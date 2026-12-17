/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Frames
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.BinaryOrder
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
public import CSLibExt.Computability.CookLevin
public import Mathlib.Tactic.FinCases
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Prepare the certificate input

Unwrap the increasing seed and check it using unary enumeration and canonical binary words.
Preserve the four trace payloads without parsing them until they are run.
-/

@[expose] public section

section

/- Increasing seed row validator

The verified entry convention is a *canonical* `bitEncode (α := List Nat) seed`
on `.field .input`, with all other stacks empty (or the `st` invariant for an
already-consumed prefix). Normalize an arbitrary instance row before entry.
This module does not promise agreement with `bitDecode` on noncanonical bytes.
-/

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.SeedRow

open Turing Function Computability
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open MetaMathlibExt.TM2Embedding
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal

inductive K | field (k : PairSplit.K) | emit (k : EmitSS.K) | count | temp
  deriving DecidableEq

instance : Fintype K where
  elems := {K.count, .temp} ∪ Finset.univ.image K.field ∪ Finset.univ.image K.emit
  complete k := by cases k <;> simp

@[reducible] def Γ : K → Type
  | .field _ => Bool
  | .emit k => EmitSS.Γ k
  | .count | .temp => Unit

inductive Lab
  | loop | copyOut | copyBack | field (l : PairSplit.Lab) | unary (l : UnaryNat.Lab)
  | ord (l : BinaryOrder.Lab) | yes | no
  deriving DecidableEq

instance : Fintype Lab where
  elems := {Lab.loop, .copyOut, .copyBack, .yes, .no} ∪ Finset.univ.image Lab.field ∪
    Finset.univ.image Lab.unary ∪ Finset.univ.image Lab.ord
  complete l := by cases l <;> simp

def fieldEmb : SEmb (fun _ : PairSplit.K => Bool) Γ where
  e := K.field
  inj := fun _ _ h => K.field.inj h
  ι _ := Equiv.refl _

def emitEmb : SEmb EmitSS.Γ Γ where
  e := K.emit
  inj := fun _ _ h => K.emit.inj h
  ι _ := Equiv.refl _

def ordEmb : SEmb (fun _ : BinaryOrder.K => Bool) Γ where
  e := fun
    | .a => .field .left
    | .b => .emit .O
  inj lhs rhs h := by cases lhs <;> cases rhs <;> cases h <;> rfl
  ι k := by cases k <;> exact Equiv.refl _

def ordNext (o : Ordering) : Lab := if o = .eq then .loop else .no

def fieldLabel : PairSplit.Lab → Lab
  | .good => .ord (.scan .eq)
  | .bad => .no
  | l => .field l

def emitLabel : UnaryNat.Lab → Lab
  | .done => .field .read
  | l => .unary l

def ordLabel : BinaryOrder.Lab → Lab
  | .done o => ordNext o
  | l => .ord l

/- One counter increment per frame. The copy gives the existing unary-to-binary
machine its own disposable counter. The binary comparator consumes both operands. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .loop => .peek (.field .input) (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .yes) (incr .count () .copyOut)
  | .copyOut => xfer .count [⟨.emit .A, EmitSS.U⟩, ⟨.temp, ()⟩] .copyOut .copyBack
  | .copyBack => xfer .temp [⟨.count, ()⟩] .copyBack (.unary (.emit .hv))
  | .field l => mapS fieldEmb fieldLabel (PairSplit.prog l)
  | .unary l => mapS emitEmb emitLabel (UnaryNat.prog false l)
  | .ord l => mapS ordEmb ordLabel (BinaryOrder.prog l)
  | .yes | .no => .halt

private theorem embeds_field : Embeds fieldEmb fieldLabel PairSplit.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_emit : Embeds emitEmb emitLabel (UnaryNat.prog false) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_ord : Embeds ordEmb ordLabel BinaryOrder.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/- A finite Host component, for embedding in a larger verifier. -/
abbrev component : Host.Comp where
  K := K
  Γ := Γ
  finΓ k := by cases k with | emit j => cases j <;> infer_instance | _ => infer_instance
  L := Lab
  prog := prog
  ks := PairSplit.component.ks.map K.field ++ (UnaryNat.component false).ks.map K.emit ++
    [K.count, K.temp]
  ks_nodup := by decide
  mem_ks k := by
    cases k with
    | field j => cases j <;> decide
    | emit j => cases j <;> decide
    | count => decide
    | temp => decide

def emitSt (count : Nat) (out : List Bool) : (k : EmitSS.K) → List (EmitSS.Γ k)
  | .A => cnt EmitSS.U count
  | .O => out
  | _ => []

/- Remaining raw fields, saved unary position, and the two workspaces. -/
def st (input left : List Bool) (i disposable : Nat) (out : List Bool) :
    (k : K) → List (Γ k)
  | .field k => PairSplit.st input left [] k
  | .emit k => emitSt disposable out k
  | .count => cnt () i
  | .temp => []

/- The scratch-free entry invariant, with `i` already processed fields. -/
abbrev ready (i : Nat) (input : List Bool) : (k : K) → List (Γ k) := st input [] i 0 []

private theorem loop_nil (i : Nat) (v : Bool) :
    Run prog 1 ⟨some .loop, v, ready i []⟩ ⟨some .yes, true, ready i []⟩ := by
  apply Run.single
  simp [prog, TM2.stepAux, ready, st, PairSplit.st]

private theorem loop_cons (b : Bool) (r : List Bool) (i : Nat) (v : Bool) :
    Run prog 1 ⟨some .loop, v, ready i (b :: r)⟩
      ⟨some .copyOut, false, ready (i + 1) (b :: r)⟩ := by
  have hs : update (ready i (b :: r)) K.count (() :: cnt () i) = ready (i + 1) (b :: r) := by
    funext k
    cases k <;> simp [ready, st, update, cnt_succ]
  apply Run.single
  simpa [prog, TM2.stepAux, ready, st, PairSplit.st, incr] using hs

private theorem copy_count (x : List Bool) (i : Nat) (v : Bool) :
    Run prog (2 * i + 2) ⟨some .copyOut, v, ready i x⟩
      ⟨some (.unary (.emit .hv)), false, st x [] i i []⟩ := by
  have h := copy_run (M := prog) (a := K.count) (c := K.emit .A) (t := K.temp)
    (l₁ := Lab.copyOut) (l₂ := Lab.copyBack) (next := Lab.unary (.emit .hv))
    (ua := ()) (uc := EmitSS.U) (ut := ()) rfl rfl (by decide) (by decide) (by decide)
    i 0 v (ready i x) rfl rfl rfl
  have he : update (ready i x) (.emit .A) (cnt EmitSS.U (i + 0)) = st x [] i i [] := by
    funext k
    cases k with
    | emit j => cases j <;> simp [ready, st, emitSt, update]
    | field j => simp [ready, st, update]
    | count => simp [ready, st, update]
    | temp => simp [ready, st, update]
  have ht : (Flag.tag false : Bool) = false := rfl
  simpa only [he, ht] using h

private theorem emit_count (x : List Bool) (i : Nat) (v : Bool) :
    ∃ v', RunLe prog (710 * i + 306) ⟨some (.unary (.emit .hv)), v, st x [] i i []⟩
      ⟨some (.field .read), v', st x [] i 0 (encodeNat i)⟩ := by
  obtain ⟨v', U, hr, ho, ha, hh, ht, hx, hf⟩ :=
    UnaryNat.run_raw i [] v (emitSt i []) rfl rfl rfl rfl rfl
  have hU : U = emitSt 0 (encodeNat i) := by
    funext j
    cases j with
    | O => simpa [emitSt] using ho
    | A => exact ha
    | H => exact hh
    | T => exact ht
    | X => exact hx
    | _ => exact hf _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hU] at hr
  obtain ⟨T, hr', hA, hF⟩ := runLe_embed emitLabel embeds_emit hr
    (S' := st x [] i i []) (by intro j; exact (List.map_id _).symm)
  have he : T = st x [] i 0 (encodeNat i) := by
    funext k
    cases k with
    | emit j => exact (hA j).trans (List.map_id _)
    | field j => exact hF _ (by intro l h; change K.emit l = K.field j at h; cases h)
    | count => exact hF _ (by intro l; cases l <;> decide)
    | temp => exact hF _ (by intro l; cases l <;> decide)
  exact ⟨v', he ▸ hr'⟩

private theorem read_field (p r : List Bool) (i : Nat) (v : Bool) :
    ∃ v', RunLe prog (2 * p.length + 2)
      ⟨some (.field .read), v, st (delimit p ++ r) [] i 0 (encodeNat i)⟩
      ⟨some (.ord (.scan .eq)), v', st r p i 0 (encodeNat i)⟩ := by
  obtain ⟨v', hr⟩ := PairSplit.run_delimit p r [] v
  simp only [List.append_nil] at hr
  obtain ⟨T, hr', hA, hF⟩ := runLe_embed fieldLabel embeds_field (hr.le le_rfl)
    (S' := st (delimit p ++ r) [] i 0 (encodeNat i)) (by intro j; exact (List.map_id _).symm)
  have he : T = st r p i 0 (encodeNat i) := by
    funext k
    cases k with
    | field j => exact (hA j).trans (List.map_id _)
    | emit j => exact hF _ (by intro l h; change K.field l = K.emit j at h; cases h)
    | count => exact hF _ (by intro l; cases l <;> decide)
    | temp => exact hF _ (by intro l; cases l <;> decide)
  exact ⟨v', he ▸ hr'⟩

private theorem compare_field (a i : Nat) (r : List Bool) (v : Bool) :
    ∃ v', RunLe prog (a.size + i.size + 1)
      ⟨some (.ord (.scan .eq)), v, st r (encodeNat a) i 0 (encodeNat i)⟩
      ⟨some (ordNext (compare a i)), v', ready i r⟩ := by
  obtain ⟨v', hr⟩ := BinaryOrder.run_encodeNat a i v
  obtain ⟨T, hr', hA, hF⟩ := runLe_embed ordLabel embeds_ord hr
    (S' := st r (encodeNat a) i 0 (encodeNat i))
    (by intro j; cases j <;> exact (List.map_id _).symm)
  have he : T = ready i r := by
    funext k
    cases k with
    | field j =>
      cases j with
      | left => exact hA .a
      | _ => exact hF _ (by intro l; cases l <;> decide)
    | emit j =>
      cases j with
      | O => exact hA .b
      | _ => exact hF _ (by intro l; cases l <;> decide)
    | count => exact hF _ (by intro l; cases l <;> decide)
    | temp => exact hF _ (by intro l; cases l <;> decide)
  exact ⟨v', he ▸ hr'⟩

/- One canonical field, with an *arbitrary* untouched suffix. The comparison
loops on equality and rejects otherwise; both outcomes restore clean workspaces. -/
theorem run_record (a i : Nat) (r : List Bool) (v : Bool) :
    let j := i + 1
    ∃ v', RunLe prog (712 * j + 3 * a.size + j.size + 312)
      ⟨some .loop, v, ready i (delimit (encodeNat a) ++ r)⟩
      ⟨some (if a = j then .loop else .no), v', ready j r⟩ := by
  intro j
  let x := delimit (encodeNat a) ++ r
  have hne : x ≠ [] := by dsimp [x]; cases encodeNat a <;> simp [delimit]
  have h₁ : Run prog 1 ⟨some .loop, v, ready i x⟩ ⟨some .copyOut, false, ready j x⟩ := by
    cases hx : x with
    | nil => exact (hne hx).elim
    | cons b w => simpa only [hx] using loop_cons b w i v
  have h₂ := copy_count x j false
  obtain ⟨v₃, h₃⟩ := emit_count x j false
  obtain ⟨v₄, h₄⟩ := read_field (encodeNat a) r j v₃
  obtain ⟨v₅, h₅⟩ := compare_field a j r v₄
  have h := (((((h₁.le le_rfl).trans (h₂.le le_rfl)).trans h₃).trans h₄).trans h₅)
  simp only [BinaryNatEncoding.length_encodeNat, ordNext, Nat.compare_eq_eq] at h
  exact ⟨v₅, h.mono (by omega)⟩

private theorem encode_cons (a : Nat) (as : List Nat) :
    bitEncode (a :: as) = delimit (encodeNat a) ++ bitEncode as := rfl

private theorem length_row (as : List Nat) : as.length ≤ (bitEncode as).length := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [encode_cons, List.length_cons, List.length_append, length_delimit]
    omega

private theorem size_le_self (i : Nat) : i.size ≤ i := by
  rw [← BinaryNatEncoding.length_encodeNat]
  exact EmitSS.encodeNat_length_le i

/- From a canonical suffix and a count of already processed fields, verify the
corresponding consecutive range. `cap` bounds both total count and raw bit size. -/
theorem run_from (as : List Nat) (cap i : Nat) (v : Bool)
    (hi : i + as.length ≤ cap) (hx : (bitEncode as).length ≤ cap) :
    ∃ v' S, RunLe prog (as.length * (1000 * (cap + 1)) + 1)
      ⟨some .loop, v, ready i (bitEncode as)⟩
      ⟨some (if as = List.range' (i + 1) as.length then .yes else .no), v', S⟩ := by
  induction as generalizing i v with
  | nil => exact ⟨true, ready i [], (loop_nil i v).le (by simp)⟩
  | cons a as ih =>
    rw [encode_cons] at hx ⊢
    have hx' : (bitEncode as).length ≤ cap := by
      simp only [List.length_append] at hx
      omega
    have ha : a.size ≤ cap := by
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat] at hx
      omega
    simp only [List.length_cons] at hi ⊢
    obtain ⟨v', h⟩ := run_record a i (bitEncode as) v
    have hj : (i + 1).size ≤ i + 1 := size_le_self _
    have hb : RunLe prog (1000 * (cap + 1))
        ⟨some .loop, v, ready i (delimit (encodeNat a) ++ bitEncode as)⟩
        ⟨some (if a = i + 1 then .loop else .no), v', ready (i + 1) (bitEncode as)⟩ :=
      h.mono (by omega)
    by_cases he : a = i + 1
    · obtain ⟨v'', S, hr⟩ := ih (i + 1) v' (by omega) hx'
      simp only [ite_eq_left he] at hb
      have hrange : (a :: as = List.range' (i + 1) (as.length + 1)) ↔
          as = List.range' (i + 1 + 1) as.length := by
        rw [List.range'_succ]
        exact ⟨fun h => (List.cons.inj h).2, fun h => congrArg₂ List.cons he h⟩
      let c := 1000 * (cap + 1)
      have htime : c + (as.length * c + 1) = (as.length + 1) * c + 1 := by
        rw [Nat.succ_mul as.length c]
        omega
      refine ⟨v'', S, ?_⟩
      have hh := hb.trans hr
      change RunLe prog (c + (as.length * c + 1)) _ _ at hh
      rw [htime] at hh
      simpa only [hrange] using hh
    · simp only [ite_eq_right he] at hb
      refine ⟨v', ready (i + 1) (bitEncode as), ?_⟩
      have hb' := hb.mono (show 1000 * (cap + 1) ≤ (as.length + 1) * (1000 * (cap + 1)) + 1 by
        rw [Nat.succ_mul as.length (1000 * (cap + 1))]
        omega)
      simpa [List.range'_succ, he] using hb'

/- Standalone component contract: given the *canonical encoded row*, start
with all work stacks empty and reach yes iff it is exactly `[1,…, n]`.
In particular the raw empty list reaches yes. The bound is in input bits. -/
theorem run (as : List Nat) (v : Bool) :
    ∃ v' S, RunLe prog (1000 * ((bitEncode as).length + 1) ^ 2 + 1)
      ⟨some .loop, v, ready 0 (bitEncode as)⟩
      ⟨some (if as = List.range' 1 as.length then .yes else .no), v', S⟩ := by
  let n := (bitEncode as).length
  have hn : as.length ≤ n := length_row as
  obtain ⟨v', S, h⟩ := run_from as n 0 v (by simpa only [Nat.zero_add] using hn) le_rfl
  refine ⟨v', S, h.mono ?_⟩
  calc
    as.length * (1000 * (n + 1)) + 1 ≤ (n + 1) * (1000 * (n + 1)) + 1 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ = 1000 * (n + 1) ^ 2 + 1 := by ring

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.SeedRow

end

section

/- Prepare a raw certificate without opening its four path payloads. -/
namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.CertificatePrepare

open Turing Function MetaMathlibExt
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF

abbrev Bits := List Bool
abbrev PathBits := Bits × Bits × Bits × Bits

def takeSingleton : List Bits → Option Bits
  | [b] => some b
  | _ => none

def parseOne (buf : Bits) : Option Bits :=
  (FixedFrames.decode 1 buf).bind takeSingleton

/- Unwrap exactly five outer frames and exactly two nested singleton frames
around the seed. The path payloads are deliberately never decoded here. -/
def peel (w : Bits) : Option (Bits × PathBits) :=
  (FixedFrames.decode 5 w).bind fun
    | [packed, a, b, c, d] =>
      ((parseOne packed).bind parseOne).map fun raw => (raw, a, b, c, d)
    | _ => none

def decode (w : Bits) : Option (List Nat × PathBits) :=
  (peel w).bind fun (raw, paths) =>
    (bitDecode (α := List Nat) raw).bind fun seed =>
      if seed = List.range' 1 seed.length then some (seed, paths) else none

private theorem only_one (fs : List Bits) (h : fs.length = 1) : ∃ b, fs = [b] := by
  rcases fs with _ | ⟨a, _ | ⟨b, tail⟩⟩ <;> simp_all

private theorem only_five (fs : List Bits) (h : fs.length = 5) :
    ∃ a b c d e, fs = [a, b, c, d, e] := by
  rcases fs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩ <;> simp_all

/- Raw framing statement, without a condition on the contents of any path. -/
theorem peel_iff (w raw a b c d : Bits) : peel w = some (raw, a, b, c, d) ↔
    w = ([delimit (delimit raw), a, b, c, d].map delimit).flatten := by
  let packed := delimit (delimit raw)
  have inner : FixedFrames.decode 1 packed = some [delimit raw] := by
    exact FixedFrames.decode_iff.mpr ⟨rfl, by simp [packed]⟩
  have inner' : FixedFrames.decode 1 (delimit raw) = some [raw] := by
    exact FixedFrames.decode_iff.mpr ⟨rfl, by simp⟩
  constructor
  · intro h
    unfold peel at h
    obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hw, hl⟩ := (FixedFrames.decode_iff.mp hf).symm
    obtain ⟨p, aa, bb, cc, dd, rfl⟩ := only_five fs hl
    change ((parseOne p).bind parseOne).map (fun t => (t, aa, bb, cc, dd)) = _ at h
    obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp h
    have hh : t = raw ∧ aa = a ∧ bb = b ∧ cc = c ∧ dd = d := by
      simpa only [Prod.mk.injEq] using he
    obtain ⟨hr, ha, hb, hc, hd⟩ := hh
    subst t; subst aa; subst bb; subst cc; subst dd
    obtain ⟨m, hm, hs⟩ := Option.bind_eq_some_iff.mp ht
    unfold parseOne at hm hs
    obtain ⟨us, hu, he⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨hp, huLen⟩ := (FixedFrames.decode_iff.mp hu).symm
    obtain ⟨u, rfl⟩ := only_one us huLen
    obtain ⟨vs, hv, he'⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hm', hvLen⟩ := (FixedFrames.decode_iff.mp hv).symm
    obtain ⟨v, rfl⟩ := only_one vs hvLen
    simp only [takeSingleton, Option.some.injEq] at he he'
    subst u; subst v
    have hm'' : m = delimit raw := by simpa using hm'
    have hp' : p = delimit (delimit raw) := by simpa [hm''] using hp
    simpa [hp'] using hw
  · intro hw
    rw [hw]
    have h : FixedFrames.decode 5 (([packed, a, b, c, d].map delimit).flatten) =
        some [packed, a, b, c, d] := FixedFrames.decode_iff.mpr ⟨rfl, rfl⟩
    change peel (([packed, a, b, c, d].map delimit).flatten) = _
    unfold peel
    rw [h]
    have hp : parseOne packed = some (delimit raw) := by rw [parseOne, inner]; rfl
    have hraw : parseOne (delimit raw) = some raw := by rw [parseOne, inner']; rfl
    simp only [Option.bind_some, hp, hraw, Option.map_some]

/- Direct raw-language specification for preparation; the four paths are opaque. -/
theorem decode_iff (w : Bits) (seed : List Nat) (a b c d : Bits) :
    decode w = some (seed, a, b, c, d) ↔ ∃ raw : Bits,
      w = ([delimit (delimit raw), a, b, c, d].map delimit).flatten ∧
      bitDecode raw = some seed ∧ seed = List.range' 1 seed.length := by
  constructor
  · intro h
    unfold decode at h
    obtain ⟨⟨raw, p⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hseed : s = List.range' 1 s.length
    · rw [ite_eq_left hseed] at h
      obtain ⟨he, hpaths⟩ := Prod.mk.inj (Option.some.inj h)
      subst s; subst p
      exact ⟨raw, (peel_iff w raw a b c d).mp hp, hs, hseed⟩
    · simp only [ite_eq_right hseed, reduceCtorEq] at h
  · rintro ⟨raw, hwire, hs, hseed⟩
    have hp := (peel_iff w raw a b c d).mpr hwire
    simp only [decode, hp, Option.bind_some, hs, ite_eq_left hseed]

inductive BKey
  | outer (k : FixedFrames.K 5) | middle | norm (k : ListNatMachine.K) | temp
  deriving DecidableEq

inductive K | bits (k : BKey) | check (k : SeedRow.K)
  deriving DecidableEq

inductive Lab
  | outer (l : FixedFrames.Lab 5) | one (second : Bool) (l : FixedFrames.Lab 1)
  | norm (l : ListNatMachine.Lab) | copy1 | copy2 | check (l : SeedRow.Lab)
  | cleanup | yes | no
  deriving DecidableEq

instance : Fintype BKey where
  elems := {BKey.middle, .temp} ∪ Finset.univ.image BKey.outer ∪ Finset.univ.image BKey.norm
  complete k := by cases k <;> simp

instance : Fintype K where
  elems := Finset.univ.image K.bits ∪ Finset.univ.image K.check
  complete k := by cases k <;> simp

instance : Fintype Lab where
  elems := {Lab.copy1, .copy2, .cleanup, .yes, .no} ∪ Finset.univ.image Lab.outer ∪
    Finset.univ.image Lab.norm ∪ Finset.univ.image Lab.check ∪
    Finset.univ.image (fun p : Bool × FixedFrames.Lab 1 => Lab.one p.1 p.2)
  complete l := by cases l <;> simp

@[reducible] def Γ : K → Type
  | .bits _ => Bool
  | .check k => SeedRow.Γ k

def outerEmb : SEmb (fun _ : FixedFrames.K 5 => Bool) Γ :=
  ⟨fun k => .bits (.outer k), by intro a b h; cases h; rfl, fun _ => Equiv.refl _⟩

def firstPort : FixedFrames.K 1 → K
  | .input => .bits (.outer (.slot 0))
  | .work => .bits (.outer .work)
  | .slot _ => .bits .middle

def secondPort : FixedFrames.K 1 → K
  | .input => .bits .middle
  | .work => .bits (.outer .work)
  | .slot _ => .bits (.norm .input)

def oneEmb (b : Bool) : SEmb (fun _ : FixedFrames.K 1 => Bool) Γ where
  e := if b then secondPort else firstPort
  inj i j h := by
    cases b <;> cases i <;> cases j <;>
      first | rfl | exact congrArg FixedFrames.K.slot (Subsingleton.elim _ _) | cases h
  ι k := by cases b <;> cases k <;> exact Equiv.refl _

def normEmb : SEmb (fun _ : ListNatMachine.K => Bool) Γ :=
  ⟨fun k => .bits (.norm k), by intro a b h; cases h; rfl, fun _ => Equiv.refl _⟩

def checkEmb : SEmb SeedRow.Γ Γ :=
  ⟨K.check, fun _ _ h => K.check.inj h, fun _ => Equiv.refl _⟩

def outerLabel : FixedFrames.Lab 5 → Lab
  | .yes => .one false (FixedFrames.entry 1 0)
  | .no => .no
  | l => .outer l

def oneLabel (b : Bool) : FixedFrames.Lab 1 → Lab
  | .yes => if b then .norm .loop else .one true (FixedFrames.entry 1 0)
  | .no => .no
  | l => .one b l

def normLabel : ListNatMachine.Lab → Lab
  | .good => .copy1
  | .bad => .no
  | l => .norm l

def checkLabel : SeedRow.Lab → Lab
  | .yes => .cleanup
  | .no => .no
  | l => .check l

def checkKs : List K := SeedRow.component.ks.map K.check
private theorem checkKs_nodup : checkKs.Nodup := by decide
private theorem check_mem (k : SeedRow.K) : K.check k ∈ checkKs :=
  List.mem_map.mpr ⟨k, SeedRow.component.mem_ks k, rfl⟩
private theorem bits_not_mem (k : BKey) : K.bits k ∉ checkKs := by
  intro h; obtain ⟨j, _, he⟩ := List.mem_map.mp h; cases he

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .outer l => mapS outerEmb outerLabel (FixedFrames.prog l)
  | .one b l => mapS (oneEmb b) (oneLabel b) (FixedFrames.prog l)
  | .norm l => mapS normEmb normLabel (ListNatMachine.prog l)
  | .copy1 => moveB (.bits (.norm .output)) (.bits .temp) some id .copy1 .copy2
  | .copy2 => splitB (.bits .temp) (.bits (.norm .output)) (.check (.field .input)) some id id
      .copy2 (.check .loop)
  | .check l => mapS checkEmb checkLabel (SeedRow.prog l)
  | .cleanup => cleanS checkKs .cleanup .yes
  | .yes | .no => .halt

private theorem embeds_outer : Embeds outerEmb outerLabel FixedFrames.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem embeds_one (b : Bool) : Embeds (oneEmb b) (oneLabel b) FixedFrames.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem embeds_norm : Embeds normEmb normLabel ListNatMachine.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem embeds_check : Embeds checkEmb checkLabel SeedRow.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

noncomputable abbrev component : Host.Comp where
  K := K
  Γ := Γ
  finΓ k := by
    cases k with
    | bits _ => infer_instance
    | check j => exact SeedRow.component.finΓ j
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := by simp

def frameSt {n : Nat} (buf : Bits) (f : List Bits) : FixedFrames.K n → Bits
  | .input => buf
  | .work => []
  | .slot i => f[i.val]?.getD []

abbrev rowSt (raw canonical : Bits) :=
  ListNatMachine.st raw [] canonical (NormalizeMachine.st [] [] [])

def layout (buf : Bits) (fs : List Bits) (mid raw canonical : Bits)
    (check : (j : SeedRow.K) → List (SeedRow.Γ j)) : (k : K) → List (Γ k)
  | .bits (.outer j) => frameSt buf fs j
  | .bits .middle => mid
  | .bits (.norm j) => rowSt raw canonical j
  | .bits .temp => []
  | .check j => check j

abbrev emptyCheck : (j : SeedRow.K) → List (SeedRow.Γ j) := fun _ => []
def pathSlots (p : PathBits) := [[], p.1, p.2.1, p.2.2.1, p.2.2.2]

abbrev init (w : Bits) : (k : K) → List (Γ k) := layout w [] [] [] [] emptyCheck

def output (seed : List Nat) (p : PathBits) : (k : K) → List (Γ k) :=
  layout [] (pathSlots p) [] [] (bitEncode seed) emptyCheck

abbrev normReady (raw : Bits) (p : PathBits) := layout [] (pathSlots p) [] raw [] emptyCheck

private theorem mounted_frames {n : Nat} (E : SEmb (fun _ : FixedFrames.K n => Bool) Γ)
    (φ : FixedFrames.Lab n → Lab) (he : Embeds E φ FixedFrames.prog prog)
    (buf : Bits) (v : Bool) (S : (k : K) → List (Γ k)) (ha : Agree E (frameSt buf []) S) :
    ∃ w T, RunLe prog (n * (buf.length + 1) + 1) ⟨some (φ (FixedFrames.entry n 0)), v, S⟩
      ⟨some (φ (if (FixedFrames.decode n buf).isSome then .yes else .no)), w, T⟩ ∧
      Frame E S T ∧ ∀ fs, FixedFrames.decode n buf = some fs → Agree E (frameSt [] fs) T := by
  obtain ⟨w, U, h, hout⟩ := FixedFrames.run n buf v (frameSt buf []) rfl rfl (fun _ => rfl)
  obtain ⟨T, hr, hA, hf⟩ := runLe_embed φ he h ha
  refine ⟨w, T, hr, hf, ?_⟩
  intro fs hfs
  obtain ⟨hi, hw, hs⟩ := hout fs hfs
  have hu : U = frameSt [] fs := by
    funext k
    cases k with
    | input => exact hi
    | work => exact hw
    | slot i => simp [frameSt, hs i]
  simpa only [hu] using hA

private theorem outer_run (w : Bits) (v : Bool) :
    ∃ v' S, RunLe prog (5 * (w.length + 1) + 1)
      ⟨some (.outer (FixedFrames.entry 5 0)), v, init w⟩
      ⟨some (if (FixedFrames.decode 5 w).isSome then .one false (FixedFrames.entry 1 0)
        else .no), v', S⟩ ∧
      ∀ fs, FixedFrames.decode 5 w = some fs → S = layout [] fs [] [] [] emptyCheck := by
  obtain ⟨v', S, h, hf, ho⟩ := mounted_frames outerEmb outerLabel embeds_outer w v (init w)
    (by intro k; exact (List.map_id _).symm)
  have hs : outerLabel (FixedFrames.entry 5 0) = .outer (FixedFrames.entry 5 0) := rfl
  rw [hs] at h
  refine ⟨v', S, ?_, ?_⟩
  · cases hd : FixedFrames.decode 5 w <;> simpa [hd, outerLabel] using h
  · intro fs hd
    have ha := ho fs hd
    funext k
    cases k with
    | check j => exact hf _ (by intro l e; cases e)
    | bits j =>
      cases j with
      | outer i => exact (ha i).trans (List.map_id _)
      | _ => exact hf _ (by intro l e; cases e)

private theorem mounted_one (b : Bool) (buf : Bits) (v : Bool) (S : (k : K) → List (Γ k))
    (ha : Agree (oneEmb b) (frameSt buf []) S) :
    ∃ w T, RunLe prog (buf.length + 2) ⟨some (.one b (FixedFrames.entry 1 0)), v, S⟩
      ⟨some (if (parseOne buf).isSome then oneLabel b .yes else .no), w, T⟩ ∧
      Frame (oneEmb b) S T ∧ ∀ raw, parseOne buf = some raw
        → Agree (oneEmb b) (frameSt [] [raw]) T := by
  obtain ⟨w, T, h, hf, ho⟩ := mounted_frames (oneEmb b) (oneLabel b) (embeds_one b) buf v S ha
  have hs : oneLabel b (FixedFrames.entry 1 0) = .one b (FixedFrames.entry 1 0) := rfl
  rw [hs] at h
  cases hd : FixedFrames.decode 1 buf with
  | none =>
    refine ⟨w, T, ?_, hf, ?_⟩
    · simpa [parseOne, hd, oneLabel] using h
    · intro raw h; simp [parseOne, hd] at h
  | some fs =>
    obtain ⟨p, rfl⟩ := only_one fs ((FixedFrames.decode_iff.mp hd).symm).2
    refine ⟨w, T, ?_, hf, ?_⟩
    · simpa [parseOne, hd, takeSingleton] using h
    · intro raw h
      have hr : p = raw := by simpa [parseOne, hd, takeSingleton] using h
      subst raw; exact ho [p] hd

private theorem first_run (p a b c d : Bits) (v : Bool) :
    ∃ v' S, RunLe prog (p.length + 2)
      ⟨some (.one false (FixedFrames.entry 1 0)), v, layout [] [p, a, b, c, d] [] [] [] emptyCheck⟩
      ⟨some (if (parseOne p).isSome then .one true (FixedFrames.entry 1 0) else .no), v', S⟩ ∧
      ∀ q, parseOne p = some q → S = layout [] [[], a, b, c, d] q [] [] emptyCheck := by
  obtain ⟨v', S, h, hf, ho⟩ := mounted_one false p v (layout [] [p, a, b, c, d] [] [] [] emptyCheck)
    (by intro k; cases k <;> exact (List.map_id _).symm)
  refine ⟨v', S, h, ?_⟩
  intro q hq
  have ha := ho q hq
  funext k
  cases k with
  | check j => exact hf _ (by intro j e; cases j <;> cases e)
  | bits j =>
    cases j with
    | middle => exact (ha (.slot 0)).trans (List.map_id _)
    | outer j =>
      cases j with
      | input => exact hf _ (by intro r e; cases r <;> cases e)
      | work => exact (ha .work).trans (List.map_id _)
      | slot i =>
        fin_cases i
        · exact (ha .input).trans (List.map_id _)
        all_goals exact hf _ (by intro r e; cases r <;> cases e)
    | _ => exact hf _ (by intro r e; cases r <;> cases e)

private theorem second_run (q : Bits) (p : PathBits) (v : Bool) :
    ∃ v' S, RunLe prog (q.length + 2)
      ⟨some (.one true (FixedFrames.entry 1 0)), v, layout [] (pathSlots p) q [] [] emptyCheck⟩
      ⟨some (if (parseOne q).isSome then .norm .loop else .no), v', S⟩ ∧
      ∀ r, parseOne q = some r → S = normReady r p := by
  obtain ⟨v', S, h, hf, ho⟩ := mounted_one true q v (layout [] (pathSlots p) q [] [] emptyCheck)
    (by intro k; cases k <;> exact (List.map_id _).symm)
  refine ⟨v', S, h, ?_⟩
  intro r hr
  have ha := ho r hr
  funext k
  cases k with
  | check j => exact hf _ (by intro j e; cases j <;> cases e)
  | bits j =>
    cases j with
    | middle => exact (ha .input).trans (List.map_id _)
    | outer j =>
      cases j with
      | work => exact (ha .work).trans (List.map_id _)
      | _ => exact hf _ (by intro r e; cases r <;> cases e)
    | norm j =>
      cases j with
      | input => exact (ha (.slot 0)).trans (List.map_id _)
      | _ => exact hf _ (by intro r e; cases r <;> cases e)
    | temp => exact hf _ (by intro r e; cases r <;> cases e)

private theorem parseOne_exact {buf raw : Bits} (h : parseOne buf = some raw) :
    buf = delimit raw := by
  obtain ⟨fs, hf, hh⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hp, hlen⟩ := (FixedFrames.decode_iff.mp hf).symm
  obtain ⟨p, rfl⟩ := only_one fs hlen
  have he : p = raw := by simpa [takeSingleton] using hh
  simpa [he] using hp

private theorem peel_run (w : Bits) (v : Bool) :
    ∃ v' S, RunLe prog (7 * w.length + 10)
      ⟨some (.outer (FixedFrames.entry 5 0)), v, init w⟩
      ⟨some (if (peel w).isSome then .norm .loop else .no), v', S⟩ ∧
      ∀ raw p, peel w = some (raw, p) → S = normReady raw p ∧ raw.length ≤ w.length := by
  obtain ⟨v₀, S₀, h₀, ho⟩ := outer_run w v
  cases hw : FixedFrames.decode 5 w with
  | none =>
    refine ⟨v₀, S₀, ?_, ?_⟩
    · simpa [peel, hw] using h₀.mono (by omega : 5 * (w.length + 1) + 1 ≤ 7 * w.length + 10)
    · intro raw p h; simp [peel, hw] at h
  | some fs =>
    obtain ⟨hex, hlen⟩ := (FixedFrames.decode_iff.mp hw).symm
    obtain ⟨p, a, b, c, d, rfl⟩ := only_five fs hlen
    have hp : p.length ≤ w.length := by
      have hh := congrArg List.length hex
      simp [length_delimit] at hh
      omega
    have he := ho [p, a, b, c, d] hw
    simp only [hw, Option.isSome_some, ite_true, he] at h₀
    obtain ⟨v₁, S₁, h₁, hS₁⟩ := first_run p a b c d v₀
    cases hq : parseOne p with
    | none =>
      refine ⟨v₁, S₁, ?_, ?_⟩
      · have h := (h₀.trans h₁).mono (by omega :
          5 * (w.length + 1) + 1 + (p.length + 2) ≤ 7 * w.length + 10)
        simpa [peel, hw, hq] using h
      · intro raw p' h; simp [peel, hw, hq] at h
    | some q =>
      have hh := congrArg List.length (parseOne_exact hq)
      simp only [length_delimit] at hh
      have hf := hS₁ q hq
      simp only [hq, Option.isSome_some, ite_true, hf] at h₁
      obtain ⟨v₂, S₂, h₂, hS₂⟩ := second_run q (a, b, c, d) v₁
      have h := ((h₀.trans h₁).trans h₂).mono (by omega :
        5 * (w.length + 1) + 1 + (p.length + 2) + (q.length + 2) ≤ 7 * w.length + 10)
      refine ⟨v₂, S₂, ?_, ?_⟩
      · cases hr : parseOne q <;> simpa [peel, hw, hq, hr] using h
      · intro raw p' h
        have he : parseOne q = some raw ∧ (a, b, c, d) = p' := by
          simpa [peel, hw, hq] using h
        obtain ⟨hr, rfl⟩ := he
        have h := congrArg List.length (parseOne_exact hr)
        simp only [length_delimit] at h
        exact ⟨hS₂ raw hr, by omega⟩

private theorem norm_run (raw : Bits) (p : PathBits) (v : Bool) :
    ∃ w S, RunLe prog (11 * raw.length + 2) ⟨some (.norm .loop), v, normReady raw p⟩
      ⟨some (if (bitDecode (α := List Nat) raw).isSome then .copy1 else .no), w, S⟩ ∧
      ∀ seed : List Nat, bitDecode raw = some seed → S = output seed p := by
  obtain ⟨w, S, hr, hf, ho⟩ := ListNatMachine.run_embedded normEmb normLabel embeds_norm raw v
    (normReady raw p) (by intro k; exact (List.map_id _).symm)
  refine ⟨w, S, ?_, ?_⟩
  · cases hd : bitDecode (α := List Nat) raw <;> simpa [hd, normLabel] using hr
  · intro seed hs
    have ha := ho seed hs
    funext k
    cases k with
    | check j => exact hf _ (by intro r e; cases e)
    | bits j =>
      cases j with
      | norm r => exact (ha r).trans (List.map_id _)
      | _ => exact hf _ (by intro r e; cases e)

private theorem copy_run (seed : List Nat) (p : PathBits) (v : Bool) :
    RunLe prog (2 * (bitEncode seed).length + 2) ⟨some .copy1, v, output seed p⟩
      ⟨some (.check .loop), false,
        layout [] (pathSlots p) [] [] (bitEncode seed) (SeedRow.ready 0 (bitEncode seed))⟩ := by
  let bs := bitEncode seed
  obtain ⟨T, h, ha, ht, hb, hf⟩ := copyB_run (M := prog)
    (a := .bits (.norm .output)) (b := .check (.field .input)) (t := .bits .temp)
    (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
    (first := .copy1) (second := .copy2) (next := .check .loop)
    rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
    bs [] v (output seed p) (by simp [output, layout, ListNatMachine.st, bs]) rfl rfl
  have he : T = layout [] (pathSlots p) [] [] bs (SeedRow.ready 0 bs) := by
    funext k
    cases k with
    | bits j =>
      cases j with
      | temp => exact ht
      | norm r =>
        cases r with
        | output => exact ha
        | _ => exact hf _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      | _ => exact hf _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    | check j =>
      cases j with
      | field x =>
        cases x with
        | input => simpa [output, layout, SeedRow.ready, SeedRow.st, PairSplit.st] using hb
        | _ => exact hf _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      | emit r =>
        cases r <;> exact hf _
          (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      | _ => exact hf _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
  exact he ▸ h.le le_rfl

def seedTM : FinTM2 where
  K := SeedRow.K
  Γ := SeedRow.Γ
  Λ := SeedRow.Lab
  σ := Bool
  k₀ := .field .input
  k₁ := .field .input
  main := .loop
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := SeedRow.prog

noncomputable def gain : Nat := TM2Composition.pushBound seedTM

def seedCost (n : Nat) : Nat := 1000 * (n + 1) ^ 2 + 1

noncomputable def budget (n : Nat) : Nat :=
  30 * n + 20 + seedCost (3 * n) + gain * seedCost (3 * n)

noncomputable def budgetPoly : Polynomial Nat :=
  let x : Polynomial Nat := Polynomial.X
  let q := Polynomial.C 1000 * (Polynomial.C 3 * x + 1) ^ 2 + 1
  Polynomial.C 30 * x + Polynomial.C 20 + q + Polynomial.C gain * q

@[simp] theorem budgetPoly_eval (n : Nat) : budgetPoly.eval n = budget n := by
  simp [budgetPoly, budget, seedCost]

private theorem check_run (seed : List Nat) (p : PathBits) (v : Bool) :
    let n := (bitEncode seed).length
    ∃ w S, RunLe prog (seedCost n + (n + gain * seedCost n + 1))
      ⟨some (.check .loop), v,
        layout [] (pathSlots p) [] [] (bitEncode seed) (SeedRow.ready 0 (bitEncode seed))⟩
      ⟨some (if seed = List.range' 1 seed.length then .yes else .no), w, S⟩ ∧
      (seed = List.range' 1 seed.length → S = output seed p) := by
  intro n
  let bs := bitEncode seed
  let start := layout [] (pathSlots p) [] [] bs (SeedRow.ready 0 bs)
  obtain ⟨w, U, h⟩ := SeedRow.run seed v
  by_cases hs : seed = List.range' 1 seed.length
  · simp only [ite_eq_left hs] at h ⊢
    obtain ⟨S, hr, hA, hF⟩ := runLe_embed checkLabel embeds_check h
      (S' := start) (by intro k; exact (List.map_id _).symm)
    have hStart : ∀ k : SeedRow.K, (SeedRow.ready 0 bs k).length ≤ n := by
      intro k
      cases k with
      | field j => cases j <;> simp [SeedRow.ready, SeedRow.st, PairSplit.st, bs, n]
      | emit j => cases j <;> exact Nat.zero_le _
      | count | temp => exact Nat.zero_le _
    obtain ⟨steps, hsteps, hexact⟩ := h
    have hslen := Host.stk_length_le seedTM hStart hexact
    have hlim : ∀ k ∈ checkKs, (S k).length ≤ n + gain * seedCost n := by
      intro k hk
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
      have hlen : (S (K.check j)).length = (U j).length := by
        have ha := congrArg List.length (hA j)
        simpa [checkEmb] using ha
      rw [hlen]
      exact (hslen j).trans (Nat.add_le_add_left (Nat.mul_le_mul_left gain hsteps) n)
    have hc := clean_run (M := prog) (self := Lab.cleanup) (next := Lab.yes) rfl checkKs_nodup
      (n + gain * seedCost n) w S hlim
    have he : (fun k => if k ∈ checkKs then [] else S k) = output seed p := by
      funext k
      cases k with
      | check j => simp [check_mem, output, layout]
      | bits j =>
        rw [ite_eq_right (bits_not_mem j)]
        have hsame : start (.bits j) = output seed p (.bits j) := by cases j <;> rfl
        exact (hF (.bits j) (by intro r e; change K.check r = K.bits j at e; cases e)).trans hsame
    rw [he] at hc
    exact ⟨Flag.tag false, output seed p, hr.trans hc, fun _ => rfl⟩
  · simp only [ite_eq_right hs] at h ⊢
    obtain ⟨S, hr, _, _⟩ := runLe_embed checkLabel embeds_check h
      (S' := start) (by intro k; exact (List.map_id _).symm)
    have hbound : seedCost n ≤ seedCost n + (n + gain * seedCost n + 1) := by omega
    exact ⟨w, S, hr.mono hbound, fun hh => (hs hh).elim⟩

private theorem seedCost_mono {a b : Nat} (h : a ≤ b) : seedCost a ≤ seedCost b := by
  unfold seedCost
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 1000
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2)) 1

/- Total raw witness preparation with a quadratic bound in `w.length`.
Only the seed is decoded and normalized; the four raw paths remain exact. -/
theorem run (w : Bits) (v : Bool) :
    ∃ v' S, RunLe prog (budget w.length) ⟨some (.outer (FixedFrames.entry 5 0)), v, init w⟩
      ⟨some (if (decode w).isSome then .yes else .no), v', S⟩ ∧
      ∀ seed p, decode w = some (seed, p) → S = output seed p := by
  obtain ⟨v₀, S₀, h₀, hS₀⟩ := peel_run w v
  cases hp : peel w with
  | none =>
    refine ⟨v₀, S₀, ?_, ?_⟩
    · have hb : 7 * w.length + 10 ≤ budget w.length := by unfold budget; omega
      simpa [decode, hp] using h₀.mono hb
    · intro seed p h; simp [decode, hp] at h
  | some f =>
    obtain ⟨raw, p⟩ := f
    obtain ⟨he, hb⟩ := hS₀ raw p hp
    simp only [hp, Option.isSome_some, ite_true, he] at h₀
    obtain ⟨v₁, S₁, h₁, hS₁⟩ := norm_run raw p v₀
    cases hs : bitDecode (α := List Nat) raw with
    | none =>
      refine ⟨v₁, S₁, ?_, ?_⟩
      · have hbound : 7 * w.length + 10 + (11 * raw.length + 2) ≤ budget w.length := by
          unfold budget; omega
        simpa [decode, hp, hs] using (h₀.trans h₁).mono hbound
      · intro seed p h; simp [decode, hp, hs] at h
    | some seed =>
      have hS := hS₁ seed hs
      simp only [hs, Option.isSome_some, ite_true, hS] at h₁
      have h₂ := copy_run seed p v₁
      obtain ⟨v₃, S₃, h₃, hout⟩ := check_run seed p false
      have hlen := decoded_list_nat_encode_length_le hs
      have hb' : (bitEncode seed).length ≤ 3 * w.length := by omega
      have hcost := seedCost_mono hb'
      have hmul := Nat.mul_le_mul_left gain hcost
      have hbound : 7 * w.length + 10 + (11 * raw.length + 2) + (2 * (bitEncode seed).length + 2) +
          (seedCost (bitEncode seed).length + ((bitEncode seed).length + gain *
            seedCost (bitEncode seed).length + 1)) ≤ budget w.length := by unfold budget; omega
      have hr := (((h₀.trans h₁).trans h₂).trans h₃).mono hbound
      have hd : decode w = (if seed = List.range' 1 seed.length then some (seed, p) else none) := by
        simp [decode, hp, hs]
      refine ⟨v₃, S₃, ?_, ?_⟩
      · by_cases he : seed = List.range' 1 seed.length
        · simpa only [hd, ite_eq_left he, Option.isSome_some, ite_true] using hr
        · simpa only [hd, ite_eq_right he, Option.isSome_none, Bool.false_eq_true, ite_false]
          using hr
      · intro seed' p' hh
        by_cases he : seed = List.range' 1 seed.length
        · have hpair : seed = seed' ∧ p = p' := by
            simpa only [hd, ite_eq_left he, Option.some.injEq, Prod.mk.injEq] using hh
          rcases hpair with ⟨rfl, rfl⟩
          exact hout he
        · simp only [hd, ite_eq_right he, reduceCtorEq] at hh

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.CertificatePrepare

end
