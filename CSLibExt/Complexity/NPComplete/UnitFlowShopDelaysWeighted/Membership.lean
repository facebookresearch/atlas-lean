/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopDelaysWeightedDefs
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# `F2|p_ij=1;t_j|Σw_jC_j` belongs to NP

Every feasible schedule `(s₁, s₂)` can be compressed without raising any completion time:
replacing `s₁` by its rank order compresses `s₁` into `{0, ..., n - 1}`, and greedily
left-shifting `s₂` in its own increasing order keeps every job's start time on `M₂` at most
`2 n + max_j t_j` while preserving non-overlap and the transportation delays. All start times,
slacks, partial products and suffix sums therefore have bit length linear in the input length.

A certificate for an instance `x` with `n` jobs `(t_j, w_j)` and bound `K` consists of:

* the total slack `K - ∑_j w_j (s₂ j + 1)`;
* one block per job `j`, holding `s₁ j`, `s₂ j`, the delay slack `s₂ j - (s₁ j + 1 + t_j)`,
  the binary-multiplication trace `P_{j,k} = bitsVal ((encodeNat w_j).drop k) * (s₂ j + 1)` for
  `0 ≤ k < (encodeNat w_j).length`, and the suffix sum `A_j = ∑_{k ≥ j} w_k (s₂ k + 1)`.

Its length is at most `64 (|x| + 1)³`.

The verifier reads `x` and `w` as raw bit strings using `PolynomialEncoding.StreamScan`,
`IsPolyTime.iterate` and the SUBSET-SUM certificate check `SSVerify.ssCheck`. For each job it
checks the delay equality `s₁ j + 1 + t_j + d_j = s₂ j`, verifies the multiplication trace bit by
bit using `P_{j,k} = 2 P_{j,k+1} + b_k (s₂ j + 1)` (with `s₂ j + 1` formed by `SSVerify.incB`),
checks the running sum `P_{j,0} + A_{j+1} = A_j`, and scans all later blocks to verify
`s₁ j ≠ s₁ k` and `s₂ j ≠ s₂ k` (which for unit-length operations is equivalent to non-overlap).
Finally it checks `A_0 + slack = K` and that the job list and certificate block list have the
same length.

The raw-string helpers (the polynomial-time Boolean combinators, the guarded loop steps, the frame
maps `frames`, `lay`, `cut`, `suf` and `fld`, and the decoding lemmas) are adapted from the private
helpers of `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyLengthLe)
open Computability (decodeNat encodeNat)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (incB incB_encodeNat pick ssCheck ssCheck_encode)
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat normalizeNat_encodeNat
  normalizeNat_eq_encode_decode)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Polynomial-time maps on raw bit strings -/

private theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem bitEncode_bits_append (x y : List Bool) :
    bitEncode (x ++ y) = bitEncode x ++ bitEncode y := by
  change (((x ++ y).map bitEncode).map delimit).flatten =
    ((x.map bitEncode).map delimit).flatten ++ ((y.map bitEncode).map delimit).flatten
  simp

private theorem length_bitEncode_bits (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  change (((x.map bitEncode).map delimit).flatten).length = _
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons] at ih ⊢
    change 2 * 1 + 1 + _ = _
    omega

private theorem polyToRaw : IsPolyTime (fun q : List Bool × List Bool => delimit q.1 ++ q.2) := by
  have hc : IsPolyTime (fun q : List Bool × List Bool => q.1 ++ q.2) := by
    apply polyEncoded (polyField true true)
    rintro ⟨x, y⟩
    change field true true (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
    rw [field_delimit, bitEncode_bits_append]
    simp
  exact polyDelimit.map_fst.comp hc

private def gateStep : Option Bool → Bool → Option Bool × List Bool
  | none, c => (some c, [])
  | some g, c => (some g, if g then [c] else [])

private def gate : List Bool → List Bool := scan gateStep (fun _ => []) none

private theorem gate_cons (b : Bool) (l : List Bool) : gate (b :: l) = if b then l else [] := by
  have keep : ∀ (g : Bool) (l : List Bool),
      scan gateStep (fun _ => []) (some g) l = if g then l else [] := by
    intro g l
    induction l with
    | nil => cases g <;> rfl
    | cons c l ih => cases g <;> simp_all [scan, gateStep]
  simp [gate, scan, gateStep, keep]

private theorem polyIte {p : List Bool → Bool} {f : List Bool → List Bool}
    (hp : IsPolyTime p) (hf : IsPolyTime f) :
    IsPolyTime (fun s => if p s then f s else []) := by
  convert (polyAppend (hp.comp isPolyTime_singleton) hf).comp
    (polyScan gateStep (fun _ => []) none) using 1
  funext s
  exact (gate_cons (p s) (f s)).symm

private theorem polyAnd {p q : List Bool → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun s => p s && q s) :=
  IsPolyTime.combine Bool.and hp hq

private theorem polyNot {p : List Bool → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun s => !p s) :=
  IsPolyTime.combine (fun a _ => !a) hp hp

private theorem polyIf {p : List Bool → Bool} {f g : List Bool → List Bool}
    (hp : IsPolyTime p) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => if p s then f s else g s) := by
  convert polyAppend (polyIte hp hf) (polyIte (polyNot hp) hg) using 1
  funext s
  cases p s <;> simp

private theorem scan_silent {Q : Type} (step : Q → Bool → Q) (fin : Q → List Bool) :
    ∀ (q : Q) (s : List Bool), scan (fun q b => (step q b, [])) fin q s = fin (s.foldl step q)
  | _, [] => rfl
  | q, b :: s => by simp [scan, scan_silent step fin (step q b) s]

private theorem polyFold {Q : Type} [Finite Q] (step : Q → Bool → Q) (q₀ : Q) (out : Q → Bool) :
    IsPolyTime (fun s : List Bool => out (s.foldl step q₀)) := by
  apply polyDecode
  have h : scan (fun q b => (step q b, [])) (fun q => [out q]) q₀ =
      fun s => bitEncode (out (s.foldl step q₀)) := funext (scan_silent step _ q₀)
  exact h ▸ polyScan _ _ _

private def nonemptyStep (_ _ : Bool) : Bool := true

private theorem polyIsEmpty : IsPolyTime (fun s : List Bool => s.isEmpty) := by
  have h : ∀ (q : Bool) (s : List Bool), s.foldl nonemptyStep q = (q || !s.isEmpty) := by
    intro q s
    induction s generalizing q with
    | nil => simp
    | cons b s ih => simp [ih, nonemptyStep]
  convert polyFold nonemptyStep false (fun q => !q) using 1
  funext s
  simp [h]

private def tailStep : Bool → Bool → Bool × List Bool
  | false, _ => (true, [])
  | true, b => (true, [b])

private theorem polyTail : IsPolyTime (List.tail : List Bool → List Bool) := by
  have htrue : ∀ l : List Bool, scan tailStep (fun _ => []) true l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, tailStep, ih]
  have h : scan tailStep (fun _ => []) false = List.tail := by
    funext l
    cases l with
    | nil => rfl
    | cons b l => simp [scan, tailStep, htrue]
  exact h ▸ polyScan tailStep (fun _ => []) false

private def headStep : Bool → Bool → Bool × List Bool
  | false, b => (true, [b])
  | true, _ => (true, [])

private theorem polyHeadBit : IsPolyTime (fun l : List Bool => [l.headD false]) := by
  have htrue : ∀ l : List Bool,
      scan headStep (fun q => if q then [] else [false]) true l = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, headStep, ih]
  have h : scan headStep (fun q => if q then [] else [false]) false =
      fun l => [l.headD false] := by
    funext l
    cases l with
    | nil => rfl
    | cons b l => simp [scan, headStep, htrue]
  exact h ▸ polyScan headStep (fun q => if q then [] else [false]) false

private theorem polyIncB : IsPolyTime (incB true) := by
  have h : ∀ (u : List Bool) (c : Bool),
      scan (fun c a => (a && c, [a ^^ c])) (fun c => if c then [true] else []) c u = incB c u := by
    intro u
    induction u with
    | nil => intro c; rfl
    | cons a u ih => intro c; simp [scan, incB, ih]
  exact (funext fun u => h u true) ▸ polyScan (fun c a => (a && c, [a ^^ c]))
    (fun c => if c then [true] else []) true

/-! ### Guarded steps -/

private def guard (go : List Bool → Bool) (f : List Bool → List Bool) (s : List Bool) :
    List Bool :=
  if go s && decide ((f s).length ≤ (s ++ [false, false]).length) then f s else s

private theorem polyGuard {go : List Bool → Bool} {f : List Bool → List Bool}
    (hgo : IsPolyTime go) (hf : IsPolyTime f) : IsPolyTime (guard go f) :=
  polyIf (polyAnd hgo ((polyPair (polyAppend polyId (polyConst [false, false])) hf).comp
    polyLengthLe)) hf polyId

private theorem length_guard (go : List Bool → Bool) (f : List Bool → List Bool)
    (s : List Bool) : (guard go f s).length ≤ s.length + 2 := by
  unfold guard
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append] at h
    simpa using h.2
  · omega

private theorem guard_of {go : List Bool → Bool} {f : List Bool → List Bool} {s : List Bool}
    (hgo : go s = true) (hf : (f s).length ≤ s.length + 2) : guard go f s = f s := by
  simp [guard, hgo, hf]

private theorem guard_not {go : List Bool → Bool} {f : List Bool → List Bool} {s : List Bool}
    (hgo : go s = false) : guard go f s = s := by
  simp [guard, hgo]

/-! ### Frames and fields -/

private def frames (ps : List (List Bool)) : List Bool := (ps.map delimit).flatten

@[simp] private theorem frames_nil : frames [] = [] := rfl

@[simp] private theorem frames_cons (p : List Bool) (ps : List (List Bool)) :
    frames (p :: ps) = delimit p ++ frames ps := rfl

private def lay : List (List Bool) → List Bool → List Bool
  | [], t => t
  | f :: fs, t => delimit f ++ lay fs t

-- `cut` restates `StreamScan.field` with its step function in reach so the loops below can use
-- `cut_nil` and `length_cut_le`.
private def splitStep (left right : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

private def cut (left right : Bool) : List Bool → List Bool :=
  scan (splitStep left right) (fun _ => []) (some false)

private theorem polyCut (left right : Bool) : IsPolyTime (cut left right) := polyScan _ _ _

private theorem cut_delimit (left right : Bool) (p r : List Bool) :
    cut left right (delimit p ++ r) = (if left then p else []) ++ (if right then r else []) := by
  have tail : scan (splitStep left right) (fun _ => []) none r = if right then r else [] := by
    induction r with
    | nil => cases right <;> rfl
    | cons b r ih => cases right <;> simp_all [scan, splitStep]
  induction p with
  | nil => simpa [cut, delimit, scan, splitStep] using tail
  | cons b p ih => cases left <;> simp_all [cut, delimit, scan, splitStep]

private theorem cut_nil (left right : Bool) : cut left right [] = [] := rfl

private theorem cut_fst (p r : List Bool) : cut true false (delimit p ++ r) = p := by
  simp [cut_delimit]

private theorem cut_snd (p r : List Bool) : cut false true (delimit p ++ r) = r := by
  simp [cut_delimit]

private theorem length_cut_le (left right : Bool) (s : List Bool) :
    (cut left right s).length ≤ s.length := by
  have h : ∀ (q : Option Bool) (s : List Bool),
      (scan (splitStep left right) (fun _ => []) q s).length ≤ s.length := by
    intro q s
    induction s generalizing q with
    | nil => simp [scan]
    | cons b s ih =>
      have := ih (splitStep left right q b).1
      have hb : (splitStep left right q b).2.length ≤ 1 := by
        rcases q with _ | _ | _ <;> cases left <;> cases right <;> simp [splitStep]
      simp only [scan, List.length_append, List.length_cons]
      omega
  exact h _ s

private def suf : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, s => suf k (cut false true s)

private def fld (k : ℕ) (s : List Bool) : List Bool := cut true false (suf k s)

private theorem polySuf (k : ℕ) : IsPolyTime (suf k) := by
  induction k with
  | zero => exact polyId
  | succ k ih => exact (polyCut false true).comp ih

private theorem polyFld (k : ℕ) : IsPolyTime (fld k) :=
  (polySuf k).comp (polyCut true false)

private theorem suf_nil : ∀ k : ℕ, suf k [] = []
  | 0 => rfl
  | k + 1 => by simpa [suf, cut_nil] using suf_nil k

private theorem suf_frames : ∀ (p : ℕ) (bs : List (List Bool)),
    suf p (frames bs) = frames (bs.drop p)
  | 0, _ => rfl
  | p + 1, [] => by simpa [suf, cut_nil] using suf_frames p []
  | p + 1, b :: bs => by simp [suf, cut_snd, suf_frames p bs]

private theorem delimit_ne_nil (p : List Bool) : delimit p ≠ [] := by
  cases p <;> simp [delimit]

private theorem length_frames_le (ps : List (List Bool)) (B : ℕ)
    (h : ∀ p ∈ ps, p.length ≤ B) : (frames ps).length ≤ ps.length * (2 * B + 1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have := ih fun q hq => h q (by simp [hq])
    simp only [frames_cons, List.length_append, length_delimit, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

private theorem length_le_frames {r : List Bool} {rs : List (List Bool)} (h : r ∈ rs) :
    r.length ≤ (frames rs).length := by
  induction rs with
  | nil => simp at h
  | cons r' rs ih =>
    rw [frames_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

private theorem ite_nil_iff (p : Prop) [Decidable p] :
    (if p then ([] : List Bool) else [true]) = [] ↔ p := by
  by_cases h : p <;> simp [h]

private theorem polyLay2 {a b t : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (ht : IsPolyTime t) :
    IsPolyTime (fun s => lay [a s, b s] (t s)) :=
  polyAppend (ha.comp polyDelimit) (polyAppend (hb.comp polyDelimit) ht)

private theorem polyLay3 {a b c t : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (ht : IsPolyTime t) :
    IsPolyTime (fun s => lay [a s, b s, c s] (t s)) :=
  polyAppend (ha.comp polyDelimit) (polyLay2 hb hc ht)

private theorem lay2 (a b t : List Bool) :
    fld 0 (lay [a, b] t) = a ∧ fld 1 (lay [a, b] t) = b ∧ suf 2 (lay [a, b] t) = t := by
  simp [fld, suf, lay, cut_fst, cut_snd]

private theorem lay3 (a b c t : List Bool) :
    fld 0 (lay [a, b, c] t) = a ∧ fld 1 (lay [a, b, c] t) = b ∧
      fld 2 (lay [a, b, c] t) = c ∧ suf 3 (lay [a, b, c] t) = t := by
  simp [fld, suf, lay, cut_fst, cut_snd]

private theorem lay4 (a b c d t : List Bool) :
    fld 0 (lay [a, b, c, d] t) = a ∧ fld 1 (lay [a, b, c, d] t) = b ∧
      fld 2 (lay [a, b, c, d] t) = c ∧ fld 3 (lay [a, b, c, d] t) = d ∧
      suf 4 (lay [a, b, c, d] t) = t := by
  simp [fld, suf, lay, cut_fst, cut_snd]

private theorem length_lay2 (a b t : List Bool) :
    (lay [a, b] t).length = 2 * a.length + 2 * b.length + 2 + t.length := by
  simp only [lay, List.length_append, length_delimit]
  omega

private theorem length_lay3 (a b c t : List Bool) :
    (lay [a, b, c] t).length = 2 * a.length + 2 * b.length + 2 * c.length + 3 + t.length := by
  simp only [lay, List.length_append, length_delimit]
  omega

private theorem length_lay4 (a b c d t : List Bool) :
    (lay [a, b, c, d] t).length =
      2 * a.length + 2 * b.length + 2 * c.length + 2 * d.length + 4 + t.length := by
  simp only [lay, List.length_append, length_delimit]
  omega

/-! ### Arithmetic checks via `SSVerify.ssCheck` -/

private def normF (s : List Bool) : List Bool := delimit (normalizeNat s)

private theorem polyNormF : IsPolyTime normF :=
  Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp polyDelimit

/-- Check `decodeNat b = decodeNat a`. -/
private def eqNatOK (a b : List Bool) : Bool :=
  ssCheck (normF a ++ normF b) [true]

private theorem polyEqNatOK {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => eqNatOK (a s) (b s)) :=
  (polyPair (polyAppend (ha.comp polyNormF) (hb.comp polyNormF)) (polyConst [true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem eqNatOK_eq (a b : List Bool) :
    eqNatOK a b = decide (decodeNat b = decodeNat a) := by
  have he : normF a ++ normF b = encodeSS [decodeNat b] (decodeNat a) := by
    simp [normF, encodeSS, normalizeNat_eq_encode_decode]
  rw [eqNatOK, he, Bool.eq_iff_iff, ssCheck_encode]
  simp [pick]

/-- Check `decodeNat a + decodeNat b = decodeNat t`. -/
private def sum2OK (t a b : List Bool) : Bool :=
  ssCheck (normF t ++ normF a ++ normF b) [true, true]

private theorem polySum2OK {t a b : List Bool → List Bool} (ht : IsPolyTime t)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => sum2OK (t s) (a s) (b s)) :=
  (polyPair (polyAppend (polyAppend (ht.comp polyNormF) (ha.comp polyNormF)) (hb.comp polyNormF))
    (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem sum2OK_eq (t a b : List Bool) :
    sum2OK t a b = decide (decodeNat a + decodeNat b = decodeNat t) := by
  have he : normF t ++ normF a ++ normF b = encodeSS [decodeNat a, decodeNat b] (decodeNat t) := by
    simp [normF, encodeSS, normalizeNat_eq_encode_decode, List.append_assoc]
  rw [sum2OK, he, Bool.eq_iff_iff, ssCheck_encode]
  simp [pick]

/-- Check `decodeNat s1 + 1 + decodeNat t + decodeNat d = decodeNat s2`. -/
private def delayOK (s2 s1 t d : List Bool) : Bool :=
  ssCheck (normF s2 ++ normF s1 ++ delimit [true] ++ normF t ++ normF d) [true, true, true, true]

private theorem polyDelayOK {s2 s1 t d : List Bool → List Bool} (hs2 : IsPolyTime s2)
    (hs1 : IsPolyTime s1) (ht : IsPolyTime t) (hd : IsPolyTime d) :
    IsPolyTime (fun s => delayOK (s2 s) (s1 s) (t s) (d s)) :=
  (polyPair (polyAppend (polyAppend (polyAppend (polyAppend (hs2.comp polyNormF)
    (hs1.comp polyNormF)) (polyConst (delimit [true]))) (ht.comp polyNormF)) (hd.comp polyNormF))
    (polyConst [true, true, true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem delayOK_eq (s2 s1 t d : List Bool) :
    delayOK s2 s1 t d = decide (decodeNat s1 + 1 + decodeNat t + decodeNat d = decodeNat s2) := by
  have h1 : encodeNat 1 = [true] := rfl
  have he : normF s2 ++ normF s1 ++ delimit [true] ++ normF t ++ normF d =
      encodeSS [decodeNat s1, 1, decodeNat t, decodeNat d] (decodeNat s2) := by
    simp [normF, encodeSS, normalizeNat_eq_encode_decode, h1, List.append_assoc]
  rw [delayOK, he, Bool.eq_iff_iff, ssCheck_encode]
  simp [pick, Nat.add_assoc]

/-- Check `2 * decodeNat nxt + cond bit cVal 0 = decodeNat p` for canonical `c = encodeNat cVal`
and singleton `b = [bit]`. -/
private def mulStepOK (p nxt c b : List Bool) : Bool :=
  ssCheck (normF p ++ normF nxt ++ normF nxt ++ delimit c) ([true, true] ++ b)

private theorem polyMulStepOK {p nxt c b : List Bool → List Bool} (hp : IsPolyTime p)
    (hnxt : IsPolyTime nxt) (hc : IsPolyTime c) (hb : IsPolyTime b) :
    IsPolyTime (fun s => mulStepOK (p s) (nxt s) (c s) (b s)) :=
  (polyPair (polyAppend (polyAppend (polyAppend (hp.comp polyNormF) (hnxt.comp polyNormF))
    (hnxt.comp polyNormF)) (hc.comp polyDelimit)) (polyAppend (polyConst [true, true]) hb)).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem mulStepOK_eq (p nxt : List Bool) (cVal : ℕ) (bit : Bool) :
    mulStepOK p nxt (encodeNat cVal) [bit] =
      decide (decodeNat nxt + decodeNat nxt + cond bit cVal 0 = decodeNat p) := by
  have he : normF p ++ normF nxt ++ normF nxt ++ delimit (encodeNat cVal) =
      encodeSS [decodeNat nxt, decodeNat nxt, cVal] (decodeNat p) := by
    simp [normF, encodeSS, normalizeNat_eq_encode_decode, List.append_assoc]
  rw [mulStepOK, he, Bool.eq_iff_iff, ssCheck_encode]
  cases bit <;> simp [pick, Nat.add_assoc]

/-! ### Multiplication check loop -/

/-- One step of the multiplication check on `lay [F, W, Ps] C`: pop bit `b` off `W` and frame `p`
off `Ps`, check `2 * nxt + cond b c 0 = p`, and log a failure bit on mismatch. -/
private def prodRaw (s : List Bool) : List Bool :=
  let Ps := fld 2 s
  let ok := !Ps.isEmpty &&
    mulStepOK (cut true false Ps) (cut true false (cut false true Ps)) (suf 3 s)
      [(fld 1 s).headD false]
  lay [fld 0 s ++ (if ok then [] else [true]), (fld 1 s).tail, cut false true Ps] (suf 3 s)

private def prodStep : List Bool → List Bool := guard (fun s => !(fld 1 s).isEmpty) prodRaw

private theorem polyProdStep : IsPolyTime prodStep := by
  have hPs : IsPolyTime (fld 2) := polyFld 2
  have hp : IsPolyTime (fun s => cut true false (fld 2 s)) := hPs.comp (polyCut true false)
  have hPs' : IsPolyTime (fun s => cut false true (fld 2 s)) := hPs.comp (polyCut false true)
  have hnxt : IsPolyTime (fun s => cut true false (cut false true (fld 2 s))) :=
    hPs'.comp (polyCut true false)
  have hok : IsPolyTime (fun s => !(fld 2 s).isEmpty &&
      mulStepOK (cut true false (fld 2 s)) (cut true false (cut false true (fld 2 s))) (suf 3 s)
        [(fld 1 s).headD false]) :=
    polyAnd (hPs.comp (polyNot polyIsEmpty))
      (polyMulStepOK hp hnxt (polySuf 3) ((polyFld 1).comp polyHeadBit))
  exact polyGuard ((polyFld 1).comp (polyNot polyIsEmpty))
    (polyLay3 (polyAppend (polyFld 0) (polyIf hok (polyConst []) (polyConst [true])))
      ((polyFld 1).comp polyTail) hPs' (polySuf 3))

private def prodIter (t : List Bool) : List Bool := prodStep^[(bitEncode t).length + 1] t

private theorem polyProdIter : IsPolyTime prodIter :=
  IsPolyTime.iterate polyProdStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun s => !(fld 1 s).isEmpty) prodRaw s
    unfold prodStep
    omega

private def prodFails (C : List Bool) : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: W, Ps =>
    (if !Ps.isEmpty && mulStepOK (cut true false Ps) (cut true false (cut false true Ps)) C [b]
      then [] else [true]) ++ prodFails C W (cut false true Ps)

private theorem prodStep_cons (F : List Bool) (b : Bool) (W Ps C : List Bool) :
    prodStep (lay [F, b :: W, Ps] C) =
      lay [F ++ (if !Ps.isEmpty &&
        mulStepOK (cut true false Ps) (cut true false (cut false true Ps)) C [b]
        then [] else [true]), W, cut false true Ps] C := by
  obtain ⟨h0, h1, h2, h3⟩ := lay3 F (b :: W) Ps C
  have hraw : prodRaw (lay [F, b :: W, Ps] C) =
      lay [F ++ (if !Ps.isEmpty &&
        mulStepOK (cut true false Ps) (cut true false (cut false true Ps)) C [b]
        then [] else [true]), W, cut false true Ps] C := by
    simp [prodRaw, h0, h1, h2, h3]
  unfold prodStep
  rw [guard_of (by simp [h1]), hraw]
  rw [hraw, length_lay3, length_lay3]
  have := length_cut_le false true Ps
  simp only [List.length_cons]
  split <;> simp <;> omega

private theorem prodStep_nil (F Ps C : List Bool) :
    prodStep (lay [F, [], Ps] C) = lay [F, [], Ps] C := by
  obtain ⟨-, h1, -, -⟩ := lay3 F [] Ps C
  exact guard_not (by simp [h1])

private theorem prod_iterate (C : List Bool) : ∀ (W F Ps : List Bool) (N : ℕ), W.length ≤ N →
    prodStep^[N] (lay [F, W, Ps] C) = lay [F ++ prodFails C W Ps, [], suf W.length Ps] C
  | [], F, Ps, N, _ => by
    simpa [prodFails, suf] using Function.iterate_fixed (prodStep_nil F Ps C) N
  | b :: W, F, Ps, N, h => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Function.iterate_succ_apply, prodStep_cons,
      prod_iterate C W _ _ N (by simpa using h)]
    simp [prodFails, List.append_assoc, suf]

/-- Check that `Ps` is a valid binary-multiplication trace for `W` and canonical `C`. -/
private def prodOK (W Ps C : List Bool) : Bool :=
  (undelimitBlocks Ps).isSome &&
    (fld 0 (prodIter (lay [[], W, Ps] C))).isEmpty &&
    (fld 2 (prodIter (lay [[], W, Ps] C))).isEmpty

private theorem polyProdOK {W Ps C : List Bool → List Bool} (hW : IsPolyTime W)
    (hPs : IsPolyTime Ps) (hC : IsPolyTime C) :
    IsPolyTime (fun s => prodOK (W s) (Ps s) (C s)) := by
  have ht := (polyLay3 (polyConst []) hW hPs hC).comp polyProdIter
  exact polyAnd (polyAnd (hPs.comp polyUndelimitBlocksIsSome)
    ((ht.comp (polyFld 0)).comp polyIsEmpty)) ((ht.comp (polyFld 2)).comp polyIsEmpty)

private theorem prodFails_sound (cVal : ℕ) : ∀ (W : List Bool) (qs : List (List Bool)),
    prodFails (encodeNat cVal) W (frames qs) = [] →
    frames (qs.drop W.length) = [] →
    decodeNat (cut true false (frames qs)) = bitsVal W * cVal
  | [], qs, _, hdrop => by
    simp only [List.length_nil, List.drop_zero] at hdrop
    rw [hdrop, cut_nil]
    simp [bitsVal]
    rfl
  | b :: W, qs, hf, hdrop => by
    simp only [prodFails, List.append_eq_nil_iff, Bool.and_eq_true, ite_nil_iff] at hf
    obtain ⟨⟨hne, hstep⟩, hrest⟩ := hf
    cases qs with
    | nil => simp at hne
    | cons q qs =>
      simp only [frames_cons, cut_fst, cut_snd] at hstep hrest ⊢
      rw [mulStepOK_eq, decide_eq_true_eq] at hstep
      have hd : frames (qs.drop W.length) = [] := by
        simpa [List.length_cons] using hdrop
      have ih := prodFails_sound cVal W qs hrest hd
      rw [ih] at hstep
      rw [← hstep]
      cases b <;> simp [bitsVal, Nat.two_mul, Nat.add_mul]

private theorem prodOK_sound {W Ps : List Bool} {cVal : ℕ}
    (h : prodOK W Ps (encodeNat cVal) = true) :
    decodeNat (cut true false Ps) = bitsVal W * cVal := by
  simp only [prodOK, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨qs, hqs⟩, h0⟩, h2⟩ := h
  have hPs : Ps = frames qs := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hqs
  subst hPs
  have hN : W.length ≤ (bitEncode (lay [[], W, frames qs] (encodeNat cVal))).length + 1 := by
    rw [length_bitEncode_bits, length_lay3]
    omega
  rw [prodIter, prod_iterate _ W [] (frames qs) _ hN] at h0 h2
  obtain ⟨hf0, -, hf2, -⟩ := lay3 ([] ++ prodFails (encodeNat cVal) W (frames qs)) []
    (suf W.length (frames qs)) (encodeNat cVal)
  rw [hf0, List.nil_append, List.isEmpty_iff] at h0
  rw [hf2, suf_frames, List.isEmpty_iff] at h2
  exact prodFails_sound cVal W qs h0 h2

/-- The binary-multiplication trace `[bitsVal (W.drop k) * c | 0 ≤ k < W.length]`. -/
private def prodTrace (c : ℕ) : List Bool → List ℕ
  | [] => []
  | b :: bs => (bitsVal (b :: bs) * c) :: prodTrace c bs

private theorem prodTrace_length (c : ℕ) : ∀ W : List Bool, (prodTrace c W).length = W.length
  | [] => rfl
  | b :: bs => by simp [prodTrace, prodTrace_length c bs]

private theorem prodTrace_le (c : ℕ) : ∀ (W : List Bool) (p : ℕ),
    p ∈ prodTrace c W → p ≤ bitsVal W * c
  | [], _, hp => by simp [prodTrace] at hp
  | b :: bs, p, hp => by
    simp only [prodTrace, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact le_rfl
    · have ih := prodTrace_le c bs p hp
      have hle : bitsVal bs ≤ bitsVal (b :: bs) := by
        cases b <;> simp [bitsVal] <;> omega
      exact ih.trans (Nat.mul_le_mul_right c hle)

private theorem decodeNat_cut_prodTrace (c : ℕ) : ∀ W : List Bool,
    decodeNat (cut true false (frames ((prodTrace c W).map encodeNat))) = bitsVal W * c
  | [] => by simp [prodTrace, cut_nil, bitsVal]; rfl
  | b :: bs => by
    simp [prodTrace, frames_cons, cut_fst, Computability.decode_encodeNat]

private theorem prodFails_complete (c : ℕ) : ∀ W : List Bool,
    prodFails (encodeNat c) W (frames ((prodTrace c W).map encodeNat)) = []
  | [] => rfl
  | b :: bs => by
    simp only [prodTrace, List.map_cons, frames_cons, prodFails, cut_fst, cut_snd,
      List.append_eq_nil_iff, Bool.and_eq_true, ite_nil_iff]
    refine ⟨⟨by simp [delimit_ne_nil], ?_⟩, prodFails_complete c bs⟩
    rw [mulStepOK_eq, decodeNat_cut_prodTrace, Computability.decode_encodeNat, decide_eq_true_eq]
    cases b <;> simp [bitsVal, Nat.two_mul, Nat.add_mul]

private theorem prodOK_complete (c : ℕ) (W : List Bool) :
    prodOK W (frames ((prodTrace c W).map encodeNat)) (encodeNat c) = true := by
  have hN : W.length ≤ (bitEncode (lay [[], W,
      frames ((prodTrace c W).map encodeNat)] (encodeNat c))).length + 1 := by
    rw [length_bitEncode_bits, length_lay3]
    omega
  simp only [prodOK, prodIter, prod_iterate _ W [] _ _ hN, Bool.and_eq_true]
  obtain ⟨hf0, -, hf2, -⟩ := lay3
    ([] ++ prodFails (encodeNat c) W (frames ((prodTrace c W).map encodeNat))) []
    (suf W.length (frames ((prodTrace c W).map encodeNat))) (encodeNat c)
  rw [hf0, hf2, List.nil_append, suf_frames]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [frames, undelimitBlocks_flatten_delimit]; rfl
  · rw [prodFails_complete]; rfl
  · rw [List.drop_eq_nil_of_le (by simp [prodTrace_length])]; rfl

/-! ### Pairwise non-overlap check loop -/

/-- One step of the non-overlap check on `lay [F, S1, S2] CB`: check that the first block of `CB`
differs from `S1` on `M₁` and from `S2` on `M₂`, log a failure bit on collision, and drop it. -/
private def disjRaw (s : List Bool) : List Bool :=
  let B := cut true false (suf 3 s)
  let ok := !eqNatOK (fld 1 s) (fld 0 B) && !eqNatOK (fld 2 s) (fld 1 B)
  lay [fld 0 s ++ (if ok then [] else [true]), fld 1 s, fld 2 s] (cut false true (suf 3 s))

private def disjStep : List Bool → List Bool := guard (fun s => !(suf 3 s).isEmpty) disjRaw

private theorem polyDisjStep : IsPolyTime disjStep := by
  have hB : IsPolyTime (fun s => cut true false (suf 3 s)) := (polySuf 3).comp (polyCut true false)
  have hok : IsPolyTime (fun s => !eqNatOK (fld 1 s) (fld 0 (cut true false (suf 3 s))) &&
      !eqNatOK (fld 2 s) (fld 1 (cut true false (suf 3 s)))) :=
    polyAnd (polyNot (polyEqNatOK (polyFld 1) (hB.comp (polyFld 0))))
      (polyNot (polyEqNatOK (polyFld 2) (hB.comp (polyFld 1))))
  exact polyGuard ((polySuf 3).comp (polyNot polyIsEmpty))
    (polyLay3 (polyAppend (polyFld 0) (polyIf hok (polyConst []) (polyConst [true])))
      (polyFld 1) (polyFld 2) ((polySuf 3).comp (polyCut false true)))

private def disjIter (t : List Bool) : List Bool := disjStep^[(bitEncode t).length + 1] t

private theorem polyDisjIter : IsPolyTime disjIter :=
  IsPolyTime.iterate polyDisjStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun s => !(suf 3 s).isEmpty) disjRaw s
    unfold disjStep
    omega

private def disjFails (S1 S2 : List Bool) : List (List Bool) → List Bool
  | [] => []
  | b :: bs =>
    (if !eqNatOK S1 (fld 0 b) && !eqNatOK S2 (fld 1 b) then [] else [true]) ++
      disjFails S1 S2 bs

private theorem disjStep_cons (F S1 S2 b : List Bool) (bs : List (List Bool)) :
    disjStep (lay [F, S1, S2] (frames (b :: bs))) =
      lay [F ++ (if !eqNatOK S1 (fld 0 b) && !eqNatOK S2 (fld 1 b) then [] else [true]),
        S1, S2] (frames bs) := by
  obtain ⟨h0, h1, h2, h3⟩ := lay3 F S1 S2 (frames (b :: bs))
  have hraw : disjRaw (lay [F, S1, S2] (frames (b :: bs))) =
      lay [F ++ (if !eqNatOK S1 (fld 0 b) && !eqNatOK S2 (fld 1 b) then [] else [true]),
        S1, S2] (frames bs) := by
    rw [disjRaw, h0, h1, h2, h3]
    simp only [frames_cons, cut_fst, cut_snd]
  unfold disjStep
  rw [guard_of (by rw [h3]; simp [delimit_ne_nil]), hraw]
  rw [hraw, length_lay3, length_lay3]
  simp only [frames_cons, List.length_append, length_delimit]
  split <;> simp <;> omega

private theorem disjStep_nil (F S1 S2 : List Bool) :
    disjStep (lay [F, S1, S2] []) = lay [F, S1, S2] [] := by
  obtain ⟨-, -, -, h3⟩ := lay3 F S1 S2 []
  exact guard_not (by simp [h3])

private theorem disj_iterate (S1 S2 : List Bool) : ∀ (bs : List (List Bool)) (F : List Bool)
    (N : ℕ), bs.length ≤ N →
    disjStep^[N] (lay [F, S1, S2] (frames bs)) = lay [F ++ disjFails S1 S2 bs, S1, S2] []
  | [], F, N, _ => by
    simpa [disjFails] using Function.iterate_fixed (disjStep_nil F S1 S2) N
  | b :: bs, F, N, h => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Function.iterate_succ_apply, disjStep_cons,
      disj_iterate S1 S2 bs _ N (by simpa using h)]
    simp [disjFails, List.append_assoc]

private def disjOK (S1 S2 CB : List Bool) : Bool :=
  (fld 0 (disjIter (lay [[], S1, S2] CB))).isEmpty

private theorem polyDisjOK {S1 S2 CB : List Bool → List Bool} (h1 : IsPolyTime S1)
    (h2 : IsPolyTime S2) (hCB : IsPolyTime CB) :
    IsPolyTime (fun s => disjOK (S1 s) (S2 s) (CB s)) :=
  (((polyLay3 (polyConst []) h1 h2 hCB).comp polyDisjIter).comp (polyFld 0)).comp polyIsEmpty

private theorem disjFails_eq_nil (S1 S2 : List Bool) : ∀ bs : List (List Bool),
    disjFails S1 S2 bs = [] ↔
      ∀ b ∈ bs, decodeNat (fld 0 b) ≠ decodeNat S1 ∧ decodeNat (fld 1 b) ≠ decodeNat S2
  | [] => by simp [disjFails]
  | b :: bs => by
    simp only [disjFails, List.append_eq_nil_iff, ite_nil_iff, Bool.and_eq_true,
      Bool.not_eq_true', eqNatOK_eq, decide_eq_false_iff_not, disjFails_eq_nil S1 S2 bs,
      List.mem_cons, forall_eq_or_imp]

private theorem disjOK_frames (S1 S2 : List Bool) (bs : List (List Bool)) :
    disjOK S1 S2 (frames bs) = true ↔
      ∀ b ∈ bs, decodeNat (fld 0 b) ≠ decodeNat S1 ∧ decodeNat (fld 1 b) ≠ decodeNat S2 := by
  have hN : bs.length ≤ (bitEncode (lay [[], S1, S2] (frames bs))).length + 1 := by
    rw [length_bitEncode_bits, length_lay3]
    have := length_le_length_flatten_delimit bs
    unfold frames
    omega
  rw [disjOK, disjIter, disj_iterate S1 S2 bs [] _ hN]
  obtain ⟨hf0, -, -, -⟩ := lay3 ([] ++ disjFails S1 S2 bs) S1 S2 []
  rw [hf0, List.nil_append, List.isEmpty_iff, disjFails_eq_nil]

/-! ### Outer loop: one job per step -/

/-- The checks of one job on its raw instance payload `p` and remaining certificate blocks `CB`. -/
private def rowOK (p CB : List Bool) : Bool :=
  let B := cut true false CB
  let CB' := cut false true CB
  !CB.isEmpty && (undelimit p).isSome &&
    delayOK (fld 1 B) (fld 0 B) (cut true false p) (fld 2 B) &&
    prodOK (normalizeNat (cut false true p)) (fld 3 B) (incB true (normalizeNat (fld 1 B))) &&
    sum2OK (suf 4 B) (cut true false (fld 3 B)) (suf 4 (cut true false CB')) &&
    disjOK (fld 0 B) (fld 1 B) CB'

private theorem polyRowOK {p CB : List Bool → List Bool} (hp : IsPolyTime p)
    (hCB : IsPolyTime CB) : IsPolyTime (fun s => rowOK (p s) (CB s)) := by
  have hB : IsPolyTime (fun s => cut true false (CB s)) := hCB.comp (polyCut true false)
  have hCB' : IsPolyTime (fun s => cut false true (CB s)) := hCB.comp (polyCut false true)
  have hS1 : IsPolyTime (fun s => fld 0 (cut true false (CB s))) := hB.comp (polyFld 0)
  have hS2 : IsPolyTime (fun s => fld 1 (cut true false (CB s))) := hB.comp (polyFld 1)
  have hD : IsPolyTime (fun s => fld 2 (cut true false (CB s))) := hB.comp (polyFld 2)
  have hPs : IsPolyTime (fun s => fld 3 (cut true false (CB s))) := hB.comp (polyFld 3)
  have hA : IsPolyTime (fun s => suf 4 (cut true false (CB s))) := hB.comp (polySuf 4)
  have hAnext : IsPolyTime (fun s => suf 4 (cut true false (cut false true (CB s)))) :=
    (hCB'.comp (polyCut true false)).comp (polySuf 4)
  have ht : IsPolyTime (fun s => cut true false (p s)) := hp.comp (polyCut true false)
  have hw : IsPolyTime (fun s => normalizeNat (cut false true (p s))) :=
    (hp.comp (polyCut false true)).comp
      Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hC : IsPolyTime (fun s => incB true (normalizeNat (fld 1 (cut true false (CB s))))) :=
    (hS2.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyIncB
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
    (hCB.comp (polyNot polyIsEmpty)) (hp.comp polyUndelimitIsSome))
    (polyDelayOK hS2 hS1 ht hD))
    (polyProdOK hw hPs hC))
    (polySum2OK hA (hPs.comp (polyCut true false)) hAnext))
    (polyDisjOK hS1 hS2 hCB')

private def outerRaw (s : List Bool) : List Bool :=
  lay [fld 0 s ++ (if rowOK (cut true false (fld 1 s)) (suf 2 s) then [] else [true]),
    cut false true (fld 1 s)] (cut false true (suf 2 s))

private def outerStep : List Bool → List Bool := guard (fun s => !(fld 1 s).isEmpty) outerRaw

private theorem polyOuterStep : IsPolyTime outerStep := by
  have hq := polyRowOK ((polyFld 1).comp (polyCut true false)) (polySuf 2)
  exact polyGuard ((polyFld 1).comp (polyNot polyIsEmpty))
    (polyLay2 (polyAppend (polyFld 0) (polyIf hq (polyConst []) (polyConst [true])))
      ((polyFld 1).comp (polyCut false true)) ((polySuf 2).comp (polyCut false true)))

private def outerIter (t : List Bool) : List Bool := outerStep^[(bitEncode t).length + 1] t

private theorem polyOuterIter : IsPolyTime outerIter :=
  IsPolyTime.iterate polyOuterStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun s => !(fld 1 s).isEmpty) outerRaw s
    unfold outerStep
    omega

private def outerFails : List (List Bool) → List Bool → List Bool
  | [], _ => []
  | p :: ps, CB => (if rowOK p CB then [] else [true]) ++ outerFails ps (cut false true CB)

private theorem outerStep_cons (F p CB : List Bool) (ps : List (List Bool)) :
    outerStep (lay [F, frames (p :: ps)] CB) =
      lay [F ++ (if rowOK p CB then [] else [true]), frames ps] (cut false true CB) := by
  obtain ⟨h0, h1, h2⟩ := lay2 F (frames (p :: ps)) CB
  have hraw : outerRaw (lay [F, frames (p :: ps)] CB) =
      lay [F ++ (if rowOK p CB then [] else [true]), frames ps] (cut false true CB) := by
    rw [outerRaw, h0, h1, h2]
    simp only [frames_cons, cut_fst, cut_snd]
  unfold outerStep
  rw [guard_of (by rw [h1]; simp [delimit_ne_nil]), hraw]
  rw [hraw, length_lay2, length_lay2]
  have := length_cut_le false true CB
  simp only [frames_cons, List.length_append, length_delimit]
  split <;> simp <;> omega

private theorem outerStep_nil (F CB : List Bool) :
    outerStep (lay [F, []] CB) = lay [F, []] CB := by
  obtain ⟨-, h1, -⟩ := lay2 F [] CB
  exact guard_not (by simp [h1])

private theorem outer_iterate : ∀ (ps : List (List Bool)) (F CB : List Bool) (N : ℕ),
    ps.length ≤ N →
    outerStep^[N] (lay [F, frames ps] CB) = lay [F ++ outerFails ps CB, []] (suf ps.length CB)
  | [], F, CB, N, _ => by
    simpa [outerFails, suf] using Function.iterate_fixed (outerStep_nil F CB) N
  | p :: ps, F, CB, N, h => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Function.iterate_succ_apply, outerStep_cons,
      outer_iterate ps _ _ N (by simpa using h)]
    simp [outerFails, List.append_assoc, suf]

private theorem outerFails_eq_nil : ∀ (ps : List (List Bool)) (CB : List Bool),
    outerFails ps CB = [] ↔ ∀ j (hj : j < ps.length), rowOK ps[j] (suf j CB) = true
  | [], _ => by simp [outerFails]
  | p :: ps, CB => by
    simp only [outerFails, List.append_eq_nil_iff, outerFails_eq_nil ps, ite_nil_iff]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases j with _ | j
      · exact h1
      · exact h2 j (by simpa using hj)
    · intro h
      exact ⟨h 0 (by simp), fun j hj => h (j + 1) (by simpa using hj)⟩

/-! ### The top-level verifier -/

private def xOf (t : List Bool) : List Bool := cut true false t
private def wOf (t : List Bool) : List Bool := cut false true t
private def jOf (t : List Bool) : List Bool := cut true false (xOf t)
private def kOf (t : List Bool) : List Bool := cut false true (xOf t)
private def slackOf (t : List Bool) : List Bool := cut true false (wOf t)
private def cbOf (t : List Bool) : List Bool := cut false true (wOf t)
private def finOf (t : List Bool) : List Bool := outerIter (lay [[], jOf t] (cbOf t))

/-- The verifier on `delimit x ++ w`. -/
private def checkT (t : List Bool) : Bool :=
  (undelimit (xOf t)).isSome && (undelimitBlocks (jOf t)).isSome &&
    (undelimit (wOf t)).isSome && (undelimitBlocks (cbOf t)).isSome &&
    (fld 0 (finOf t)).isEmpty && (suf 2 (finOf t)).isEmpty &&
    sum2OK (kOf t) (suf 4 (cut true false (cbOf t))) (slackOf t)

private theorem polyCheckT : IsPolyTime checkT := by
  have hx : IsPolyTime xOf := polyCut true false
  have hw : IsPolyTime wOf := polyCut false true
  have hj : IsPolyTime jOf := hx.comp (polyCut true false)
  have hk : IsPolyTime kOf := hx.comp (polyCut false true)
  have hsl : IsPolyTime slackOf := hw.comp (polyCut true false)
  have hcb : IsPolyTime cbOf := hw.comp (polyCut false true)
  have hfin : IsPolyTime finOf := (polyLay2 (polyConst []) hj hcb).comp polyOuterIter
  have h1 : IsPolyTime ((fun x => (undelimit x).isSome) ∘ xOf) := hx.comp polyUndelimitIsSome
  have h2 : IsPolyTime ((fun x => (undelimitBlocks x).isSome) ∘ jOf) :=
    hj.comp polyUndelimitBlocksIsSome
  have h3 : IsPolyTime ((fun x => (undelimit x).isSome) ∘ wOf) := hw.comp polyUndelimitIsSome
  have h4 : IsPolyTime ((fun x => (undelimitBlocks x).isSome) ∘ cbOf) :=
    hcb.comp polyUndelimitBlocksIsSome
  have h5 : IsPolyTime ((fun x : List Bool => x.isEmpty) ∘ fld 0 ∘ finOf) :=
    (hfin.comp (polyFld 0)).comp polyIsEmpty
  have h6 : IsPolyTime ((fun x : List Bool => x.isEmpty) ∘ suf 2 ∘ finOf) :=
    (hfin.comp (polySuf 2)).comp polyIsEmpty
  have h7 : IsPolyTime (fun t => sum2OK (kOf t) (suf 4 (cut true false (cbOf t))) (slackOf t)) :=
    polySum2OK hk ((hcb.comp (polyCut true false)).comp (polySuf 4)) hsl
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd h1 h2) h3) h4) h5) h6) h7

/-! ### Decoding -/

private theorem decode_nat (p : List Bool) : bitDecode (α := ℕ) p = some (decodeNat p) := rfl

private theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) :
    bitDecode (α := α × β) x = (match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) := rfl

private theorem decode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (ha : bitDecode p = some a) (hb : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  rw [decode_pair, undelimit_delimit]
  simp [ha, hb]

private def jobOf (p : List Bool) : ℕ × ℕ :=
  (decodeNat (cut true false p), decodeNat (cut false true p))

private theorem decode_job_of_undelimit {p : List Bool} (h : (undelimit p).isSome = true) :
    bitDecode (α := ℕ × ℕ) p = some (jobOf p) := by
  obtain ⟨⟨tR, wR⟩, hu⟩ := Option.isSome_iff_exists.mp h
  have hp := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
  rw [hp, decode_pair_delimit (decode_nat tR) (decode_nat wR)]
  simp [jobOf, cut_fst, cut_snd]

private theorem decode_jobs : ∀ ps : List (List Bool),
    (∀ p ∈ ps, (undelimit p).isSome = true) →
    ps.mapM (bitDecode (α := ℕ × ℕ)) = some (ps.map jobOf)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := decode_job_of_undelimit (h p (by simp))
    have hps := decode_jobs ps fun q hq => h q (by simp [hq])
    simp [List.mapM_cons, hp, hps]

private theorem decode_inst (ps : List (List Bool)) (KR : List Bool)
    (h : ∀ p ∈ ps, (undelimit p).isSome = true) :
    bitDecode (α := UnitFlowShopDelaysWeightedInstance) (delimit (frames ps) ++ KR) =
      some (ps.map jobOf, decodeNat KR) := by
  have hl : bitDecode (α := List (ℕ × ℕ)) (frames ps) = some (ps.map jobOf) := by
    change (undelimitBlocks (frames ps)).bind (List.mapM bitDecode) = _
    rw [frames, undelimitBlocks_flatten_delimit, Option.bind_some]
    exact decode_jobs ps h
  exact decode_pair_delimit hl (decode_nat KR)

/-! ### Soundness -/

private theorem frames_eq_nil_iff (bs : List (List Bool)) : frames bs = [] ↔ bs = [] := by
  cases bs with
  | nil => simp
  | cons b bs => simp [delimit_ne_nil]

private theorem outer_len : ∀ (ps bs : List (List Bool)),
    outerFails ps (frames bs) = [] → frames (bs.drop ps.length) = [] → bs.length = ps.length
  | [], bs, _, hdrop => by
    simp only [List.length_nil, List.drop_zero, frames_eq_nil_iff] at hdrop
    simp [hdrop]
  | p :: ps, bs, hf, hdrop => by
    simp only [outerFails, List.append_eq_nil_iff, ite_nil_iff] at hf
    obtain ⟨hrow, hrest⟩ := hf
    cases bs with
    | nil => simp [rowOK] at hrow
    | cons b bs =>
      simp only [frames_cons, cut_snd] at hrest
      have hd : frames (bs.drop ps.length) = [] := by simpa [List.length_cons] using hdrop
      simpa using outer_len ps bs hrest hd

private theorem outer_sum : ∀ (ps bs : List (List Bool)), bs.length = ps.length →
    outerFails ps (frames bs) = [] →
    decodeNat (suf 4 (cut true false (frames bs))) =
      (List.zipWith (fun p b => (jobOf p).2 * (decodeNat (fld 1 b) + 1)) ps bs).sum
  | [], [], _, _ => by simp [cut_nil, suf_nil]; rfl
  | p :: ps, b :: bs, hlen, hf => by
    simp only [outerFails, List.append_eq_nil_iff, ite_nil_iff] at hf
    obtain ⟨hrow, hrest⟩ := hf
    simp only [rowOK, frames_cons, cut_fst, cut_snd, Bool.and_eq_true] at hrow hrest ⊢
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hprod⟩, hsum⟩, -⟩ := hrow
    rw [normalizeNat_eq_encode_decode (fld 1 b), incB_encodeNat] at hprod
    have hp := prodOK_sound hprod
    rw [normalizeNat_eq_encode_decode, bitsVal_encodeNat] at hp
    rw [sum2OK_eq, decide_eq_true_eq] at hsum
    have ih := outer_sum ps bs (by simpa using hlen) hrest
    simp only [List.zipWith_cons_cons, List.sum_cons, jobOf]
    rw [← hsum, hp, ih]
    rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

private theorem sum_zipWith_eq_fin {α β : Type} (f : α → β → ℕ) :
    ∀ (as : List α) (bs : List β) (h : bs.length = as.length),
      (List.zipWith f as bs).sum = ∑ j : Fin as.length, f as[j.1] (bs[j.1]'(by omega))
  | [], [], _ => by simp
  | a :: as, b :: bs, h => by
    have h' : bs.length = as.length := by simpa using h
    rw [List.zipWith_cons_cons, List.sum_cons]
    have hs : (∑ j : Fin (a :: as).length,
        f (a :: as)[j.1] ((b :: bs)[j.1]'(by rw [h]; exact j.isLt))) =
        f a b + ∑ j : Fin as.length, f as[j.1] (bs[j.1]'(by rw [h']; exact j.isLt)) :=
      Fin.sum_univ_succ (n := as.length)
        (fun j : Fin (as.length + 1) =>
          f (a :: as)[j.1] ((b :: bs)[j.1]'(by rw [List.length_cons, h']; exact j.isLt)))
    rw [hs, sum_zipWith_eq_fin f as bs h']
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem checkT_sound {x w : List Bool} (h : checkT (delimit x ++ w) = true) :
    unitFlowShopDelaysWeightedDec x = true := by
  simp only [checkT, xOf, wOf, jOf, kOf, slackOf, cbOf, finOf, cut_fst, cut_snd, Bool.and_eq_true,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨J, KR⟩, hxu⟩, ⟨ps, hps⟩⟩, ⟨⟨slackR, CB⟩, hwu⟩⟩, ⟨bs, hbs⟩⟩, hF⟩, hrem⟩, hK⟩ := h
  have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hxu
  have hw := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hwu
  subst hx hw
  simp only [cut_fst, cut_snd] at hps hbs hF hrem hK
  have hJ : J = frames ps := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
  have hCB : CB = frames bs := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
  subst hJ hCB
  have hN : ps.length ≤ (bitEncode (lay [[], frames ps] (frames bs))).length + 1 := by
    rw [length_bitEncode_bits, length_lay2]
    have := length_le_length_flatten_delimit ps
    unfold frames
    omega
  rw [outerIter, outer_iterate ps [] (frames bs) _ hN] at hF hrem
  obtain ⟨hf0, -, hf2⟩ := lay2 ([] ++ outerFails ps (frames bs)) [] (suf ps.length (frames bs))
  rw [hf0, List.nil_append, List.isEmpty_iff] at hF
  rw [hf2, suf_frames, List.isEmpty_iff] at hrem
  have hlen : bs.length = ps.length := outer_len ps bs hF hrem
  have hrows := (outerFails_eq_nil ps (frames bs)).mp hF
  have hrow_at : ∀ j (hj : j < ps.length),
      (undelimit ps[j]).isSome = true ∧
      decodeNat (fld 0 (bs[j]'(hlen ▸ hj))) + 1 + (jobOf ps[j]).1 ≤
        decodeNat (fld 1 (bs[j]'(hlen ▸ hj))) ∧
      ∀ k (hk : k < ps.length), j < k →
        decodeNat (fld 0 (bs[k]'(hlen ▸ hk))) ≠ decodeNat (fld 0 (bs[j]'(hlen ▸ hj))) ∧
        decodeNat (fld 1 (bs[k]'(hlen ▸ hk))) ≠ decodeNat (fld 1 (bs[j]'(hlen ▸ hj))) := by
    intro j hj
    have hr := hrows j hj
    rw [suf_frames, List.drop_eq_getElem_cons (hlen ▸ hj), frames_cons] at hr
    simp only [rowOK, cut_fst, cut_snd, Bool.and_eq_true] at hr
    obtain ⟨⟨⟨⟨⟨-, hup⟩, hdel⟩, -⟩, -⟩, hdisj⟩ := hr
    rw [delayOK_eq, decide_eq_true_eq] at hdel
    rw [disjOK_frames] at hdisj
    refine ⟨hup, by simp only [jobOf]; omega, fun k hk hjk => ?_⟩
    have hmem : bs[k]'(hlen ▸ hk) ∈ bs.drop (j + 1) := by
      rw [List.mem_drop_iff_getElem]
      exact ⟨k - (j + 1), by omega, by congr 1; omega⟩
    exact hdisj _ hmem
  have hdec : ∀ p ∈ ps, (undelimit p).isSome = true := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact (hrow_at j hj).1
  unfold unitFlowShopDelaysWeightedDec
  rw [decode_inst ps KR hdec]
  simp only [decide_eq_true_eq]
  refine ⟨trivial, fun j => decodeNat (fld 0 (bs[j.1]'(by simpa [hlen] using j.isLt))),
    fun j => decodeNat (fld 1 (bs[j.1]'(by simpa [hlen] using j.isLt))), ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    dsimp only
    have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    have hj : j.1 < ps.length := by simpa using j.isLt
    have hk : k.1 < ps.length := by simpa using k.isLt
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := ((hrow_at j.1 hj).2.2 k.1 hk hlt).1
      omega
    · have := ((hrow_at k.1 hk).2.2 j.1 hj hgt).1
      omega
  · intro j k hjk
    dsimp only
    have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    have hj : j.1 < ps.length := by simpa using j.isLt
    have hk : k.1 < ps.length := by simpa using k.isLt
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := ((hrow_at j.1 hj).2.2 k.1 hk hlt).2
      omega
    · have := ((hrow_at k.1 hk).2.2 j.1 hj hgt).2
      omega
  · intro j
    have hj : j.1 < ps.length := by simpa using j.isLt
    simpa [List.get_eq_getElem] using (hrow_at j.1 hj).2.1
  · rw [sum2OK_eq, decide_eq_true_eq] at hK
    have hsum := outer_sum ps bs hlen hF
    rw [sum_zipWith_eq_fin _ ps bs hlen] at hsum
    have hfin : (∑ j : Fin (ps.map jobOf).length,
        ((ps.map jobOf).get j).2 *
          (decodeNat (fld 1 (bs[j.1]'(by simpa [hlen] using j.isLt))) + 1)) =
        ∑ j : Fin ps.length,
          (jobOf ps[j.1]).2 * (decodeNat (fld 1 (bs[j.1]'(by omega))) + 1) := by
      refine Finset.sum_equiv (finCongr (List.length_map _)) (by simp) fun j _ => ?_
      simp [List.get_eq_getElem]
    change (∑ j : Fin (ps.map jobOf).length,
      ((ps.map jobOf).get j).2 *
        (decodeNat (fld 1 (bs[j.1]'(by simpa [hlen] using j.isLt))) + 1)) ≤ decodeNat KR
    rw [hfin, ← hsum]
    omega

/-! ### Schedule compression -/

private def rankOf {n : ℕ} (s : Fin n → ℕ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => s k < s j).card

private theorem rankOf_lt {n : ℕ} (s : Fin n → ℕ) (j : Fin n) : rankOf s j < n := by
  have hss : Finset.univ.filter (fun k : Fin n => s k < s j) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun he => ?_⟩
    have hj : j ∈ Finset.univ.filter (fun k : Fin n => s k < s j) := by
      rw [he]; exact Finset.mem_univ j
    simp at hj
  unfold rankOf
  simpa using Finset.card_lt_card hss

private theorem rankOf_le {n : ℕ} {s : Fin n → ℕ} (hinj : Function.Injective s) (j : Fin n) :
    rankOf s j ≤ s j := by
  have hcard : (Finset.univ.filter fun k : Fin n => s k < s j).card ≤ (Finset.range (s j)).card :=
    Finset.card_le_card_of_injOn s
      (fun k hk => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hk))
      (fun k₁ _ k₂ _ he => hinj he)
  simpa [rankOf] using hcard

private theorem rankOf_strictMono {n : ℕ} {s : Fin n → ℕ} {j k : Fin n} (h : s j < s k) :
    rankOf s j < rankOf s k := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simp [h], by simp⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    omega

private theorem inj_of_sep {n : ℕ} {s : Fin n → ℕ}
    (h : ∀ j k, j ≠ k → s j + 1 ≤ s k ∨ s k + 1 ≤ s j) : Function.Injective s := by
  intro j k he
  by_contra hne
  have := h j k hne
  omega

private def shiftTime {n : ℕ} (r : Fin n → ℕ) : (m : ℕ) → m < n → ℕ
  | 0, hm => r ⟨0, hm⟩
  | m + 1, hm => max (r ⟨m + 1, hm⟩) (shiftTime r m (by omega) + 1)

private theorem shiftTime_ge {n : ℕ} (r : Fin n → ℕ) : ∀ (m : ℕ) (hm : m < n),
    r ⟨m, hm⟩ ≤ shiftTime r m hm
  | 0, _ => le_rfl
  | _ + 1, _ => le_max_left _ _

private theorem shiftTime_strictMono {n : ℕ} (r : Fin n → ℕ) :
    ∀ (m₁ m₂ : ℕ) (h₁ : m₁ < n) (h₂ : m₂ < n), m₁ < m₂ →
      shiftTime r m₁ h₁ + 1 ≤ shiftTime r m₂ h₂
  | _, 0, _, _, hlt => by omega
  | m₁, m₂ + 1, h₁, h₂, hlt => by
    by_cases he : m₁ = m₂
    · subst he
      exact le_max_right _ _
    · have ih := shiftTime_strictMono r m₁ m₂ h₁ (by omega) (by omega)
      have hstep : shiftTime r m₂ (by omega) + 1 ≤ shiftTime r (m₂ + 1) h₂ := le_max_right _ _
      omega

private theorem shiftTime_le_of_mono {n : ℕ} (r g : Fin n → ℕ) (hrg : ∀ m, r m ≤ g m)
    (hg : ∀ (m : ℕ) (hm : m + 1 < n), g ⟨m, by omega⟩ + 1 ≤ g ⟨m + 1, hm⟩) :
    ∀ (m : ℕ) (hm : m < n), shiftTime r m hm ≤ g ⟨m, hm⟩
  | 0, hm => hrg ⟨0, hm⟩
  | m + 1, hm => max_le (hrg ⟨m + 1, hm⟩)
      ((Nat.add_le_add_right (shiftTime_le_of_mono r g hrg hg m (by omega)) 1).trans (hg m hm))

private theorem shiftTime_le_bound {n : ℕ} (r : Fin n → ℕ) (B : ℕ) (hB : ∀ m, r m ≤ B) :
    ∀ (m : ℕ) (hm : m < n), shiftTime r m hm ≤ B + m
  | 0, hm => by simpa [shiftTime] using hB ⟨0, hm⟩
  | m + 1, hm => max_le ((hB ⟨m + 1, hm⟩).trans (by omega))
      (by have := shiftTime_le_bound r B hB m (by omega); omega)

private theorem compress_schedule (i : UnitFlowShopDelaysWeightedInstance)
    (hf : UnitFlowShopDelaysWeightedFeasible i) :
    ∃ s₁ s₂ : Fin i.1.length → ℕ,
      (∀ j k, j ≠ k → s₁ j + 1 ≤ s₁ k ∨ s₁ k + 1 ≤ s₁ j) ∧
      (∀ j k, j ≠ k → s₂ j + 1 ≤ s₂ k ∨ s₂ k + 1 ≤ s₂ j) ∧
      (∀ j, s₁ j + 1 + (i.1.get j).1 ≤ s₂ j) ∧
      (∑ j, (i.1.get j).2 * (s₂ j + 1) ≤ i.2) ∧
      (∀ j, s₁ j < i.1.length) ∧
      (∀ j, s₂ j ≤ 2 * i.1.length + Finset.univ.sup fun k : Fin i.1.length => (i.1.get k).1) := by
  obtain ⟨s₁, s₂, h₁, h₂, hd, hK⟩ := hf
  let n := i.1.length
  let T := Finset.univ.sup fun k : Fin n => (i.1.get k).1
  have hinj₁ : Function.Injective s₁ := inj_of_sep h₁
  have hinj₂ : Function.Injective s₂ := inj_of_sep h₂
  let s₁' : Fin n → ℕ := rankOf s₁
  have hs₁'_lt : ∀ j, s₁' j < n := rankOf_lt s₁
  have hs₁'_le : ∀ j, s₁' j ≤ s₁ j := rankOf_le hinj₁
  have hs₁'_sep : ∀ j k, j ≠ k → s₁' j + 1 ≤ s₁' k ∨ s₁' k + 1 ≤ s₁' j := by
    intro j k hjk
    dsimp only [s₁']
    rcases h₁ j k hjk with h | h
    · left; have := rankOf_strictMono (s := s₁) (by omega : s₁ j < s₁ k); omega
    · right; have := rankOf_strictMono (s := s₁) (by omega : s₁ k < s₁ j); omega
  let f₂ : Fin n → Fin n := fun j => ⟨rankOf s₂ j, rankOf_lt s₂ j⟩
  have hf₂_inj : Function.Injective f₂ := by
    intro j k he
    by_contra hne
    have hval : rankOf s₂ j = rankOf s₂ k := congrArg Fin.val he
    rcases h₂ j k hne with h | h
    · have := rankOf_strictMono (s := s₂) (by omega : s₂ j < s₂ k); omega
    · have := rankOf_strictMono (s := s₂) (by omega : s₂ k < s₂ j); omega
  let e₂ : Fin n ≃ Fin n := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
  let σ : Fin n ≃ Fin n := e₂.symm
  have hσ_mono : ∀ (m : ℕ) (hm : m + 1 < n), s₂ (σ ⟨m, by omega⟩) + 1 ≤ s₂ (σ ⟨m + 1, hm⟩) := by
    intro m hm
    by_contra hlt
    have hne : σ ⟨m, by omega⟩ ≠ σ ⟨m + 1, hm⟩ := fun he => by
      have := σ.injective he
      simp [Fin.ext_iff] at this
    have hgt : s₂ (σ ⟨m + 1, hm⟩) < s₂ (σ ⟨m, by omega⟩) := by
      rcases h₂ _ _ hne with h | h <;> omega
    have hr := rankOf_strictMono hgt
    have he₁ : rankOf s₂ (σ ⟨m, by omega⟩) = m :=
      congrArg Fin.val (e₂.apply_symm_apply ⟨m, by omega⟩)
    have he₂ : rankOf s₂ (σ ⟨m + 1, hm⟩) = m + 1 :=
      congrArg Fin.val (e₂.apply_symm_apply ⟨m + 1, hm⟩)
    omega
  let r : Fin n → ℕ := fun m => s₁' (σ m) + 1 + (i.1.get (σ m)).1
  let s₂' : Fin n → ℕ := fun j => shiftTime r (σ.symm j).1 (σ.symm j).isLt
  have hs₂'_le : ∀ j, s₂' j ≤ s₂ j := by
    intro j
    have h := shiftTime_le_of_mono r (fun m => s₂ (σ m))
      (fun m => by
        have h1 := hs₁'_le (σ m)
        have h2 := hd (σ m)
        dsimp only [r]
        omega)
      hσ_mono (σ.symm j).1 (σ.symm j).isLt
    simpa [s₂'] using h
  refine ⟨s₁', s₂', hs₁'_sep, ?_, ?_, ?_, hs₁'_lt, ?_⟩
  · intro j k hjk
    have hne : (σ.symm j).1 ≠ (σ.symm k).1 := fun h => hjk (σ.symm.injective (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; exact shiftTime_strictMono r _ _ _ _ hlt
    · right; exact shiftTime_strictMono r _ _ _ _ hgt
  · intro j
    have h := shiftTime_ge r (σ.symm j).1 (σ.symm j).isLt
    simpa [s₂', r] using h
  · exact (Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (hs₂'_le j) 1)).trans hK
  · intro j
    have hB : ∀ m : Fin n, r m ≤ n + T := by
      intro m
      have h1 := hs₁'_lt (σ m)
      have h2 : (i.1.get (σ m)).1 ≤ T :=
        Finset.le_sup (f := fun k : Fin n => (i.1.get k).1) (Finset.mem_univ (σ m))
      dsimp only [r]
      omega
    have h := shiftTime_le_bound r (n + T) hB (σ.symm j).1 (σ.symm j).isLt
    have hj := (σ.symm j).isLt
    change s₂' j ≤ 2 * n + T
    dsimp only [s₂']
    omega

/-! ### Completeness -/

private def suffixSums : List ℕ → List ℕ
  | [] => []
  | a :: as => (a + as.sum) :: suffixSums as

private theorem suffixSums_length : ∀ l : List ℕ, (suffixSums l).length = l.length
  | [] => rfl
  | _ :: l => by simp [suffixSums, suffixSums_length l]

private theorem suffixSums_mem_le : ∀ (l : List ℕ) (a : ℕ), a ∈ suffixSums l → a ≤ l.sum
  | [], _, ha => by simp [suffixSums] at ha
  | b :: l, a, ha => by
    simp only [suffixSums, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_rfl
    · have := suffixSums_mem_le l a ha
      simp only [List.sum_cons]
      omega

private theorem decode_list_some {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ ps : List (List Bool), x = frames ps ∧
      List.Forall₂ (fun p a => bitDecode (α := α) p = some a) ps as := by
  obtain ⟨ps, hps, -⟩ := Option.bind_eq_some_iff.mp h
  have hx : x = frames ps := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
  refine ⟨ps, hx, ?_⟩
  subst hx
  clear hps
  induction ps generalizing as with
  | nil =>
    change some [] = some as at h
    cases h
    exact List.Forall₂.nil
  | cons p ps ih =>
    rw [frames_cons, Cslib.Complexity.PolynomialEncoding.decode_list_delimit] at h
    obtain ⟨a, ha, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as', has, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact List.Forall₂.cons ha (ih has)

private theorem exists_raw {x : List Bool} {i : UnitFlowShopDelaysWeightedInstance}
    (h : bitDecode x = some i) :
    ∃ (js : List (List Bool × List Bool)) (KR : List Bool),
      x = delimit (frames (js.map fun q => delimit q.1 ++ q.2)) ++ KR ∧
      i = (js.map fun q => (decodeNat q.1, decodeNat q.2), decodeNat KR) := by
  obtain ⟨jobs, K⟩ := i
  obtain ⟨J, KR, rfl, hJ, hK⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨ps, rfl, hall⟩ := decode_list_some hJ
  have key : ∀ (ps : List (List Bool)) (jobs : List (ℕ × ℕ)),
      List.Forall₂ (fun p job => bitDecode (α := ℕ × ℕ) p = some job) ps jobs →
      ∃ js : List (List Bool × List Bool),
        ps = js.map (fun q => delimit q.1 ++ q.2) ∧
        jobs = js.map (fun q => (decodeNat q.1, decodeNat q.2)) := by
    intro ps jobs hf
    induction hf with
    | nil => exact ⟨[], rfl, rfl⟩
    | @cons p job ps jobs hp _ ih =>
      obtain ⟨js, rfl, rfl⟩ := ih
      obtain ⟨t, w⟩ := job
      obtain ⟨tR, wR, rfl, ht, hw⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hp
      have ht' : t = decodeNat tR := Option.some.inj (ht.symm.trans (decode_nat tR))
      have hw' : w = decodeNat wR := Option.some.inj (hw.symm.trans (decode_nat wR))
      exact ⟨(tR, wR) :: js, rfl, by rw [ht', hw']; rfl⟩
  obtain ⟨js, rfl, rfl⟩ := key ps jobs hall
  have hK' : K = decodeNat KR := Option.some.inj (hK.symm.trans (decode_nat KR))
  exact ⟨js, KR, rfl, by rw [hK']⟩

private theorem two_mul_add_one_lt_pow : ∀ m : ℕ, 2 * m + 1 < 2 ^ (m + 1)
  | 0 => by decide
  | m + 1 => by
    have ih := two_mul_add_one_lt_pow m
    rw [pow_succ]
    omega

private theorem size_le_self (m : ℕ) : m.size ≤ m := by
  rw [Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem checkT_complete_core (js : List (List Bool × List Bool)) (KR : List Bool)
    (i : UnitFlowShopDelaysWeightedInstance)
    (hi : i = (js.map fun q => (decodeNat q.1, decodeNat q.2), decodeNat KR))
    (hf : UnitFlowShopDelaysWeightedFeasible i) :
    let x := delimit (frames (js.map fun q => delimit q.1 ++ q.2)) ++ KR
    ∃ w : List Bool, w.length ≤ 64 * (x.length + 1) ^ 3 ∧ checkT (delimit x ++ w) = true := by
  intro x
  obtain ⟨s₁, s₂, h₁, h₂, hd, hK, hs₁_lt, hs₂_le⟩ := compress_schedule i hf
  let n := i.1.length
  let T := Finset.univ.sup fun k : Fin n => (i.1.get k).1
  have hn : n = js.length := by simp [n, hi]
  have hnx : n ≤ x.length := by
    have h1 := length_le_length_flatten_delimit (js.map fun q => delimit q.1 ++ q.2)
    change (js.map fun q => delimit q.1 ++ q.2).length ≤
      (frames (js.map fun q => delimit q.1 ++ q.2)).length at h1
    simp only [List.length_map] at h1
    simp only [x, List.length_append, length_delimit]
    omega
  have hK_size : i.2.size ≤ x.length + 1 := by
    have h1 := length_normalizeNat_le KR
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h1
    have h2 : i.2 = decodeNat KR := by rw [hi]
    rw [h2]
    simp only [x, List.length_append, length_delimit]
    omega
  have hjob_size : ∀ j : Fin n, (i.1.get j).1.size ≤ x.length + 1 ∧
      (i.1.get j).2.size ≤ x.length + 1 := by
    intro j
    have hj : j.1 < js.length := hn ▸ j.isLt
    have hmem : delimit js[j.1].1 ++ js[j.1].2 ∈ js.map (fun q => delimit q.1 ++ q.2) :=
      List.mem_map.mpr ⟨js[j.1], List.getElem_mem hj, rfl⟩
    have hlf := length_le_frames hmem
    have ht1 := length_normalizeNat_le js[j.1].1
    have hw1 := length_normalizeNat_le js[j.1].2
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at ht1 hw1
    have hget : i.1.get j = (decodeNat js[j.1].1, decodeNat js[j.1].2) := by
      simp [List.get_eq_getElem, hi]
    rw [hget]
    simp only [x, List.length_append, length_delimit] at hlf ⊢
    omega
  have hT_lt : T < 2 ^ (x.length + 1) := by
    have hle : T ≤ 2 ^ (x.length + 1) - 1 := by
      refine Finset.sup_le fun k _ => ?_
      have hk := Nat.size_le.mp (hjob_size k).1
      omega
    have hpos : 0 < 2 ^ (x.length + 1) := Nat.two_pow_pos _
    omega
  have hs₂_size : ∀ j : Fin n, (s₂ j + 1).size ≤ x.length + 2 := by
    intro j
    rw [Nat.size_le, pow_succ]
    have h1 : s₂ j ≤ 2 * n + T := hs₂_le j
    have h2 := two_mul_add_one_lt_pow x.length
    omega
  have hs₁_size : ∀ j : Fin n, (s₁ j).size ≤ x.length := fun j =>
    (size_le_self (s₁ j)).trans (by have := hs₁_lt j; omega)
  let costs : List ℕ := List.ofFn fun j : Fin n => (i.1.get j).2 * (s₂ j + 1)
  have hcosts_sum : costs.sum = ∑ j : Fin n, (i.1.get j).2 * (s₂ j + 1) := by
    simp [costs, List.sum_ofFn]
  let A : List ℕ := suffixSums costs
  have hA_len : A.length = n := by simp [A, suffixSums_length, costs]
  have hA_le : ∀ j : Fin n, A[j.1]'(by omega) ≤ i.2 := fun j =>
    (suffixSums_mem_le costs _ (List.getElem_mem _)).trans (hcosts_sum.symm ▸ hK)
  let slack : ℕ := i.2 - costs.sum
  let blk : Fin n → List Bool := fun j =>
    lay [encodeNat (s₁ j), encodeNat (s₂ j), encodeNat (s₂ j - (s₁ j + 1 + (i.1.get j).1)),
      frames ((prodTrace (s₂ j + 1) (encodeNat (i.1.get j).2)).map encodeNat)]
      (encodeNat (A[j.1]'(by omega)))
  have hblk_flds : ∀ j : Fin n,
      fld 0 (blk j) = encodeNat (s₁ j) ∧ fld 1 (blk j) = encodeNat (s₂ j) ∧
      fld 2 (blk j) = encodeNat (s₂ j - (s₁ j + 1 + (i.1.get j).1)) ∧
      fld 3 (blk j) = frames ((prodTrace (s₂ j + 1) (encodeNat (i.1.get j).2)).map encodeNat) ∧
      suf 4 (blk j) = encodeNat (A[j.1]'(by omega)) := fun j => lay4 _ _ _ _ _
  let bs : List (List Bool) := List.ofFn blk
  refine ⟨delimit (encodeNat slack) ++ frames bs, ?_, ?_⟩
  · have hblk_len : ∀ b ∈ bs, b.length ≤ 30 * (x.length + 1) ^ 2 := by
      intro b hb
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      have hPs : (frames ((prodTrace (s₂ j + 1) (encodeNat (i.1.get j).2)).map encodeNat)).length ≤
          (x.length + 1) * (2 * (2 * x.length + 3) + 1) := by
        have hlen_f := length_frames_le
          ((prodTrace (s₂ j + 1) (encodeNat (i.1.get j).2)).map encodeNat) (2 * x.length + 3)
          fun e he => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
            rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
            have hple := prodTrace_le (s₂ j + 1) (encodeNat (i.1.get j).2) p hp
            rw [bitsVal_encodeNat] at hple
            have hwlt := Nat.size_le.mp (hjob_size j).2
            have hclt := Nat.size_le.mp (hs₂_size j)
            calc p ≤ (i.1.get j).2 * (s₂ j + 1) := hple
              _ < 2 ^ (x.length + 1) * 2 ^ (x.length + 2) := Nat.mul_lt_mul'' hwlt hclt
              _ = 2 ^ (2 * x.length + 3) := by rw [← pow_add]; congr 1; omega
        simp only [List.length_map, prodTrace_length, BinaryNatEncoding.length_encodeNat] at hlen_f
        exact hlen_f.trans (Nat.mul_le_mul_right _ (hjob_size j).2)
      have h1 : (encodeNat (s₁ j)).length ≤ x.length := by
        rw [BinaryNatEncoding.length_encodeNat]; exact hs₁_size j
      have h2 : (encodeNat (s₂ j)).length ≤ x.length + 2 := by
        rw [BinaryNatEncoding.length_encodeNat]
        exact (Nat.size_le_size (Nat.le_succ _)).trans (hs₂_size j)
      have h3 : (encodeNat (s₂ j - (s₁ j + 1 + (i.1.get j).1))).length ≤ x.length + 2 := by
        rw [BinaryNatEncoding.length_encodeNat]
        exact (Nat.size_le_size (Nat.sub_le _ _)).trans
          ((Nat.size_le_size (Nat.le_succ _)).trans (hs₂_size j))
      have h4 : (encodeNat (A[j.1]'(by omega))).length ≤ x.length + 1 := by
        rw [BinaryNatEncoding.length_encodeNat]
        exact (Nat.size_le_size (hA_le j)).trans hK_size
      simp only [blk, length_lay4]
      nlinarith
    have hbs : (frames bs).length ≤ n * (2 * (30 * (x.length + 1) ^ 2) + 1) := by
      simpa [bs] using length_frames_le bs _ hblk_len
    have hsl : (encodeNat slack).length ≤ x.length + 1 := by
      rw [BinaryNatEncoding.length_encodeNat]
      exact (Nat.size_le_size (Nat.sub_le _ _)).trans hK_size
    simp only [List.length_append, length_delimit]
    have hmul : n * (2 * (30 * (x.length + 1) ^ 2) + 1) ≤
        x.length * (2 * (30 * (x.length + 1) ^ 2) + 1) :=
      Nat.mul_le_mul_right _ hnx
    nlinarith
  · let ps := js.map fun q => delimit q.1 ++ q.2
    have hps_len : ps.length = n := by simp [ps, hn]
    have hN : ps.length ≤ (bitEncode (lay [[], frames ps] (frames bs))).length + 1 := by
      rw [length_bitEncode_bits, length_lay2]
      have := length_le_length_flatten_delimit ps
      unfold frames
      omega
    have hA_suf : ∀ k : ℕ, decodeNat (suf 4 (cut true false (frames (bs.drop k)))) =
        (costs.drop k).sum := by
      intro k
      by_cases hk : k < n
      · have hbsk : k < bs.length := by simpa [bs] using hk
        rw [List.drop_eq_getElem_cons hbsk, frames_cons, cut_fst]
        have hb : bs[k] = blk ⟨k, hk⟩ := by simp [bs]
        rw [hb, (hblk_flds ⟨k, hk⟩).2.2.2.2, Computability.decode_encodeNat]
        have hdrop : ∀ (l : List ℕ) (m : ℕ) (hm : m < l.length),
            (suffixSums l)[m]'(by rw [suffixSums_length]; exact hm) = (l.drop m).sum := by
          intro l
          induction l with
          | nil => intro m hm; simp at hm
          | cons a l ih =>
            intro m hm
            rcases m with _ | m
            · simp [suffixSums]
            · simpa [suffixSums] using ih m (by simpa using hm)
        exact hdrop costs k (by simp [costs, hk])
      · rw [List.drop_eq_nil_of_le (by simp [bs]; omega), frames_nil, cut_nil, suf_nil,
          List.drop_eq_nil_of_le (by simp [costs]; omega)]
        rfl
    simp only [x, checkT, xOf, wOf, jOf, kOf, slackOf, cbOf, finOf, cut_fst, cut_snd,
      Bool.and_eq_true]
    change ((((((undelimit (delimit (frames ps) ++ KR)).isSome = true ∧
      (undelimitBlocks (frames ps)).isSome = true) ∧
      (undelimit (delimit (encodeNat slack) ++ frames bs)).isSome = true) ∧
      (undelimitBlocks (frames bs)).isSome = true) ∧
      (fld 0 (outerIter (lay [[], frames ps] (frames bs)))).isEmpty = true) ∧
      (suf 2 (outerIter (lay [[], frames ps] (frames bs)))).isEmpty = true) ∧
      sum2OK KR (suf 4 (cut true false (frames bs))) (encodeNat slack) = true
    rw [outerIter, outer_iterate ps [] (frames bs) _ hN]
    obtain ⟨hf0, -, hf2⟩ := lay2 ([] ++ outerFails ps (frames bs)) [] (suf ps.length (frames bs))
    rw [hf0, hf2, List.nil_append, suf_frames]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [undelimit_delimit]
    · rw [frames, undelimitBlocks_flatten_delimit]; rfl
    · simp [undelimit_delimit]
    · rw [frames, undelimitBlocks_flatten_delimit]; rfl
    · rw [List.isEmpty_iff, outerFails_eq_nil]
      intro j hj
      have hj' : j < n := hps_len ▸ hj
      have hbsj : j < bs.length := by simpa [bs] using hj'
      rw [suf_frames, List.drop_eq_getElem_cons hbsj, frames_cons]
      have hb : bs[j] = blk ⟨j, hj'⟩ := by simp [bs]
      have hpj : ps[j] = delimit (js[j]'(hn ▸ hj')).1 ++ (js[j]'(hn ▸ hj')).2 := by
        simp [ps]
      have hget : i.1.get ⟨j, hj'⟩ =
          (decodeNat (js[j]'(hn ▸ hj')).1, decodeNat (js[j]'(hn ▸ hj')).2) := by
        simp [List.get_eq_getElem, hi]
      obtain ⟨hl0, hl1, hl2, hl3, hl4⟩ := hblk_flds ⟨j, hj'⟩
      simp only [rowOK, cut_fst, cut_snd, hb, hpj, hl0, hl1, hl2, hl3, hl4, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simp [delimit_ne_nil]
      · simp [undelimit_delimit]
      · rw [delayOK_eq, Computability.decode_encodeNat, Computability.decode_encodeNat,
          Computability.decode_encodeNat, decide_eq_true_eq]
        have hdj := hd ⟨j, hj'⟩
        rw [hget] at hdj ⊢
        dsimp only at hdj ⊢
        omega
      · rw [normalizeNat_eq_encode_decode, normalizeNat_encodeNat, incB_encodeNat]
        have hw : decodeNat (js[j]'(hn ▸ hj')).2 = (i.1.get ⟨j, hj'⟩).2 := by rw [hget]
        rw [hw]
        exact prodOK_complete (s₂ ⟨j, hj'⟩ + 1) (encodeNat (i.1.get ⟨j, hj'⟩).2)
      · rw [sum2OK_eq, decodeNat_cut_prodTrace, bitsVal_encodeNat, Computability.decode_encodeNat,
          hA_suf (j + 1), decide_eq_true_eq]
        have hAj : A[j]'(by omega) = (costs.drop j).sum := by
          have := hA_suf j
          rw [List.drop_eq_getElem_cons hbsj, frames_cons, cut_fst, hb] at this
          simpa [hl4, Computability.decode_encodeNat] using this
        rw [hAj, List.drop_eq_getElem_cons (i := j) (by simp [costs, hj']), List.sum_cons]
        simp [costs]
      · rw [disjOK_frames]
        intro b' hb'
        rw [List.mem_drop_iff_getElem] at hb'
        obtain ⟨d, hd', rfl⟩ := hb'
        have hk : j + 1 + d < n := by simp [bs] at hd'; omega
        have hbk : bs[j + 1 + d]'(by simp [bs, hk]) = blk ⟨j + 1 + d, hk⟩ := by simp [bs]
        rw [hbk]
        obtain ⟨kl0, kl1, -, -, -⟩ := hblk_flds ⟨j + 1 + d, hk⟩
        rw [kl0, kl1, Computability.decode_encodeNat, Computability.decode_encodeNat,
          Computability.decode_encodeNat, Computability.decode_encodeNat]
        have hne : (⟨j + 1 + d, hk⟩ : Fin n) ≠ ⟨j, hj'⟩ := by simp [Fin.ext_iff]; omega
        have := h₁ _ _ hne
        have := h₂ _ _ hne
        omega
    · rw [List.drop_eq_nil_of_le (by simp [bs, hps_len])]; rfl
    · rw [sum2OK_eq, Computability.decode_encodeNat, decide_eq_true_eq]
      have h0 := hA_suf 0
      simp only [List.drop_zero] at h0
      rw [h0]
      have hKe : decodeNat KR = i.2 := by rw [hi]
      rw [← hcosts_sum] at hK
      rw [hKe]
      dsimp only [slack]
      omega

private theorem checkT_complete {x : List Bool} (hx : unitFlowShopDelaysWeightedDec x = true) :
    ∃ w : List Bool, w.length ≤ 64 * (x.length + 1) ^ 3 ∧ checkT (delimit x ++ w) = true := by
  unfold unitFlowShopDelaysWeightedDec at hx
  cases hd : bitDecode (α := UnitFlowShopDelaysWeightedInstance) x with
  | none => rw [hd] at hx; exact absurd hx (by simp)
  | some i =>
    rw [hd] at hx
    simp only [decide_eq_true_eq] at hx
    obtain ⟨-, hf⟩ := hx
    obtain ⟨js, KR, rfl, hi⟩ := exists_raw hd
    exact checkT_complete_core js KR i hi hf

/-! ### Membership in NP -/

private theorem polyVerifier :
    IsPolyTime (checkT ∘ fun q : List Bool × List Bool => delimit q.1 ++ q.2) :=
  polyToRaw.comp polyCheckT

/-- **F2|p_ij=1;t_j|Σw_jC_j belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unitFlowShopDelaysWeighted_mem_NP :
    unitFlowShopDelaysWeightedDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3,
    checkT ∘ fun q : List Bool × List Bool => delimit q.1 ++ q.2, polyVerifier,
    fun x => ⟨fun hx => ?_, fun ⟨w, _, hw⟩ => checkT_sound hw⟩⟩
  obtain ⟨w, hlen, hw⟩ := checkT_complete hx
  exact ⟨w, by simpa using hlen, hw⟩

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted
