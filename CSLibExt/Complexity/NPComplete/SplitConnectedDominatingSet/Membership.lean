/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SplitConnectedDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PathCorrect
import CSLibExt.Computability.Complexity.PathInP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# CONNECTED DOMINATING SET ON SPLIT GRAPHS belongs to NP

For any yes-instance `(n, E, K)`, every vertex of a connected graph on `n ≥ 2` vertices has an
incident edge in `E`, so `n ≤ 2 |E| + 1` even though `n` and `K` are encoded in binary. A
certificate therefore fits in `25 (|x| + 1)²` bits and carries four raw fields:

* a bitstring `c` of length `n`, the characteristic vector of a clique `C` whose complement is
  an independent set;
* a bitstring `s` of length `n`, the characteristic vector of a connected dominating set `S`;
* a binary natural number `slack = K - |S|`, certifying `|S| ≤ K`;
* a unary twin `U` of the edge list `E`, listing each edge `(u, v)` as `1^u` and `1^v`.

The verifier reads `x` and `w` as raw bitstrings and is composed from polynomial-time maps already
in the library, with no new Turing machine:

* `GraphColoring.Verification.gcCheck` on `(n, E, n)` with certificate `E` checks that `E` decodes
  to a duplicate-free simple edge list with endpoints below `n` and no reversed pairs;
* `Cslib.Complexity.Karp.SSVerify.ssCheck` checks that `|c| = |s| = n`, that `slack + |S| = K`,
  and that each unary edge in `U` matches the corresponding binary edge in `E`;
* bounded iteration (`IsPolyTime.iterate`) with finite-state stream scans (`StreamScan`) checks
  that `Cᶜ` is independent, that `C` has `|C| (|C| - 1) / 2` edges (hence is a clique), and that
  `S` dominates every vertex;
* `Cslib.Complexity.Path.pathCheck` checks that every vertex of `S` is reachable in `G[S]` from
  the first vertex of `S`.

The raw-bit-string helpers (`polyId` to `encodeSS_eq`, and `polyVerifier`) are copied from the
private helpers of `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`, and
`polyIsEmpty` and `polyLay4` are adapted from it; `polyHead`, `tailStep`, `polyTail` and
`polyCons` are copied from
`CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination.Membership`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyLengthLe)
open Computability (decodeNat encodeNat)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick delimit_ne_nil)
open Cslib.Complexity.FramedCNF (normalizeNat)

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

/-- The tail of `b :: l` when `b` is true, and the empty string otherwise. -/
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

private theorem polyOr {p q : List Bool → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun s => p s || q s) :=
  IsPolyTime.combine Bool.or hp hq

private theorem polyNot {p : List Bool → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun s => !p s) :=
  IsPolyTime.combine (fun a _ => !a) hp hp

private theorem polyIf {p : List Bool → Bool} {f g : List Bool → List Bool}
    (hp : IsPolyTime p) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => if p s then f s else g s) := by
  convert polyAppend (polyIte hp hf) (polyIte (polyNot hp) hg) using 1
  funext s
  cases p s <;> simp

/-- A scan that emits nothing before its end computes a left fold. -/
private theorem scan_silent {Q : Type} (step : Q → Bool → Q) (fin : Q → List Bool) :
    ∀ (q : Q) (s : List Bool), scan (fun q b => (step q b, [])) fin q s = fin (s.foldl step q)
  | _, [] => rfl
  | q, b :: s => by simp [scan, scan_silent step fin (step q b) s]

/-- A Boolean left fold with finitely many states is polynomial-time. -/
private theorem polyFold {Q : Type} [Finite Q] (step : Q → Bool → Q) (q₀ : Q) (out : Q → Bool) :
    IsPolyTime (fun s : List Bool => out (s.foldl step q₀)) := by
  apply polyDecode
  have h : scan (fun q b => (step q b, [])) (fun q => [out q]) q₀ =
      fun s => bitEncode (out (s.foldl step q₀)) := funext (scan_silent step _ q₀)
  exact h ▸ polyScan _ _ _

private theorem polyIsEmpty : IsPolyTime (fun s : List Bool => s.isEmpty) := by
  have h : ∀ (q : Bool) (s : List Bool), s.foldl (fun _ _ => true) q = (q || !s.isEmpty) := by
    intro q s
    induction s generalizing q with
    | nil => simp
    | cons b s ih => simp [ih]
  convert polyFold (fun (_ _ : Bool) => true) false (fun q => !q) using 1
  funext s
  simp [h]

private theorem polyHead : IsPolyTime (fun s : List Bool => s.headD false) :=
  isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)

private def tailStep (seen b : Bool) : Bool × List Bool := (true, if seen then [b] else [])

private theorem polyTail : IsPolyTime (fun s : List Bool => s.tail) := by
  have h : ∀ t, scan tailStep (fun _ => []) true t = t := by
    intro t
    induction t with
    | nil => rfl
    | cons b t ih => simp [scan, tailStep, ih]
  convert polyScan tailStep (fun _ => []) false using 1
  funext s
  cases s with
  | nil => rfl
  | cons b s => simp [scan, tailStep, h]

private theorem polyCons (b : Bool) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun s => b :: f s) :=
  polyAppend (polyConst [b]) hf

private theorem polyAnyTrue : IsPolyTime (fun s : List Bool => s.any id) := by
  have h : ∀ (q : Bool) (s : List Bool), s.foldl (fun a b => a || b) q = (q || s.any id) := by
    intro q s
    induction s generalizing q with
    | nil => simp
    | cons b s ih => simp [ih, Bool.or_assoc]
  convert polyFold (fun a b => a || b) false id using 1
  funext s
  simp [h]

private theorem polyAllTrue : IsPolyTime (fun s : List Bool => s.all id) := by
  have h : ∀ (q : Bool) (s : List Bool), s.foldl (fun a b => a && b) q = (q && s.all id) := by
    intro q s
    induction s generalizing q with
    | nil => simp
    | cons b s ih => simp [ih, Bool.and_assoc]
  convert polyFold (fun a b => a && b) true id using 1
  funext s
  simp [h]

private theorem polyFilterTrue : IsPolyTime (fun s : List Bool => s.filter id) := by
  have h : ∀ s : List Bool,
      scan (fun (_ : Unit) b => ((), if b then [true] else [])) (fun _ => []) () s =
        s.filter id := by
    intro s
    induction s with
    | nil => rfl
    | cons b s ih => cases b <;> simp [scan, ih]
  exact (funext h) ▸ polyScan _ _ ()

private def toOnes : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ()

private theorem polyToOnes : IsPolyTime toOnes := polyScan _ _ ()

private theorem toOnes_eq (s : List Bool) : toOnes s = List.replicate s.length true := by
  induction s with
  | nil => rfl
  | cons b s ih => simpa [toOnes, scan, List.replicate_succ] using ih

private def ftStep : Bool → Bool → Bool × List Bool
  | false, false => (false, [true])
  | false, true => (true, [])
  | true, _ => (true, [])

/-- Unary index of the first `true` bit of a bitstring. -/
private def firstTrue : List Bool → List Bool := scan ftStep (fun _ => []) false

private theorem polyFirstTrue : IsPolyTime firstTrue := polyScan _ _ _

private theorem firstTrue_spec {s : List Bool} (hs : s.any id = true) :
    (firstTrue s).length < s.length ∧ s.getD (firstTrue s).length false = true ∧
      firstTrue s = List.replicate (firstTrue s).length true := by
  have hdone : ∀ t : List Bool, scan ftStep (fun _ => []) true t = [] := by
    intro t
    induction t with
    | nil => rfl
    | cons b t ih => simpa [scan, ftStep] using ih
  induction s with
  | nil => simp at hs
  | cons b s ih =>
    cases b with
    | true =>
      have hft : firstTrue (true :: s) = [] := by simpa [firstTrue, scan, ftStep] using hdone s
      simp [hft]
    | false =>
      have hs' : s.any id = true := by simpa using hs
      have hft : firstTrue (false :: s) = true :: firstTrue s := rfl
      obtain ⟨h1, h2, h3⟩ := ih hs'
      refine ⟨?_, ?_, ?_⟩
      · simp [hft]; omega
      · rw [hft, List.length_cons, List.getD_cons_succ]
        exact h2
      · rw [hft, List.length_cons, List.replicate_succ, ← h3]

private def lenEqBits (a b : List Bool) : Bool :=
  decide (a.length ≤ b.length) && decide (b.length ≤ a.length)

private theorem polyLenEqBits {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => lenEqBits (a s) (b s)) :=
  polyAnd ((polyPair hb ha).comp polyLengthLe) ((polyPair ha hb).comp polyLengthLe)

private theorem lenEqBits_iff (a b : List Bool) : lenEqBits a b = true ↔ a.length = b.length := by
  simp [lenEqBits]; omega

/-! ### Guarded steps -/

/-- Apply `f` when `go` holds and `f` lengthens its input by at most two bits; otherwise keep
the input. Every guarded step meets the length condition of `IsPolyTime.iterate`. -/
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

/-- The raw frames of a list of payloads. -/
private def frames (ps : List (List Bool)) : List Bool := (ps.map delimit).flatten

@[simp] private theorem frames_nil : frames [] = [] := rfl

@[simp] private theorem frames_cons (p : List Bool) (ps : List (List Bool)) :
    frames (p :: ps) = delimit p ++ frames ps := rfl

/-- A layout of framed fields followed by a raw last field. -/
private def lay : List (List Bool) → List Bool → List Bool
  | [], t => t
  | f :: fs, t => delimit f ++ lay fs t

private def splitStep (left right : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

/-- The payload of the first frame (`left`), the suffix after it (`right`), or both. -/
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
  | cons b p ih =>
    cases left <;> simp_all [cut, delimit, scan, splitStep]

private theorem cut_fst (p r : List Bool) : cut true false (delimit p ++ r) = p := by
  simp [cut_delimit]

private theorem cut_snd (p r : List Bool) : cut false true (delimit p ++ r) = r := by
  simp [cut_delimit]

/-- The suffix of a raw string after its first `k` frames. -/
private def suf : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, s => suf k (cut false true s)

/-- The payload of the frame after the first `k` frames. -/
private def fld (k : ℕ) (s : List Bool) : List Bool := cut true false (suf k s)

private theorem polySuf (k : ℕ) : IsPolyTime (suf k) := by
  induction k with
  | zero => exact polyId
  | succ k ih => exact (polyCut false true).comp ih

private theorem polyFld (k : ℕ) : IsPolyTime (fld k) :=
  (polySuf k).comp (polyCut true false)

private theorem polyLay2 {a b t : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (ht : IsPolyTime t) : IsPolyTime (fun s => lay [a s, b s] (t s)) :=
  polyAppend (ha.comp polyDelimit) (polyAppend (hb.comp polyDelimit) ht)

private theorem lay2 (a b t : List Bool) :
    fld 0 (lay [a, b] t) = a ∧ fld 1 (lay [a, b] t) = b ∧ suf 2 (lay [a, b] t) = t := by
  simp [fld, suf, lay, cut_fst, cut_snd]

private theorem length_lay2 (a b t : List Bool) :
    (lay [a, b] t).length = 2 * a.length + 2 * b.length + 2 + t.length := by
  simp only [lay, List.length_append, length_delimit]
  omega

private theorem polyLay3 {a b c t : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (ht : IsPolyTime t) :
    IsPolyTime (fun s => lay [a s, b s, c s] (t s)) :=
  polyAppend (ha.comp polyDelimit) (polyLay2 hb hc ht)

private theorem lay3 (a b c t : List Bool) :
    fld 0 (lay [a, b, c] t) = a ∧ fld 1 (lay [a, b, c] t) = b ∧ fld 2 (lay [a, b, c] t) = c ∧
      suf 3 (lay [a, b, c] t) = t := by
  simp [fld, suf, lay, cut_fst, cut_snd]

private theorem length_lay3 (a b c t : List Bool) :
    (lay [a, b, c] t).length = 2 * a.length + 2 * b.length + 2 * c.length + 3 + t.length := by
  simp only [lay, List.length_append, length_delimit]
  omega

private theorem polyLay4 {a b c d t : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) (ht : IsPolyTime t) :
    IsPolyTime (fun s => lay [a s, b s, c s, d s] (t s)) :=
  polyAppend (ha.comp polyDelimit) (polyLay3 hb hc hd ht)

private theorem lay4 (a b c d t : List Bool) :
    fld 0 (lay [a, b, c, d] t) = a ∧ fld 1 (lay [a, b, c, d] t) = b ∧
      fld 2 (lay [a, b, c, d] t) = c ∧ fld 3 (lay [a, b, c, d] t) = d ∧
      suf 4 (lay [a, b, c, d] t) = t := by
  simp [fld, suf, lay, cut_fst, cut_snd]

private theorem length_lay4 (a b c d t : List Bool) :
    (lay [a, b, c, d] t).length =
      2 * a.length + 2 * b.length + 2 * c.length + 2 * d.length + 4 + t.length := by
  simp only [lay, List.length_append, length_delimit]
  omega

/-! ### Arithmetic checks via SUBSET-SUM -/

private theorem bitEncode_natList (as : List ℕ) :
    bitEncode as = as.flatMap fun a => delimit (encodeNat a) := by
  change ((as.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

private theorem encodeSS_eq (as : List ℕ) (t : ℕ) :
    encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
  rw [bitEncode_natList]
  rfl

private def onesAsSS : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [true, true, false])) (fun _ => []) ()

private theorem polyOnesAsSS : IsPolyTime onesAsSS := polyScan _ _ ()

private theorem onesAsSS_eq (bs : List Bool) :
    onesAsSS bs = bitEncode (List.replicate bs.length (1 : ℕ)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change [true, true, false] ++ onesAsSS bs =
      delimit (encodeNat 1) ++ bitEncode (List.replicate bs.length (1 : ℕ))
    rw [ih]
    rfl

private theorem sum_pick_replicate_one : ∀ (bs : List Bool),
    (pick (List.replicate bs.length 1) bs).sum = bs.count true
  | [] => rfl
  | b :: bs => by
    rw [List.length_cons, List.replicate_succ, Cslib.Complexity.Karp.SSVerify.sum_pick_cons,
      List.headD_cons, List.tail_cons, sum_pick_replicate_one bs]
    cases b <;> simp [Nat.add_comm]

/-- Whether `bits.length = decodeNat numR`, checked with `ssCheck`. -/
private def lenNatOK (numR bits : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat numR) ++ onesAsSS bits) (toOnes bits)

private theorem polyLenNatOK {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => lenNatOK (a s) (b s)) :=
  (polyPair (polyAppend
    ((ha.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit)
    (hb.comp polyOnesAsSS)) (hb.comp polyToOnes)).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem lenNatOK_eq (numR bits : List Bool) :
    lenNatOK numR bits = decide (bits.length = decodeNat numR) := by
  unfold lenNatOK
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, onesAsSS_eq, ← encodeSS_eq,
    toOnes_eq, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    show List.replicate bits.length 1 = List.replicate (List.replicate bits.length true).length 1 by
      simp, sum_pick_replicate_one]
  simp

/-- Whether `decodeNat slackR + s.count true = decodeNat kR`, checked with `ssCheck`. -/
private def cardLeOK (kR slackR s : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat kR) ++ (delimit (normalizeNat slackR) ++ onesAsSS s)) (true :: s)

private theorem polyCardLeOK {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime (fun s => cardLeOK (a s) (b s) (c s)) :=
  (polyPair (polyAppend
    ((ha.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit)
    (polyAppend
      ((hb.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
        polyDelimit)
      (hc.comp polyOnesAsSS))) (polyCons true hc)).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem cardLeOK_eq (kR slackR s : List Bool) :
    cardLeOK kR slackR s = decide (decodeNat slackR + s.count true = decodeNat kR) := by
  have he : delimit (normalizeNat kR) ++ (delimit (normalizeNat slackR) ++ onesAsSS s) =
      encodeSS (decodeNat slackR :: List.replicate s.length 1) (decodeNat kR) := by
    rw [encodeSS_eq, onesAsSS_eq, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    rfl
  unfold cardLeOK
  rw [he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.Karp.SSVerify.sum_pick_cons, List.headD_cons, List.tail_cons,
    sum_pick_replicate_one]
  simp

/-- Whether `0 < decodeNat kR`. -/
private def posNatOK (kR : List Bool) : Bool := !(normalizeNat kR).isEmpty

private theorem polyPosNatOK {a : List Bool → List Bool} (ha : IsPolyTime a) :
    IsPolyTime (fun s => posNatOK (a s)) :=
  (ha.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
    (polyNot polyIsEmpty)

private theorem posNatOK_eq (kR : List Bool) : posNatOK kR = decide (0 < decodeNat kR) := by
  unfold posNatOK
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq]
  constructor
  · intro hne
    by_contra h0
    have hz : decodeNat kR = 0 := by omega
    rw [hz] at hne
    exact hne rfl
  · intro hpos he
    have hz : decodeNat (encodeNat (decodeNat kR)) = decodeNat [] := congrArg decodeNat he
    rw [Computability.decode_encodeNat] at hz
    change decodeNat kR = 0 at hz
    omega

/-! ### Dropping and indexing a bitstring by unary length -/

private def dropRaw (st : List Bool) : List Bool :=
  delimit (cut true false st).tail ++ (cut false true st).tail

private def dropStep : List Bool → List Bool :=
  guard (fun st => !(cut false true st).isEmpty) dropRaw

private theorem polyDropStep : IsPolyTime dropStep :=
  polyGuard ((polyCut false true).comp (polyNot polyIsEmpty))
    (polyAppend (((polyCut true false).comp polyTail).comp polyDelimit)
      ((polyCut false true).comp polyTail))

private def dropIter (st : List Bool) : List Bool := dropStep^[(bitEncode st).length + 1] st

private theorem polyDropIter : IsPolyTime dropIter :=
  IsPolyTime.iterate polyDropStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun st => !(cut false true st).isEmpty) dropRaw s
    unfold dropStep
    omega

/-- Drop `u.length` bits from `bs`. -/
private def dropBy (bs u : List Bool) : List Bool :=
  cut true false (dropIter (delimit bs ++ u))

private theorem polyDropBy {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => dropBy (a s) (b s)) :=
  ((polyAppend (ha.comp polyDelimit) hb).comp polyDropIter).comp (polyCut true false)

/-- Read bit `u.length` of `bs`, defaulting to `false`. -/
private def getBit (bs u : List Bool) : Bool := (dropBy bs u).headD false

private theorem polyGetBit {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => getBit (a s) (b s)) :=
  (polyDropBy ha hb).comp polyHead

private theorem dropStep_cons (bs : List Bool) (b : Bool) (u : List Bool) :
    dropStep (delimit bs ++ (b :: u)) = delimit bs.tail ++ u := by
  have hraw : dropRaw (delimit bs ++ (b :: u)) = delimit bs.tail ++ u := by
    simp [dropRaw, cut_fst, cut_snd]
  unfold dropStep
  rw [guard_of (by simp [cut_snd]), hraw]
  rw [hraw]
  simp only [List.length_append, length_delimit, List.length_tail, List.length_cons]
  omega

private theorem dropStep_nil (bs : List Bool) :
    dropStep (delimit bs ++ []) = delimit bs ++ [] :=
  guard_not (by rw [cut_snd]; rfl)

private theorem dropStep_iterate : ∀ (u bs : List Bool) (N : ℕ), u.length ≤ N →
    dropStep^[N] (delimit bs ++ u) = delimit (bs.drop u.length) ++ []
  | [], bs, N, _ => by
    simpa using Function.iterate_fixed (dropStep_nil bs) N
  | b :: u, bs, N, hN => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply, dropStep_cons,
      dropStep_iterate u bs.tail N (by simpa using hN)]
    simp [List.drop_tail]

private theorem dropBy_eq (bs u : List Bool) : dropBy bs u = bs.drop u.length := by
  have hN : u.length ≤ (bitEncode (delimit bs ++ u)).length + 1 := by
    rw [length_bitEncode_bits, List.length_append]
    omega
  unfold dropBy dropIter
  rw [dropStep_iterate u bs _ hN, cut_fst]

private theorem getBit_eq (bs u : List Bool) : getBit bs u = bs.getD u.length false := by
  unfold getBit
  rw [dropBy_eq]
  induction bs generalizing u with
  | nil => simp
  | cons b bs ih =>
    cases u with
    | nil => simp
    | cons _ u => simp

/-! ### Simple-graph well-formedness via the GRAPH COLORING verifier -/

/-- Simple-graph well-formedness of `(nR, ER)` checked via `GraphColoring.Verification.gcCheck`. -/
private def gcOK (nR ER : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit nR ++ (delimit ER ++ nR)) ER

private theorem polyGcOK {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => gcOK (a s) (b s)) :=
  (polyPair (polyAppend (ha.comp polyDelimit) (polyAppend (hb.comp polyDelimit) ha)) hb).comp
    GraphColoring.Verification.isPolyTime_gcCheck

private theorem decode_delimit_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p r : List Bool) :
    bitDecode (α := α × β) (delimit p ++ r) =
      (bitDecode (α := α) p).bind fun a => (bitDecode (α := β) r).map fun b => (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  cases bitDecode (α := α) p <;> cases bitDecode (α := β) r <;> rfl

private theorem decode_triple (nR ER kR : List Bool) :
    bitDecode (α := SplitConnectedDominatingSetInstance) (delimit nR ++ (delimit ER ++ kR)) =
      (bitDecode (α := List (ℕ × ℕ)) ER).map fun E => (decodeNat nR, E, decodeNat kR) := by
  rw [decode_delimit_pair, decode_delimit_pair]
  change (some (decodeNat nR)).bind (fun a =>
    ((bitDecode (α := List (ℕ × ℕ)) ER).bind fun b =>
      (some (decodeNat kR)).map fun c => (b, c)).map fun bc => (a, bc)) = _
  cases bitDecode (α := List (ℕ × ℕ)) ER <;> rfl

private theorem gcOK_iff (nR ER : List Bool) :
    gcOK nR ER = true ↔
      ∃ E : List (ℕ × ℕ), bitDecode (α := List (ℕ × ℕ)) ER = some E ∧
        E.Nodup ∧ ∀ e ∈ E, e.1 < decodeNat nR ∧ e.2 < decodeNat nR ∧
          e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  unfold gcOK GraphColoring.Verification.gcCheck
  change (match bitDecode (α := SplitConnectedDominatingSetInstance)
        (delimit nR ++ (delimit ER ++ nR)), bitDecode (α := List (ℕ × ℕ)) ER with
      | some (n, es, K), some cs => GraphColoring.Verification.ok n K es cs
      | _, _ => false) = true ↔ _
  rw [decode_triple]
  cases hE : bitDecode (α := List (ℕ × ℕ)) ER with
  | none => simp
  | some E =>
    simp only [Option.map_some]
    constructor
    · intro hok
      have hs := GraphColoring.Verification.sound hok
      exact ⟨E, rfl, hs.1.1, hs.1.2⟩
    · rintro ⟨E', hEq, hnd, hwf⟩
      obtain rfl := Option.some.inj hEq
      have hrecs : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
        simpa using GraphColoring.Verification.recs_map E id
      simp only [GraphColoring.Verification.ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
        bne_iff_ne, ne_eq, List.all_eq_true, hrecs, true_and]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · intro r hr
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
        obtain ⟨h1, h2, hne, -⟩ := hwf e he
        rw [GraphColoring.Verification.single_iff]
        exact ⟨h1, h2, h1, h2, hne, hne⟩
      · rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
        refine hnd.imp_of_mem fun {e e'} he he' hne => ?_
        rw [GraphColoring.Verification.pairOk_iff]
        refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
        have hrev := (hwf e' he').2.2.2
        have hEq' : (e'.2, e'.1) = e := Prod.ext h.1.symm h.2.symm
        exact hrev (hEq' ▸ he)

/-! ### Matching binary edges to unary edges -/

/-- Unary encoding of a single edge `(u, v)`. -/
private def unaryEdge (e : ℕ × ℕ) : List Bool :=
  delimit (List.replicate e.1 true) ++ List.replicate e.2 true

/-- Framed unary encoding of an edge list. -/
private def unaryEdges (E : List (ℕ × ℕ)) : List Bool :=
  frames (E.map unaryEdge)

private theorem all_id_eq_replicate : ∀ {bs : List Bool}, bs.all id = true →
    bs = List.replicate bs.length true
  | [], _ => rfl
  | true :: bs, h => by
    have h' : bs.all id = true := by simpa using h
    rw [List.length_cons, List.replicate_succ, ← all_id_eq_replicate h']
  | false :: _, h => by simp at h

/-- Whether a raw binary edge frame `eB` matches a raw unary edge frame `eU`. -/
private def edgePairOK (eB eU : List Bool) : Bool :=
  (undelimit eU).isSome && (cut true false eU).all id && (cut false true eU).all id &&
    lenNatOK (cut true false eB) (cut true false eU) &&
    lenNatOK (cut false true eB) (cut false true eU)

private theorem polyEdgePairOK {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => edgePairOK (a s) (b s)) :=
  polyAnd (polyAnd (polyAnd (polyAnd
    (hb.comp polyUndelimitIsSome)
    ((hb.comp (polyCut true false)).comp polyAllTrue))
    ((hb.comp (polyCut false true)).comp polyAllTrue))
    (polyLenNatOK (ha.comp (polyCut true false)) (hb.comp (polyCut true false))))
    (polyLenNatOK (ha.comp (polyCut false true)) (hb.comp (polyCut false true)))

private theorem edgePairOK_iff (uR vR eU : List Bool) :
    edgePairOK (delimit uR ++ vR) eU = true ↔ eU = unaryEdge (decodeNat uR, decodeNat vR) := by
  constructor
  · intro h
    simp only [edgePairOK, Bool.and_eq_true, cut_fst, cut_snd, lenNatOK_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hu, ha⟩, hb⟩, hlu⟩, hlv⟩ := h
    obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp hu
    have heu : eU = delimit a ++ b := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hab
    subst heu
    simp only [cut_fst, cut_snd] at ha hb hlu hlv
    rw [all_id_eq_replicate ha, all_id_eq_replicate hb, hlu, hlv]
    rfl
  · rintro rfl
    simp [edgePairOK, unaryEdge, undelimit_delimit, cut_fst, cut_snd, lenNatOK_eq]

private def matchRaw (st : List Bool) : List Bool :=
  lay [cut false true (fld 0 st), cut false true (fld 1 st)]
    (suf 2 st ++ if edgePairOK (cut true false (fld 0 st)) (cut true false (fld 1 st))
      then [] else [true])

private def matchStep : List Bool → List Bool :=
  guard (fun st => !(fld 0 st).isEmpty && !(fld 1 st).isEmpty) matchRaw

private theorem polyMatchStep : IsPolyTime matchStep :=
  polyGuard
    (polyAnd ((polyFld 0).comp (polyNot polyIsEmpty)) ((polyFld 1).comp (polyNot polyIsEmpty)))
    (polyLay2 ((polyFld 0).comp (polyCut false true)) ((polyFld 1).comp (polyCut false true))
      (polyAppend (polySuf 2)
        (polyIf (polyEdgePairOK ((polyFld 0).comp (polyCut true false))
          ((polyFld 1).comp (polyCut true false))) (polyConst []) (polyConst [true]))))

private def matchIter (t : List Bool) : List Bool := matchStep^[(bitEncode t).length + 1] t

private theorem polyMatchIter : IsPolyTime matchIter :=
  IsPolyTime.iterate polyMatchStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun st => !(fld 0 st).isEmpty && !(fld 1 st).isEmpty) matchRaw s
    unfold matchStep
    omega

/-- Whether the framed binary edge list `ER` and framed unary edge list `U` match entry by entry. -/
private def matchOK (ER U : List Bool) : Bool :=
  let res := matchIter (lay [ER, U] [])
  (fld 0 res).isEmpty && (fld 1 res).isEmpty && (suf 2 res).isEmpty

private theorem polyMatchOK {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => matchOK (a s) (b s)) := by
  have hr := (polyLay2 ha hb (polyConst [])).comp polyMatchIter
  exact polyAnd (polyAnd ((hr.comp (polyFld 0)).comp polyIsEmpty)
    ((hr.comp (polyFld 1)).comp polyIsEmpty)) ((hr.comp (polySuf 2)).comp polyIsEmpty)

private theorem matchStep_cons (b u F : List Bool) (bs us : List (List Bool)) :
    matchStep (lay [frames (b :: bs), frames (u :: us)] F) =
      lay [frames bs, frames us] (F ++ if edgePairOK b u then [] else [true]) := by
  obtain ⟨h0, h1, h2⟩ := lay2 (frames (b :: bs)) (frames (u :: us)) F
  have hraw : matchRaw (lay [frames (b :: bs), frames (u :: us)] F) =
      lay [frames bs, frames us] (F ++ if edgePairOK b u then [] else [true]) := by
    rw [matchRaw, h0, h1, h2]
    simp only [frames_cons, cut_fst, cut_snd]
  unfold matchStep
  rw [guard_of (by rw [h0, h1]; simp [delimit_ne_nil]), hraw]
  rw [hraw, length_lay2, length_lay2]
  simp only [frames_cons, List.length_append, length_delimit]
  split <;> simp <;> omega

private theorem matchStep_nil_left (U F : List Bool) :
    matchStep (lay [[], U] F) = lay [[], U] F := by
  obtain ⟨h0, -, -⟩ := lay2 [] U F
  exact guard_not (by simp [h0])

private theorem matchStep_nil_right (ER F : List Bool) :
    matchStep (lay [ER, []] F) = lay [ER, []] F := by
  obtain ⟨-, h1, -⟩ := lay2 ER [] F
  exact guard_not (by simp [h1])

private def matchFails : List (List Bool) → List (List Bool) → List Bool
  | b :: bs, u :: us => (if edgePairOK b u then [] else [true]) ++ matchFails bs us
  | _, _ => []

private theorem matchStep_iterate : ∀ (bs us : List (List Bool)) (F : List Bool) (N : ℕ),
    bs.length ≤ N →
    matchStep^[N] (lay [frames bs, frames us] F) =
      lay [frames (bs.drop us.length), frames (us.drop bs.length)] (F ++ matchFails bs us)
  | [], us, F, N, _ => by
    simpa [matchFails] using Function.iterate_fixed (matchStep_nil_left (frames us) F) N
  | b :: bs, [], F, N, _ => by
    simpa [matchFails] using Function.iterate_fixed (matchStep_nil_right (frames (b :: bs)) F) N
  | b :: bs, u :: us, F, N, hN => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply, matchStep_cons,
      matchStep_iterate bs us _ N (by simpa using hN)]
    simp [matchFails, List.append_assoc]

private theorem matchOK_frames (rbs : List (List Bool × List Bool)) (us : List (List Bool)) :
    matchOK (frames (rbs.map fun p => delimit p.1 ++ p.2)) (frames us) = true ↔
      us = (rbs.map fun p => (decodeNat p.1, decodeNat p.2)).map unaryEdge := by
  set bs := rbs.map fun p => delimit p.1 ++ p.2
  have hN : bs.length ≤ (bitEncode (lay [frames bs, frames us] [])).length + 1 := by
    rw [length_bitEncode_bits, length_lay2]
    have := length_le_length_flatten_delimit bs
    change bs.length ≤ (frames bs).length at this
    omega
  unfold matchOK matchIter
  dsimp only
  rw [matchStep_iterate bs us [] _ hN]
  obtain ⟨h0, h1, h2⟩ := lay2 (frames (bs.drop us.length)) (frames (us.drop bs.length))
    ([] ++ matchFails bs us)
  rw [h0, h1, h2, List.nil_append]
  have hframes_empty : ∀ l : List (List Bool), (frames l).isEmpty = true ↔ l = [] := by
    intro l
    cases l with
    | nil => simp
    | cons a l => simp [delimit_ne_nil]
  simp only [Bool.and_eq_true, hframes_empty, List.drop_eq_nil_iff, List.isEmpty_iff]
  have key : ∀ (rbs : List (List Bool × List Bool)) (us : List (List Bool)),
      (rbs.length ≤ us.length ∧ us.length ≤ rbs.length) ∧
        matchFails (rbs.map fun p => delimit p.1 ++ p.2) us = [] ↔
        us = (rbs.map fun p => (decodeNat p.1, decodeNat p.2)).map unaryEdge := by
    intro rbs
    induction rbs with
    | nil =>
      intro us
      cases us <;> simp [matchFails]
    | cons p rbs ih =>
      intro us
      cases us with
      | nil => simp [matchFails]
      | cons u us =>
        simp only [List.length_cons, List.map_cons, matchFails, List.append_eq_nil_iff,
          Nat.add_le_add_iff_right, List.cons.injEq]
        have hite : (if edgePairOK (delimit p.1 ++ p.2) u then ([] : List Bool) else [true]) = [] ↔
            edgePairOK (delimit p.1 ++ p.2) u = true := by
          cases edgePairOK (delimit p.1 ++ p.2) u <;> simp
        rw [hite, edgePairOK_iff, ← ih us]
        tauto
  simpa [bs] using key rbs us

private theorem exists_raw_edges {ER : List Bool} {E : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) ER = some E) :
    ∃ rbs : List (List Bool × List Bool),
      ER = frames (rbs.map fun p => delimit p.1 ++ p.2) ∧
        E = rbs.map fun p => (decodeNat p.1, decodeNat p.2) := by
  change (undelimitBlocks ER).bind (List.mapM (bitDecode (α := ℕ × ℕ))) = some E at hE
  obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hE
  have her : ER = frames bs := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
  have key : ∀ (bs : List (List Bool)) (E : List (ℕ × ℕ)),
      bs.mapM (bitDecode (α := ℕ × ℕ)) = some E →
      ∃ rbs : List (List Bool × List Bool),
        bs = rbs.map (fun p => delimit p.1 ++ p.2) ∧
          E = rbs.map (fun p => (decodeNat p.1, decodeNat p.2)) := by
    intro bs
    induction bs with
    | nil =>
      intro E h
      obtain rfl : E = [] := by simpa using h.symm
      exact ⟨[], rfl, rfl⟩
    | cons b bs ih =>
      intro E h
      rw [List.mapM_cons] at h
      obtain ⟨e, he, hrest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨es, hes, hE'⟩ := Option.bind_eq_some_iff.mp hrest
      obtain rfl : e :: es = E := Option.some.inj hE'
      obtain ⟨uR, vR, rfl, hu, hv⟩ :=
        Cslib.Complexity.PolynomialEncoding.decoded_pair_parts he
      have hu' : decodeNat uR = e.1 := Option.some.inj hu
      have hv' : decodeNat vR = e.2 := Option.some.inj hv
      have heq : e = (decodeNat uR, decodeNat vR) := Prod.ext hu'.symm hv'.symm
      obtain ⟨rbs, rfl, rfl⟩ := ih es hes
      exact ⟨(uR, vR) :: rbs, rfl, by simp [heq]⟩
  obtain ⟨rbs, rfl, rfl⟩ := key bs E hmap
  exact ⟨rbs, her, rfl⟩

/-! ### Split-graph check: independent complement and clique edge count -/

private def spRaw (st : List Bool) : List Bool :=
  let eU := cut true false (fld 1 st)
  let cu := getBit (fld 0 st) (cut true false eU)
  let cv := getBit (fld 0 st) (cut false true eU)
  lay [fld 0 st, cut false true (fld 1 st), fld 2 st ++ if cu || cv then [] else [true]]
    (suf 3 st ++ if cu && cv then [true] else [])

private def spStep : List Bool → List Bool :=
  guard (fun st => !(fld 1 st).isEmpty) spRaw

private theorem polySpStep : IsPolyTime spStep := by
  have heU := (polyFld 1).comp (polyCut true false)
  have hcu := polyGetBit (polyFld 0) (heU.comp (polyCut true false))
  have hcv := polyGetBit (polyFld 0) (heU.comp (polyCut false true))
  exact polyGuard ((polyFld 1).comp (polyNot polyIsEmpty))
    (polyLay3 (polyFld 0) ((polyFld 1).comp (polyCut false true))
      (polyAppend (polyFld 2) (polyIf (polyOr hcu hcv) (polyConst []) (polyConst [true])))
      (polyAppend (polySuf 3) (polyIf (polyAnd hcu hcv) (polyConst [true]) (polyConst []))))

private def spIter (t : List Bool) : List Bool := spStep^[(bitEncode t).length + 1] t

private theorem polySpIter : IsPolyTime spIter :=
  IsPolyTime.iterate polySpStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun st => !(fld 1 st).isEmpty) spRaw s
    unfold spStep
    omega

private def spFails (c : List Bool) : List (ℕ × ℕ) → List Bool
  | [] => []
  | e :: es => (if c.getD e.1 false || c.getD e.2 false then [] else [true]) ++ spFails c es

private def spInC (c : List Bool) : List (ℕ × ℕ) → List Bool
  | [] => []
  | e :: es => (if c.getD e.1 false && c.getD e.2 false then [true] else []) ++ spInC c es

private theorem spStep_cons (c F inC : List Bool) (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    spStep (lay [c, unaryEdges (e :: es), F] inC) =
      lay [c, unaryEdges es, F ++ if c.getD e.1 false || c.getD e.2 false then [] else [true]]
        (inC ++ if c.getD e.1 false && c.getD e.2 false then [true] else []) := by
  obtain ⟨h0, h1, h2, h3⟩ := lay3 c (unaryEdges (e :: es)) F inC
  have hraw : spRaw (lay [c, unaryEdges (e :: es), F] inC) =
      lay [c, unaryEdges es, F ++ if c.getD e.1 false || c.getD e.2 false then [] else [true]]
        (inC ++ if c.getD e.1 false && c.getD e.2 false then [true] else []) := by
    rw [spRaw, h0, h1, h2, h3]
    simp only [unaryEdges, List.map_cons, frames_cons, cut_fst, cut_snd, unaryEdge, getBit_eq,
      List.length_replicate]
  unfold spStep
  rw [guard_of (by rw [h1]; simp [unaryEdges, delimit_ne_nil]), hraw]
  rw [hraw, length_lay3, length_lay3]
  simp only [unaryEdges, List.map_cons, frames_cons, List.length_append, length_delimit, unaryEdge,
    List.length_replicate]
  cases c.getD e.1 false <;> cases c.getD e.2 false <;> simp <;> omega

private theorem spStep_nil (c F inC : List Bool) :
    spStep (lay [c, [], F] inC) = lay [c, [], F] inC := by
  obtain ⟨-, h1, -, -⟩ := lay3 c [] F inC
  exact guard_not (by rw [h1]; rfl)

private theorem spStep_iterate (c : List Bool) : ∀ (es : List (ℕ × ℕ)) (F inC : List Bool)
    (N : ℕ), es.length ≤ N →
    spStep^[N] (lay [c, unaryEdges es, F] inC) =
      lay [c, [], F ++ spFails c es] (inC ++ spInC c es)
  | [], F, inC, N, _ => by
    simpa [unaryEdges, spFails, spInC] using
      Function.iterate_fixed (spStep_nil c F inC) N
  | e :: es, F, inC, N, hN => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply, spStep_cons,
      spStep_iterate c es _ _ N (by simpa using hN)]
    simp [spFails, spInC, List.append_assoc]

private theorem spFails_eq_nil (c : List Bool) : ∀ es : List (ℕ × ℕ),
    spFails c es = [] ↔ ∀ e ∈ es, c.getD e.1 false = true ∨ c.getD e.2 false = true
  | [] => by simp [spFails]
  | e :: es => by
    rw [spFails, List.append_eq_nil_iff, spFails_eq_nil c es]
    simp only [List.mem_cons, forall_eq_or_imp]
    cases h1 : c.getD e.1 false <;> cases h2 : c.getD e.2 false <;> simp

private theorem length_spInC (c : List Bool) : ∀ es : List (ℕ × ℕ),
    (spInC c es).length = es.countP fun e => c.getD e.1 false && c.getD e.2 false
  | [] => rfl
  | e :: es => by
    rw [spInC, List.length_append, length_spInC c es, List.countP_cons]
    cases c.getD e.1 false && c.getD e.2 false <;> simp [Nat.add_comm]

/-- One step of checking `pool.length = outer.length * k1.length`. -/
private def mulRaw (st : List Bool) : List Bool :=
  lay [(fld 0 st).tail, fld 1 st, dropBy (fld 2 st) (fld 1 st)]
    (suf 3 st ++ if decide ((fld 1 st).length ≤ (fld 2 st).length) then [] else [true])

private def mulStep : List Bool → List Bool :=
  guard (fun st => !(fld 0 st).isEmpty) mulRaw

private theorem polyMulStep : IsPolyTime mulStep :=
  polyGuard ((polyFld 0).comp (polyNot polyIsEmpty))
    (polyLay3 ((polyFld 0).comp polyTail) (polyFld 1) (polyDropBy (polyFld 2) (polyFld 1))
      (polyAppend (polySuf 3)
        (polyIf ((polyPair (polyFld 2) (polyFld 1)).comp polyLengthLe)
          (polyConst []) (polyConst [true]))))

private def mulIter (t : List Bool) : List Bool := mulStep^[(bitEncode t).length + 1] t

private theorem polyMulIter : IsPolyTime mulIter :=
  IsPolyTime.iterate polyMulStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun st => !(fld 0 st).isEmpty) mulRaw s
    unfold mulStep
    omega

/-- Whether `pool.length = ones.length * (ones.length - 1)`. -/
private def mulOK (ones pool : List Bool) : Bool :=
  let res := mulIter (lay [ones, ones.tail, pool] [])
  (fld 2 res).isEmpty && (suf 3 res).isEmpty

private theorem polyMulOK {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => mulOK (a s) (b s)) := by
  have hr := (polyLay3 ha (ha.comp polyTail) hb (polyConst [])).comp polyMulIter
  exact polyAnd ((hr.comp (polyFld 2)).comp polyIsEmpty) ((hr.comp (polySuf 3)).comp polyIsEmpty)

private theorem mulStep_cons (b : Bool) (outer k1 pool F : List Bool) :
    mulStep (lay [b :: outer, k1, pool] F) =
      lay [outer, k1, pool.drop k1.length]
        (F ++ if decide (k1.length ≤ pool.length) then [] else [true]) := by
  obtain ⟨h0, h1, h2, h3⟩ := lay3 (b :: outer) k1 pool F
  have hraw : mulRaw (lay [b :: outer, k1, pool] F) =
      lay [outer, k1, pool.drop k1.length]
        (F ++ if decide (k1.length ≤ pool.length) then [] else [true]) := by
    rw [mulRaw, h0, h1, h2, h3, dropBy_eq]
    rfl
  unfold mulStep
  rw [guard_of (by simp [h0]), hraw]
  rw [hraw, length_lay3, length_lay3]
  simp only [List.length_cons, List.length_drop, List.length_append]
  split <;> simp <;> omega

private theorem mulStep_nil (k1 pool F : List Bool) :
    mulStep (lay [[], k1, pool] F) = lay [[], k1, pool] F := by
  obtain ⟨h0, -, -, -⟩ := lay3 [] k1 pool F
  exact guard_not (by simp [h0])

private def mulRem : List Bool → List Bool → List Bool → List Bool × List Bool
  | [], _, pool => (pool, [])
  | _ :: outer, k1, pool =>
    let r := mulRem outer k1 (pool.drop k1.length)
    (r.1, (if decide (k1.length ≤ pool.length) then [] else [true]) ++ r.2)

private theorem mulStep_iterate : ∀ (outer k1 pool F : List Bool) (N : ℕ), outer.length ≤ N →
    mulStep^[N] (lay [outer, k1, pool] F) =
      lay [[], k1, (mulRem outer k1 pool).1] (F ++ (mulRem outer k1 pool).2)
  | [], k1, pool, F, N, _ => by
    simpa [mulRem] using Function.iterate_fixed (mulStep_nil k1 pool F) N
  | b :: outer, k1, pool, F, N, hN => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply, mulStep_cons,
      mulStep_iterate outer k1 _ _ N (by simpa using hN)]
    simp [mulRem, List.append_assoc]

private theorem mulRem_ok : ∀ (outer k1 pool : List Bool),
    ((mulRem outer k1 pool).1.isEmpty && (mulRem outer k1 pool).2.isEmpty) = true ↔
      pool.length = outer.length * k1.length
  | [], k1, pool => by simp [mulRem]
  | _ :: outer, k1, pool => by
    simp only [mulRem, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff, List.length_cons]
    have hite : (if decide (k1.length ≤ pool.length) then ([] : List Bool) else [true]) = [] ↔
        k1.length ≤ pool.length := by
      by_cases h : k1.length ≤ pool.length <;> simp [h]
    have ih := mulRem_ok outer k1 (pool.drop k1.length)
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.length_drop] at ih
    rw [hite, Nat.add_mul, Nat.one_mul]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := ih.mp ⟨h1, h3⟩
      omega
    · intro h
      have hle : k1.length ≤ pool.length := by omega
      have h4 : pool.length - k1.length = outer.length * k1.length := by omega
      obtain ⟨h1, h3⟩ := ih.mpr h4
      exact ⟨h1, hle, h3⟩

private theorem mulOK_iff (ones pool : List Bool) :
    mulOK ones pool = true ↔ pool.length = ones.length * (ones.length - 1) := by
  have hN : ones.length ≤ (bitEncode (lay [ones, ones.tail, pool] [])).length + 1 := by
    rw [length_bitEncode_bits, length_lay3]
    omega
  unfold mulOK mulIter
  dsimp only
  rw [mulStep_iterate ones ones.tail pool [] _ hN]
  obtain ⟨-, -, h2, h3⟩ := lay3 [] ones.tail (mulRem ones ones.tail pool).1
    ([] ++ (mulRem ones ones.tail pool).2)
  rw [h2, h3, List.nil_append, mulRem_ok, List.length_tail]

/-- Whether `c` defines a split partition `(C, Cᶜ)` of the graph with unary edges `U`. -/
private def splitOK (c U : List Bool) : Bool :=
  let res := spIter (lay [c, U, []] [])
  (fld 2 res).isEmpty && mulOK (c.filter id) (suf 3 res ++ suf 3 res)

private theorem polySplitOK {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => splitOK (a s) (b s)) := by
  have hr := (polyLay3 ha hb (polyConst []) (polyConst [])).comp polySpIter
  exact polyAnd ((hr.comp (polyFld 2)).comp polyIsEmpty)
    (polyMulOK (ha.comp polyFilterTrue) (polyAppend (hr.comp (polySuf 3)) (hr.comp (polySuf 3))))

private theorem card_filter_getD {n : ℕ} {bs : List Bool} (hlen : bs.length = n) :
    (Finset.univ.filter fun v : Fin n => bs.getD v.val false = true).card = bs.count true := by
  induction bs generalizing n with
  | nil =>
    subst hlen
    simp
  | cons b bs ih =>
    subst hlen
    rw [List.length_cons, Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter,
      List.count_cons]
    have hrest : (Finset.univ.filter fun v : Fin bs.length =>
        (b :: bs).getD v.succ.val false = true).card = bs.count true := by
      simpa using ih rfl
    rw [hrest]
    cases b <;> simp [Nat.add_comm]

private theorem clique_iff_countP {n : ℕ} {E : List (ℕ × ℕ)} {c : List Bool}
    (hnd : E.Nodup)
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    (Cslib.Complexity.Karp.edgeGraph n E).IsClique
        (↑(Finset.univ.filter fun v : Fin n => c.getD v.val false = true) : Set (Fin n)) ↔
      2 * (E.countP fun e => c.getD e.1 false && c.getD e.2 false) =
        (Finset.univ.filter fun v : Fin n => c.getD v.val false = true).card *
          ((Finset.univ.filter fun v : Fin n => c.getD v.val false = true).card - 1) := by
  classical
  set C : Finset (Fin n) := Finset.univ.filter fun v => c.getD v.val false = true
  let A : Finset (Fin n × Fin n) := C.offDiag.filter fun p =>
    (Cslib.Complexity.Karp.edgeGraph n E).Adj p.1 p.2
  let A₁ : Finset (Fin n × Fin n) := C.offDiag.filter fun p => (p.1.val, p.2.val) ∈ E
  let A₂ : Finset (Fin n × Fin n) := C.offDiag.filter fun p => (p.2.val, p.1.val) ∈ E
  have hA_eq : A = A₁ ∪ A₂ := by
    ext ⟨u, v⟩
    simp only [A, A₁, A₂, Finset.mem_filter, Finset.mem_union, Finset.mem_offDiag,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    tauto
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [A₁, A₂, Finset.mem_filter] at h1 h2
    exact (hwf (u.val, v.val) h1.2).2.2.2 h2.2
  have hA₂_card : A₂.card = A₁.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p₁ _ p₂ _ h => ?_)
      (fun p hp => ?_)
    · simp only [A₁, A₂, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [A₁, A₂, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
  let Ec : List (ℕ × ℕ) := E.filter fun e => c.getD e.1 false && c.getD e.2 false
  have hEc_nodup : Ec.Nodup := hnd.filter _
  have hA₁_card : A₁.card = Ec.length := by
    rw [← List.toFinset_card_of_nodup hEc_nodup]
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) (fun p hp => ?_)
      (fun p₁ _ p₂ _ h => ?_) (fun e he => ?_)
    · simp only [A₁, Finset.mem_filter, Finset.mem_offDiag, C, Finset.mem_univ, true_and] at hp
      simp only [Ec, List.mem_toFinset, List.mem_filter, Bool.and_eq_true]
      exact ⟨hp.2, hp.1.1, hp.1.2.1⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · simp only [Ec, List.mem_toFinset, List.mem_filter, Bool.and_eq_true] at he
      obtain ⟨h1, h2, hne, -⟩ := hwf e he.1
      refine ⟨(⟨e.1, h1⟩, ⟨e.2, h2⟩), ?_, rfl⟩
      simp only [A₁, Finset.mem_filter, Finset.mem_offDiag, C, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff]
      exact ⟨⟨he.2.1, he.2.2, hne⟩, he.1⟩
  have hA_card : A.card = 2 * (E.countP fun e => c.getD e.1 false && c.getD e.2 false) := by
    rw [hA_eq, Finset.card_union_of_disjoint hdisj, hA₂_card, hA₁_card,
      List.countP_eq_length_filter]
    dsimp only [Ec]
    omega
  have hoff_card : C.offDiag.card = C.card * (C.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  have hcliq : (Cslib.Complexity.Karp.edgeGraph n E).IsClique (↑C : Set (Fin n)) ↔
      A = C.offDiag := by
    rw [SimpleGraph.isClique_iff]
    constructor
    · intro h
      refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun p hp => ?_
      rw [Finset.mem_filter]
      rw [Finset.mem_offDiag] at hp
      exact ⟨Finset.mem_offDiag.mpr hp, h hp.1 hp.2.1 hp.2.2⟩
    · intro h u hu v hv huv
      have hp : (u, v) ∈ A := h ▸ Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩
      exact (Finset.mem_filter.mp hp).2
  rw [hcliq, ← hA_card, ← hoff_card]
  constructor
  · intro h; rw [h]
  · intro h; exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge

private theorem splitOK_unaryEdges {n : ℕ} {E : List (ℕ × ℕ)} {c : List Bool}
    (hc : c.length = n) (hnd : E.Nodup)
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    splitOK c (unaryEdges E) = true ↔
      (Cslib.Complexity.Karp.edgeGraph n E).IsClique
          (↑(Finset.univ.filter fun v : Fin n => c.getD v.val false = true) : Set (Fin n)) ∧
        (Cslib.Complexity.Karp.edgeGraph n E).IsIndepSet
          (↑(Finset.univ.filter fun v : Fin n => c.getD v.val false = true) : Set (Fin n))ᶜ := by
  set C : Finset (Fin n) := Finset.univ.filter fun v => c.getD v.val false = true
  have hN : E.length ≤ (bitEncode (lay [c, unaryEdges E, []] [])).length + 1 := by
    rw [length_bitEncode_bits, length_lay3]
    have := length_le_length_flatten_delimit (E.map unaryEdge)
    change (E.map unaryEdge).length ≤ (unaryEdges E).length at this
    simp only [List.length_map] at this
    omega
  unfold splitOK spIter
  dsimp only
  rw [spStep_iterate c E [] [] _ hN]
  obtain ⟨-, -, h2, h3⟩ := lay3 c [] ([] ++ spFails c E) ([] ++ spInC c E)
  rw [h2, h3, List.nil_append, List.nil_append, Bool.and_eq_true, List.isEmpty_iff,
    spFails_eq_nil, mulOK_iff, List.length_append, length_spInC]
  have hfil : (c.filter id).length = C.card := by
    rw [card_filter_getD hc, List.count_eq_countP, List.countP_eq_length_filter]
    congr 1
  rw [hfil, show (E.countP fun e => c.getD e.1 false && c.getD e.2 false) +
      (E.countP fun e => c.getD e.1 false && c.getD e.2 false) =
      2 * (E.countP fun e => c.getD e.1 false && c.getD e.2 false) by omega,
    ← clique_iff_countP hnd hwf, and_comm]
  refine and_congr_right fun _ => ?_
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro hind u hu v hv huv hadj
    simp only [Set.mem_compl_iff, Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ,
      true_and] at hu hv
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with he | he
    · rcases hind _ he with h | h
      · exact hu h
      · exact hv h
    · rcases hind _ he with h | h
      · exact hv h
      · exact hu h
  · intro hind e he
    obtain ⟨h1, h2, hne, -⟩ := hwf e he
    by_contra h
    push Not at h
    have hadj : (Cslib.Complexity.Karp.edgeGraph n E).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := by
      rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h' => hne (congrArg Fin.val h'), Or.inl he⟩
    have hu : (⟨e.1, h1⟩ : Fin n) ∈ (↑C : Set (Fin n))ᶜ := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h.1
    have hv : (⟨e.2, h2⟩ : Fin n) ∈ (↑C : Set (Fin n))ᶜ := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h.2
    exact hind hu hv (fun h' => hne (congrArg Fin.val h')) hadj

/-! ### Domination check -/

private def domEdgeRaw (st : List Bool) : List Bool :=
  let eU := cut true false (fld 2 st)
  let u := cut true false eU
  let v := cut false true eU
  let hit := (lenEqBits u (fld 1 st) && getBit (fld 0 st) v) ||
    (lenEqBits v (fld 1 st) && getBit (fld 0 st) u)
  lay [fld 0 st, fld 1 st, cut false true (fld 2 st)] (if hit then [true] else suf 3 st)

private def domEdgeStep : List Bool → List Bool :=
  guard (fun st => !(fld 2 st).isEmpty) domEdgeRaw

private theorem polyDomEdgeStep : IsPolyTime domEdgeStep := by
  have heU := (polyFld 2).comp (polyCut true false)
  have hu := heU.comp (polyCut true false)
  have hv := heU.comp (polyCut false true)
  have hhit := polyOr
    (polyAnd (polyLenEqBits hu (polyFld 1)) (polyGetBit (polyFld 0) hv))
    (polyAnd (polyLenEqBits hv (polyFld 1)) (polyGetBit (polyFld 0) hu))
  exact polyGuard ((polyFld 2).comp (polyNot polyIsEmpty))
    (polyLay3 (polyFld 0) (polyFld 1) ((polyFld 2).comp (polyCut false true))
      (polyIf hhit (polyConst [true]) (polySuf 3)))

private def domEdgeIter (t : List Bool) : List Bool := domEdgeStep^[(bitEncode t).length + 1] t

private theorem polyDomEdgeIter : IsPolyTime domEdgeIter :=
  IsPolyTime.iterate polyDomEdgeStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun st => !(fld 2 st).isEmpty) domEdgeRaw s
    unfold domEdgeStep
    omega

/-- Whether vertex `idx.length` has a neighbor in `s` along some unary edge in `U`. -/
private def hasDomEdge (s idx U : List Bool) : Bool :=
  !(suf 3 (domEdgeIter (lay [s, idx, U] []))).isEmpty

private theorem polyHasDomEdge {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime (fun s => hasDomEdge (a s) (b s) (c s)) :=
  (((polyLay3 ha hb hc (polyConst [])).comp polyDomEdgeIter).comp (polySuf 3)).comp
    (polyNot polyIsEmpty)

private theorem domEdgeStep_cons (s idx found : List Bool) (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    domEdgeStep (lay [s, idx, unaryEdges (e :: es)] found) =
      lay [s, idx, unaryEdges es]
        (if (decide (e.1 = idx.length) && s.getD e.2 false) ||
            (decide (e.2 = idx.length) && s.getD e.1 false)
         then [true] else found) := by
  obtain ⟨h0, h1, h2, h3⟩ := lay3 s idx (unaryEdges (e :: es)) found
  have hlen1 : lenEqBits (List.replicate e.1 true) idx = decide (e.1 = idx.length) := by
    rw [Bool.eq_iff_iff, lenEqBits_iff, List.length_replicate, decide_eq_true_eq]
  have hlen2 : lenEqBits (List.replicate e.2 true) idx = decide (e.2 = idx.length) := by
    rw [Bool.eq_iff_iff, lenEqBits_iff, List.length_replicate, decide_eq_true_eq]
  have hraw : domEdgeRaw (lay [s, idx, unaryEdges (e :: es)] found) =
      lay [s, idx, unaryEdges es]
        (if (decide (e.1 = idx.length) && s.getD e.2 false) ||
            (decide (e.2 = idx.length) && s.getD e.1 false)
         then [true] else found) := by
    rw [domEdgeRaw, h0, h1, h2, h3]
    simp only [unaryEdges, List.map_cons, frames_cons, cut_fst, cut_snd, unaryEdge, getBit_eq,
      List.length_replicate, hlen1, hlen2]
  unfold domEdgeStep
  rw [guard_of (by rw [h2]; simp [unaryEdges, delimit_ne_nil]), hraw]
  rw [hraw, length_lay3, length_lay3]
  simp only [unaryEdges, List.map_cons, frames_cons, List.length_append, length_delimit, unaryEdge,
    List.length_replicate]
  split
  · simp only [List.length_singleton]; omega
  · omega

private theorem domEdgeStep_nil (s idx found : List Bool) :
    domEdgeStep (lay [s, idx, []] found) = lay [s, idx, []] found := by
  obtain ⟨-, -, h2, -⟩ := lay3 s idx [] found
  exact guard_not (by rw [h2]; rfl)

private def hasDomEdgePure (s : List Bool) (v : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | e :: es => (decide (e.1 = v) && s.getD e.2 false) ||
      (decide (e.2 = v) && s.getD e.1 false) || hasDomEdgePure s v es

private theorem domEdgeStep_iterate (s idx : List Bool) :
    ∀ (es : List (ℕ × ℕ)) (found : List Bool) (N : ℕ), es.length ≤ N →
      (!(suf 3 (domEdgeStep^[N] (lay [s, idx, unaryEdges es] found))).isEmpty) =
        (!found.isEmpty || hasDomEdgePure s idx.length es)
  | [], found, N, _ => by
    rw [show unaryEdges [] = [] from rfl, Function.iterate_fixed (domEdgeStep_nil s idx found) N]
    obtain ⟨-, -, -, h3⟩ := lay3 s idx [] found
    simp [h3, hasDomEdgePure]
  | e :: es, found, N, hN => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply, domEdgeStep_cons,
      domEdgeStep_iterate s idx es _ N (by simpa using hN), hasDomEdgePure]
    cases (decide (e.1 = idx.length) && s.getD e.2 false) ||
        (decide (e.2 = idx.length) && s.getD e.1 false) <;>
      cases found <;> simp

private theorem hasDomEdge_unaryEdges (s idx : List Bool) (E : List (ℕ × ℕ)) :
    hasDomEdge s idx (unaryEdges E) = true ↔
      ∃ e ∈ E, (e.1 = idx.length ∧ s.getD e.2 false = true) ∨
        (e.2 = idx.length ∧ s.getD e.1 false = true) := by
  have hN : E.length ≤ (bitEncode (lay [s, idx, unaryEdges E] [])).length + 1 := by
    rw [length_bitEncode_bits, length_lay3]
    have := length_le_length_flatten_delimit (E.map unaryEdge)
    change (E.map unaryEdge).length ≤ (unaryEdges E).length at this
    simp only [List.length_map] at this
    omega
  unfold hasDomEdge domEdgeIter
  rw [domEdgeStep_iterate s idx E [] _ hN]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or]
  clear hN
  induction E with
  | nil => simp [hasDomEdgePure]
  | cons e es ih =>
    simp only [hasDomEdgePure, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih,
      List.mem_cons, exists_eq_or_imp]

private def domRaw (st : List Bool) : List Bool :=
  let ok := (fld 2 st).headD false || hasDomEdge (fld 0 st) (fld 3 st) (fld 1 st)
  lay [fld 0 st, fld 1 st, (fld 2 st).tail, true :: fld 3 st]
    (suf 4 st ++ if ok then [] else [true])

private def domStep : List Bool → List Bool :=
  guard (fun st => !(fld 2 st).isEmpty) domRaw

private theorem polyDomStep : IsPolyTime domStep := by
  have hok := polyOr ((polyFld 2).comp polyHead)
    (polyHasDomEdge (polyFld 0) (polyFld 3) (polyFld 1))
  exact polyGuard ((polyFld 2).comp (polyNot polyIsEmpty))
    (polyLay4 (polyFld 0) (polyFld 1) ((polyFld 2).comp polyTail) (polyCons true (polyFld 3))
      (polyAppend (polySuf 4) (polyIf hok (polyConst []) (polyConst [true]))))

private def domIter (t : List Bool) : List Bool := domStep^[(bitEncode t).length + 1] t

private theorem polyDomIter : IsPolyTime domIter :=
  IsPolyTime.iterate polyDomStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun st => !(fld 2 st).isEmpty) domRaw s
    unfold domStep
    omega

/-- Whether `s` is a dominating set of the graph with unary edges `U`. -/
private def domOK (s U : List Bool) : Bool :=
  (suf 4 (domIter (lay [s, U, s, []] []))).isEmpty

private theorem polyDomOK {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => domOK (a s) (b s)) :=
  (((polyLay4 ha hb ha (polyConst []) (polyConst [])).comp polyDomIter).comp (polySuf 4)).comp
    polyIsEmpty

private theorem domStep_cons (s U : List Bool) (b : Bool) (rem idx F : List Bool) :
    domStep (lay [s, U, b :: rem, idx] F) =
      lay [s, U, rem, true :: idx]
        (F ++ if b || hasDomEdge s idx U then [] else [true]) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := lay4 s U (b :: rem) idx F
  have hraw : domRaw (lay [s, U, b :: rem, idx] F) =
      lay [s, U, rem, true :: idx]
        (F ++ if b || hasDomEdge s idx U then [] else [true]) := by
    rw [domRaw, h0, h1, h2, h3, h4]
    rfl
  unfold domStep
  rw [guard_of (by simp [h2]), hraw]
  rw [hraw, length_lay4, length_lay4]
  simp only [List.length_cons, List.length_append]
  split <;> simp <;> omega

private theorem domStep_nil (s U idx F : List Bool) :
    domStep (lay [s, U, [], idx] F) = lay [s, U, [], idx] F := by
  obtain ⟨-, -, h2, -, -⟩ := lay4 s U [] idx F
  exact guard_not (by simp [h2])

private def domFails (s U : List Bool) : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: rem, idx =>
    (if b || hasDomEdge s idx U then [] else [true]) ++ domFails s U rem (true :: idx)

private theorem domStep_iterate (s U : List Bool) :
    ∀ (rem idx F : List Bool) (N : ℕ), rem.length ≤ N →
      domStep^[N] (lay [s, U, rem, idx] F) =
        lay [s, U, [], List.replicate rem.length true ++ idx] (F ++ domFails s U rem idx)
  | [], idx, F, N, _ => by
    simpa [domFails] using Function.iterate_fixed (domStep_nil s U idx F) N
  | b :: rem, idx, F, N, hN => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply, domStep_cons,
      domStep_iterate s U rem (true :: idx) _ N (by simpa using hN)]
    have hrep : List.replicate rem.length true ++ true :: idx =
        List.replicate (rem.length + 1) true ++ idx := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    simp [domFails, List.append_assoc, hrep]

private theorem domFails_eq_nil (s : List Bool) (E : List (ℕ × ℕ)) :
    ∀ (rem idx : List Bool),
      domFails s (unaryEdges E) rem idx = [] ↔
        ∀ k (hk : k < rem.length),
          rem[k] = true ∨
            ∃ e ∈ E, (e.1 = idx.length + k ∧ s.getD e.2 false = true) ∨
              (e.2 = idx.length + k ∧ s.getD e.1 false = true)
  | [], idx => by simp [domFails]
  | b :: rem, idx => by
    rw [domFails, List.append_eq_nil_iff, domFails_eq_nil s E rem (true :: idx)]
    have hite : (if b || hasDomEdge s idx (unaryEdges E) then ([] : List Bool) else [true]) = [] ↔
        b = true ∨ hasDomEdge s idx (unaryEdges E) = true := by
      cases b <;> cases hasDomEdge s idx (unaryEdges E) <;> simp
    rw [hite, hasDomEdge_unaryEdges]
    constructor
    · rintro ⟨h0, hrest⟩ k hk
      rcases k with _ | k
      · simpa using h0
      · have hk' : k < rem.length := by simpa using hk
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest k hk'
    · intro h
      refine ⟨?_, fun k hk => ?_⟩
      · have h0 := h 0 (by simp)
        simpa using h0
      · have hk' := h (k + 1) (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk'

private theorem domOK_unaryEdges {n : ℕ} {E : List (ℕ × ℕ)} {s : List Bool}
    (hs : s.length = n)
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    domOK s (unaryEdges E) = true ↔
      (Cslib.Complexity.Karp.edgeGraph n E).IsDominating
        (↑(Finset.univ.filter fun v : Fin n => s.getD v.val false = true) : Set (Fin n)) := by
  set S : Finset (Fin n) := Finset.univ.filter fun v => s.getD v.val false = true
  have hN : s.length ≤ (bitEncode (lay [s, unaryEdges E, s, []] [])).length + 1 := by
    rw [length_bitEncode_bits, length_lay4]
    omega
  unfold domOK domIter
  rw [domStep_iterate s (unaryEdges E) s [] [] _ hN]
  obtain ⟨-, -, -, -, h4⟩ := lay4 s (unaryEdges E) [] (List.replicate s.length true ++ [])
    ([] ++ domFails s (unaryEdges E) s [])
  rw [h4, List.nil_append, List.isEmpty_iff, domFails_eq_nil]
  simp only [List.length_nil, Nat.zero_add, SimpleGraph.IsDominating, Finset.mem_coe, S,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h v
    have hv : v.val < s.length := hs ▸ v.isLt
    rcases h v.val hv with hb | ⟨⟨a, b⟩, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left
      rw [List.getD_eq_getElem _ _ hv]
      exact hb
    · right
      obtain ⟨hu1, hu2, hne, -⟩ := hwf (a, b) he
      dsimp only at h1 h2 hu1 hu2 hne
      subst h1
      refine ⟨⟨b, hu2⟩, h2, ?_⟩
      rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h' => hne (congrArg Fin.val h').symm, Or.inr he⟩
    · right
      obtain ⟨hu1, hu2, hne, -⟩ := hwf (a, b) he
      dsimp only at h1 h2 hu1 hu2 hne
      subst h1
      refine ⟨⟨a, hu1⟩, h2, ?_⟩
      rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h' => hne (congrArg Fin.val h'), Or.inl he⟩
  · intro h k hk
    have hk' : k < n := hs ▸ hk
    rcases h ⟨k, hk'⟩ with hb | ⟨u, hu, hadj⟩
    · left
      rwa [List.getD_eq_getElem _ _ hk] at hb
    · right
      rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with he | he
      · exact ⟨(u.val, k), he, Or.inr ⟨rfl, hu⟩⟩
      · exact ⟨(k, u.val), he, Or.inl ⟨rfl, hu⟩⟩

/-! ### Induced connectivity check via `Path.pathCheck` -/

/-- Symmetric directed edges of the subgraph induced by `s`. -/
private def inducedEdges (s : List Bool) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.flatMap fun e => if s.getD e.1 false && s.getD e.2 false then [(e.1, e.2), (e.2, e.1)] else []

private def indRaw (st : List Bool) : List Bool :=
  let eU := cut true false (fld 1 st)
  let u := cut true false eU
  let v := cut false true eU
  let add := if getBit (fld 0 st) u && getBit (fld 0 st) v
    then u ++ (false :: (v ++ (false :: (v ++ (false :: (u ++ [false])))))) else []
  lay [fld 0 st, cut false true (fld 1 st)] (suf 2 st ++ add)

private def indStep : List Bool → List Bool :=
  guard (fun st => !(fld 1 st).isEmpty) indRaw

private theorem polyIndStep : IsPolyTime indStep := by
  have heU := (polyFld 1).comp (polyCut true false)
  have hu := heU.comp (polyCut true false)
  have hv := heU.comp (polyCut false true)
  have hboth := polyAnd (polyGetBit (polyFld 0) hu) (polyGetBit (polyFld 0) hv)
  have hpair := polyAppend hu (polyCons false (polyAppend hv (polyCons false
    (polyAppend hv (polyCons false (polyAppend hu (polyConst [false])))))))
  exact polyGuard ((polyFld 1).comp (polyNot polyIsEmpty))
    (polyLay2 (polyFld 0) ((polyFld 1).comp (polyCut false true))
      (polyAppend (polySuf 2) (polyIte hboth hpair)))

private def indIter (t : List Bool) : List Bool := indStep^[(bitEncode t).length + 1] t

private theorem polyIndIter : IsPolyTime indIter :=
  IsPolyTime.iterate polyIndStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun st => !(fld 1 st).isEmpty) indRaw s
    unfold indStep
    omega

/-- Edge bits (`Karp.edgeBits`) of the symmetric subgraph induced by `s`. -/
private def inducedEdgeBits (s U : List Bool) : List Bool :=
  suf 2 (indIter (lay [s, U] []))

private theorem polyInducedEdgeBits {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => inducedEdgeBits (a s) (b s)) :=
  ((polyLay2 ha hb (polyConst [])).comp polyIndIter).comp (polySuf 2)

private theorem indStep_cons (s acc : List Bool) (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    indStep (lay [s, unaryEdges (e :: es)] acc) =
      lay [s, unaryEdges es]
        (acc ++ if s.getD e.1 false && s.getD e.2 false
          then List.replicate e.1 true ++ (false :: (List.replicate e.2 true ++
            (false :: (List.replicate e.2 true ++
              (false :: (List.replicate e.1 true ++ [false]))))))
          else []) := by
  obtain ⟨h0, h1, h2⟩ := lay2 s (unaryEdges (e :: es)) acc
  have hraw : indRaw (lay [s, unaryEdges (e :: es)] acc) =
      lay [s, unaryEdges es]
        (acc ++ if s.getD e.1 false && s.getD e.2 false
          then List.replicate e.1 true ++ (false :: (List.replicate e.2 true ++
            (false :: (List.replicate e.2 true ++
              (false :: (List.replicate e.1 true ++ [false]))))))
          else []) := by
    rw [indRaw, h0, h1, h2]
    simp only [unaryEdges, List.map_cons, frames_cons, cut_fst, cut_snd, unaryEdge, getBit_eq,
      List.length_replicate]
  unfold indStep
  rw [guard_of (by rw [h1]; simp [unaryEdges, delimit_ne_nil]), hraw]
  rw [hraw, length_lay2, length_lay2]
  simp only [unaryEdges, List.map_cons, frames_cons, List.length_append, length_delimit, unaryEdge,
    List.length_replicate]
  cases s.getD e.1 false && s.getD e.2 false <;> simp <;> omega

private theorem indStep_nil (s acc : List Bool) :
    indStep (lay [s, []] acc) = lay [s, []] acc := by
  obtain ⟨-, h1, -⟩ := lay2 s [] acc
  exact guard_not (by rw [h1]; rfl)

private theorem indStep_iterate (s : List Bool) : ∀ (es : List (ℕ × ℕ)) (acc : List Bool) (N : ℕ),
    es.length ≤ N →
    indStep^[N] (lay [s, unaryEdges es] acc) =
      lay [s, []] (acc ++ Cslib.Complexity.Karp.edgeBits (inducedEdges s es))
  | [], acc, N, _ => by
    simpa [unaryEdges, inducedEdges, Cslib.Complexity.Karp.edgeBits] using
      Function.iterate_fixed (indStep_nil s acc) N
  | e :: es, acc, N, hN => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply, indStep_cons,
      indStep_iterate s es _ N (by simpa using hN)]
    have hstep : Cslib.Complexity.Karp.edgeBits (inducedEdges s (e :: es)) =
        (if s.getD e.1 false && s.getD e.2 false
          then List.replicate e.1 true ++ (false :: (List.replicate e.2 true ++
            (false :: (List.replicate e.2 true ++
              (false :: (List.replicate e.1 true ++ [false]))))))
          else []) ++ Cslib.Complexity.Karp.edgeBits (inducedEdges s es) := by
      unfold inducedEdges Cslib.Complexity.Karp.edgeBits
      cases h : s.getD e.1 false && s.getD e.2 false
      · simp only [List.flatMap_cons, h, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      · simp only [List.flatMap_cons, h, ↓reduceIte, List.nil_append, List.append_assoc,
          List.cons_append]
    rw [hstep, List.append_assoc]

private theorem inducedEdgeBits_unaryEdges (s : List Bool) (E : List (ℕ × ℕ)) :
    inducedEdgeBits s (unaryEdges E) = Cslib.Complexity.Karp.edgeBits (inducedEdges s E) := by
  have hN : E.length ≤ (bitEncode (lay [s, unaryEdges E] [])).length + 1 := by
    rw [length_bitEncode_bits, length_lay2]
    have := length_le_length_flatten_delimit (E.map unaryEdge)
    change (E.map unaryEdge).length ≤ (unaryEdges E).length at this
    simp only [List.length_map] at this
    omega
  unfold inducedEdgeBits indIter
  rw [indStep_iterate s E [] _ hN]
  obtain ⟨-, -, h2⟩ := lay2 s [] ([] ++ Cslib.Complexity.Karp.edgeBits (inducedEdges s E))
  simpa using h2

private def connRaw (st : List Bool) : List Bool :=
  let ok := !(fld 2 st).headD false ||
    Cslib.Complexity.Path.pathCheck (fld 0 st ++ (false :: (fld 3 st ++ (false :: fld 1 st))))
  lay [fld 0 st, fld 1 st, (fld 2 st).tail, true :: fld 3 st]
    (suf 4 st ++ if ok then [] else [true])

private def connStep : List Bool → List Bool :=
  guard (fun st => !(fld 2 st).isEmpty) connRaw

private theorem polyConnStep : IsPolyTime connStep := by
  have hp := (polyAppend (polyFld 0) (polyCons false (polyAppend (polyFld 3)
    (polyCons false (polyFld 1))))).comp Cslib.Complexity.Path.isPolyTime_pathCheck
  have hok := polyOr (polyNot ((polyFld 2).comp polyHead)) hp
  exact polyGuard ((polyFld 2).comp (polyNot polyIsEmpty))
    (polyLay4 (polyFld 0) (polyFld 1) ((polyFld 2).comp polyTail) (polyCons true (polyFld 3))
      (polyAppend (polySuf 4) (polyIf hok (polyConst []) (polyConst [true]))))

private def connIter (t : List Bool) : List Bool := connStep^[(bitEncode t).length + 1] t

private theorem polyConnIter : IsPolyTime connIter :=
  IsPolyTime.iterate polyConnStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun st => !(fld 2 st).isEmpty) connRaw s
    unfold connStep
    omega

/-- Whether every `true` position of `s` is reachable from `firstTrue s` in `G[S]`. -/
private def connOK (s U : List Bool) : Bool :=
  (suf 4 (connIter
    (lay [firstTrue s, toOnes s ++ (false :: inducedEdgeBits s U), s, []] []))).isEmpty

private theorem polyConnOK {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => connOK (a s) (b s)) :=
  (((polyLay4 (ha.comp polyFirstTrue)
    (polyAppend (ha.comp polyToOnes) (polyCons false (polyInducedEdgeBits ha hb)))
    ha (polyConst []) (polyConst [])).comp polyConnIter).comp (polySuf 4)).comp polyIsEmpty

private theorem connStep_cons (r gEnc : List Bool) (b : Bool) (rem idx F : List Bool) :
    connStep (lay [r, gEnc, b :: rem, idx] F) =
      lay [r, gEnc, rem, true :: idx]
        (F ++ if !b || Cslib.Complexity.Path.pathCheck (r ++ (false :: (idx ++ (false :: gEnc))))
          then [] else [true]) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := lay4 r gEnc (b :: rem) idx F
  have hraw : connRaw (lay [r, gEnc, b :: rem, idx] F) =
      lay [r, gEnc, rem, true :: idx]
        (F ++ if !b || Cslib.Complexity.Path.pathCheck (r ++ (false :: (idx ++ (false :: gEnc))))
          then [] else [true]) := by
    rw [connRaw, h0, h1, h2, h3, h4]
    rfl
  unfold connStep
  rw [guard_of (by simp [h2]), hraw]
  rw [hraw, length_lay4, length_lay4]
  simp only [List.length_cons, List.length_append]
  split <;> simp <;> omega

private theorem connStep_nil (r gEnc idx F : List Bool) :
    connStep (lay [r, gEnc, [], idx] F) = lay [r, gEnc, [], idx] F := by
  obtain ⟨-, -, h2, -, -⟩ := lay4 r gEnc [] idx F
  exact guard_not (by simp [h2])

private def connFails (r gEnc : List Bool) : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: rem, idx =>
    (if !b || Cslib.Complexity.Path.pathCheck (r ++ (false :: (idx ++ (false :: gEnc))))
      then [] else [true]) ++ connFails r gEnc rem (true :: idx)

private theorem connStep_iterate (r gEnc : List Bool) :
    ∀ (rem idx F : List Bool) (N : ℕ), rem.length ≤ N →
      connStep^[N] (lay [r, gEnc, rem, idx] F) =
        lay [r, gEnc, [], List.replicate rem.length true ++ idx] (F ++ connFails r gEnc rem idx)
  | [], idx, F, N, _ => by
    simpa [connFails] using Function.iterate_fixed (connStep_nil r gEnc idx F) N
  | b :: rem, idx, F, N, hN => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply, connStep_cons,
      connStep_iterate r gEnc rem (true :: idx) _ N (by simpa using hN)]
    have hrep : List.replicate rem.length true ++ true :: idx =
        List.replicate (rem.length + 1) true ++ idx := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    simp [connFails, List.append_assoc, hrep]

private theorem connFails_eq_nil (r gEnc : List Bool) :
    ∀ (rem : List Bool) (m : ℕ),
      connFails r gEnc rem (List.replicate m true) = [] ↔
        ∀ k (hk : k < rem.length), rem[k] = true →
          Cslib.Complexity.Path.pathCheck
            (r ++ (false :: (List.replicate (m + k) true ++ (false :: gEnc)))) = true
  | [], m => by simp [connFails]
  | b :: rem, m => by
    rw [connFails, List.append_eq_nil_iff, show true :: List.replicate m true =
      List.replicate (m + 1) true from (List.replicate_succ (a := true) (n := m)).symm,
      connFails_eq_nil r gEnc rem (m + 1)]
    have hite : (if !b || Cslib.Complexity.Path.pathCheck
          (r ++ (false :: (List.replicate m true ++ (false :: gEnc))))
        then ([] : List Bool) else [true]) = [] ↔
        (b = true → Cslib.Complexity.Path.pathCheck
          (r ++ (false :: (List.replicate m true ++ (false :: gEnc)))) = true) := by
      cases b <;> cases Cslib.Complexity.Path.pathCheck
        (r ++ (false :: (List.replicate m true ++ (false :: gEnc)))) <;> simp
    rw [hite]
    constructor
    · rintro ⟨h0, hrest⟩ k hk hb
      rcases k with _ | k
      · simpa using h0 hb
      · have hk' : k < rem.length := by simpa using hk
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest k hk' hb
    · intro h
      refine ⟨fun hb => by have h0 := h 0 (by simp); simpa using h0 hb, fun k hk hb => ?_⟩
      have hk' := h (k + 1) (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk' hb

private theorem arc_inducedEdges_iff {n : ℕ} {E : List (ℕ × ℕ)} {s : List Bool}
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) (a b : ℕ) :
    Cslib.Complexity.Path.arc n (inducedEdges s E) a b ↔
      ∃ (ha : a < n) (hb : b < n),
        s.getD a false = true ∧ s.getD b false = true ∧
          (Cslib.Complexity.Karp.edgeGraph n E).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  unfold Cslib.Complexity.Path.arc inducedEdges
  simp only [List.mem_flatMap, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
    Fin.ext_iff]
  constructor
  · rintro ⟨⟨e, he, hmem⟩, ha, hb⟩
    split_ifs at hmem with hboth
    · simp only [Bool.and_eq_true] at hboth
      obtain ⟨-, -, hne, -⟩ := hwf e he
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb, hboth.1, hboth.2, hne, Or.inl he⟩
      · exact ⟨ha, hb, hboth.2, hboth.1, hne.symm, Or.inr he⟩
    · simp at hmem
  · rintro ⟨ha, hb, hsa, hsb, -, he | he⟩
    · refine ⟨⟨(a, b), he, ?_⟩, ha, hb⟩
      simp only [hsa, hsb, Bool.and_self, ↓reduceIte, List.mem_cons, true_or]
    · refine ⟨⟨(b, a), he, ?_⟩, ha, hb⟩
      simp only [hsa, hsb, Bool.and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        or_true]

private theorem pathCheck_induced_iff {n : ℕ} {E : List (ℕ × ℕ)} {s : List Bool}
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)
    {a b : Fin n} (ha : s.getD a.val false = true) (hb : s.getD b.val false = true) :
    Cslib.Complexity.Path.pathCheck (Cslib.Complexity.Path.encodeP a.val b.val n
        (inducedEdges s E)) = true ↔
      ((Cslib.Complexity.Karp.edgeGraph n E).induce
        (↑(Finset.univ.filter fun v : Fin n => s.getD v.val false = true) : Set (Fin n))).Reachable
        ⟨a, by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact ha⟩
        ⟨b, by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hb⟩ := by
  set S : Finset (Fin n) := Finset.univ.filter fun v => s.getD v.val false = true
  rw [← Cslib.Complexity.Path.pathDec_eq_pathCheck]
  simp only [Cslib.Complexity.Path.pathDec, decide_eq_true_eq]
  have hiff : (∃ s' t' n' es',
      Cslib.Complexity.Path.encodeP s' t' n' es' =
        Cslib.Complexity.Path.encodeP a.val b.val n (inducedEdges s E) ∧
      s' < n' ∧ t' < n' ∧ Relation.ReflTransGen (Cslib.Complexity.Path.arc n' es') s' t') ↔
      Relation.ReflTransGen (Cslib.Complexity.Path.arc n (inducedEdges s E)) a.val b.val := by
    constructor
    · rintro ⟨s', t', n', es', heq, -, -, hrt⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Cslib.Complexity.Path.encodeP_inj heq
      exact hrt
    · intro hrt
      exact ⟨a.val, b.val, n, inducedEdges s E, rfl, a.isLt, b.isLt, hrt⟩
  rw [hiff]
  constructor
  · intro hrt
    have key : ∀ {x y : ℕ}, Relation.ReflTransGen (Cslib.Complexity.Path.arc n (inducedEdges s E))
        x y → ∀ (hx : x < n) (hy : y < n) (hsx : s.getD x false = true)
          (hsy : s.getD y false = true),
        ((Cslib.Complexity.Karp.edgeGraph n E).induce (↑S : Set (Fin n))).Reachable
          ⟨⟨x, hx⟩, by
            simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hsx⟩
          ⟨⟨y, hy⟩, by
            simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hsy⟩ := by
      intro x y h
      induction h with
      | refl =>
        intro hx hy hsx hsy
        exact SimpleGraph.Reachable.refl _
      | @tail z w _ hstep ih =>
        intro hx hw hsx hsw
        obtain ⟨hz, _, hsz, _, hadj⟩ := (arc_inducedEdges_iff hwf z w).mp hstep
        exact (ih hx hz hsx hsz).trans (SimpleGraph.Adj.reachable hadj)
    exact key hrt a.isLt b.isLt ha hb
  · rintro ⟨walk⟩
    have key : ∀ {u v : ↑(S : Set (Fin n))},
        ((Cslib.Complexity.Karp.edgeGraph n E).induce (↑S : Set (Fin n))).Walk u v →
        Relation.ReflTransGen (Cslib.Complexity.Path.arc n (inducedEdges s E))
          u.val.val v.val.val := by
      intro u v w
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | @cons x y z hadj _ ih =>
        have hx : s.getD x.val.val false = true := by
          have := x.property
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        have hy : s.getD y.val.val false = true := by
          have := y.property
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        exact Relation.ReflTransGen.head
          ((arc_inducedEdges_iff hwf x.val.val y.val.val).mpr
            ⟨x.val.isLt, y.val.isLt, hx, hy, hadj⟩) ih
    exact key walk

private theorem connOK_unaryEdges {n : ℕ} {E : List (ℕ × ℕ)} {s : List Bool}
    (hs : s.length = n) (hne : s.any id = true)
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    connOK s (unaryEdges E) = true ↔
      ((Cslib.Complexity.Karp.edgeGraph n E).induce
        (↑(Finset.univ.filter fun v : Fin n => s.getD v.val false = true) :
          Set (Fin n))).Connected := by
  set S : Finset (Fin n) := Finset.univ.filter fun v => s.getD v.val false = true
  obtain ⟨hrlt, hrs, hrrep⟩ := firstTrue_spec hne
  have hrn : (firstTrue s).length < n := hs ▸ hrlt
  have hge : toOnes s ++ (false :: inducedEdgeBits s (unaryEdges E)) =
      Cslib.Complexity.Karp.encodeE n (inducedEdges s E) := by
    rw [toOnes_eq, hs, inducedEdgeBits_unaryEdges, Cslib.Complexity.Karp.encodeE_eq]
  have hN : s.length ≤ (bitEncode (lay [firstTrue s,
      toOnes s ++ (false :: inducedEdgeBits s (unaryEdges E)), s, []] [])).length + 1 := by
    rw [length_bitEncode_bits, length_lay4]
    omega
  unfold connOK connIter
  rw [connStep_iterate (firstTrue s) _ s [] [] _ hN]
  obtain ⟨-, -, -, -, h4⟩ := lay4 (firstTrue s)
    (toOnes s ++ (false :: inducedEdgeBits s (unaryEdges E))) []
    (List.replicate s.length true ++ [])
    ([] ++ connFails (firstTrue s) (toOnes s ++ (false :: inducedEdgeBits s (unaryEdges E))) s [])
  have hcf := connFails_eq_nil (firstTrue s)
    (toOnes s ++ (false :: inducedEdgeBits s (unaryEdges E))) s 0
  simp only [List.replicate_zero] at hcf
  rw [h4, List.nil_append, List.isEmpty_iff, hcf, hge]
  let root : ↑(S : Set (Fin n)) :=
    ⟨⟨(firstTrue s).length, hrn⟩, by
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hrs⟩
  constructor
  · intro hall
    have : Nonempty ↑(S : Set (Fin n)) := ⟨root⟩
    refine ⟨fun u v => ?_⟩
    have hreach : ∀ x : ↑(S : Set (Fin n)),
        ((Cslib.Complexity.Karp.edgeGraph n E).induce (↑S : Set (Fin n))).Reachable root x := by
      intro x
      have hx : s.getD x.val.val false = true := by
        have := x.property
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      have hxl : x.val.val < s.length := hs ▸ x.val.isLt
      have hxb : s[x.val.val] = true := by rwa [List.getD_eq_getElem _ _ hxl] at hx
      have hp := hall x.val.val hxl hxb
      rw [Nat.zero_add, hrrep] at hp
      exact (pathCheck_induced_iff hwf hrs hx).mp hp
    exact (hreach u).symm.trans (hreach v)
  · intro hconn k hk hkb
    have hkn : k < n := hs ▸ hk
    have hks : s.getD k false = true := by rwa [List.getD_eq_getElem _ _ hk]
    rw [Nat.zero_add, hrrep]
    exact (pathCheck_induced_iff hwf hrs hks).mpr
      (hconn.preconnected root ⟨⟨k, hkn⟩, by
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hks⟩)

/-! ### Full verifier, soundness, completeness and membership in NP -/

private def checkT (raw : List Bool) : Bool :=
  let x := cut true false raw
  let w := cut false true raw
  let nR := cut true false x
  let r1 := cut false true x
  let ER := cut true false r1
  let kR := cut false true r1
  let c := cut true false w
  let w1 := cut false true w
  let s := cut true false w1
  let w2 := cut false true w1
  let slackR := cut true false w2
  let U := cut false true w2
  (undelimit x).isSome && (undelimit r1).isSome &&
    (undelimit w).isSome && (undelimit w1).isSome && (undelimit w2).isSome &&
    (undelimitBlocks U).isSome &&
    gcOK nR ER && posNatOK kR &&
    lenNatOK nR c && lenNatOK nR s && cardLeOK kR slackR s && s.any id &&
    matchOK ER U && splitOK c U && domOK s U && connOK s U

private theorem polyCheckT : IsPolyTime checkT := by
  have hx := polyCut true false
  have hw := polyCut false true
  have hnR := hx.comp (polyCut true false)
  have hr1 := hx.comp (polyCut false true)
  have hER := hr1.comp (polyCut true false)
  have hkR := hr1.comp (polyCut false true)
  have hc := hw.comp (polyCut true false)
  have hw1 := hw.comp (polyCut false true)
  have hs := hw1.comp (polyCut true false)
  have hw2 := hw1.comp (polyCut false true)
  have hslack := hw2.comp (polyCut true false)
  have hU := hw2.comp (polyCut false true)
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
    (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
      (hx.comp polyUndelimitIsSome)
      (hr1.comp polyUndelimitIsSome))
      (hw.comp polyUndelimitIsSome))
      (hw1.comp polyUndelimitIsSome))
      (hw2.comp polyUndelimitIsSome))
      (hU.comp polyUndelimitBlocksIsSome))
      (polyGcOK hnR hER))
      (polyPosNatOK hkR))
      (polyLenNatOK hnR hc))
      (polyLenNatOK hnR hs))
      (polyCardLeOK hkR hslack hs))
      (hs.comp polyAnyTrue))
      (polyMatchOK hER hU))
      (polySplitOK hc hU))
      (polyDomOK hs hU))
      (polyConnOK hs hU)

private theorem checkT_sound {x w : List Bool} (h : checkT (delimit x ++ w) = true) :
    splitConnectedDominatingSetDec x = true := by
  simp only [checkT, cut_fst, cut_snd, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hux, hur1⟩, huw⟩, huw1⟩, huw2⟩, huU⟩, hgc⟩, hpos⟩, hlc⟩, hls⟩, hcard⟩,
    hsany⟩, hmatch⟩, hsplit⟩, hdom⟩, hconn⟩ := h
  obtain ⟨⟨nR, r1⟩, hnR⟩ := Option.isSome_iff_exists.mp hux
  have hx : x = delimit nR ++ r1 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hnR
  subst hx
  simp only [cut_fst, cut_snd] at hur1 hgc hpos hlc hls hcard hmatch
  obtain ⟨⟨ER, kR⟩, hER⟩ := Option.isSome_iff_exists.mp hur1
  have hr1 : r1 = delimit ER ++ kR := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hER
  subst hr1
  simp only [cut_fst, cut_snd] at hgc hpos hcard hmatch
  obtain ⟨⟨c, w1⟩, hc⟩ := Option.isSome_iff_exists.mp huw
  have hw : w = delimit c ++ w1 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hc
  subst hw
  simp only [cut_fst, cut_snd] at huw1 huw2 huU hlc hls hcard hsany hmatch hsplit hdom hconn
  obtain ⟨⟨s, w2⟩, hs⟩ := Option.isSome_iff_exists.mp huw1
  have hw1 : w1 = delimit s ++ w2 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hs
  subst hw1
  simp only [cut_fst, cut_snd] at huw2 huU hls hcard hsany hmatch hsplit hdom hconn
  obtain ⟨⟨slackR, U⟩, hslack⟩ := Option.isSome_iff_exists.mp huw2
  have hw2 : w2 = delimit slackR ++ U := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hslack
  subst hw2
  simp only [cut_fst, cut_snd] at huU hcard hmatch hsplit hdom hconn
  obtain ⟨us, hus⟩ := Option.isSome_iff_exists.mp huU
  have hUeq : U = frames us := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hus
  obtain ⟨E, hEdec, hnd, hwf⟩ := (gcOK_iff nR ER).mp hgc
  obtain ⟨rbs, hER_eq, hE_eq⟩ := exists_raw_edges hEdec
  rw [hER_eq, hUeq, matchOK_frames, ← hE_eq] at hmatch
  have hU_unary : U = unaryEdges E := by rw [hUeq, hmatch]; rfl
  rw [lenNatOK_eq, decide_eq_true_eq] at hlc hls
  rw [posNatOK_eq, decide_eq_true_eq] at hpos
  rw [cardLeOK_eq, decide_eq_true_eq] at hcard
  rw [hU_unary] at hsplit hdom hconn
  obtain ⟨hcliq, hind⟩ := (splitOK_unaryEdges hlc hnd hwf).mp hsplit
  have hdom' := (domOK_unaryEdges hls hwf).mp hdom
  have hconn' := (connOK_unaryEdges hls hsany hwf).mp hconn
  unfold splitConnectedDominatingSetDec
  rw [decode_triple, hEdec]
  simp only [Option.map_some, decide_eq_true_eq]
  refine ⟨⟨⟨hnd, hwf⟩, ⟨↑(Finset.univ.filter fun v : Fin (decodeNat nR) =>
      c.getD v.val false = true), hcliq, hind⟩, hpos⟩,
    ⟨Finset.univ.filter fun v : Fin (decodeNat nR) => s.getD v.val false = true, ?_, hdom',
      hconn'⟩⟩
  rw [card_filter_getD hls]
  dsimp only
  omega

private theorem n_le_two_mul_edges {n K : ℕ} {E : List (ℕ × ℕ)}
    (hf : SplitConnectedDominatingSetFeasible (n, E, K)) :
    n ≤ 2 * E.length + 1 := by
  by_cases hn : n ≤ 1
  · omega
  · obtain ⟨S, -, hdom, hconn⟩ := hf
    have hdeg : ∀ v : Fin n, ∃ u : Fin n, (Cslib.Complexity.Karp.edgeGraph n E).Adj v u := by
      intro v
      by_cases hv : v ∈ S
      · by_cases hall : ∃ u ∈ S, u ≠ v
        · obtain ⟨u, hu, huv⟩ := hall
          obtain ⟨walk⟩ := hconn.preconnected ⟨v, hv⟩ ⟨u, hu⟩
          cases walk with
          | nil => exact absurd rfl huv.symm
          | cons hadj _ => exact ⟨_, hadj⟩
        · push Not at hall
          have hex : ∃ u : Fin n, u ≠ v := by
            by_cases h0 : v.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega⟩
          obtain ⟨u, huv⟩ := hex
          have hu : u ∉ S := fun huS => huv (hall u huS)
          rcases hdom u with huS | ⟨w, hwS, hadj⟩
          · exact absurd huS hu
          · have hwv : w = v := hall w hwS
            exact ⟨u, hwv ▸ hadj⟩
      · rcases hdom v with hvS | ⟨u, -, hadj⟩
        · exact absurd hvS hv
        · exact ⟨u, hadj.symm⟩
    let ends : List ℕ := E.flatMap fun e => [e.1, e.2]
    have hsub : Finset.range n ⊆ ends.toFinset := by
      intro k hk
      rw [Finset.mem_range] at hk
      obtain ⟨u, hadj⟩ := hdeg ⟨k, hk⟩
      rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      simp only [ends, List.mem_toFinset, List.mem_flatMap]
      rcases hadj.2 with he | he
      · exact ⟨(k, u.val), he, by simp⟩
      · exact ⟨(u.val, k), he, by simp⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hlen : ends.toFinset.card ≤ 2 * E.length := by
      refine (List.toFinset_card_le ends).trans ?_
      simp [ends, List.length_flatMap, Nat.mul_comm]
    omega

private theorem unaryEdges_length_le {n : ℕ} {E : List (ℕ × ℕ)}
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (unaryEdges E).length ≤ E.length * (6 * n + 1) := by
  induction E with
  | nil => simp [unaryEdges]
  | cons e es ih =>
    have he := hwf e List.mem_cons_self
    have hrest := ih fun e' he' => hwf e' (List.mem_cons_of_mem _ he')
    simp only [unaryEdges, List.map_cons, frames_cons, List.length_append, length_delimit,
      unaryEdge, List.length_replicate, List.length_cons, Nat.add_mul, Nat.one_mul] at hrest ⊢
    omega

private theorem checkT_complete {x : List Bool} (hx : splitConnectedDominatingSetDec x = true) :
    ∃ w : List Bool, w.length ≤ 25 * (x.length + 1) ^ 2 ∧ checkT (delimit x ++ w) = true := by
  classical
  unfold splitConnectedDominatingSetDec at hx
  cases hd : bitDecode (α := SplitConnectedDominatingSetInstance) x with
  | none => rw [hd] at hx; simp at hx
  | some i =>
    obtain ⟨n, E, K⟩ := i
    rw [hd] at hx
    simp only [decide_eq_true_eq] at hx
    obtain ⟨⟨⟨hnd, hwf⟩, ⟨C, hcliq, hind⟩, hKpos⟩, ⟨S, hScard, hdom, hconn⟩⟩ := hx
    dsimp only at hnd hwf hKpos hScard
    obtain ⟨nR, r1, rfl, hnR, hr1⟩ :=
      Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hd
    obtain ⟨ER, kR, rfl, hER, hkR⟩ :=
      Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr1
    have hn : decodeNat nR = n := Option.some.inj hnR
    have hK : decodeNat kR = K := Option.some.inj hkR
    obtain ⟨rbs, hER_eq, hE_eq⟩ := exists_raw_edges hER
    let c : List Bool := List.ofFn fun v : Fin n => decide (v ∈ C)
    let s : List Bool := List.ofFn fun v : Fin n => decide (v ∈ S)
    let slackR : List Bool := encodeNat (K - S.card)
    let U : List Bool := unaryEdges E
    have hc_len : c.length = n := by simp [c]
    have hs_len : s.length = n := by simp [s]
    have hc_getD : ∀ v : Fin n, c.getD v.val false = decide (v ∈ C) := by
      intro v
      simp [c, List.getD_eq_getElem?_getD]
    have hs_getD : ∀ v : Fin n, s.getD v.val false = decide (v ∈ S) := by
      intro v
      simp [s, List.getD_eq_getElem?_getD]
    have hC_eq : (Finset.univ.filter fun v : Fin n => c.getD v.val false = true) =
        Finset.univ.filter fun v : Fin n => v ∈ C := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hc_getD]
      simp
    have hC_coe : ((Finset.univ.filter fun v : Fin n => c.getD v.val false = true :
        Finset (Fin n)) : Set (Fin n)) = C := by
      rw [hC_eq]; ext v; simp
    have hS_eq : (Finset.univ.filter fun v : Fin n => s.getD v.val false = true) = S := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hs_getD]
      simp
    have hs_count : s.count true = S.card := by
      rw [← card_filter_getD hs_len, hS_eq]
    have hs_any : s.any id = true := by
      obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
      have hvS : v ∈ S := Finset.mem_coe.mp hv
      rw [List.any_eq_true]
      refine ⟨true, ?_, rfl⟩
      have hv_lt : v.val < s.length := by rw [hs_len]; exact v.isLt
      have hv' : s[v.val]'hv_lt = true := by
        simp only [s, List.getElem_ofFn, decide_eq_true_eq]
        exact hvS
      rw [← hv']
      exact List.getElem_mem hv_lt
    have hEm : E.length ≤ (delimit nR ++ (delimit ER ++ kR)).length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hd
    have hn_le : n ≤ 2 * E.length + 1 := n_le_two_mul_edges ⟨S, hScard, hdom, hconn⟩
    have hslack_le : slackR.length ≤ kR.length + 1 := by
      have h1 : (K - S.card).size ≤ K.size := Nat.size_le_size (Nat.sub_le _ _)
      have h2 : (encodeNat K).length = (normalizeNat kR).length := by
        rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hK]
      have h3 := Cslib.Complexity.FramedCNF.length_normalizeNat_le kR
      simp only [slackR, BinaryNatEncoding.length_encodeNat] at h2 ⊢
      omega
    have hkR_le : kR.length ≤ (delimit nR ++ (delimit ER ++ kR)).length := by
      simp only [List.length_append]
      omega
    have hU_le : U.length ≤ E.length * (6 * n + 1) :=
      unaryEdges_length_le fun e he => ⟨(hwf e he).1, (hwf e he).2.1⟩
    refine ⟨delimit c ++ (delimit s ++ (delimit slackR ++ U)), ?_, ?_⟩
    · set L := (delimit nR ++ (delimit ER ++ kR)).length
      simp only [List.length_append, length_delimit, hc_len, hs_len]
      nlinarith
    · simp only [checkT, cut_fst, cut_snd, Bool.and_eq_true, undelimit_delimit, Option.isSome_some,
        true_and]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [show U = frames (E.map unaryEdge) from rfl, frames, undelimitBlocks_flatten_delimit]
        rfl
      · rw [gcOK_iff, hn]
        exact ⟨E, hER, hnd, hwf⟩
      · rw [posNatOK_eq, hK, decide_eq_true_eq]
        exact hKpos
      · rw [lenNatOK_eq, hn, hc_len, decide_eq_true_eq]
      · rw [lenNatOK_eq, hn, hs_len, decide_eq_true_eq]
      · rw [cardLeOK_eq, hK, hs_count, decide_eq_true_eq]
        simp only [slackR, Computability.decode_encodeNat]
        omega
      · exact hs_any
      · rw [hER_eq, show U = frames (E.map unaryEdge) from rfl, matchOK_frames, hE_eq]
      · subst hn
        rw [splitOK_unaryEdges hc_len hnd hwf, hC_coe]
        exact ⟨hcliq, hind⟩
      · subst hn
        rw [domOK_unaryEdges hs_len hwf, hS_eq]
        exact hdom
      · subst hn
        rw [connOK_unaryEdges hs_len hs_any hwf, hS_eq]
        exact hconn

private theorem polyVerifier :
    IsPolyTime (checkT ∘ fun q : List Bool × List Bool => delimit q.1 ++ q.2) :=
  polyToRaw.comp polyCheckT

/-- **CONNECTED DOMINATING SET ON SPLIT GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem splitConnectedDominatingSet_mem_NP :
    splitConnectedDominatingSetDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 25 * (Polynomial.X + 1) ^ 2,
    checkT ∘ fun q : List Bool × List Bool => delimit q.1 ++ q.2, polyVerifier,
    fun x => ⟨fun hx => ?_, fun ⟨w, _, hw⟩ => checkT_sound hw⟩⟩
  obtain ⟨w, hlen, hw⟩ := checkT_complete hx
  exact ⟨w, by simpa using hlen, hw⟩

end MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet
