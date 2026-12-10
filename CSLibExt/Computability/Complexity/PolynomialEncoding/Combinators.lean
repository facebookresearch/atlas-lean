/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor

/-!
# Combinators for polynomial-time maps on bit strings

Equations for the canonical bitstring encodings of pairs, lists and bits, and closure lemmas
for `MetaMathlibExt.ComplexityTheory.IsPolyTime` built from the stream scans of
`CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan` and the raw-encoding transfer
lemmas of `CSLibExt.Complexity.KeyTheorems.PHCollapse`:

* `isPolyTime_pair`: pairing two polynomial-time maps on bit strings;
* `isPolyTime_prod_fst`, `isPolyTime_prod_snd`: projections of encoded pairs;
* `isPolyTime_headD`, `isPolyTime_not`, `isPolyTime_length_le`: bit tests;
* `isPolyTime_replicate_length`: the unary length of a list of bit strings;
* `isPolyTime_take_replicate`: truncation to a length given in unary;
* `isPolyTime_ite_nil`: a map guarded by a test, with the empty bit string as default;
* `IsPolyTime.map_fst_any`: a map on the first component of a pair with any second component.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open StreamScan

/-! ### Canonical encodings -/

theorem encode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

theorem encode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

theorem encode_nil {α : Type} [BitstringEncoding α] : bitEncode ([] : List α) = [] := rfl

theorem encode_bool (b : Bool) : bitEncode b = [b] := rfl

theorem encode_bits_cons (b : Bool) (x : List Bool) :
    bitEncode (b :: x) = true :: b :: false :: bitEncode x := rfl

theorem encode_append_singleton {α : Type} [BitstringEncoding α] (l : List α) (a : α) :
    bitEncode (l ++ [a]) = bitEncode l ++ delimit (bitEncode a) := by
  induction l with
  | nil => simp [encode_cons, encode_nil]
  | cons b l ih => rw [List.cons_append, encode_cons, encode_cons, ih, List.append_assoc]

theorem length_encode_bits (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [encode_bits_cons]
    simp only [List.length_cons, ih]
    omega

theorem length_le_encode_list {α : Type} [BitstringEncoding α] (l : List α) :
    l.length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encode_cons, List.length_append, length_delimit, List.length_cons]
    omega

theorem head?_getD_encode_bits (x : List Bool) :
    (bitEncode x).head?.getD false = !x.isEmpty := by
  cases x <;> rfl

theorem isEmpty_delimit (p : List Bool) : (delimit p).isEmpty = false := by
  cases p <;> rfl

theorem encode_replicate_false (n : ℕ) :
    bitEncode (List.replicate n false) = (List.replicate n [true, false, false]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encode_bits_cons, ih]

/-- Dropping the first frame of the encoding of a bit list encodes its tail. -/
theorem field_tail (x : List Bool) : field false true (bitEncode x) = bitEncode x.tail := by
  cases x with
  | nil => simp [encode_nil]
  | cons b x =>
    rw [encode_cons, field_delimit]
    simp

/-! ### Closure lemmas -/

/-- Two polynomial-time maps on bit strings give a polynomial-time map into pairs. -/
theorem isPolyTime_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : List Bool → α} {g : List Bool → β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => (f s, g s)) := by
  apply polyDecode
  change IsPolyTime (fun s => delimit (bitEncode (f s)) ++ bitEncode (g s))
  exact polyAppend ((hf.comp polyEncode).comp polyDelimit) (hg.comp polyEncode)

theorem isPolyTime_prod_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) :=
  polyEncoded (polyField true false) (fun p => by
    rcases p with ⟨a, b⟩
    simp [encode_prod, field_delimit])

theorem isPolyTime_prod_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) :=
  polyEncoded (polyField false true) (fun p => by
    rcases p with ⟨a, b⟩
    simp [encode_prod, field_delimit])

theorem isPolyTime_headD : IsPolyTime (fun s : List Bool => s.headD false) :=
  isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)

theorem isPolyTime_not {p : List Bool → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun s => !p s) :=
  IsPolyTime.combine (fun a _ => !a) hp hp

theorem isPolyTime_length_le {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => decide ((a s).length ≤ (b s).length)) :=
  (isPolyTime_pair hb ha).comp polyLengthLe

theorem isPolyTime_unframeBits : IsPolyTime unframeBits := polyBlocks _ _ _

/-- The unary length $t \mapsto 0^{|t|}$ of a list of bit strings is polynomial-time. -/
theorem isPolyTime_replicate_length :
    IsPolyTime (fun t : List (List Bool) => List.replicate t.length false) := by
  have hm : IsPolyTime (marks [true, false, false]) := polyBlocks _ _ _
  refine polyEncoded hm (fun t => ?_)
  have ht : bitEncode t = ((t.map bitEncode).map delimit).flatten := rfl
  rw [ht, marks_frames, encode_replicate_false, List.length_map]

theorem zipWith_xor_replicate_false (l : List Bool) (n : ℕ) :
    List.zipWith xor l (List.replicate n false) = l.take n := by
  induction l generalizing n with
  | nil => simp
  | cons b l ih =>
    cases n with
    | zero => simp
    | succ n => simp [List.replicate_succ, ih]

/-- Truncating a bit string to a length given in unary is polynomial-time. -/
theorem isPolyTime_take_replicate {c : List Bool → List Bool} {n : List Bool → ℕ}
    (hc : IsPolyTime c) (hn : IsPolyTime (fun s => List.replicate (n s) false)) :
    IsPolyTime (fun s => (c s).take (n s)) := by
  have h := (isPolyTime_pair hc hn).comp
    Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor
  simpa only [Function.comp_def, zipWith_xor_replicate_false] using h

/-- **One step of a gate.** The first bit $b$ is read into the state; afterwards every bit is
copied if $b$ is true and dropped otherwise. -/
def scanGateStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some true, b => (some true, [b])
  | some false, _ => (some false, [])

/-- **Gate.** `scanGate (b :: w)` is $w$ if $b$ is true and empty otherwise; it is the scan by
`scanGateStep` from the state `none`. -/
def scanGate : List Bool → List Bool := scan scanGateStep (fun _ => []) none

theorem scanGate_cons (b : Bool) (w : List Bool) :
    scanGate (b :: w) = if b then w else [] := by
  have hT : ∀ w, scan scanGateStep (fun _ => []) (some true) w = w := by
    intro w
    induction w with
    | nil => rfl
    | cons c w ih => simp [scan, scanGateStep, ih]
  have hF : ∀ w, scan scanGateStep (fun _ => []) (some false) w = [] := by
    intro w
    induction w with
    | nil => rfl
    | cons c w ih => simp [scan, scanGateStep, ih]
  cases b <;> simp [scanGate, scan, scanGateStep, hT, hF]

/-- A polynomial-time map guarded by a polynomial-time test, with the empty bit string as the
default value, is polynomial-time. -/
theorem isPolyTime_ite_nil {p : List Bool → Bool} {g : List Bool → List Bool}
    (hp : IsPolyTime p) (hg : IsPolyTime g) :
    IsPolyTime (fun s => if p s then g s else []) := by
  have hG : IsPolyTime scanGate := polyScan _ _ _
  have h := (polyAppend (hp.comp isPolyTime_singleton) hg).comp hG
  simpa only [Function.comp_def, List.singleton_append, scanGate_cons] using h

end Cslib.Complexity.PolynomialEncoding

namespace MetaMathlibExt.ComplexityTheory

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

/-- **Mapping the first component, for any second component.** If $f$ is polynomial-time on bit
strings, then $(x, b) \mapsto (f(x), b)$ is polynomial-time for every encoded type of second
components. -/
theorem IsPolyTime.map_fst_any {β : Type} [BitstringEncoding β] {f : List Bool → List Bool}
    (hf : IsPolyTime f) : IsPolyTime (fun p : List Bool × β => (f p.1, p.2)) := by
  refine polyEncoded (f := fun s =>
      delimit (bitEncode (f (unframeBits (field true false s)))) ++ field false true s)
    (polyAppend (((((polyField true false).comp isPolyTime_unframeBits).comp hf).comp
      (polyEncode (α := List Bool))).comp polyDelimit) (polyField false true)) (fun p => ?_)
  rcases p with ⟨x, b⟩
  simp [encode_prod, field_delimit, unframeBits_encode]

end MetaMathlibExt.ComplexityTheory
