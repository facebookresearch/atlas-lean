/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeafDegree
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackIndexedUnaryCopy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackSameIndexedLabel

/-!
# Validate the leaf and label at a bounded target vertex

Confirm the target has original degree one. Compare the original labels of
that vertex and the source vertex using physical lookups and the exact raw
natural decoder. The result on success preserves the canonical target index
for emission into the leaf-target list.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Combined endpoints and the canonical target word, then degree-test scratch.
def targetLeafDegreeSlots : Fin 7 ↪ Fin 14 := ⟨![0, 1, 7, 8, 9, 10, 11], by decide⟩

-- Install a temporary unary target at slot 2 with physical fuel at slot 3.
def targetLeafUnarySlots : Fin 7 ↪ Fin 14 := ⟨![1, 2, 3, 7, 8, 9, 10], by decide⟩

-- Labels, source and target positions, and shared scratch.
def targetLeafLabelSlots : Fin 11 ↪ Fin 14 :=
  ⟨![4, 5, 6, 2, 7, 8, 9, 10, 11, 12, 13], by decide⟩

/-- **Check that an existing target vertex is an original leaf with the source label.**
The successful result restores every input and all scratch.

Source: derived here. -/
noncomputable def stackTargetLeaf (k : Fin 14 ↪ K) : Program K Unit :=
  bind (stackFramedOnce (targetLeafDegreeSlots.trans k)) fun isLeaf =>
    bind (indexedUnaryCopy (targetLeafUnarySlots.trans k)) fun _ =>
      bind (stackSameIndexedLabel (targetLeafLabelSlots.trans k)) fun same =>
        if isLeaf && same then clear (k 2) else fail

-- The exact charged cost of reaching a validated leaf target.
def targetLeafCost (ends key n left right u v : ℕ) : ℕ :=
  stackFramedOnceCost ends key + (((n + 1) * (3 * key + 2 * n + 8) + 3 * n + key + 4) +
    ((indexedLabelReadCost left u + (indexedLabelReadCost right v +
      (5 * (left + right) + 13 + (left + 1 + (right + 1 + 1))))) + (v + 1)))

/-- **Actual polynomial-time validation of the decoded target and both original labels.**
The input target index is in range; a non-leaf or label mismatch takes the failure exit.

Source: derived here. -/
theorem stackTargetLeaf_run (k : Fin 14 ↪ K) (S : Store K) (t s : TreeCode)
    (hs : SimpleEdgeList s) (u : Fin t.1.length) (v : Fin s.1.length)
    (h0 : S (k 0) = bitEncode (s.2.map Prod.fst ++ s.2.map Prod.snd))
    (h1 : S (k 1) = encodeNat v.val) (h2 : S (k 2) = []) (h3 : (S (k 3)).length = s.1.length)
    (h4 : bitDecode (α := List ℕ) (S (k 4)) = some t.1) (h5 : (S (k 5)).length = u.val)
    (h6 : bitDecode (α := List ℕ) (S (k 6)) = some s.1)
    (he : ∀ i : Fin 14, 7 ≤ i.val → S (k i) = []) :
    Works (stackTargetLeaf k) (targetLeafCost (S (k 0)).length (S (k 1)).length s.1.length
      (S (k 4)).length (S (k 6)).length u.val v.val) S
      (if (graph s).degree v = 1 ∧ t.1.get u = s.1.get v then some ((), S) else none) := by
  let kd := targetLeafDegreeSlots.trans k
  let ki := targetLeafUnarySlots.trans k
  let kl := targetLeafLabelSlots.trans k
  let P := stackFramedOnce kd
  let Q := indexedUnaryCopy ki
  let R := stackSameIndexedLabel kl
  let n := s.1.length
  let N := (S (k 1)).length
  let L := (S (k 4)).length
  let M := (S (k 6)).length
  let T := update S (k 2) (List.replicate v.val true)
  let D := decide ((graph s).degree v = 1)
  let A := decide (t.1.get u = s.1.get v)
  have hds : ∀ i : Fin 7, 2 ≤ i.val → 7 ≤ (targetLeafDegreeSlots i).val := by decide
  have hP := stackLeafDegree_run kd S s hs v h0 h1 (fun i hi => he _ (hds i hi))
  have hq := indexedUnaryCopy_run ki S v.val h1 (he 7 (by decide)) (he 8 (by decide))
    (he 9 (by decide)) (he 10 (by decide))
  change Works Q (((S (k 3)).length + 1) * (3 * N + 2 * (S (k 3)).length + 8) +
    3 * (S (k 3)).length + N + 4) S
    (if v.val ≤ (S (k 3)).length then
      some ((), update S (k 2) (List.replicate v.val true ++ S (k 2))) else none) at hq
  rw [h3, ite_eq_left v.isLt.le, h2, List.append_nil] at hq
  have hT {i : Fin 14} (hi : i ≠ 2) : T (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hT4 : T (k 4) = S (k 4) := hT (by decide)
  have hT5 : T (k 5) = S (k 5) := hT (by decide)
  have hT6 : T (k 6) = S (k 6) := hT (by decide)
  have hT2 : T (k 2) = List.replicate v.val true := update_self _ _ _
  have hLen : (T (k 2)).length = v.val := by rw [hT2, List.length_replicate]
  have hLabelLeft : t.1[u.val]? = some (t.1.get u) := by
    simp only [List.getElem?_eq_getElem u.isLt, List.get_eq_getElem]
  have hLabelRight : s.1[v.val]? = some (s.1.get v) := by
    simp only [List.getElem?_eq_getElem v.isLt, List.get_eq_getElem]
  have hls : ∀ i : Fin 11, 4 ≤ i.val →
      7 ≤ (targetLeafLabelSlots i).val ∧ targetLeafLabelSlots i ≠ 2 := by decide
  have hr := stackSameIndexedLabel_run kl T t.1 s.1 u.val v.val (t.1.get u) (s.1.get v)
    (by rwa [show T (kl 0) = S (k 4) from hT4])
    ((congrArg List.length hT5).trans h5) (by rwa [show T (kl 2) = S (k 6) from hT6]) hLen
    hLabelLeft hLabelRight (fun i hi => (hT (hls i hi).2).trans (he _ (hls i hi).1))
  change Works R (indexedLabelReadCost (T (k 4)).length u.val +
    (indexedLabelReadCost (T (k 6)).length v.val +
      (5 * ((T (k 4)).length + (T (k 6)).length) + 13 +
        ((T (k 4)).length + 1 + ((T (k 6)).length + 1 + 1))))) T (some (A, T)) at hr
  rw [hT4, hT6] at hr
  let finish (d a : Bool) : Program K Unit := if d && a then clear (k 2) else fail
  let withLabel (d : Bool) := bind R (finish d)
  let withUnary (d : Bool) := bind Q fun _ => withLabel d
  have hKeep : update T (k 2) [] = S := by
    unfold T
    rw [update_idem, ← h2, update_eq_self]
  have hClear := clear_run (k 2) T
  rw [hLen, hKeep] at hClear
  have hFinish : Works (finish D A) (v.val + 1) T
      (if (graph s).degree v = 1 ∧ t.1.get u = s.1.get v then some ((), S) else none) := by
    have heq : (D && A) = true ↔ (graph s).degree v = 1 ∧ t.1.get u = s.1.get v := by
      simp only [D, A, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : (graph s).degree v = 1 ∧ t.1.get u = s.1.get v
    · simpa only [finish, ite_eq_left (heq.mpr h), ite_eq_left h] using hClear
    · have h' : ¬ (D && A) = true := fun H => h (heq.mp H)
      simpa only [finish, ite_eq_right h', ite_eq_right h] using
        (fail_run (α := Unit) T).mono (show 1 ≤ v.val + 1 by omega)
  exact bind_some (q := withUnary) hP
    (bind_some (q := fun _ : Unit => withLabel D) hq (bind_some (q := finish D) hr hFinish))

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
