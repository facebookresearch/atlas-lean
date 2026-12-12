/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Robust binary landmark-distance measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming distance and unique decoding, pp. 132–134. Vadhan defines Hamming distance and
relates decoding ambiguity to intersecting balls. The candidate-difference audit for a
distance-report code is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.LandmarkDistanceReportSeparation
open Finset
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- **Binary landmark measurement.** Identify a word with its set of ones. The
reported distance is the number of coordinates with different membership in the word
and the landmark.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming distance and unique decoding, pp. 132–134. Vadhan defines coordinate Hamming
distance. The observed symbol in this report protocol is the entire distance to a landmark. -/
def readout (X P : Finset I) := #{i | ¬(i ∈ X ↔ i ∈ P)}

/-- **Audit by disjoint signed changes.** A fixed family of landmarks produces a
vector of distances. For a pair of words, remove all coordinates where both words have a
one. For each remaining side sum $+1$ outside the landmark and $-1$ inside. The reports
differ precisely where these sums differ. Unique recovery after at most $e$ arbitrary
report replacements is equivalent to more than $2e$ such separating landmarks for every
disjoint pair of changes with nonempty union. Landmarks may repeat and are counted by
index. The replacement budget is on reports, not on coordinates of the input word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming distance and unique decoding, pp. 132–134. Vadhan characterizes uniqueness under
substitutions using distance. The disjoint-change audit for the landmark report alphabet is
proved here. -/
theorem audit (P : J → Finset I) (e : ℕ) :
    let val := fun (A : Finset I) j ↦ ∑ i ∈ A,if i ∈ P j then (-1:ℤ) else 1
    let compatible := fun (X : Finset I) (r : J → ℕ) ↦ #{j | readout X (P j)≠r j}≤e
    (∀ X Y j,(readout X (P j):ℤ)-readout Y (P j)=val (X \ Y) j-val (Y \ X) j) ∧
      ((∀ X Y r,compatible X r → compatible Y r → X=Y) ↔
        ∀ A B : Finset I,Disjoint A B → A≠B → 2*e<#{j | val A j≠val B j}) := by
  classical
  intro val compatible
  have diag (X Y : Finset I) j :
      (readout X (P j):ℤ)-readout Y (P j)=val (X \ Y) j-val (Y \ X) j := by
    dsimp only [readout,val]; simp_rw [card_filter,Nat.cast_sum];
    have filt (U : Finset I) : (∑ i ∈ U,if i ∈ P j then (-1:ℤ) else 1)=
        ∑ i : I,if i ∈ U then (if i ∈ P j then (-1:ℤ) else 1) else 0 := by
      rw [← sum_filter]; simp
    rw [filt,filt,← sum_sub_distrib,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    by_cases a : i ∈ X <;> by_cases b : i ∈ Y <;> by_cases c : i ∈ P j <;> simp [a,b,c]
  have coord (X Y : Finset I) j :
      readout X (P j)≠readout Y (P j) ↔ val (X \ Y) j≠val (Y \ X) j := by
    have h := diag X Y j; omega
  have overlap X Y : (∃ r,compatible X r ∧ compatible Y r) ↔
      #{j | readout X (P j)≠readout Y (P j)}≤2*e := by
    let D := univ.filter (fun j ↦ readout X (P j)≠readout Y (P j))
    constructor
    · rintro ⟨r,l,h⟩; let A := univ.filter (fun j ↦ readout X (P j)≠r j)
      let B := univ.filter (fun j ↦ readout Y (P j)≠r j)
      have sub : D ⊆ A ∪ B := by
        intro j hj; by_cases t : readout X (P j)=r j
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun z ↦
            (mem_filter.mp hj).2 (t.trans z.symm)⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩)
      have bd := (card_le_card sub).trans (card_union_le ..)
      change A.card≤e at l; change B.card≤e at h; change D.card≤2*e; omega
    · intro small; change D.card≤2*e at small
      obtain ⟨A,hA,sz⟩ := exists_subset_card_eq (s := D) (min_le_left D.card e)
      let r := fun j ↦ if j ∈ A then readout Y (P j) else readout X (P j)
      have left : univ.filter (fun j ↦ readout X (P j)≠r j) ⊆ A := by
        intro j hj; by_contra h; exact (mem_filter.mp hj).2 (by simp [r,h])
      have right : univ.filter (fun j ↦ readout Y (P j)≠r j) ⊆ D \ A := by
        intro j hj; have ha : j ∉ A := fun h ↦ (mem_filter.mp hj).2 (by simp [r,h])
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun h ↦
          (mem_filter.mp hj).2 (by simp [r,ha,h])⟩,ha⟩
      refine ⟨r,(card_le_card left).trans (sz.trans_le (min_le_right ..)),
        (card_le_card right).trans ?_⟩
      rw [card_sdiff_of_subset hA,sz]; omega
  refine ⟨diag,⟨?_,?_⟩⟩
  · intro inj A B dis ne; by_contra! sm
    have count : #{j | readout A (P j)≠readout B (P j)}≤2*e := by
      simp_rw [coord A B,sdiff_eq_left.mpr dis,sdiff_eq_left.mpr dis.symm]; exact sm
    obtain ⟨r,l,h⟩ := (overlap A B).mpr count; exact ne (inj A B r l h)
  · intro test X Y r l h; by_contra ne
    have ab : X \ Y≠Y \ X := by
      intro eq; apply ne; ext i; have e := Finset.ext_iff.mp eq i
      simp only [mem_sdiff] at e; tauto
    have hi := test (X \ Y) (Y \ X) (disjoint_left.mpr fun i a b ↦
       (mem_sdiff.mp b).2 (mem_sdiff.mp a).1) ab
    have lo := (overlap X Y).mp ⟨r,l,h⟩; simp_rw [coord] at lo; omega

end MathlibExt.InformationTheory.LandmarkDistanceReportSeparation
