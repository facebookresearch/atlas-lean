/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Optimal single flat approximation at fixed support size

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.1.2, Definition 6.9 and Lemma 6.10, p. 173. Vadhan decomposes a
capped source into a mixture of flat sources. The nearest individual flat source and the exact
equality conditions are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.NearestFlatSupportThreshold
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Distance to one flat source.** On the selected finite support, give each member
mass $1/k$, and give all other atoms zero. The half sum of absolute differences is a
probability distance when the support size is exactly the positive integer $k$ and the
input weights form a law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.1.2, Definition 6.9 and Lemma 6.10, p. 173. Vadhan defines
flat sources and statistical distance. This loss compares one chosen flat law, not a mixture,
with a given law. -/
noncomputable def loss (p : I → ℝ) (k : ℕ) (T : Finset I) :=
  (∑ i, |p i-(if i ∈ T then 1/(k:ℝ) else 0)|)/2

omit [Fintype I] [DecidableEq I] in
private theorem top (w : I → ℝ) (T : Finset I) :
    (∀ U : Finset I,U.card=T.card → (∑ i ∈ U,w i) ≤ ∑ i ∈ T,w i) ↔
      ∀ i ∈ T, ∀ j ∉ T, w j ≤ w i := by
  classical
  constructor
  · intro h i hi j hj
    let U := insert j (T.erase i); have no : j ∉ T.erase i := fun m ↦ hj (mem_of_mem_erase m)
    have size : U.card=T.card := by
      dsimp [U]; rw [card_insert_of_notMem no,card_erase_of_mem hi]
      have := card_pos.mpr ⟨_,hi⟩; omega
    have v := h U size; dsimp [U] at v; rw [sum_insert no] at v; linarith [sum_erase_add T w hi]
  · intro h U eq; let A := U \ T; let B := T \ U
    have size : A.card=B.card := card_sdiff_comm eq
    have comp : (∑ i ∈ A,w i) ≤ ∑ i ∈ B,w i := by
      by_cases n : B.Nonempty
      · obtain ⟨i,hi,lo⟩ := B.exists_min_image w n
        have l := sum_le_sum (s := A) fun j hj ↦ h i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).2
        have u := sum_le_sum (s := B) fun j hj ↦ lo j hj
        simp only [sum_const,nsmul_eq_mul,size] at l u; exact l.trans u
      · have b := not_nonempty_iff_eq_empty.mp n
        have a : A=∅ := card_eq_zero.mp (by rw [size,b,card_empty])
        simp [a,b]
    have l := sum_sdiff (f := w) (inter_subset_left : U ∩ T ⊆ U)
    have r := sum_sdiff (f := w) (inter_subset_right : U ∩ T ⊆ T)
    simp only [sdiff_inter_self_left,sdiff_inter_self_right] at l r; dsimp [A,B] at comp; linarith

/-- **Clipped atom weights characterize all nearest flat laws.** On a finite alphabet
with nonnegative unit-sum atom masses, fix a nonempty support of size $k$. Its distance to
the input law is one minus its sum of atom masses clipped at $1/k$. It is a closest support
of this size iff no excluded clipped mass exceeds any included clipped mass. In particular
a heaviest $k$-subset in the original order works, but an omitted heavier atom can tie an
included lighter one if both have reached the clipping level.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.1.2, Definition 6.9 and Lemma 6.10, p. 173. Lemma 6.10
concerns convex mixtures of flat sources. The single-support optimization and its saturation ties
are derived here. -/
theorem nearest (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (unit : ∑ i, p i = 1)
    (T : Finset I) (k : ℕ) (pos : 0 < k) (size : T.card = k) :
    let w := fun i ↦ min (p i) (1/(k:ℝ))
    loss p k T=1-∑ i ∈ T,w i ∧
      ((∀ U : Finset I,U.card=k → loss p k T ≤ loss p k U) ↔ ∀ i ∈ T, ∀ j ∉ T,w j ≤ w i) ∧
      ((∀ i ∈ T, ∀ j ∉ T,p j ≤ p i) → ∀ U : Finset I,U.card=k → loss p k T ≤ loss p k U) := by
  intro w
  have realPos : 0 < (k:ℝ) := by exact_mod_cast pos
  have exactLoss U (h : U.card=k) : loss p k U=1-∑ i ∈ U,w i := by
    let u := fun i ↦ if i ∈ U then (1:ℝ)/k else 0
    have total : (∑ i,u i)=1 := by simp [u,h,realPos.ne']
    have ex i : |p i-u i| = p i+u i-2*(if i ∈ U then w i else 0) := by
      by_cases m : i ∈ U
      · dsimp only [u,w]; rw [ite_eq_left m,ite_eq_left m]
        rcases le_total (p i) (1/(k:ℝ)) with l|l
        · rw [min_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]; ring
        · rw [min_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]; ring
      · simp [u,m,abs_of_nonneg (nn i)]
    unfold loss; change (∑ i, |p i-u i|)/2 = _
    simp_rw [ex,sum_sub_distrib,sum_add_distrib,← mul_sum,unit,total,← sum_filter]
    simp; ring
  have cert : (∀ U : Finset I,U.card=k → loss p k T ≤ loss p k U) ↔
      ∀ i ∈ T, ∀ j ∉ T,w j ≤ w i := by
    rw [← top]; constructor <;> intro h U hu
    · have m := h U (hu.trans size); rw [exactLoss T size,exactLoss U (hu.trans size)] at m
      linarith
    · rw [exactLoss T size,exactLoss U hu]; have m := h U (hu.trans size.symm); linarith
  exact ⟨exactLoss T size,cert,fun h ↦ cert.mpr (fun i hi j hj ↦ min_le_min (h i hi j hj) le_rfl)⟩

end MathlibExt.Probability.NearestFlatSupportThreshold
