/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Source identification from near-unanimous panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23; §6.1.2, finite sources, pp. 171–173. Vadhan uses
independent repetitions and finite source masses. This one-dissenter protocol and its
identifiability theorem are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneDissenterLabelIdentification
open Finset
variable {I : Type*} [Fintype I]

/-- **Raw almost-unanimous label mass.** In a panel of $k+3$ independent draws,
report a letter when exactly $k+2$ draws equal it. The remaining draw may occur anywhere
and must differ. This report is unique since the panel has at least three members.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23; §6.1.2, finite sources, pp. 171–173. Vadhan discusses
independent decisions and finite source masses. This near-unanimity readout is defined here. -/
def mass (k : ℕ) (z : ℝ) := ((k:ℝ)+3)*z^(k+2)*(1-z)

/-- **Almost-unanimous positive reports identify every non-point law.** Compare
all raw announced label probabilities at one known panel size of at least three. Equal
reports force identical normalized source laws except for two point sources, which always
reject. Although a single label has a nonmonotone response, any two distinct positive
solutions of its scalar equation have combined mass greater than one. Zero-mass letters
are allowed, and the rejection mass need not be observed separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23; §6.1.2, finite sources, pp. 171–173. Vadhan considers
independent repetitions and finite sources. The exact source ambiguity of the one-dissenter test
is proved here. -/
theorem classify (k : ℕ) (p q : I → ℝ) (pp : ∀ i, 0 ≤ p i) (pq : ∀ i, 0 ≤ q i)
    (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) :
    ((∀ i,mass k (p i)=mass k (q i)) ↔ p=q ∨ ((∃ i,p i=1) ∧ ∃ i,q i=1)) ∧
      ∀ x y : ℝ,0 < x → x < y → x+y ≤ 1 → mass k x < mass k y := by
  classical
  have strict x y (px : 0 < x) (lt : x < y) (le : x+y ≤ 1) : mass k x < mass k y := by
    have a := pow_lt_pow_left₀ lt px.le (Nat.succ_ne_zero k)
    have b : x*(1-x) ≤ y*(1-y) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr le)]
    have pos : 0 < x*(1-x) := mul_pos px (by linarith)
    have z := mul_lt_mul_of_pos_right a pos
    have z' := mul_le_mul_of_nonneg_left b (pow_nonneg (px.le.trans lt.le) (k+1))
    unfold mass; simp only [mul_assoc]; apply mul_lt_mul_of_pos_left _ (by positivity)
    simp only [pow_succ] at z z' ⊢; nlinarith only [z,z']
  have coord (r : I → ℝ) (nr : ∀ i,0 ≤ r i) (s : (∑ i,r i)=1) i : r i ≤ 1 :=
    (single_le_sum (s := univ) (fun j _ ↦ nr j) (mem_univ i)).trans_eq s
  have pointZero (r : I → ℝ) (nr : ∀ i,0 ≤ r i) (s : (∑ i,r i)=1)
      (h : ∃ i,r i=1) j : mass k (r j)=0 := by
    obtain ⟨i,hi⟩ := h; by_cases e : i=j; · rw [← e,hi]; simp [mass]
    have le := sum_le_sum_of_subset_of_nonneg (f := r) (subset_univ ({i,j} : Finset I))
      (fun z _ _ ↦ nr z)
    rw [sum_pair e,hi,s] at le
    have zero : r j=0 := le_antisymm (by linarith) (nr j); simp [mass,zero]
  have nz x (px : 0 < x) (small : x < 1) : 0 < mass k x := by
    dsimp [mass]; exact mul_pos (by positivity) (sub_pos.mpr small)
  have fromZero (r : I → ℝ) (nr : ∀ i,0 ≤ r i) (s : (∑ i,r i)=1)
      (zero : ∀ j,mass k (r j)=0) : ∃ i,r i=1 := by
    by_contra! nope; have all i : r i=0 := by
      by_contra ne; have p0 := lt_of_le_of_ne (nr i) (Ne.symm ne)
      exact (nz _ p0 ((coord _ nr s i).lt_of_ne (nope i))).ne' (zero i)
    simp [all] at s
  refine ⟨⟨?_,?_⟩,strict⟩
  · intro obs; by_cases pure : ∃ i,p i=1
    · exact Or.inr ⟨pure,fromZero _ pq sq (fun i ↦ (obs i).symm.trans (pointZero _ pp sp pure i))⟩
    · left; by_contra ne; obtain ⟨a,ab⟩ : ∃ i,p i < q i := by
        by_contra! le
        have eq := (sum_eq_sum_iff_of_le (s := univ) (fun i _ ↦ le i)).mp (sq.trans sp.symm)
        exact ne (funext (fun i ↦ (eq i (mem_univ i)).symm))
      obtain ⟨b,ba⟩ : ∃ i,q i < p i := by
        by_contra! le
        have eq := (sum_eq_sum_iff_of_le (s := univ) (fun i _ ↦ le i)).mp (sp.trans sq.symm)
        exact ne (funext (fun i ↦ eq i (mem_univ i)))
      have nq : ¬∃ i,q i=1 := fun h ↦
        pure (fromZero _ pp sp (fun i ↦ (obs i).trans (pointZero _ pq sq h i)))
      have heavy x y (hx : 0 ≤ x) (hy : y < 1) (lt : x < y) (eq : mass k x=mass k y) : 1 < x+y := by
        by_contra! le; rcases hx.eq_or_lt with e|e
        · rw [← e,show mass k 0=0 by simp [mass]] at eq
          exact (nz y (by linarith) hy).ne' eq.symm
        · exact (strict x y e lt le).ne eq
      have A := heavy _ _ (pp a) ((coord _ pq sq a).lt_of_ne (fun z ↦ nq ⟨a,z⟩)) ab (obs a)
      have B := heavy _ _ (pq b) ((coord _ pp sp b).lt_of_ne (fun z ↦ pure ⟨b,z⟩)) ba (obs b).symm
      have ij : a≠b := by rintro rfl; exact ab.not_gt ba
      have lp := sum_le_sum_of_subset_of_nonneg (f := p) (subset_univ ({a,b} : Finset I))
        (fun i _ _ ↦ pp i)
      have lq := sum_le_sum_of_subset_of_nonneg (f := q) (subset_univ ({a,b} : Finset I))
        (fun i _ _ ↦ pq i)
      rw [sum_pair ij,sp] at lp; rw [sum_pair ij,sq] at lq; linarith only [lp,lq,A,B]
  · rintro (rfl|⟨a,b⟩) i; · rfl
    rw [pointZero _ pp sp a,pointZero _ pq sq b]

end MathlibExt.Probability.OneDissenterLabelIdentification
