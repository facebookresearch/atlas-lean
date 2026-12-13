/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Completing matched traffic to minimize immediate returns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks, pp. 35–37; §4.5, Problem 4.4, return probabilities, p. 123. Vadhan studies
even-time walk returns. The constrained reversible completion and its quantitative optimality
certificate are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MatchedReturnTrafficCompletion
open Finset

/-- **Two-step return contribution of an unfinished reversible pair.** The endpoints
have positive stationary masses $m,n$ and residual outgoing masses $a,b$. Assign symmetric
cross traffic $x$ and place the remaining mass on the two loops. Stationary return weight
from these four entries uses the reciprocal endpoint masses; other entries add a constant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks, pp. 35–37; §4.5, Problem 4.4, return probabilities, p. 123. Vadhan
considers return probabilities of walks of even length. This objective for matched residual
traffic is derived here. -/
noncomputable def bill (m n a b x : ℝ) := ((a-x)^2+x^2)/m+((b-x)^2+x^2)/n

/-- **A clipped common price uniquely minimizes immediate returns at fixed traffic.**
Give each of finitely many disjoint pairs positive endpoint masses and nonnegative residuals.
For a common real price, clip the unconstrained quadratic minimizer to the interval from zero to
the smaller residual. Among feasible allocations with the same total as this clipped table, its
return bill is least. The excess dominates the sum of the squared traffic deviations weighted by
twice the sum of reciprocal endpoint masses; equality of bills forces the entire allocation to
agree, even if some intervals are singletons.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks, pp. 35–37; §4.5, Problem 4.4, return probabilities, p. 123. Vadhan asks
about return counts. The price certificate and quantitative uniqueness for completing reversible
traffic are proved here. -/
theorem optimal {I : Type*} [Fintype I] (m n a b : I → ℝ) (price : ℝ)
    (pos : ∀ i, 0 < m i ∧ 0 < n i) (nn : ∀ i, 0 ≤ a i ∧ 0 ≤ b i) :
    let C := fun i ↦ 2*(1/m i+1/n i); let L := fun i ↦ 2*(a i/m i+b i/n i)
    let z := fun i ↦ min (min (a i) (b i)) (max 0 ((L i-price)/(2*C i)))
    let F := fun (y : I → ℝ) ↦ ∑ i,bill (m i) (n i) (a i) (b i) (y i)
    (∀ i,0 ≤ z i ∧ z i ≤ min (a i) (b i)) ∧ ∀ y : I → ℝ,
      (∀ i,0 ≤ y i ∧ y i ≤ min (a i) (b i)) → (∑ i,y i)=(∑ i,z i) →
      (∑ i,C i*(y i-z i)^2) ≤ F y-F z ∧ (F y=F z ↔ y=z) := by
  intro C L z F
  have cp i : 0 < C i := by
    dsimp [C]; apply mul_pos (by norm_num : (0:ℝ)<2)
    exact add_pos (one_div_pos.mpr (pos i).1) (one_div_pos.mpr (pos i).2)
  have cap i : 0 ≤ min (a i) (b i) := le_min (nn i).1 (nn i).2
  refine ⟨fun i ↦ ⟨le_min (cap i) (le_max_left ..),min_le_left ..⟩,?_⟩
  intro y hy total
  have cell i : C i*(y i-z i)^2-price*(y i-z i) ≤
      bill (m i) (n i) (a i) (b i) (y i)-bill (m i) (n i) (a i) (b i) (z i) := by
    let t := (L i-price)/(2*C i); let u := min (a i) (b i)
    have eq : t*(2*C i)=L i-price := div_mul_cancel₀ _ (mul_pos (by norm_num) (cp i)).ne'
    have sign : 0 ≤ (z i-t)*(y i-z i) := by
      change 0 ≤ (min u (max 0 t)-t)*(y i-min u (max 0 t)); rcases le_total t 0 with h|h
      · rw [max_eq_left h,min_eq_right (cap i)]
        exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hy i).1)
      · rw [max_eq_right h]; rcases le_total t u with v|v
        · simp [min_eq_right v]
        · rw [min_eq_left v]
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr v) (sub_nonpos.mpr (hy i).2)
    have gap := mul_nonneg (show 0 ≤ 2*C i by linarith [cp i]) sign
    have identity : bill (m i) (n i) (a i) (b i) (y i)-bill (m i) (n i) (a i) (b i) (z i)-
        (C i*(y i-z i)^2-price*(y i-z i))=(2*C i*z i-L i+price)*(y i-z i) := by
      dsimp only [C,L,bill]; ring
    have coeff : 2*C i*z i-L i+price=2*C i*(z i-t) := by linear_combination eq
    rw [coeff,mul_assoc] at identity; linarith only [identity,gap]
  have bound : (∑ i,C i*(y i-z i)^2) ≤ F y-F z := by
    have h := sum_le_sum (s := univ) (fun i _ ↦ cell i)
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_sub_distrib,
      total,sub_self,mul_zero,sub_zero] at h
    exact h
  refine ⟨bound,?_⟩; constructor
  · intro eq; rw [eq,sub_self] at bound
    have nn' i : 0 ≤ C i*(y i-z i)^2 := mul_nonneg (cp i).le (sq_nonneg _)
    have all := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn' i)).mp
      (le_antisymm bound (sum_nonneg fun i _ ↦ nn' i))
    funext i; have term := (mul_eq_zero.mp (all i (mem_univ _))).resolve_left (cp i).ne'; nlinarith
  · rintro rfl; rfl

end MathlibExt.Probability.MatchedReturnTrafficCompletion
