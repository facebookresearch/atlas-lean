/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Nonnegative phase-one inflation

`MathlibExt.Economics.PhaseOneInflationWanted.phaseOneInflation_nonneg` proves that
inflation is nonnegative at every feasible point of the phase-one problem.
The proof bounds each player's income by expenditure using a maximal
utility-to-price ratio, then sums expenditures using the supply equations.

## Main results

* `MathlibExt.Economics.PhaseOneInflationWanted.phaseOneInflation_nonneg`.

## References

Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium",
Mathematical Programming, https://doi.org/10.1007/s10107-006-0065-5, Section 3.2,
systems (19)–(20), Lemma 1 and its proof, pp. 19–20 of the author's manuscript
dated February 20, 2004, revised July 15, 2005; published pagination was not checked.
-/

namespace MathlibExt.Economics.PhaseOneInflationWanted

/-- **The phase-one inflation is nonnegative.** Players and goods share a nonempty
finite index type `ι`; player `i` owns one unit of good `i`, so its income is `p i`.
Utility rates `u i j` are nonnegative, every player values some good positively,
and every good is valued positively by some player. If an allocation `x` is
nonnegative, prices `p` are strictly positive, each good has total allocation
`1 + θ`, and `∑ k, u i k * x i k ≥ u i j * p i / p j` whenever `u i j ≠ 0`,
then `0 ≤ θ`. This holds for every feasible point, without an optimality assumption.
Nonemptiness is explicit because an empty market makes all constraints vacuous.

Source: Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium",
Mathematical Programming, https://doi.org/10.1007/s10107-006-0065-5, Section 3.2,
systems (19)–(20), Lemma 1 and its proof, pp. 19–20 of the author's manuscript
dated February 20, 2004, revised July 15, 2005; published pagination was not checked. -/
public theorem phaseOneInflation_nonneg
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (u x : ι → ι → ℝ) (p : ι → ℝ) (θ : ℝ)
    (hu_nonneg : ∀ i j, 0 ≤ u i j)
    (hu_player : ∀ i, ∃ j, 0 < u i j)
    (hu_good : ∀ j, ∃ i, 0 < u i j)
    (hx_nonneg : ∀ i j, 0 ≤ x i j)
    (hp_pos : ∀ i, 0 < p i)
    (hsupply : ∀ j, ∑ i, x i j = 1 + θ)
    (hutility : ∀ i j, u i j ≠ 0 → u i j * p i / p j ≤ ∑ k, u i k * x i k) :
    0 ≤ θ := by
  classical
  have hincome (i : ι) : p i ≤ ∑ k, p k * x i k := by
    obtain ⟨j, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun k => u i k / p k) Finset.univ_nonempty
    obtain ⟨k, hk⟩ := hu_player i
    have hr : 0 < u i j / p j :=
      lt_of_lt_of_le (div_pos hk (hp_pos k)) (hmax k (Finset.mem_univ k))
    have huj : 0 < u i j := by
      simpa only [zero_mul] using (lt_div_iff₀ (hp_pos j)).mp hr
    have hlower : (u i j / p j) * p i ≤ ∑ k, u i k * x i k := by
      simpa only [div_mul_eq_mul_div] using hutility i j (ne_of_gt huj)
    have hupper : ∑ k, u i k * x i k ≤ (u i j / p j) * ∑ k, p k * x i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hbound : u i k ≤ (u i j / p j) * p k :=
        (div_le_iff₀ (hp_pos k)).mp (hmax k (Finset.mem_univ k))
      calc
        u i k * x i k ≤ ((u i j / p j) * p k) * x i k :=
          mul_le_mul hbound le_rfl (hx_nonneg i k) ((hu_nonneg i k).trans hbound)
        _ = (u i j / p j) * (p k * x i k) := mul_assoc _ _ _
    exact (mul_le_mul_iff_right₀ hr).mp (hlower.trans hupper)
  have htotal : ∑ i, p i ≤ (1 + θ) * ∑ j, p j := by
    calc
      ∑ i, p i ≤ ∑ i, ∑ j, p j * x i j := Finset.sum_le_sum fun i _ => hincome i
      _ = ∑ j, ∑ i, p j * x i j := Finset.sum_comm
      _ = ∑ j, p j * (1 + θ) := by simp_rw [← Finset.mul_sum, hsupply]
      _ = (1 + θ) * ∑ j, p j := by rw [← Finset.sum_mul, mul_comm]
  obtain ⟨i, -⟩ := hu_good (Classical.arbitrary ι)
  have hprice : 0 < ∑ i, p i :=
    Finset.sum_pos' (fun k _ => (hp_pos k).le) ⟨i, Finset.mem_univ i, hp_pos i⟩
  have hfactor : (1 : ℝ) ≤ 1 + θ :=
    (mul_le_mul_iff_left₀ hprice).mp (by simpa only [one_mul] using htotal)
  exact (le_add_iff_nonneg_right (1 : ℝ)).mp hfactor

end MathlibExt.Economics.PhaseOneInflationWanted
