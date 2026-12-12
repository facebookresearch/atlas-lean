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
# Second moments for unbiased prefix truncation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
studies oracle averages and variance bounds. The random-prefix estimator, dependent inclusion
indicators and exact second moment are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.RandomPrefixTelescopeRisk
open Finset
variable {S : Type*} [Fintype S] {n : ℕ}

/-- **Tail inclusion probability.** For finitely many stopping scenarios, add the masses
of those whose prefix includes increment $i$. Lengths beyond the last increment are harmless.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
averages oracle observations. These nested inclusion events for a random truncation are defined
here. -/
noncomputable def survive (p : S → ℝ) (L : S → ℕ) (i : Fin n) :=
  ∑ s, if i.val < L s then p s else 0

/-- **Stopped sum.** Return the signed increments reached before stopping, each divided by
its own survival mass. Positive survival is needed for unbiasedness at all indices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. The
source gives an empirical mean. Reweighting a random prefix of deterministic increments is local.
-/
noncomputable def score (p : S → ℝ) (L : S → ℕ) (d : Fin n → ℝ) (s : S) :=
  ∑ i, if i.val < L s then d i/survive p L i else 0

/-- **Exact risk of a shared stopping prefix.** For a finite stopping law and strictly
positive survival at every increment, the reweighted score has mean equal to the full sum.
Its squared error is a double sum over pairs of increments. The coefficient for an ordered
pair is the reciprocal survival of the earlier index minus one; the indicators are nested,
not independent. Negative increments may cancel part of the risk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
uses variance for averaging random samples. This formula for one shared stopping prefix is
derived here. -/
theorem moment (p : S → ℝ) (L : S → ℕ) (unit : ∑ s, p s = 1) (d : Fin n → ℝ)
    (pos : ∀ i : Fin n, 0 < survive p L i) :
    (∑ s, p s*score p L d s) = ∑ i,d i ∧
      (∑ s, p s*(score p L d s-(∑ i,d i))^2) =
        ∑ i, ∑ j,d i*d j*((survive p L (min i j))⁻¹-1) := by
  let u := fun s (i : Fin n) ↦ if i.val<L s then d i/survive p L i else 0
  have marginal i : (∑ s, p s*u s i) = d i := by
    have ex s : p s*u s i = (if i.val<L s then p s else 0)*(d i/survive p L i) := by
      dsimp [u]; split_ifs <;> ring
    simp_rw [ex,← sum_mul]; change survive p L i * _ = _; field_simp [(pos i).ne']
  have mean : (∑ s,p s*score p L d s) = ∑ i,d i := by
    unfold score; simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ ↦ marginal i
  have pair (i j : Fin n) : (∑ s,p s*(u s i*u s j)) = d i*d j/(survive p L (min i j)) := by
    have ex s : p s*(u s i*u s j) = (if (max i j).val<L s then p s else 0)*
        (d i/survive p L i*(d j/survive p L j)) := by
      simp only [u,Fin.val_max,max_lt_iff]; split_ifs <;> grind
    simp_rw [ex,← sum_mul]; change survive p L (max i j) * _ = _
    rcases le_total i j with h|h <;> simp [h] <;>
      field_simp [(pos i).ne',(pos j).ne']
  let m := ∑ i,d i
  have second : (∑ s,p s*score p L d s^2) = ∑ i, ∑ j,d i*d j/(survive p L (min i j)) := by
    have ex s : p s*score p L d s^2 = ∑ i, ∑ j,p s*(u s i*u s j) := by
      change p s*((∑ i,u s i)^2) = _; rw [sq,sum_mul_sum]; simp_rw [mul_sum]
    simp_rw [ex]; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]; simp_rw [pair]
  have risk : (∑ s,p s*(score p L d s-m)^2) = (∑ s,p s*score p L d s^2)-m^2 := by
    have ex s : p s*(score p L d s-m)^2 =
        p s*score p L d s^2 - (p s*score p L d s)*(2*m) + p s*m^2 := by ring
    simp_rw [ex,sum_add_distrib,sum_sub_distrib,← sum_mul]; rw [unit,mean]; dsimp [m]; ring
  refine ⟨mean,?_⟩; rw [risk,second]; dsimp [m]; rw [sq,sum_mul_sum]
  simp_rw [mul_sub,mul_one,sum_sub_distrib,div_eq_mul_inv]

end MathlibExt.Probability.RandomPrefixTelescopeRisk
