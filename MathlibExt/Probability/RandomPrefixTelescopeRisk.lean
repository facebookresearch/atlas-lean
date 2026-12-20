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

Sources: D. G. Horvitz and D. J. Thompson, "A generalization of sampling without replacement
from a finite universe", J. Amer. Statist. Assoc. 47 (1952), 663–685 (not read; unverified),
for the inverse-inclusion-probability estimator, its unbiasedness and its double-sum variance;
`score` is this estimator for the nested samples `{i | i < L s}`. Background on averaging and
variance: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68.
-/

@[expose] public section
namespace MathlibExt.Probability.RandomPrefixTelescopeRisk
open Finset
variable {S : Type*} [Fintype S] {n : ℕ}

/-- **Tail inclusion probability.** For finitely many stopping scenarios with real weights
`p`, the sum of the weights `p s` of the scenarios whose prefix length `L s` exceeds the index
$i$. Lengths beyond the last increment are allowed.

Sources: D. G. Horvitz and D. J. Thompson, "A generalization of sampling without replacement
from a finite universe", J. Amer. Statist. Assoc. 47 (1952), 663–685 (not read; unverified),
for inclusion probabilities. Background:
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. -/
noncomputable def survive (p : S → ℝ) (L : S → ℕ) (i : Fin n) :=
  ∑ s, if i.val < L s then p s else 0

/-- **Stopped sum.** Return the signed increments reached before stopping, each divided by
its own survival mass `survive p L i`.

Sources: D. G. Horvitz and D. J. Thompson, "A generalization of sampling without replacement
from a finite universe", J. Amer. Statist. Assoc. 47 (1952), 663–685 (not read; unverified);
`score` is the Horvitz–Thompson estimator for the nested samples `{i | i < L s}`. Background:
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. -/
noncomputable def score (p : S → ℝ) (L : S → ℕ) (d : Fin n → ℝ) (s : S) :=
  ∑ i, if i.val < L s then d i/survive p L i else 0

/-- **Exact risk of a shared stopping prefix.** For finitely many stopping scenarios with
real weights `p` summing to one (in particular, a probability law on `S`), and with
`0 < survive p L i` for every `i`, the weighted mean of the reweighted score equals the full
sum of the increments. Its weighted squared deviation from that sum is a double sum over pairs
of increments, whose coefficient for an ordered pair is the reciprocal survival of the earlier
index minus one.

Sources: D. G. Horvitz and D. J. Thompson, "A generalization of sampling without replacement
from a finite universe", J. Amer. Statist. Assoc. 47 (1952), 663–685 (not read; unverified);
this is the Horvitz–Thompson mean and variance for the nested samples `{i | i < L s}`. Background:
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. -/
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
