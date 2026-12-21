/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueAxioms
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Conditional veto credits at a uniform arrival cutoff -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ShapleyCutoffMoments

open Finset MathlibExt.GameTheory.ShapleyValue

/-- **Credit polynomial of a veto portfolio.** A focal player is required by each of finitely
many teams. Team $k$ has $d_k$ other required players and dividend $c_k$. The credit at $p$ is
the polynomial $\sum_k c_k p^{d_k}$.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13
December 2016 edition, Example 12.3.1, p. 206, and Theorem 12.3.5, p. 208, give veto games and
random-arrival credit. The polynomial is the derivative along the diagonal in Owen's
multilinear-extension formula for the Shapley value: G. Owen, *Multilinear extensions of games*,
Management Science 18, no. 5, part 2 (January 1972), pp. 64–79, DOI 10.1287/mnsc.18.5.64
(not read; unverified). -/
def credit {K : Type*} [Fintype K] (c : K → ℝ) (d : K → ℕ) (p : ℝ) := ∑ k, c k * p ^ (d k)

private theorem moment {K : Type*} [Fintype K] (c : K → ℝ) (d : K → ℕ) :
    (∫ p : ℝ in 0..1, credit c d p) = ∑ k, c k / ((d k : ℝ) + 1) := by
  unfold credit
  rw [intervalIntegral.integral_finsetSum (f := fun i (p : ℝ) => c i * p ^ (d i)) (fun i _ =>
    (continuous_const.mul (continuous_id.pow (d i))).intervalIntegrable ..)]
  apply sum_congr rfl; intro i _
  rw [intervalIntegral.integral_const_mul, integral_pow]; simp [div_eq_mul_inv]

/-- **Averaging the cutoff gives the actual Shapley share.** Suppose every required team contains
$i$. For any real dividends, integrating the credit polynomial on $[0,1]$ gives $i$'s Shapley value
in the sum of the corresponding unanimity games.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13
December 2016 edition, Theorem 12.3.5 and Remark 12.3.6, p. 208, express Shapley value through
marginal contributions. The integral representation is Owen's multilinear-extension formula,
specialised to sums of unanimity games: G. Owen, *Multilinear extensions of games*, Management
Science 18, no. 5, part 2 (January 1972), pp. 64–79, DOI 10.1287/mnsc.18.5.64
(not read; unverified). -/
theorem shapley_mean {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (i : I)
    (T : K → Finset I) (c : K → ℝ) (member : ∀ k, i ∈ T k) :
    (∫ p : ℝ in 0..1, credit c (fun k => (T k).card - 1) p) =
      shapleyFormula (∑ k, c k • unanimity (T k)) i := by
  rw [moment, map_sum]; simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl; intro k _; have pos := card_pos.mpr ⟨i, member k⟩
  rw [shapleyFormula_unanimity ⟨i, member k⟩, ite_eq_left (member k), Nat.cast_sub pos]
  push_cast; ring

/-- **Variance of the credit at a uniform point.** For real dividends $c_k$ and numbers $d_k$ of
other required players, the variance of the credit polynomial at a point $p$ uniform on $[0,1]$,
that is $\int_0^1 \mathrm{credit}^2 - (\int_0^1 \mathrm{credit})^2$, is a double sum. The
coefficient for degrees $a,b$ is $ab/((a+1)(b+1)(a+b+1))$. With nonnegative dividends the variance
vanishes exactly when all positive dividends have degree zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, identifies the mean of
the random marginal. The second moment and degeneracy criterion for its cutoff mean are local. -/
theorem cutoff_variance {K : Type*} [Fintype K] (c : K → ℝ) (d : K → ℕ) :
    let ker := fun i j => (d i : ℝ) * d j / (((d i : ℝ) + 1) * (d j + 1 : ℝ) * (d i + d j + 1 : ℝ))
    let V := (∫ p : ℝ in 0..1, (credit c d p) ^ 2) - (∫ p : ℝ in 0..1, credit c d p) ^ 2
    V = (∑ i,∑ j, c i * c j * ker i j) ∧ ((∀ i, 0 ≤ c i) → (V=0 ↔ ∀ i, 0 < c i → d i=0)) := by
  intro ker V
  have square (p : ℝ) : (credit c d p) ^ 2 = credit (fun k : K × K => c k.1 * c k.2)
      (fun k => d k.1 + d k.2) p := by
    dsimp [credit]; rw [sq, Fintype.sum_prod_type, sum_mul]; apply sum_congr rfl; intro i _
    rw [mul_sum]; apply sum_congr rfl; intro j _; rw [pow_add]; ring
  have eq : V = ∑ i,∑ j, c i * c j * ker i j := by
    dsimp [V]; simp_rw [square]; rw [moment, moment, sq, Fintype.sum_prod_type, sum_mul]
    simp_rw [mul_sum]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; dsimp [ker]; push_cast; field_simp; ring
  refine ⟨eq, ?_⟩; intro nn
  have nonneg (i j) : 0 ≤ c i * c j * ker i j := by
    dsimp [ker]; have a := nn i; have b := nn j; positivity
  rw [eq, sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nonneg i j)]
  constructor
  · intro zero i ci; by_contra! no
    have term := (sum_eq_zero_iff_of_nonneg (fun j _ => nonneg i j)).1 (zero i (mem_univ i))
    have diag := term i (mem_univ i)
    have pos : 0 < c i * c i * ker i i := by
      dsimp [ker]; have dd : 0 < (d i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero no
      positivity
    linarith
  · intro only i _; apply sum_eq_zero; intro j _; rcases (nn i).eq_or_lt with h | h
    · simp [← h]
    · simp [ker, only i h]

end MathlibExt.GameTheory.ShapleyCutoffMoments
