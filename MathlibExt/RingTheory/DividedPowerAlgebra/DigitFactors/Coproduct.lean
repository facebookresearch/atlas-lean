/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DividedPowerAlgebra.DigitFactors.Coordinates
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-!
# Divided-power coproduct

Multiplying two antidiagonals gives a rectangular double sum. Fixing the output bidegree
turns its coefficient into Vandermonde's convolution.
-/

@[expose] public noncomputable section
open Finset TensorProduct DividedPowerAlgebra
open scoped TensorProduct
namespace DividedPowerDigits
variable (p : ℕ) [Fact p.Prime]
abbrev Square := D p ⊗[F p] D p
abbrev pair (v : ℕ × ℕ) : Square p := c p v.1 ⊗ₜ[F p] c p v.2
def splitSum (n : ℕ) := ∑ v ∈ antidiagonal n, pair p v

private def block (r t : ℕ × ℕ) := (t.1.choose r.1 * t.2.choose r.2) • pair p t

private lemma pair_mul (r s : ℕ × ℕ) : pair p r * pair p s = block p r (r + s) := by
  rw [pair, pair, Algebra.TensorProduct.tmul_mul_tmul, c, c, c, c, dp_mul, dp_mul]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]; rfl

omit [Fact p.Prime] in
private lemma row (n m : ℕ) (r : ℕ × ℕ) (hr : r ∈ antidiagonal n) :
    ∑ s ∈ antidiagonal m, block p r (r + s) = ∑ t ∈ antidiagonal (n+m), block p r t := by
  rw [mem_antidiagonal] at hr
  apply sum_bij_ne_zero (fun s _ _ => r + s)
  · intro s hs _; rw [mem_antidiagonal] at hs ⊢; change r.1 + s.1 + (r.2 + s.2) = _; omega
  · intro a ha ea b hb eb e; exact add_left_cancel e
  · intro t ht h; rw [mem_antidiagonal] at ht
    have lu : r.1 ≤ t.1 := by
      by_contra! e; exact h (by simp [block, Nat.choose_eq_zero_of_lt e])
    have lv : r.2 ≤ t.2 := by
      by_contra! e; exact h (by simp [block, Nat.choose_eq_zero_of_lt e])
    have eq : r + (t.1-r.1,t.2-r.2) = t := Prod.ext (by change _ + (_-_) = _; omega)
      (by change _ + (_-_) = _; omega)
    exact ⟨_, mem_antidiagonal.mpr (by dsimp; omega), eq.symm ▸ h, eq⟩
  · intros; rfl

private lemma split_mul (n m : ℕ) : splitSum p n * splitSum p m =
    (n+m).choose n • splitSum p (n+m) := by
  simp only [splitSum, sum_mul, mul_sum, pair_mul]
  rw [sum_comm]
  calc
    _ = ∑ r ∈ antidiagonal n, ∑ t ∈ antidiagonal (n+m), block p r t := sum_congr rfl (row p n m)
    _ = _ := by
      rw [sum_comm, Finset.smul_sum]; apply sum_congr rfl
      intro t ht; rw [mem_antidiagonal] at ht
      rw [← ht, Nat.add_choose_eq, Finset.sum_smul]; rfl

omit [Fact p.Prime] in
private lemma split_zero : splitSum p 0 = 1 := by
  simp [splitSum, pair, c, dp_zero, Algebra.TensorProduct.one_def]

private def splitLinear : D p →ₗ[F p] Square p := (basis p).constr (F p) (splitSum p)
private lemma split_c (n : ℕ) : splitLinear p (c p n) = splitSum p n := by
  rw [← basis_c p n, splitLinear, Module.Basis.constr_basis]

private lemma split_mult (a b : D p) : splitLinear p (a*b) = splitLinear p a * splitLinear p b := by
  let f := splitLinear p
  have genGen (i j : ℕ) : f (c p i * c p j) = f (c p i) * f (c p j) := by
    have hc : c p i * c p j = (i+j).choose i • c p (i+j) := dp_mul
    rw [hc, map_nsmul]; unfold f; rw [split_c, split_c, split_c, split_mul]
  have oneSide (i : ℕ) : f.comp (LinearMap.mul (F p) _ (c p i)) =
      (LinearMap.mul (F p) _ (f (c p i))).comp f := by
    apply (basis p).ext; intro j; rw [basis_c]; exact genGen i j
  have other : f.comp (LinearMap.mul (F p) _ b) =
      (LinearMap.mul (F p) _ (f b)).comp f := by
    apply (basis p).ext; intro i; rw [basis_c]; change f (b * c p i) = f b * f (c p i)
    rw [mul_comm b, mul_comm (f b)]; exact LinearMap.congr_fun (oneSide i) b
  have hh := LinearMap.congr_fun other a
  change f (b*a) = f b * f a at hh; simpa only [mul_comm b, mul_comm (f b)] using hh

/-- **The divided-power coproduct splits the index without binomial coefficients.** The
rank-one divided power algebra over the prime field maps as an algebra into its tensor
square. The divided power of index $n$ maps to the sum of the pure tensors of indices
$i,j$ with $i+j=n$, each with coefficient one.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5, printed p. 286, for the coproduct on the
divided-power basis and its reduction to prime coefficients. -/
@[no_expose] def diagonal : D p →ₐ[F p] Square p := AlgHom.ofLinearMap (splitLinear p)
  (by simpa [c, dp_zero] using (split_c p 0).trans (split_zero p)) (split_mult p)

lemma diagonal_c (n : ℕ) : diagonal p (c p n) = splitSum p n := split_c p n

end DividedPowerDigits
