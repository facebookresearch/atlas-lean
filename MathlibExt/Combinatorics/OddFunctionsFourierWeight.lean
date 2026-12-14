/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd functions have odd-degree Fourier weight

For an odd real-valued function on the Boolean cube, every even-degree Fourier
coefficient vanishes, and noise stability at `-ρ` is the negation of noise
stability at `ρ`.

## Main results

* `BooleanCube.odd_fourier_weight_and_noise_stability`: for every natural dimension
  `n` and every `f : BoolCube n → ℝ` with `f(-x) = -f(x)` for all `x`,
  `boolFourierCoeff n f S = 0` whenever `S.card` is even, and
  `boolNoiseStab (-ρ) f = -boolNoiseStab ρ f` for every real `ρ`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  corrected electronic edition (https://arxiv.org/abs/2105.10386), Exercises 1.8(b)–(c)
  and 2.36. Exercise 2.36 states the noise-stability identity for `ρ ∈ [-1, 1]`;
  the declaration states it for every real `ρ`.
-/

@[expose] public section

namespace BooleanCube

open scoped BigOperators

private def negCube (n : ℕ) (x : BoolCube n) : BoolCube n :=
  fun i ↦ !(x i)

private theorem negCube_apply (n : ℕ) (x : BoolCube n) (i : Fin n) :
    negCube n x i = !(x i) := rfl

private theorem negCube_involutive (n : ℕ) : Function.Involutive (negCube n) := by
  intro x
  funext i
  simp only [negCube_apply]
  cases x i <;> simp

private theorem sum_comp_negCube (n : ℕ) {M : Type*} [AddCommMonoid M]
    (f : BoolCube n → M) : ∑ x, f (negCube n x) = ∑ x, f x :=
  Fintype.sum_bijective _ (negCube_involutive n).bijective _ _ fun _ => rfl

private theorem cubeChi_negCube (n : ℕ) (S : Finset (Fin n)) (x : BoolCube n)
    (hS : Even S.card) : cubeChi n S (negCube n x) = cubeChi n S x := by
  unfold cubeChi
  have hterm : ∀ i ∈ S, cubeVal (negCube n x i) = -1 * cubeVal (x i) := by
    intro i _
    rw [negCube_apply, cubeVal_not]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    hS.neg_one_pow, one_mul]

private theorem fourierCoeff_eq_zero_of_odd_of_even_card (n : ℕ)
    (f : BoolCube n → ℝ)
    (hodd : ∀ x : BoolCube n, f (fun i ↦ !(x i)) = -f x)
    (S : Finset (Fin n)) (hS : Even S.card) :
    boolFourierCoeff n f S = 0 := by
  have hneg : ∀ x : BoolCube n, f (negCube n x) = -f x := fun x => hodd x
  have hterm : ∀ x : BoolCube n, f (negCube n x) * cubeChi n S (negCube n x) =
      -(f x * cubeChi n S x) := by
    intro x
    rw [hneg x, cubeChi_negCube n S x hS]
    ring
  have hsum : (∑ x : BoolCube n, f x * cubeChi n S x) =
      -(∑ x : BoolCube n, f x * cubeChi n S x) := by
    calc (∑ x : BoolCube n, f x * cubeChi n S x)
        = ∑ x : BoolCube n, f (negCube n x) * cubeChi n S (negCube n x) :=
          (sum_comp_negCube n _).symm
      _ = ∑ x : BoolCube n, -(f x * cubeChi n S x) :=
          Finset.sum_congr rfl fun x _ => hterm x
      _ = -(∑ x : BoolCube n, f x * cubeChi n S x) := by
          rw [← Finset.sum_neg_distrib]
  have hzero : (∑ x : BoolCube n, f x * cubeChi n S x) = 0 := by
    linarith [hsum]
  unfold boolFourierCoeff
  rw [hzero, zero_div]

private theorem noiseStab_neg_of_odd (n : ℕ) (f : BoolCube n → ℝ)
    (h1 : ∀ S : Finset (Fin n), Even S.card → boolFourierCoeff n f S = 0)
    (ρ : ℝ) : boolNoiseStab (-ρ) f = -boolNoiseStab ρ f := by
  rw [boolNoiseStab_eq_sum, boolNoiseStab_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases Nat.even_or_odd S.card with hE | hO
  · rw [h1 S hE]
    ring
  · rw [hO.neg_pow]
    ring

/-- **Odd functions have odd-degree Fourier weight.** For every natural dimension $n$ and
real-valued function $f$ on $\{-1, 1\}^n$ satisfying $f(-x) = -f(x)$ for every $x$,
$\hat f(S) = 0$ whenever $|S|$ is even, and consequently
$\mathrm{Stab}_{-\rho}[f] = -\mathrm{Stab}_{\rho}[f]$ for every real $\rho$.
The cube uses true for $+1$ and false for $-1$, so $-x$ complements every coordinate.

Source: R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
corrected electronic edition (https://arxiv.org/abs/2105.10386), Exercises 1.8(b)–(c) and
2.36. Exercise 2.36 states the noise-stability identity for $\rho \in [-1, 1]$;
the declaration states it for every real $\rho$.
-/
public theorem odd_fourier_weight_and_noise_stability
    (n : ℕ) (f : BoolCube n → ℝ)
    (hodd : ∀ x : BoolCube n, f (fun i ↦ !(x i)) = -f x) :
    (∀ S : Finset (Fin n), Even S.card → boolFourierCoeff n f S = 0) ∧
      (∀ ρ : ℝ, boolNoiseStab (-ρ) f = -boolNoiseStab ρ f) := by
  have h1 : ∀ S : Finset (Fin n), Even S.card → boolFourierCoeff n f S = 0 :=
    fun S hS => fourierCoeff_eq_zero_of_odd_of_even_card n f hodd S hS
  exact ⟨h1, fun ρ => noiseStab_neg_of_odd n f h1 ρ⟩

end BooleanCube
