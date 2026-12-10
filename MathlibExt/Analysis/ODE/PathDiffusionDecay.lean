/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Exponential decay of a weighted diffusion on a path with an absorbing end

The sites `1, …, N` of a path carry real masses `x i`, and they have positive weights `w i` and
positive conductances `a i`. The potential of site `i` is `x i / w i`, and a site `0` of potential
`0` absorbs. The flux from site `i - 1` into site `i` is
`J i = a i (x (i - 1) / w (i - 1) - x i / w i)` for `2 ≤ i ≤ N`, the flux into site `1` is
`J 1 = -a 1 x 1 / w 1`, and no flux leaves site `N`,
`J (N + 1) = 0` (`pathFlux`). The weighted diffusion on the path is the linear system
`x i' = J i - J (i + 1)`, `1 ≤ i ≤ N`: the masses `w` would be an equilibrium if the absorbing site
had potential `1` instead of `0`.

The quadratic energy `V = ∑ᵢ x i² / w i` decreases at the rate `2 ∑ᵢ J i² / a i`
(`sum_div_mul_pathFlux_sub`), and the weighted discrete Hardy inequality
(`sum_mul_sq_le_mul_sum_mul_sub_sq`) bounds `V` by `(∑ᵢ w i) (∑ᵢ 1 / a i)` times that rate. So `V`
decays exponentially at the rate `2 c` with `c = 1 / ((∑ᵢ w i) (∑ᵢ 1 / a i))`
(`pathDiffusion_decay`), for every solution and whatever the signs of its masses.

## Main definitions

* `pathFlux N w a x i`: the flux `J i` into site `i`.

## Main results

* `sum_mul_sq_le_mul_sum_mul_sub_sq`: for `g 0 = 0`, `w ≥ 0` and `a > 0`,
  `∑ᵢ w i g i² ≤ (∑ᵢ w i) (∑ₖ 1 / a k) ∑ₖ a k (g k - g (k - 1))²`, sums over `1, …, N`.
* `sum_div_mul_pathFlux_sub`: `∑ᵢ (x i / w i) (J i - J (i + 1)) = -∑ᵢ J i² / a i`.
* `pathDiffusion_decay`: every solution satisfies `V(t) ≤ e^{-2ct} V(0)` and
  `x i(t)² ≤ w i (∑ⱼ 1 / w j) e^{-2ct} (∑ⱼ |x j(0)|)²` for `t ≥ 0`.

## Implementation notes

Sites are natural numbers and sums run over `Finset.Icc 1 N`; the values of `w`, `a` and `x` at
other sites do not matter. Solutions are taken on `[0, ∞)`, with derivatives within `[0, ∞)`, so a
solution need not be defined for negative times.
-/

@[expose] public section

set_option autoImplicit false

open Finset Real

namespace MathlibExt.Analysis.ODE.PathDiffusion

/-- **Flux of a weighted diffusion on a path.** For a natural number $N$, weights
$w : \mathbb{N} \to \mathbb{R}$, conductances $a : \mathbb{N} \to \mathbb{R}$, masses
$x : \mathbb{N} \to \mathbb{R}$ and a site $i$, the number
$a(i) \left( x(i - 1) / w(i - 1) - x(i) / w(i) \right)$ if $2 \le i \le N$,
$a(1) \left( 0 - x(1) / w(1) \right)$ if $i = 1 \le N$, and $0$ if $i = 0$ or $i > N$, with
$x / 0$ read as $0$.

Source: introduced here. -/
noncomputable def pathFlux (N : ℕ) (w a x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ N < i then 0 else a i * ((if i = 1 then 0 else x (i - 1) / w (i - 1)) - x i / w i)

-- Sums over the sites `1, …, N` as sums over `range N`.
private theorem sum_Icc_one_eq_sum_range (N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 N, f i = ∑ k ∈ range N, f (k + 1) := by
  rw [range_eq_Ico, sum_Ico_add' f 0 N 1, zero_add, Ico_add_one_right_eq_Icc]

/-- **Weighted discrete Hardy inequality on a path.** Let `N` be a natural number, let
`w a g : ℕ → ℝ` with `w i ≥ 0` and `a i > 0` for `1 ≤ i ≤ N`, and let `g 0 = 0`. Then
`∑ᵢ w i g i² ≤ (∑ᵢ w i) (∑ₖ 1 / a k) ∑ₖ a k (g k - g (k - 1))²`, all sums over `1, …, N`.

Source: derived here, from `g i = ∑_{k ≤ i} (g k - g (k - 1))` and the Cauchy–Schwarz inequality
`Finset.sq_sum_div_le_sum_sq_div`. -/
theorem sum_mul_sq_le_mul_sum_mul_sub_sq {N : ℕ} {w a g : ℕ → ℝ}
    (hw : ∀ i ∈ Icc 1 N, 0 ≤ w i) (ha : ∀ k ∈ Icc 1 N, 0 < a k) (hg : g 0 = 0) :
    ∑ i ∈ Icc 1 N, w i * g i ^ 2 ≤
      (∑ i ∈ Icc 1 N, w i) * (∑ k ∈ Icc 1 N, 1 / a k) *
        ∑ k ∈ Icc 1 N, a k * (g k - g (k - 1)) ^ 2 := by
  set S := ∑ k ∈ Icc 1 N, 1 / a k with hS
  set D := ∑ k ∈ Icc 1 N, a k * (g k - g (k - 1)) ^ 2 with hD
  have hpt : ∀ i ∈ Icc 1 N, g i ^ 2 ≤ S * D := by
    intro i hi
    have hi' := mem_Icc.1 hi
    have htel : g i = ∑ k ∈ Icc 1 i, (g k - g (k - 1)) := by
      rw [sum_Icc_one_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      rw [sum_range_sub, hg, sub_zero]
    have habs : |g i| ≤ ∑ k ∈ Icc 1 N, |g k - g (k - 1)| := by
      rw [htel]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc le_rfl hi'.2) fun _ _ _ => abs_nonneg _)
    have hSpos : 0 < S := sum_pos (fun k hk => one_div_pos.2 (ha k hk)) ⟨i, hi⟩
    have hcs := sq_sum_div_le_sum_sq_div (Icc 1 N) (fun k => |g k - g (k - 1)|)
      (g := fun k => 1 / a k) fun k hk => one_div_pos.2 (ha k hk)
    have hterm : ∑ k ∈ Icc 1 N, |g k - g (k - 1)| ^ 2 / (1 / a k) = D :=
      sum_congr rfl fun k _ => by rw [sq_abs, one_div, div_inv_eq_mul, mul_comm]
    rw [hterm, div_le_iff₀ hSpos] at hcs
    calc g i ^ 2 = |g i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ k ∈ Icc 1 N, |g k - g (k - 1)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ D * S := hcs
      _ = S * D := mul_comm _ _
  calc ∑ i ∈ Icc 1 N, w i * g i ^ 2 ≤ ∑ i ∈ Icc 1 N, w i * (S * D) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hw i hi)
    _ = (∑ i ∈ Icc 1 N, w i) * S * D := by rw [← sum_mul]; ring

/-- **Energy identity of the weighted diffusion on a path.** Let `N` be a natural number and let
`w a x : ℕ → ℝ` with `a i ≠ 0` for `1 ≤ i ≤ N`. With the fluxes `J = pathFlux N w a x`,
`∑ᵢ (x i / w i) (J i - J (i + 1)) = -∑ᵢ J i² / a i`, both sums over `1, …, N`.

Source: derived here, by summation by parts. -/
theorem sum_div_mul_pathFlux_sub (N : ℕ) (w a x : ℕ → ℝ) (ha : ∀ i ∈ Icc 1 N, a i ≠ 0) :
    ∑ i ∈ Icc 1 N, x i / w i * (pathFlux N w a x i - pathFlux N w a x (i + 1)) =
      -∑ i ∈ Icc 1 N, pathFlux N w a x i ^ 2 / a i := by
  set J := pathFlux N w a x with hJdef
  set g : ℕ → ℝ := fun i => if i = 0 then 0 else x i / w i with hgdef
  have hg0 : g 0 = 0 := by simp [hgdef]
  have hxg : ∀ i ∈ Icc 1 N, x i / w i = g i := fun i hi => by
    have : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
    simp [hgdef, this]
  have hJ : ∀ i ∈ Icc 1 N, J i = a i * (g (i - 1) - g i) := by
    intro i hi
    have hi' := mem_Icc.1 hi
    have hNi : ¬N < i := by omega
    have hi0 : i ≠ 0 := by omega
    by_cases h1 : i = 1
    · subst h1
      simp [hJdef, hgdef, pathFlux, hNi]
    · have h2 : i - 1 ≠ 0 := by omega
      simp [hJdef, hgdef, pathFlux, hNi, h1, h2, hi0]
  have hJN : J (N + 1) = 0 := by simp [hJdef, pathFlux]
  have htel : ∑ i ∈ Icc 1 N, (g (i - 1) * J i - g i * J (i + 1)) = 0 := by
    rw [sum_Icc_one_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    rw [sum_range_sub' (fun k => g k * J (k + 1)) N, hg0, hJN]
    ring
  calc ∑ i ∈ Icc 1 N, x i / w i * (J i - J (i + 1))
      = ∑ i ∈ Icc 1 N, g i * (J i - J (i + 1)) := sum_congr rfl fun i hi => by rw [hxg i hi]
    _ = ∑ i ∈ Icc 1 N, (g i - g (i - 1)) * J i +
          ∑ i ∈ Icc 1 N, (g (i - 1) * J i - g i * J (i + 1)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ Icc 1 N, (g i - g (i - 1)) * J i := by rw [htel, add_zero]
    _ = -∑ i ∈ Icc 1 N, J i ^ 2 / a i := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [hJ i hi]
        field_simp [ha i hi]
        ring

/-- **Exponential decay of a weighted diffusion on a path with an absorbing end.** Let `N` be a
natural number and let `w a : ℕ → ℝ` with `w i > 0` and `a i > 0` for `1 ≤ i ≤ N`. Let
`x : ℝ → ℕ → ℝ` have, at every `t ≥ 0` and for `1 ≤ i ≤ N`, the derivative within `[0, ∞)`
`x i'(t) = J i - J (i + 1)` with `J = pathFlux N w a (x t)`. Put
`c = 1 / ((∑ᵢ w i) (∑ᵢ 1 / a i))`, with `1 / 0` read as `0`, all sums over `1, …, N`. Then for
`t ≥ 0`:
* `∑ᵢ x i(t)² / w i ≤ e^{-2ct} ∑ᵢ x i(0)² / w i`;
* `x i(t)² ≤ w i (∑ⱼ 1 / w j) e^{-2ct} (∑ⱼ |x j(0)|)²` for `1 ≤ i ≤ N`.

Source: derived here, from `sum_div_mul_pathFlux_sub`, `sum_mul_sq_le_mul_sum_mul_sub_sq` and the
Grönwall bound `le_exp_mul_of_hasDerivWithinAt_Ici`. -/
theorem pathDiffusion_decay {N : ℕ} {w a : ℕ → ℝ} (hw : ∀ i ∈ Icc 1 N, 0 < w i)
    (ha : ∀ i ∈ Icc 1 N, 0 < a i) {x : ℝ → ℕ → ℝ}
    (hx : ∀ t, 0 ≤ t → ∀ i ∈ Icc 1 N, HasDerivWithinAt (fun s => x s i)
      (pathFlux N w a (x t) i - pathFlux N w a (x t) (i + 1)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i ∈ Icc 1 N, x t i ^ 2 / w i ≤
        exp (-(2 * ((∑ i ∈ Icc 1 N, w i) * ∑ i ∈ Icc 1 N, 1 / a i)⁻¹) * t) *
          ∑ i ∈ Icc 1 N, x 0 i ^ 2 / w i ∧
      ∀ i ∈ Icc 1 N, x t i ^ 2 ≤ w i * (∑ j ∈ Icc 1 N, 1 / w j) *
        exp (-(2 * ((∑ i ∈ Icc 1 N, w i) * ∑ i ∈ Icc 1 N, 1 / a i)⁻¹) * t) *
          (∑ j ∈ Icc 1 N, |x 0 j|) ^ 2 := by
  set F := ∑ i ∈ Icc 1 N, w i with hF
  set S := ∑ i ∈ Icc 1 N, 1 / a i with hS
  set c := (F * S)⁻¹ with hc
  set J : ℝ → ℕ → ℝ := fun s => pathFlux N w a (x s) with hJ
  set V : ℝ → ℝ := fun s => ∑ i ∈ Icc 1 N, x s i ^ 2 / w i with hV
  have hFS : 0 ≤ F * S :=
    mul_nonneg (sum_nonneg fun i hi => (hw i hi).le)
      (sum_nonneg fun i hi => (one_div_pos.2 (ha i hi)).le)
  have hderiv : ∀ s, 0 ≤ s → HasDerivWithinAt V
      (∑ i ∈ Icc 1 N, 2 * x s i * (J s i - J s (i + 1)) / w i) (Set.Ici 0) s := by
    intro s hs
    refine (HasDerivWithinAt.fun_sum (u := Icc 1 N) (A := fun i s => x s i ^ 2 / w i)
      (fun i hi => HasDerivWithinAt.div_const (HasDerivWithinAt.fun_pow (hx s hs i hi) 2)
        (w i))).congr_deriv ?_
    refine sum_congr rfl fun i _ => ?_
    simp only [hJ]
    push_cast
    ring
  have hbound : ∀ s, 0 ≤ s →
      ∑ i ∈ Icc 1 N, 2 * x s i * (J s i - J s (i + 1)) / w i ≤ -(2 * c) * V s := by
    intro s _
    have henergy := sum_div_mul_pathFlux_sub N w a (x s) fun i hi => (ha i hi).ne'
    set D := ∑ i ∈ Icc 1 N, pathFlux N w a (x s) i ^ 2 / a i with hD
    have hlhs : ∑ i ∈ Icc 1 N, 2 * x s i * (J s i - J s (i + 1)) / w i = -2 * D := by
      rw [show -2 * D = 2 * -D by ring, ← henergy, mul_sum]
      exact sum_congr rfl fun i _ => by simp only [hJ]; ring
    -- The Hardy inequality for the potential `g`.
    set g : ℕ → ℝ := fun i => if i = 0 then 0 else x s i / w i with hgdef
    have hhardy := sum_mul_sq_le_mul_sum_mul_sub_sq (w := w) (a := a) (g := g)
      (fun i hi => (hw i hi).le) ha (by simp [hgdef])
    have hleft : ∑ i ∈ Icc 1 N, w i * g i ^ 2 = V s := by
      refine sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
      simp only [hgdef, hi0, ↓reduceIte]
      field_simp [(hw i hi).ne']
    have hright : ∑ k ∈ Icc 1 N, a k * (g k - g (k - 1)) ^ 2 = D := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_Icc.1 hk
      have hNk : ¬N < k := by omega
      have hk0 : k ≠ 0 := by omega
      by_cases h1 : k = 1
      · subst h1
        simp only [hgdef, pathFlux, hNk, one_ne_zero, Nat.sub_self, false_or, ↓reduceIte]
        field_simp [(ha 1 hk).ne']
        ring
      · have h2 : k - 1 ≠ 0 := by omega
        simp only [hgdef, pathFlux, hNk, hk0, h1, h2, false_or, ↓reduceIte]
        field_simp [(ha k hk).ne']
        ring
    rw [hleft, hright] at hhardy
    have hcV : c * V s ≤ D := by
      by_cases h0 : F * S = 0
      · rw [hc, h0, inv_zero, zero_mul]
        exact sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (ha i hi).le
      · calc c * V s ≤ c * (F * S * D) :=
              mul_le_mul_of_nonneg_left hhardy (inv_nonneg.2 hFS)
          _ = D := by rw [hc, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    rw [hlhs]
    linarith
  have hdecay : V t ≤ exp (-(2 * c) * t) * V 0 :=
    le_exp_mul_of_hasDerivWithinAt_Ici hderiv hbound ht
  refine ⟨hdecay, fun i hi => ?_⟩
  have hwi := hw i hi
  have hsingle : x t i ^ 2 / w i ≤ V t :=
    single_le_sum (f := fun j => x t j ^ 2 / w j)
      (fun j hj => div_nonneg (sq_nonneg _) (hw j hj).le) hi
  have hV0 : V 0 ≤ (∑ j ∈ Icc 1 N, 1 / w j) * (∑ j ∈ Icc 1 N, |x 0 j|) ^ 2 := by
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hle : x 0 j ^ 2 ≤ (∑ k ∈ Icc 1 N, |x 0 k|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (single_le_sum (f := fun k => |x 0 k|) (fun k _ => abs_nonneg _) hj) 2
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hle (one_div_pos.2 (hw j hj)).le
  have hexp := exp_pos (-(2 * c) * t)
  calc x t i ^ 2 = w i * (x t i ^ 2 / w i) := by field_simp
    _ ≤ w i * V t := mul_le_mul_of_nonneg_left hsingle hwi.le
    _ ≤ w i * (exp (-(2 * c) * t) * V 0) := mul_le_mul_of_nonneg_left hdecay hwi.le
    _ ≤ w i * (exp (-(2 * c) * t) *
          ((∑ j ∈ Icc 1 N, 1 / w j) * (∑ j ∈ Icc 1 N, |x 0 j|) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV0 hexp.le) hwi.le
    _ = _ := by ring

end MathlibExt.Analysis.ODE.PathDiffusion
