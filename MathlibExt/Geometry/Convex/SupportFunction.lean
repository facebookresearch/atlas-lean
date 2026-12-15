/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Order.Compact
public import MathlibExt.Analysis.InnerProductSpace.PolarSet
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The support function of a compact set

The support function of a compact set `K` in a real inner product space is
`h_K (y) = max_{x ∈ K} ⟪x, y⟫`. It is positively homogeneous, subadditive and continuous, and it
describes the polar of a translate of `K`: `y ∈ (K - z)°` when `h_K y - ⟪z, y⟫ ≤ 1`
(`MathlibExt.Geometry.Convex.mem_polarSet_translate_iff`).

## Main definitions

* `MathlibExt.Geometry.Convex.supportFunction K y`: the support function of `K` at `y`.

## Main results

* `MathlibExt.Geometry.Convex.supportFunction_smul` and `supportFunction_add_le`: it is positively
  homogeneous and subadditive.
* `MathlibExt.Geometry.Convex.continuous_supportFunction`: it is continuous on a compact set.
-/

@[expose] public section

open Set Metric
open MetaMathlibExt (polarSet)

namespace MathlibExt.Geometry.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The support function of a set.** For a set `K` in a real inner product space `E` and
`y ∈ E`, the number `h_K (y) = sup {⟪x, y⟫ : x ∈ K}`. For a nonempty compact set the supremum is a
maximum.

Source: derived here, as the usual support function of a convex body. -/
noncomputable def supportFunction (K : Set E) (y : E) : ℝ := sSup ((fun x => inner ℝ x y) '' K)

-- Every point of a compact set is below the support function.
theorem inner_le_supportFunction {K : Set E} (hK : IsCompact K) {x : E} (hx : x ∈ K) (y : E) :
    inner ℝ x y ≤ supportFunction K y :=
  le_csSup ((hK.image (by fun_prop : Continuous fun x : E => inner ℝ x y)).bddAbove)
    ⟨x, hx, rfl⟩

-- The support function of a nonempty set is the least upper bound of the inner products.
theorem supportFunction_le {K : Set E} (hne : K.Nonempty) {y : E} {c : ℝ}
    (h : ∀ x ∈ K, inner ℝ x y ≤ c) : supportFunction K y ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

-- The support function is positively homogeneous.
theorem supportFunction_smul {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {t : ℝ}
    (ht : 0 < t) (y : E) : supportFunction K (t • y) = t * supportFunction K y := by
  apply le_antisymm
  · refine supportFunction_le hne fun x hx => ?_
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFunction hK hx y) ht.le
  · have h := supportFunction_le hne (y := y) (c := t⁻¹ * supportFunction K (t • y)) fun x hx => by
      have := inner_le_supportFunction hK hx (t • y)
      rw [real_inner_smul_right] at this
      rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ ht, mul_comm]
      exact this
    calc t * supportFunction K y ≤ t * (t⁻¹ * supportFunction K (t • y)) :=
          mul_le_mul_of_nonneg_left h ht.le
      _ = supportFunction K (t • y) := by field_simp

-- The support function is subadditive.
theorem supportFunction_add_le {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (y₁ y₂ : E) :
    supportFunction K (y₁ + y₂) ≤ supportFunction K y₁ + supportFunction K y₂ := by
  refine supportFunction_le hne fun x hx => ?_
  rw [inner_add_right]
  exact add_le_add (inner_le_supportFunction hK hx y₁) (inner_le_supportFunction hK hx y₂)

-- The support function of a compact set is continuous.
theorem continuous_supportFunction {K : Set E} (hK : IsCompact K) :
    Continuous (supportFunction K) :=
  hK.continuous_sSup (f := fun y x => inner ℝ x y) (by fun_prop)

-- The support function at the origin is zero.
theorem supportFunction_zero {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    supportFunction K 0 = 0 := by
  have h := supportFunction_smul hK hne (t := 2) two_pos 0
  rw [smul_zero] at h
  linarith

-- A set inside the closed ball of radius `R` has support function at most `R * ‖y‖`.
theorem supportFunction_le_mul_norm {K : Set E} (hne : K.Nonempty) {R : ℝ}
    (hR : K ⊆ closedBall 0 R) (y : E) : supportFunction K y ≤ R * ‖y‖ :=
  supportFunction_le hne fun x hx => by
    have hx' : ‖x‖ ≤ R := by simpa using hR hx
    calc inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ R * ‖y‖ := mul_le_mul_of_nonneg_right hx' (norm_nonneg y)

-- A set that contains the closed ball of radius `r` about `z` has `h_K y - ⟪z, y⟫ ≥ r * ‖y‖`.
theorem mul_norm_le_supportFunction_sub {K : Set E} (hK : IsCompact K) {z : E} {r : ℝ}
    (hr : 0 ≤ r) (hball : closedBall z r ⊆ K) (y : E) :
    r * ‖y‖ ≤ supportFunction K y - inner ℝ z y := by
  by_cases hy : y = 0
  · subst hy
    simp only [norm_zero, mul_zero, inner_zero_right, sub_zero]
    rw [supportFunction_zero hK ⟨z, hball (mem_closedBall_self hr)⟩]
  · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hmem : z + (r / ‖y‖) • y ∈ closedBall z r := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      field_simp
      exact le_rfl
    have := inner_le_supportFunction hK (hball hmem) y
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    have e : r / ‖y‖ * ‖y‖ ^ 2 = r * ‖y‖ := by field_simp
    linarith

/-- **The polar of a translate through the support function.** For a nonempty compact set `K` and
points `z` and `y`, the point `y` lies in the polar of the translate `K - z` when
`h_K (y) - ⟪z, y⟫ ≤ 1`, and only then.

Source: derived here. -/
theorem mem_polarSet_translate_iff {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (z y : E) :
    y ∈ polarSet ((fun x => x - z) '' K) ↔ supportFunction K y - inner ℝ z y ≤ 1 := by
  constructor
  · intro h
    have : supportFunction K y ≤ 1 + inner ℝ z y := supportFunction_le hne fun x hx => by
      have := h (x - z) ⟨x, hx, rfl⟩
      rw [inner_sub_left] at this
      linarith
    linarith
  · rintro h _ ⟨x, hx, rfl⟩
    have := inner_le_supportFunction hK hx y
    rw [inner_sub_left]
    linarith

end MathlibExt.Geometry.Convex
