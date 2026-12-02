/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.LinearAlgebra.Matrix.PosDef.DiagonalComparison

/-!
# Distance to the integer lattice and inhomogeneous minimum of a positive definite matrix

Let `Y` be a real symmetric positive definite `g × g` matrix (`Matrix.PosDef`), and give `ℝ^g`
the euclidean norm `‖x‖_Y = √(ᵗx Y x)`. This module defines:

* `Matrix.PosDef.intLatticeDist`: the distance `ψ_Y(x) = min_{m ∈ ℤ^g} ‖x - m‖_Y` from `x ∈ ℝ^g`
  to the lattice `ℤ^g`, the least value of `‖x - m‖_Y` over integer vectors `m`;
* `Matrix.PosDef.inhomogeneousMinimum`: the inhomogeneous minimum `μ(Y) = sup_{x ∈ ℝ^g} ψ_Y(x)`,
  the supremum over real vectors `x` of the distance `ψ_Y(x)` to the lattice `ℤ^g`.

They are written with `⨅` and `⨆` in `ℝ`. The basic API shows that they are genuine bounds:
`ψ_Y` is nonnegative, at most `‖x - m‖_Y` for every `m`, and bounded above by
`√(∑ᵢ ∑ⱼ |Y i j|)`, so that `μ(Y)` is a finite supremum, at least every `ψ_Y(x)`. The infimum
defining `ψ_Y(x)` is attained (`Matrix.PosDef.exists_intLatticeDist_eq`), so it is a minimum,
and `ψ_Y` is continuous (`Matrix.PosDef.continuous_intLatticeDist`) and `ℤ^g`-periodic
(`Matrix.PosDef.intLatticeDist_add_intCast`).

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2,
Définitions, p. 3.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

namespace PosDef

/-- The **distance to the integer lattice** for a positive definite matrix. Let `Y` be a real
symmetric positive definite `g × g` matrix. Give `ℝ^g` the euclidean norm `‖x‖_Y = √(ᵗx Y x)`
and put, for `x ∈ ℝ^g`, `ψ_Y(x) = min_{m ∈ ℤ^g} ‖x - m‖_Y`, the distance from `x` to the lattice
`ℤ^g` for this norm. The minimum is attained, as `ℤ^g` is discrete in `ℝ^g`
(`Matrix.PosDef.exists_intLatticeDist_eq`), and `ψ_Y` is continuous
(`Matrix.PosDef.continuous_intLatticeDist`) and `ℤ^g`-periodic
(`Matrix.PosDef.intLatticeDist_add_intCast`). The definition takes the infimum
`⨅ m, ‖x - m‖_Y` in `ℝ`, for every `g`, `g = 0` included.

Source: P. Autissier, *Un lemme matriciel effectif*, Math. Z. 273 (2013), 355–361, read in the
version arXiv:1104.5644, version 1, §2, Définitions, p. 3. -/
noncomputable def intLatticeDist (_hY : Y.PosDef) (x : Fin g → ℝ) : ℝ :=
  ⨅ m : Fin g → ℤ, √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m))

/-- The **inhomogeneous minimum** of a real positive definite `g × g` matrix `Y`:
`μ(Y) = sup_{x ∈ ℝ^g} ψ_Y(x)` is the supremum over real vectors `x` of the distance `ψ_Y(x)`
to the lattice `ℤ^g` (`Matrix.PosDef.intLatticeDist`). It is written as `⨆ x, ψ_Y(x)` in `ℝ`,
and it is finite (`Matrix.PosDef.inhomogeneousMinimum_le_sqrt`).

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2,
Définitions, p. 3. -/
noncomputable def inhomogeneousMinimum (hY : Y.PosDef) : ℝ :=
  ⨆ x : Fin g → ℝ, hY.intLatticeDist x

private theorem bddBelow_range (x : Fin g → ℝ) :
    BddBelow (Set.range fun m : Fin g → ℤ ↦ √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m))) :=
  ⟨0, by rintro _ ⟨m, rfl⟩; exact Real.sqrt_nonneg _⟩

-- The distance to the integer lattice is nonnegative.
theorem intLatticeDist_nonneg (hY : Y.PosDef) (x : Fin g → ℝ) : 0 ≤ hY.intLatticeDist x :=
  le_ciInf fun _ ↦ Real.sqrt_nonneg _

-- The distance to the integer lattice is at most `‖x - m‖_Y` for every `m ∈ ℤ^g`.
theorem intLatticeDist_le (hY : Y.PosDef) (x : Fin g → ℝ) (m : Fin g → ℤ) :
    hY.intLatticeDist x ≤ √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)) :=
  ciInf_le (bddBelow_range x) m

-- A lower bound for `‖x - m‖_Y` at every `m ∈ ℤ^g` bounds the distance to the integer
-- lattice from below.
theorem le_intLatticeDist (hY : Y.PosDef) {x : Fin g → ℝ} {c : ℝ}
    (h : ∀ m : Fin g → ℤ, c ≤ √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m))) :
    c ≤ hY.intLatticeDist x :=
  le_ciInf h

private theorem quad_le_sum_abs (z : Fin g → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    z ⬝ᵥ Y *ᵥ z ≤ ∑ i, ∑ j, |Y i j| := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc z i * (Y i j * z j) ≤ |z i * (Y i j * z j)| := le_abs_self _
    _ = |z i| * |Y i j| * |z j| := by rw [abs_mul, abs_mul]; ring
    _ ≤ 1 * |Y i j| * 1 := by gcongr <;> [exact hz i; exact hz j]
    _ = |Y i j| := by ring

-- The distance to the integer lattice is bounded: `ψ_Y(x) ≤ √(∑ᵢ ∑ⱼ |Y i j|)`, by its value at
-- `m = ⌊x⌋`.
theorem intLatticeDist_le_sqrt (hY : Y.PosDef) (x : Fin g → ℝ) :
    hY.intLatticeDist x ≤ √(∑ i, ∑ j, |Y i j|) := by
  refine (hY.intLatticeDist_le x fun i ↦ ⌊x i⌋).trans
    (Real.sqrt_le_sqrt (quad_le_sum_abs _ fun i ↦ ?_))
  simp only [Pi.sub_apply, Function.comp_apply, Int.self_sub_floor]
  rw [abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

private theorem bddAbove_range (hY : Y.PosDef) :
    BddAbove (Set.range hY.intLatticeDist) :=
  ⟨_, by rintro _ ⟨x, rfl⟩; exact hY.intLatticeDist_le_sqrt x⟩

-- Every value of the distance to the integer lattice is at most the inhomogeneous minimum.
theorem intLatticeDist_le_inhomogeneousMinimum (hY : Y.PosDef) (x : Fin g → ℝ) :
    hY.intLatticeDist x ≤ hY.inhomogeneousMinimum :=
  le_ciSup hY.bddAbove_range x

-- An upper bound for every value of the distance to the integer lattice bounds the
-- inhomogeneous minimum.
theorem inhomogeneousMinimum_le (hY : Y.PosDef) {c : ℝ}
    (h : ∀ x : Fin g → ℝ, hY.intLatticeDist x ≤ c) : hY.inhomogeneousMinimum ≤ c :=
  ciSup_le h

-- The inhomogeneous minimum is nonnegative.
theorem inhomogeneousMinimum_nonneg (hY : Y.PosDef) : 0 ≤ hY.inhomogeneousMinimum :=
  (hY.intLatticeDist_nonneg 0).trans (hY.intLatticeDist_le_inhomogeneousMinimum 0)

-- The inhomogeneous minimum is finite: `μ(Y) ≤ √(∑ᵢ ∑ⱼ |Y i j|)`.
theorem inhomogeneousMinimum_le_sqrt (hY : Y.PosDef) :
    hY.inhomogeneousMinimum ≤ √(∑ i, ∑ j, |Y i j|) :=
  hY.inhomogeneousMinimum_le hY.intLatticeDist_le_sqrt

private theorem quad_nonneg (hY : Y.PosDef) (z : Fin g → ℝ) : 0 ≤ z ⬝ᵥ Y *ᵥ z := by
  simpa using hY.posSemidef.dotProduct_mulVec_nonneg z

-- The distance to the integer lattice is attained: some `m ∈ ℤ^g` has `ψ_Y(x) = ‖x - m‖_Y`, as
-- only finitely many `m` have `‖x - m‖_Y ≤ ‖x‖_Y`.
theorem exists_intLatticeDist_eq (hY : Y.PosDef) (x : Fin g → ℝ) :
    ∃ m : Fin g → ℤ, hY.intLatticeDist x = √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)) := by
  set f : (Fin g → ℤ) → ℝ := fun m ↦ √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m))
  set R : Fin g → ℝ := fun i ↦ √(Y⁻¹ i i * f 0 ^ 2)
  have hfin : {m | f m ≤ f 0}.Finite := by
    refine (Fintype.piFinset fun i ↦ Finset.Icc ⌈x i - R i⌉ ⌊x i + R i⌋).finite_toSet.subset
      fun m hm ↦ ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have hq : (x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m) ≤ f 0 ^ 2 := by
      rw [← Real.sq_sqrt (quad_nonneg hY _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
    have hc := hY.sq_apply_le_inv_apply_mul_dotProduct_mulVec i (x - Int.cast ∘ m)
    have hR : |x i - m i| ≤ R i := Real.abs_le_sqrt (by
      simpa using hc.trans (mul_le_mul_of_nonneg_left hq hY.inv.diag_pos.le))
    rw [abs_le] at hR
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ f hfin ⟨0, show f 0 ≤ f 0 from le_rfl⟩
  refine ⟨m, le_antisymm (hY.intLatticeDist_le x m) (hY.le_intLatticeDist fun n ↦ ?_)⟩
  by_cases hn : f n ≤ f 0
  · exact hmin n hn
  · exact hm.trans (le_of_not_ge hn)

-- The triangle inequality for `‖x‖_Y = √(ᵗx Y x)`.
private theorem sqrt_quad_add_le (hY : Y.PosDef) (a b : Fin g → ℝ) :
    √((a + b) ⬝ᵥ Y *ᵥ (a + b)) ≤ √(a ⬝ᵥ Y *ᵥ a) + √(b ⬝ᵥ Y *ᵥ b) := by
  have hab : a ⬝ᵥ Y *ᵥ b ≤ √(a ⬝ᵥ Y *ᵥ a) * √(b ⬝ᵥ Y *ᵥ b) := by
    rw [← Real.sqrt_mul (quad_nonneg hY a)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (hY.posSemidef.dotProduct_mulVec_sq_le a b))
  have hba : b ⬝ᵥ Y *ᵥ a ≤ √(a ⬝ᵥ Y *ᵥ a) * √(b ⬝ᵥ Y *ᵥ b) := by
    rw [mul_comm, ← Real.sqrt_mul (quad_nonneg hY b)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (hY.posSemidef.dotProduct_mulVec_sq_le b a))
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (quad_nonneg hY a),
    Real.sq_sqrt (quad_nonneg hY b)]
  simp only [mulVec_add, add_dotProduct, dotProduct_add]
  linarith

-- `ψ_Y(x) ≤ ψ_Y(y) + ‖x - y‖_Y`.
private theorem intLatticeDist_le_add (hY : Y.PosDef) (x y : Fin g → ℝ) :
    hY.intLatticeDist x ≤ hY.intLatticeDist y + √((x - y) ⬝ᵥ Y *ᵥ (x - y)) := by
  rw [← sub_le_iff_le_add]
  refine hY.le_intLatticeDist fun m ↦ sub_le_iff_le_add.mpr ?_
  calc hY.intLatticeDist x ≤ √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)) :=
        hY.intLatticeDist_le x m
    _ = √(((x - y) + (y - Int.cast ∘ m)) ⬝ᵥ Y *ᵥ ((x - y) + (y - Int.cast ∘ m))) := by
        rw [sub_add_sub_cancel]
    _ ≤ √((x - y) ⬝ᵥ Y *ᵥ (x - y)) + √((y - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (y - Int.cast ∘ m)) :=
        sqrt_quad_add_le hY _ _
    _ = _ := add_comm _ _

-- The distance to the integer lattice is continuous, as `|ψ_Y(x) - ψ_Y(y)| ≤ ‖x - y‖_Y`.
theorem continuous_intLatticeDist (hY : Y.PosDef) : Continuous hY.intLatticeDist := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have h1 : Continuous fun y : Fin g → ℝ ↦ √((x - y) ⬝ᵥ Y *ᵥ (x - y)) := by fun_prop
  have h2 : Continuous fun y : Fin g → ℝ ↦ √((y - x) ⬝ᵥ Y *ᵥ (y - x)) := by fun_prop
  have h1x := h1.tendsto x
  have h2x := h2.tendsto x
  simp only [sub_self, zero_dotProduct, Real.sqrt_zero] at h1x h2x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_const_nhds.sub h1x)
    (by simpa only [add_zero] using tendsto_const_nhds.add h2x) (fun y ↦ ?_) (fun y ↦ ?_)
  · exact sub_le_iff_le_add.mpr (hY.intLatticeDist_le_add x y)
  · exact hY.intLatticeDist_le_add y x

-- The distance to the integer lattice is `ℤ^g`-periodic: `ψ_Y(x + k) = ψ_Y(x)` for `k ∈ ℤ^g`.
theorem intLatticeDist_add_intCast (hY : Y.PosDef) (x : Fin g → ℝ) (k : Fin g → ℤ) :
    hY.intLatticeDist (x + Int.cast ∘ k) = hY.intLatticeDist x := by
  refine le_antisymm (hY.le_intLatticeDist fun m ↦ ?_) (hY.le_intLatticeDist fun m ↦ ?_)
  · have e : x + Int.cast ∘ k - Int.cast ∘ (m + k) = x - Int.cast ∘ m := by
      ext i; simp
    have h := hY.intLatticeDist_le (x + Int.cast ∘ k) (m + k)
    rwa [e] at h
  · have e : x - Int.cast ∘ (m - k) = x + Int.cast ∘ k - Int.cast ∘ m := by
      ext i; simp; ring
    have h := hY.intLatticeDist_le x (m - k)
    rwa [e] at h

end PosDef

end Matrix
