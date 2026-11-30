/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Distance to the integer lattice and inhomogeneous minimum of a positive definite matrix

Let `Y` be a real symmetric positive definite `g × g` matrix (`Matrix.PosDef`), and give `ℝ^g`
the euclidean norm `‖x‖_Y = √(ᵗx Y x)`. This module defines:

* `Matrix.PosDef.intLatticeDist`: the distance `ψ_Y(x) = inf_{m ∈ ℤ^g} ‖x - m‖_Y` from `x ∈ ℝ^g`
  to the lattice `ℤ^g`, the infimum of `‖x - m‖_Y` over integer vectors `m`;
* `Matrix.PosDef.inhomogeneousMinimum`: the inhomogeneous minimum `μ(Y) = sup_{x ∈ ℝ^g} ψ_Y(x)`,
  the supremum over real vectors `x` of the distance `ψ_Y(x)` to the lattice `ℤ^g`.

They are written with `⨅` and `⨆` in `ℝ`. The basic API shows that they are genuine bounds:
`ψ_Y` is nonnegative, at most `‖x - m‖_Y` for every `m`, and bounded above by
`√(∑ᵢ ∑ⱼ |Y i j|)`, so that `μ(Y)` is a finite supremum, at least every `ψ_Y(x)`.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2,
Définitions, p. 3.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

namespace PosDef

/-- The **distance to the integer lattice** for a real positive definite `g × g` matrix `Y`:
for `x ∈ ℝ^g`, `ψ_Y(x) = inf_{m ∈ ℤ^g} ‖x - m‖_Y` is the infimum of `‖x - m‖_Y` over integer
vectors `m`, for the euclidean norm `‖x‖_Y = √(ᵗx Y x)`. It is written as `⨅ m, ‖x - m‖_Y` in `ℝ`.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2,
Définitions, p. 3. -/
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

end PosDef

end Matrix
