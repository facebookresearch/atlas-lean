/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Tactic.Ring

/-!
# Periodic FTCS discretization of the one-dimensional heat equation

Spatial steps, periodic grid points, second-difference and update matrices, and
existence of an FTCS evolution with both stencil formulas and matrix recurrence.

Sources: R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial
Differential Equations*, SIAM, 2007, §9.1, pp. 183–184,
https://doi.org/10.1137/1.9780898717839; J. C. Strikwerda, *Finite Difference
Schemes and Partial Differential Equations*, 2nd ed., SIAM, 2004, §6.3,
pp. 139–142, https://doi.org/10.1137/1.9780898717938.
-/

@[expose] public section

namespace MathlibExt.Analysis.PeriodicHeatFTCSWanted

open scoped BigOperators Matrix

/-- For a natural number $N$, the spatial step is $\Delta x=2\pi/N$, with division in $\mathbb R$
total at zero. -/
noncomputable def spatialStep (N : ℕ) : ℝ := 2 * Real.pi / N

/-- For $j\in\mathbb Z/N\mathbb Z$, the grid point is the class of $j.\mathrm{val}\,\Delta x$ in
$\mathbb R/(2\pi\mathbb Z)$, where $\Delta x=2\pi/N$ uses total real division and, for positive $N$,
$j.\mathrm{val}$ is the representative in $\{0,\ldots,N-1\}$. -/
noncomputable def gridPoint (N : ℕ) (j : ZMod N) : AddCircle (2 * Real.pi) :=
  ↑((j.val : ℝ) * spatialStep N)

/-- With row and column indices $i,j\in\mathbb Z/N\mathbb Z$, the real matrix has entry
$D_{ij}=\mathbf 1_{i-j=1}-2\mathbf 1_{i-j=0}+\mathbf 1_{i-j=-1}$. The indicators are added even when
their residues coincide. -/
def secondDifferenceMatrix (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.circulant (fun j =>
    (if j = 1 then 1 else 0) - (if j = 0 then 2 else 0) +
      (if j = -1 then 1 else 0))

/-- The real FTCS update matrix `I + r D₂`. -/
def updateMatrix (N : ℕ) (r : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  1 + r • secondDifferenceMatrix N

private lemma gridPoint_intCast (N : ℕ) [NeZero N] (k : ℤ) :
    gridPoint N (k : ZMod N) =
      (↑((k : ℝ) * spatialStep N) : AddCircle (2 * Real.pi)) := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_iff N k (k : ZMod N)).mp rfl
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hk : (k : ℝ) = ((k : ZMod N).val : ℝ) + (N : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  have hs : (N : ℝ) * spatialStep N = 2 * Real.pi := by
    rw [spatialStep, mul_comm, div_mul_cancel₀ _ hN]
  have hx : (k : ℝ) * spatialStep N =
      ((k : ZMod N).val : ℝ) * spatialStep N + m • (2 * Real.pi) := by
    rw [hk, ← hs, zsmul_eq_mul]
    ring
  rw [gridPoint, hx, AddCircle.coe_add, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

private lemma secondDifference_mulVec (N : ℕ) [NeZero N]
    (v : ZMod N → ℂ) (j : ZMod N) :
    ((secondDifferenceMatrix N).map (fun a : ℝ => (a : ℂ)) *ᵥ v) j =
      v (j + 1) - 2 * v j + v (j - 1) := by
  have h (k a : ZMod N) : j - k = a ↔ k = j - a := by
    simpa only [sub_zero] using
      (sub_eq_sub_iff_sub_eq_sub (a := j) (b := k) (c := a) (d := 0)).trans eq_comm
  have h₁ (k : ZMod N) : j - k = 1 ↔ k = j - 1 := h k 1
  have h₀ (k : ZMod N) : j - k = 0 ↔ k = j := by simp [sub_eq_zero, eq_comm]
  have hneg (k : ZMod N) : j - k = -1 ↔ k = j + 1 := by
    simpa using h k (-1)
  simp only [secondDifferenceMatrix, Matrix.mulVec, dotProduct,
    Matrix.circulant_apply, Matrix.map_apply]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, apply_ite (fun a : ℝ => (a : ℂ)),
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat]
  simp only [sub_mul, add_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₀, hneg]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma update_circulant (N : ℕ) (r : ℝ) :
    ∃ c : ZMod N → ℝ, updateMatrix N r = Matrix.circulant c := by
  refine ⟨Pi.single 0 1 + r • (fun j =>
    (if j = 1 then 1 else 0) - (if j = 0 then 2 else 0) +
      (if j = -1 then 1 else 0)), ?_⟩
  rw [Matrix.circulant_add, Matrix.circulant_single_one, Matrix.circulant_smul]
  rfl

private lemma update_isSymm (N : ℕ) (r : ℝ) : (updateMatrix N r).IsSymm := by
  have hd : (secondDifferenceMatrix N).IsSymm := by
    apply Matrix.circulant_isSymm_iff.mpr
    intro j
    simp only [neg_eq_iff_eq_neg, neg_neg, neg_zero]
    ring
  exact Matrix.isSymm_one.add (hd.smul r)

private lemma update_mulVec (N : ℕ) [NeZero N] (r : ℝ) (v : ZMod N → ℂ)
    (j : ZMod N) :
    ((updateMatrix N r).map (fun a : ℝ => (a : ℂ)) *ᵥ v) j =
      v j + (r : ℂ) * (v (j + 1) - 2 * v j + v (j - 1)) := by
  have hm : (updateMatrix N r).map (fun a : ℝ => (a : ℂ)) =
      1 + (r : ℂ) • (secondDifferenceMatrix N).map (fun a : ℝ => (a : ℂ)) := by
    ext i k
    simp [updateMatrix, Matrix.one_apply, apply_ite]
  rw [hm, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, secondDifference_mulVec]

/-- The forward-time central-space scheme for `u_t = u_xx` on the `2π`-periodic
circle: with `N ≥ 2`, spatial spacing `Δx = 2π / N`, a positive time step `Δt`
and mesh ratio `r = Δt / Δx²`, arbitrary complex initial grid values admit
an evolution satisfying both three-point stencil formulas and the update
`uⁿ⁺¹ = Sᵣ uⁿ`. The mesh ratio is positive since `Δt > 0` and `Δx > 0`.
Here `Sᵣ = I + r D₂` is real symmetric and circulant, and `D₂` acts by the
periodic second difference. Grid positions are taken modulo `2π`.
The supremum norm of a grid vector is the maximum of its component magnitudes.

Sources: R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial
Differential Equations*, SIAM, 2007, §9.1, pp. 183–184,
https://doi.org/10.1137/1.9780898717839; J. C. Strikwerda, *Finite Difference
Schemes and Partial Differential Equations*, 2nd ed., SIAM, 2004, §6.3,
pp. 139–142, https://doi.org/10.1137/1.9780898717938. -/
public theorem periodic_heat_ftcs (N : ℕ) (hN : 2 ≤ N)
    (Δt r : ℝ) (hΔt : 0 < Δt)
    (hRatio : r = Δt / spatialStep N ^ 2) (u₀ : ZMod N → ℂ) :
    letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hN)⟩
    (∀ k : ℤ, gridPoint N (k : ZMod N) =
      (↑((k : ℝ) * spatialStep N) : AddCircle (2 * Real.pi))) ∧
    (∀ (v : ZMod N → ℂ) (j : ZMod N),
      ((secondDifferenceMatrix N).map (fun a : ℝ => (a : ℂ)) *ᵥ v) j =
        v (j + 1) - 2 * v j + v (j - 1)) ∧
    (updateMatrix N r).IsSymm ∧
    (∃ c : ZMod N → ℝ, updateMatrix N r = Matrix.circulant c) ∧
    (∀ v : ZMod N → ℂ, ∃ j : ZMod N,
      ‖v‖ = ‖v j‖ ∧ ∀ k : ZMod N, ‖v k‖ ≤ ‖v‖) ∧
    ∃ u : ℕ → ZMod N → ℂ, u 0 = u₀ ∧
      (∀ (n : ℕ) (j : ZMod N),
        u (n + 1) j = u n j + (r : ℂ) *
          (u n (j + 1) - 2 * u n j + u n (j - 1))) ∧
      (∀ (n : ℕ) (j : ZMod N),
        u (n + 1) j = (r : ℂ) * u n (j - 1) +
          (1 - 2 * (r : ℂ)) * u n j + (r : ℂ) * u n (j + 1)) ∧
      (∀ n : ℕ, u (n + 1) =
        (updateMatrix N r).map (fun a : ℝ => (a : ℂ)) *ᵥ u n) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) hN
  have _hr : 0 < r := by
    have hx : 0 < spatialStep N :=
      div_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hNpos)
    rw [hRatio]
    exact div_pos hΔt (sq_pos_of_pos hx)
  let : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  refine ⟨gridPoint_intCast N, secondDifference_mulVec N, update_isSymm N r,
    update_circulant N r, ?_, ?_⟩
  · intro v
    obtain ⟨⟨j, hj⟩, _⟩ := IsGreatest.pi_norm v
    exact ⟨j, hj.symm, fun k => norm_le_pi_norm v k⟩
  · let S := fun v : ZMod N → ℂ =>
      (updateMatrix N r).map (fun a : ℝ => (a : ℂ)) *ᵥ v
    let u : ℕ → ZMod N → ℂ := fun n => S^[n] u₀
    have hu (n : ℕ) : u (n + 1) = S (u n) := Function.iterate_succ_apply' S n u₀
    have hf (n : ℕ) (j : ZMod N) : u (n + 1) j = u n j + (r : ℂ) *
        (u n (j + 1) - 2 * u n j + u n (j - 1)) := by
      rw [hu]
      exact update_mulVec N r (u n) j
    refine ⟨u, rfl, hf, ?_, hu⟩
    intro n j
    rw [hf]
    ring

end MathlibExt.Analysis.PeriodicHeatFTCSWanted
