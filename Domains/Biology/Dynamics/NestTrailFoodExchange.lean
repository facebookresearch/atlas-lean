/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.PlanarCompetitive
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Constructions
import Mathlib.Topology.Continuous
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global stability of the nest–trail food-exchange model

For positive constant rates `α`, `β`, `γ` and positive trail and nest populations `M`, `N`,
the vector field `field` on the closed unit square `square` has the unique equilibrium
`equilibrium`: every initial point in the square has a solution on `[0, ∞)`, every solution
on `[0, T]` that starts in the square stays in it, every solution on `[0, ∞)` that starts
in the square converges to the equilibrium, and such a solution with a positive period
equals the equilibrium for all nonnegative times. The square is positively invariant by the
inward-pointing criterion;
convergence follows from the Hirsch planar competitive-systems theorem, since the field is
competitive on the positive quadrant, combined with a barrier comparison giving eventual
uniform positivity of both coordinates.

Source: A. Valentine, D. M. Gordon and A. Bizyaeva, "Mixed-feedback oscillations in the foraging
dynamics of arboreal turtle ants", 2025 IEEE 64th Conference on Decision and Control (CDC),
3806–3811, Section 2 and Theorems 3.1, 4.1–4.2, doi:10.1109/cdc57313.2025.11312995
(arXiv:2504.11551).
-/

@[expose] public section

namespace WantedExt.Biology.NestTrailFoodExchangeWanted

open Filter Topology

/-- Receiver and supplier fractions `(R, S)` in the closed unit square. -/
def square : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The constant-rate nest–trail food-exchange vector field, sending `(R, S)` to
`(α(1 - R) - β(M/N)RS, γ(1 - S) - β(N/M)RS)`. -/
noncomputable def field (α β γ M N : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (α * (1 - x.1) - β * (M / N) * x.1 * x.2,
    γ * (1 - x.2) - β * (N / M) * x.1 * x.2)

/-- The point `(R*, S*)` with `S* = (A - B - 1 + √((A - B - 1)² + 4AB)) / (2A)` and
`R* = B(1 - S*)/S*`, where `A = γM²/(αN²)` and `B = γM/(βN)`. -/
noncomputable def equilibrium (α β γ M N : ℝ) : ℝ × ℝ :=
  let A := γ * M ^ 2 / (α * N ^ 2)
  let B := γ * M / (β * N)
  let S := (A - B - 1 + Real.sqrt ((A - B - 1) ^ 2 + 4 * A * B)) / (2 * A)
  (B * (1 - S) / S, S)

/-- The interaction coefficient `β * (M / N)` in the receiver equation. -/
private noncomputable def k1 (β M N : ℝ) : ℝ := β * (M / N)

/-- The interaction coefficient `β * (N / M)` in the supplier equation. -/
private noncomputable def k2 (β M N : ℝ) : ℝ := β * (N / M)

/-- The ratio `A = γM²/(αN²)` in the equilibrium formula. -/
private noncomputable def Acoef (α γ M N : ℝ) : ℝ := γ * M ^ 2 / (α * N ^ 2)

/-- The ratio `B = γM/(βN)` in the equilibrium formula. -/
private noncomputable def Bcoef (β γ M N : ℝ) : ℝ := γ * M / (β * N)

/-- The equilibrium supplier fraction `S*`. -/
private noncomputable def Sstar (α β γ M N : ℝ) : ℝ :=
  (Acoef α γ M N - Bcoef β γ M N - 1 +
    Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
      4 * Acoef α γ M N * Bcoef β γ M N)) / (2 * Acoef α γ M N)

/-- The equilibrium receiver fraction `R* = B(1 - S*)/S*`. -/
private noncomputable def Rstar (α β γ M N : ℝ) : ℝ :=
  Bcoef β γ M N * (1 - Sstar α β γ M N) / Sstar α β γ M N

private theorem pos_k1 (β M N : ℝ) (hβ : 0 < β) (hM : 0 < M) (hN : 0 < N) :
    0 < k1 β M N := by
  unfold k1
  positivity

private theorem pos_k2 (β M N : ℝ) (hβ : 0 < β) (hM : 0 < M) (hN : 0 < N) :
    0 < k2 β M N := by
  unfold k2
  positivity

private theorem pos_A (α γ M N : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hM : 0 < M)
    (hN : 0 < N) : 0 < Acoef α γ M N := by
  unfold Acoef
  positivity

private theorem pos_B (β γ M N : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (hM : 0 < M)
    (hN : 0 < N) : 0 < Bcoef β γ M N := by
  unfold Bcoef
  positivity

private theorem equilibrium_eq (α β γ M N : ℝ) :
    equilibrium α β γ M N = (Rstar α β γ M N, Sstar α β γ M N) := rfl

private theorem mem_square_iff (x : ℝ × ℝ) :
    x ∈ square ↔ x.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.2 ∈ Set.Icc (0 : ℝ) 1 :=
  Set.mem_prod

private theorem disc_nonneg (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) :
    0 ≤ (Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
      4 * Acoef α γ M N * Bcoef β γ M N := by
  have hA := pos_A α γ M N hα hγ hM hN
  have hB := pos_B β γ M N hβ hγ hM hN
  positivity

private theorem sqrtD_gt_abs (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) :
    |Acoef α γ M N - Bcoef β γ M N - 1| <
      Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
        4 * Acoef α γ M N * Bcoef β γ M N) := by
  have hA := pos_A α γ M N hα hγ hM hN
  have hB := pos_B β γ M N hβ hγ hM hN
  have hlt : (Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 <
      (Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
        4 * Acoef α γ M N * Bcoef β γ M N := by
    have hpos : 0 < 4 * Acoef α γ M N * Bcoef β γ M N := by positivity
    linarith
  rw [← Real.sqrt_sq_eq_abs (Acoef α γ M N - Bcoef β γ M N - 1)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt

private theorem Sstar_pos (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) : 0 < Sstar α β γ M N := by
  have hA := pos_A α γ M N hα hγ hM hN
  have hsqrt := sqrtD_gt_abs α β γ M N hα hβ hγ hM hN
  have h2 : -(Acoef α γ M N - Bcoef β γ M N - 1) <
      Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
        4 * Acoef α γ M N * Bcoef β γ M N) :=
    lt_of_le_of_lt (neg_le_abs _) hsqrt
  unfold Sstar
  refine div_pos ?_ (by positivity)
  linarith

private theorem Sstar_lt_one (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) : Sstar α β γ M N < 1 := by
  have hA := pos_A α γ M N hα hγ hM hN
  have hB := pos_B β γ M N hβ hγ hM hN
  have hsum : 0 < Acoef α γ M N + Bcoef β γ M N + 1 := by positivity
  have hsq : (Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
      4 * Acoef α γ M N * Bcoef β γ M N <
      (Acoef α γ M N + Bcoef β γ M N + 1) ^ 2 := by
    have e : (Acoef α γ M N + Bcoef β γ M N + 1) ^ 2 -
        ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
          4 * Acoef α γ M N * Bcoef β γ M N) = 4 * Acoef α γ M N := by
      ring
    have h4A : 0 < 4 * Acoef α γ M N := by positivity
    linarith
  have hsqrt := (Real.sqrt_lt' hsum).mpr hsq
  unfold Sstar
  rw [div_lt_one (by positivity)]
  linarith

private theorem Rstar_pos (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) : 0 < Rstar α β γ M N := by
  have hB := pos_B β γ M N hβ hγ hM hN
  have hS := Sstar_pos α β γ M N hα hβ hγ hM hN
  have hS1 := Sstar_lt_one α β γ M N hα hβ hγ hM hN
  unfold Rstar
  refine div_pos (mul_pos hB ?_) hS
  linarith

private theorem k1B_eq (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β) (hM : 0 < M)
    (hN : 0 < N) : k1 β M N * Bcoef β γ M N = Acoef α γ M N * α := by
  have hN' : N ≠ 0 := ne_of_gt hN
  have hβN : β * N ≠ 0 := mul_ne_zero (ne_of_gt hβ) hN'
  have hαN : α * N ^ 2 ≠ 0 := mul_ne_zero (ne_of_gt hα) (pow_ne_zero 2 hN')
  unfold k1 Bcoef Acoef
  field_simp

private theorem k2B_eq (β γ M N : ℝ) (hβ : 0 < β) (hM : 0 < M) (hN : 0 < N) :
    k2 β M N * Bcoef β γ M N = γ := by
  have hM' : M ≠ 0 := ne_of_gt hM
  have hβN : β * N ≠ 0 := mul_ne_zero (ne_of_gt hβ) (ne_of_gt hN)
  unfold k2 Bcoef
  field_simp

private theorem quad_discrim_eq (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) :
    discrim (Acoef α γ M N) (-(Acoef α γ M N - Bcoef β γ M N - 1))
        (-(Bcoef β γ M N)) =
      Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
          4 * Acoef α γ M N * Bcoef β γ M N) *
        Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
          4 * Acoef α γ M N * Bcoef β γ M N) := by
  have hsq := Real.mul_self_sqrt
    (disc_nonneg α β γ M N hα hβ hγ hM hN)
  unfold discrim
  linear_combination -hsq

private theorem quad_iff (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) (x : ℝ) :
    Acoef α γ M N * (x * x) + (-(Acoef α γ M N - Bcoef β γ M N - 1)) * x +
        (-(Bcoef β γ M N)) = 0 ↔
      x = Sstar α β γ M N ∨
        x = ((Acoef α γ M N - Bcoef β γ M N - 1) -
          Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
            4 * Acoef α γ M N * Bcoef β γ M N)) / (2 * Acoef α γ M N) := by
  have hA' : Acoef α γ M N ≠ 0 :=
    ne_of_gt (pos_A α γ M N hα hγ hM hN)
  have hdisc := quad_discrim_eq α β γ M N hα hβ hγ hM hN
  have hS : Sstar α β γ M N =
      (-(-(Acoef α γ M N - Bcoef β γ M N - 1)) +
        Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
          4 * Acoef α γ M N * Bcoef β γ M N)) / (2 * Acoef α γ M N) := by
    unfold Sstar
    rw [neg_neg]
  have hR : (-(-(Acoef α γ M N - Bcoef β γ M N - 1)) -
      Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
        4 * Acoef α γ M N * Bcoef β γ M N)) / (2 * Acoef α γ M N) =
      ((Acoef α γ M N - Bcoef β γ M N - 1) -
        Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
          4 * Acoef α γ M N * Bcoef β γ M N)) / (2 * Acoef α γ M N) := by
    rw [neg_neg]
  have hiff := quadratic_eq_zero_iff (K := ℝ) (a := Acoef α γ M N)
    (b := -(Acoef α γ M N - Bcoef β γ M N - 1)) (c := -(Bcoef β γ M N))
    (s := Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
      4 * Acoef α γ M N * Bcoef β γ M N)) (x := x) hA' hdisc
  rw [hiff, ← hS, hR]

private theorem RSstar_eq (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) :
    Rstar α β γ M N * Sstar α β γ M N =
      Bcoef β γ M N * (1 - Sstar α β γ M N) := by
  have hS := Sstar_pos α β γ M N hα hβ hγ hM hN
  have hS' : Sstar α β γ M N ≠ 0 := ne_of_gt hS
  unfold Rstar
  field_simp

private theorem field_equilibrium (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) :
    field α β γ M N (equilibrium α β γ M N) = 0 := by
  have hS := Sstar_pos α β γ M N hα hβ hγ hM hN
  have hS' : Sstar α β γ M N ≠ 0 := ne_of_gt hS
  have hquad : Acoef α γ M N * Sstar α β γ M N ^ 2 -
      (Acoef α γ M N - Bcoef β γ M N - 1) * Sstar α β γ M N -
      Bcoef β γ M N = 0 := by
    have hroot := (quad_iff α β γ M N hα hβ hγ hM hN
      (Sstar α β γ M N)).mpr (Or.inl rfl)
    linear_combination hroot
  have hRS := RSstar_eq α β γ M N hα hβ hγ hM hN
  have hk1B := k1B_eq α β γ M N hα hβ hM hN
  have hk2B := k2B_eq β γ M N hβ hM hN
  rw [equilibrium_eq]
  refine Prod.ext ?_ ?_
  · have hmul : Sstar α β γ M N *
        (α * (1 - Rstar α β γ M N) -
          k1 β M N * Rstar α β γ M N * Sstar α β γ M N) = 0 := by
      linear_combination α * hquad +
        (-α - k1 β M N * Sstar α β γ M N) * hRS +
        (-(Sstar α β γ M N * (1 - Sstar α β γ M N))) * hk1B
    have h1 : α * (1 - Rstar α β γ M N) -
        k1 β M N * Rstar α β γ M N * Sstar α β γ M N = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hS'
    exact h1
  · have h2 : γ * (1 - Sstar α β γ M N) -
        k2 β M N * Rstar α β γ M N * Sstar α β γ M N = 0 := by
      linear_combination (-(1 - Sstar α β γ M N)) * hk2B + (-k2 β M N) * hRS
    exact h2

private theorem Rstar_lt_one (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) : Rstar α β γ M N < 1 := by
  have hk1 := pos_k1 β M N hβ hM hN
  have hR := Rstar_pos α β γ M N hα hβ hγ hM hN
  have hS := Sstar_pos α β γ M N hα hβ hγ hM hN
  have hfield := field_equilibrium α β γ M N hα hβ hγ hM hN
  have hcomp : α * (1 - Rstar α β γ M N) -
      k1 β M N * Rstar α β γ M N * Sstar α β γ M N = 0 :=
    congrArg Prod.fst hfield
  have e1 : α * (1 - Rstar α β γ M N) =
      k1 β M N * Rstar α β γ M N * Sstar α β γ M N := by linarith
  have hpos : 0 < α * (1 - Rstar α β γ M N) := by
    rw [e1]
    positivity
  have hneg : 0 < 1 - Rstar α β γ M N := by
    by_contra hcon
    have hnn : 1 - Rstar α β γ M N ≤ 0 := le_of_not_gt hcon
    have hle : α * (1 - Rstar α β γ M N) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα.le hnn
    linarith
  linarith

private theorem mem_square_equilibrium (α β γ M N : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) :
    equilibrium α β γ M N ∈ square := by
  have hR := Rstar_pos α β γ M N hα hβ hγ hM hN
  have hR1 := Rstar_lt_one α β γ M N hα hβ hγ hM hN
  have hS := Sstar_pos α β γ M N hα hβ hγ hM hN
  have hS1 := Sstar_lt_one α β γ M N hα hβ hγ hM hN
  rw [equilibrium_eq]
  exact Set.mk_mem_prod ⟨le_of_lt hR, le_of_lt hR1⟩ ⟨le_of_lt hS, le_of_lt hS1⟩

private theorem eq_equilibrium_of_field_eq_zero (α β γ M N : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) (x : ℝ × ℝ)
    (hx : x ∈ square) (hfx : field α β γ M N x = 0) :
    x = equilibrium α β γ M N := by
  have hA := pos_A α γ M N hα hγ hM hN
  have hk1B := k1B_eq α β γ M N hα hβ hM hN
  have hk2B := k2B_eq β γ M N hβ hM hN
  have hSstar := Sstar_pos α β γ M N hα hβ hγ hM hN
  have hsqrt := sqrtD_gt_abs α β γ M N hα hβ hγ hM hN
  obtain ⟨⟨hR0, hR1⟩, ⟨hS0, hS1⟩⟩ := (mem_square_iff x).mp hx
  have heq1 : α * (1 - x.1) - k1 β M N * x.1 * x.2 = 0 :=
    congrArg Prod.fst hfx
  have heq2 : γ * (1 - x.2) - k2 β M N * x.1 * x.2 = 0 :=
    congrArg Prod.snd hfx
  have hk2' : k2 β M N ≠ 0 := ne_of_gt (pos_k2 β M N hβ hM hN)
  have hRS : x.1 * x.2 = Bcoef β γ M N * (1 - x.2) := by
    have hk2eq : k2 β M N * (x.1 * x.2) -
        k2 β M N * (Bcoef β γ M N * (1 - x.2)) = 0 := by
      linear_combination -heq2 + (-(1 - x.2)) * hk2B
    have hfac : k2 β M N * (x.1 * x.2 - Bcoef β γ M N * (1 - x.2)) = 0 := by
      linear_combination hk2eq
    have hzero : x.1 * x.2 - Bcoef β γ M N * (1 - x.2) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hk2'
    linarith
  have hquad : Acoef α γ M N * x.2 ^ 2 -
      (Acoef α γ M N - Bcoef β γ M N - 1) * x.2 - Bcoef β γ M N = 0 := by
    have hmul : α * (Acoef α γ M N * x.2 ^ 2 -
        (Acoef α γ M N - Bcoef β γ M N - 1) * x.2 - Bcoef β γ M N) = 0 := by
      linear_combination x.2 * heq1 + (α + k1 β M N * x.2) * hRS +
        (x.2 * (1 - x.2)) * hk1B
    have hα' : α ≠ 0 := ne_of_gt hα
    exact (mul_eq_zero.mp hmul).resolve_left hα'
  have hroot : Acoef α γ M N * (x.2 * x.2) +
      (-(Acoef α γ M N - Bcoef β γ M N - 1)) * x.2 +
      (-(Bcoef β γ M N)) = 0 := by
    linear_combination hquad
  rcases (quad_iff α β γ M N hα hβ hγ hM hN x.2).mp hroot with hSeq' | hneg
  · have hS' : Sstar α β γ M N ≠ 0 := ne_of_gt hSstar
    have hRSeq : Rstar α β γ M N * Sstar α β γ M N =
        Bcoef β γ M N * (1 - Sstar α β γ M N) :=
      RSstar_eq α β γ M N hα hβ hγ hM hN
    have hReq : x.1 = Rstar α β γ M N := by
      have hmul : x.1 * Sstar α β γ M N =
          Rstar α β γ M N * Sstar α β γ M N := by
        rw [hSeq'] at hRS
        linarith
      exact mul_right_cancel₀ hS' hmul
    rw [equilibrium_eq]
    exact Prod.ext hReq hSeq'
  · have hnum : (Acoef α γ M N - Bcoef β γ M N - 1) -
        Real.sqrt ((Acoef α γ M N - Bcoef β γ M N - 1) ^ 2 +
          4 * Acoef α γ M N * Bcoef β γ M N) < 0 := by
      have hle : Acoef α γ M N - Bcoef β γ M N - 1 ≤
          |Acoef α γ M N - Bcoef β γ M N - 1| := le_abs_self _
      linarith
    have hden : 0 < 2 * Acoef α γ M N := by positivity
    have hSneg : x.2 < 0 := by
      rw [hneg]
      exact div_neg_of_neg_of_pos hnum hden
    exact absurd hSneg (not_lt_of_ge hS0)

/-- The receiver rate as a function of the two fractions. -/
private noncomputable def Rdot (α β M N R S : ℝ) : ℝ :=
  α * (1 - R) - k1 β M N * R * S

/-- The supplier rate as a function of the two fractions. -/
private noncomputable def Sdot (β γ M N R S : ℝ) : ℝ :=
  γ * (1 - S) - k2 β M N * R * S

/-- The food-exchange field on `Fin 2 → ℝ`, mirroring `field` on `ℝ × ℝ`. -/
private noncomputable def F (α β γ M N : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Rdot α β M N (z 0) (z 1), Sdot β γ M N (z 0) (z 1)]

/-- The identification of `Fin 2 → ℝ` with `ℝ × ℝ`. -/
private noncomputable abbrev prodEquiv : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.finTwoArrow ℝ ℝ

private theorem F_prodEquiv (α β γ M N : ℝ) (z : Fin 2 → ℝ) :
    prodEquiv (F α β γ M N z) = field α β γ M N (prodEquiv z) := rfl

private theorem F_prodEquiv_symm (α β γ M N : ℝ) (x : ℝ × ℝ) :
    prodEquiv.symm (field α β γ M N x) = F α β γ M N (prodEquiv.symm x) := rfl

private theorem mem_box_of_mem_square (x : ℝ × ℝ) (hx : x ∈ square) :
    prodEquiv.symm x ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
  obtain ⟨⟨hR0, hR1⟩, ⟨hS0, hS1⟩⟩ := (mem_square_iff x).mp hx
  constructor
  · intro i
    fin_cases i
    · exact hR0
    · exact hS0
  · intro i
    fin_cases i
    · exact hR1
    · exact hS1

private theorem mem_square_of_mem_box (z : Fin 2 → ℝ)
    (hz : z ∈ Set.Icc (0 : Fin 2 → ℝ) 1) : prodEquiv z ∈ square := by
  obtain ⟨hlo, hhi⟩ := hz
  rw [mem_square_iff]
  exact ⟨⟨hlo 0, hhi 0⟩, ⟨hlo 1, hhi 1⟩⟩

private theorem integralCurveOn_symm (α β γ M N : ℝ) {s : Set ℝ}
    {z : ℝ → ℝ × ℝ} (h : IsIntegralCurveOn z (fun _ => field α β γ M N) s) :
    IsIntegralCurveOn (fun t => prodEquiv.symm (z t))
      (fun _ => F α β γ M N) s := by
  intro t ht
  have hz := h t ht
  have he : HasFDerivAt (⇑prodEquiv.symm)
      (prodEquiv.symm.toContinuousLinearMap) (z t) := by
    simpa only [ContinuousLinearEquiv.coe_coe] using
      ContinuousLinearMap.hasFDerivAt (prodEquiv.symm.toContinuousLinearMap)
  have hcomp := HasFDerivAt.comp_hasDerivWithinAt t he hz
  have hcomm : (prodEquiv.symm.toContinuousLinearMap) (field α β γ M N (z t)) =
      F α β γ M N (prodEquiv.symm (z t)) := by
    simpa only [ContinuousLinearEquiv.coe_coe] using
      F_prodEquiv_symm α β γ M N (z t)
  rw [hcomm] at hcomp
  exact hcomp

private theorem hasDerivAt_prodEquiv (α β γ M N : ℝ)
    {u : ℝ → Fin 2 → ℝ} {t : ℝ}
    (h : HasDerivAt u (F α β γ M N (u t)) t) :
    HasDerivAt (fun t => prodEquiv (u t))
      (field α β γ M N (prodEquiv (u t))) t := by
  have he : HasFDerivAt (⇑prodEquiv)
      (prodEquiv.toContinuousLinearMap) (u t) := by
    simpa only [ContinuousLinearEquiv.coe_coe] using
      ContinuousLinearMap.hasFDerivAt (prodEquiv.toContinuousLinearMap)
  have hcomp := HasFDerivAt.comp_hasDerivAt t he h
  have hcomm : (prodEquiv.toContinuousLinearMap) (F α β γ M N (u t)) =
      field α β γ M N (prodEquiv (u t)) := by
    simpa only [ContinuousLinearEquiv.coe_coe] using
      F_prodEquiv α β γ M N (u t)
  rw [hcomm] at hcomp
  exact hcomp

private theorem F_zero (α β γ M N : ℝ) (z : Fin 2 → ℝ) :
    F α β γ M N z 0 = Rdot α β M N (z 0) (z 1) := rfl

private theorem F_one (α β γ M N : ℝ) (z : Fin 2 → ℝ) :
    F α β γ M N z 1 = Sdot β γ M N (z 0) (z 1) := rfl

private theorem vec_eq (z : Fin 2 → ℝ) : z = ![z 0, z 1] := by
  funext i
  fin_cases i <;> rfl

private theorem contDiff_F (α β γ M N : ℝ) : ContDiff ℝ 1 (F α β γ M N) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ 1 (fun z : Fin 2 → ℝ => Rdot α β M N (z 0) (z 1))
    unfold Rdot k1
    fun_prop
  · change ContDiff ℝ 1 (fun z : Fin 2 → ℝ => Sdot β γ M N (z 0) (z 1))
    unfold Sdot k2
    fun_prop

private theorem locallyLipschitz_F (α β γ M N : ℝ) :
    LocallyLipschitz (F α β γ M N) :=
  (contDiff_F α β γ M N).locallyLipschitz

private theorem lipschitzOn_box (α β γ M N : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (F α β γ M N)
      (Set.Icc (0 : Fin 2 → ℝ) 1) :=
  (contDiff_F α β γ M N).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc

/-- The Jacobian matrix of the food-exchange field. -/
private noncomputable def J (α β γ M N R S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-α - k1 β M N * S, -(k1 β M N * R)],
    ![-(k2 β M N * S), -γ - k2 β M N * R]]

private theorem hasFDerivAt_F (α β γ M N R S : ℝ) :
    HasFDerivAt (F α β γ M N)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (J α β γ M N R S))) ![R, S] := by
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (![R, S] : Fin 2 → ℝ)
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (![R, S] : Fin 2 → ℝ)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun z : Fin 2 → ℝ => Rdot α β M N (z 0) (z 1)) _ _
    simp only [Rdot]
    refine (((hX.const_sub 1).const_mul α).fun_sub
      ((hX.const_mul (k1 β M N)).fun_mul hY)).congr_fderiv ?_
    ext v
    conv_rhs => change (Matrix.mulVec (J α β γ M N R S) v) 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, J]
    ring
  · change HasFDerivAt (fun z : Fin 2 → ℝ => Sdot β γ M N (z 0) (z 1)) _ _
    simp only [Sdot]
    refine (((hY.const_sub 1).const_mul γ).fun_sub
      ((hX.const_mul (k2 β M N)).fun_mul hY)).congr_fderiv ?_
    ext v
    conv_rhs => change (Matrix.mulVec (J α β γ M N R S) v) 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, J]
    ring

private theorem competitive (α β γ M N : ℝ) (hβ : 0 < β) (hM : 0 < M)
    (hN : 0 < N) :
    ∀ z ∈ {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1},
      fderiv ℝ (F α β γ M N) z (Pi.single 1 1) 0 ≤ 0 ∧
        fderiv ℝ (F α β γ M N) z (Pi.single 0 1) 1 ≤ 0 := by
  intro z hz
  have hf := hasFDerivAt_F α β γ M N (z 0) (z 1)
  rw [← vec_eq z] at hf
  rw [hf.fderiv]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  have e₁ : Matrix.mulVec (J α β γ M N (z 0) (z 1)) (Pi.single 1 1) 0 =
      -(k1 β M N * z 0) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, J]
  have e₂ : Matrix.mulVec (J α β γ M N (z 0) (z 1)) (Pi.single 0 1) 1 =
      -(k2 β M N * z 1) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, J]
  rw [e₁, e₂]
  have hk1 := pos_k1 β M N hβ hM hN
  have hk2 := pos_k2 β M N hβ hM hN
  have hz0 := hz.1
  have hz1 := hz.2
  constructor <;> simp only [neg_nonpos] <;> positivity

private theorem inward (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) :
    ∀ y ∈ Set.Icc (0 : Fin 2 → ℝ) 1, ∀ i,
      (y i = (0 : Fin 2 → ℝ) i → 0 ≤ F α β γ M N y i) ∧
        (y i = (1 : Fin 2 → ℝ) i → F α β γ M N y i ≤ 0) := by
  intro y hy i
  have hlo : (0 : Fin 2 → ℝ) ≤ y := hy.1
  have hy0 : 0 ≤ y 0 := hlo 0
  have hy1 : 0 ≤ y 1 := hlo 1
  have hk1 := pos_k1 β M N hβ hM hN
  have hk2 := pos_k2 β M N hβ hM hN
  fin_cases i
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : y 0 = 0 := h
      change 0 ≤ Rdot α β M N (y 0) (y 1)
      rw [h']
      simpa [Rdot] using hα.le
    · have h' : y 0 = 1 := h
      change F α β γ M N y 0 ≤ 0
      rw [F_zero, h']
      have hneg : 0 ≤ k1 β M N * y 1 := mul_nonneg hk1.le hy1
      unfold Rdot
      linarith
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : y 1 = 0 := h
      change 0 ≤ Sdot β γ M N (y 0) (y 1)
      rw [h']
      simpa [Sdot] using hγ.le
    · have h' : y 1 = 1 := h
      change F α β γ M N y 1 ≤ 0
      rw [F_one, h']
      have hneg : 0 ≤ k2 β M N * y 0 := mul_nonneg hk2.le hy0
      unfold Sdot
      linarith

private theorem exists_solution (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) (x₀ : ℝ × ℝ)
    (hx₀ : x₀ ∈ square) :
    ∃ z : ℝ → ℝ × ℝ,
      z 0 = x₀ ∧ IsIntegralCurveOn z (fun _ => field α β γ M N) (Set.Ici 0) := by
  obtain ⟨K, hK⟩ := lipschitzOn_box α β γ M N
  have hlohi : (0 : Fin 2 → ℝ) ≤ 1 := fun _ => zero_le_one
  have hx₀box : prodEquiv.symm x₀ ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    mem_box_of_mem_square x₀ hx₀
  obtain ⟨u, hu0, -, hu⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    hlohi hK (inward α β γ M N hα hβ hγ hM hN) 0 hx₀box
  refine ⟨fun t => prodEquiv (u t), ?_, ?_⟩
  · simp only [hu0, prodEquiv.apply_symm_apply]
  · intro t ht
    exact (hasDerivAt_prodEquiv α β γ M N (hu t ht)).hasDerivWithinAt

private theorem invariant_Icc (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) (T : ℝ)
    (z : ℝ → ℝ × ℝ) (hz : IsIntegralCurveOn z (fun _ => field α β γ M N)
      (Set.Icc 0 T)) (hz0 : z 0 ∈ square) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    z t ∈ square := by
  have hlohi : (0 : Fin 2 → ℝ) ≤ 1 := fun _ => zero_le_one
  have hu := integralCurveOn_symm α β γ M N hz
  have hu0 := mem_box_of_mem_square (z 0) hz0
  have hmaps := MathlibExt.Analysis.ODE.mapsTo_Icc_of_inward hlohi
    (locallyLipschitz_F α β γ M N) (inward α β γ M N hα hβ hγ hM hN) hu hu0
  have hmem : (fun t => prodEquiv.symm (z t)) t ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    hmaps ht
  have hsq := mem_square_of_mem_box (prodEquiv.symm (z t)) hmem
  exact hsq

private theorem mem_square_of_mem_Ici (α β γ M N : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) (z : ℝ → ℝ × ℝ)
    (hz : IsIntegralCurveOn z (fun _ => field α β γ M N) (Set.Ici 0))
    (hz0 : z 0 ∈ square) (t : ℝ) (ht : 0 ≤ t) : z t ∈ square :=
  invariant_Icc α β γ M N hα hβ hγ hM hN t z
    (hz.mono Set.Icc_subset_Ici_self) hz0 t ⟨ht, le_rfl⟩

/-- Eventual uniform lower bound for the receiver fraction. -/
private noncomputable def lowR (α β M N : ℝ) : ℝ := α / (2 * (α + k1 β M N))

/-- Eventual uniform lower bound for the supplier fraction. -/
private noncomputable def lowS (β γ M N : ℝ) : ℝ := γ / (2 * (γ + k2 β M N))

private theorem pos_lowR (α β M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hM : 0 < M) (hN : 0 < N) : 0 < lowR α β M N := by
  have hk1 := pos_k1 β M N hβ hM hN
  unfold lowR
  positivity

private theorem pos_lowS (β γ M N : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (hM : 0 < M) (hN : 0 < N) : 0 < lowS β γ M N := by
  have hk2 := pos_k2 β M N hβ hM hN
  unfold lowS
  positivity

private theorem eventually_R_ge (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) (z : ℝ → ℝ × ℝ)
    (hz : IsIntegralCurveOn z (fun _ => field α β γ M N) (Set.Ici 0))
    (hz0 : z 0 ∈ square) : ∀ᶠ t in atTop, lowR α β M N ≤ (z t).1 := by
  have hk1 := pos_k1 β M N hβ hM hN
  have hmem := mem_square_of_mem_Ici α β γ M N hα hβ hγ hM hN z hz hz0
  have hck : α + k1 β M N ≠ 0 := ne_of_gt (by positivity)
  have hL : (α + k1 β M N) * lowR α β M N = α / 2 := by
    unfold lowR
    field_simp
  apply MathlibExt.Analysis.ODE.BarrierDissipation.eventually_ge_of_deriv_ge
    (t₀ := 0) (L := lowR α β M N) (c := α / 2) (f := fun t => (z t).1)
    (f' := fun t => (field α β γ M N (z t)).1)
  · positivity
  · intro t ht
    have hw := hz t (le_of_lt ht)
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
    have hd := hw.hasDerivAt hnhds
    exact HasFDerivAt.comp_hasDerivAt t
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z t)) hd
  · intro t ht hle
    have hRt := hmem t ht.le
    obtain ⟨⟨hR0, -⟩, ⟨-, hS1⟩⟩ := (mem_square_iff (z t)).mp hRt
    have hle1 : k1 β M N * (z t).1 * (z t).2 ≤ k1 β M N * (z t).1 * 1 :=
      mul_le_mul_of_nonneg_left hS1 (mul_nonneg hk1.le hR0)
    rw [mul_one] at hle1
    have hle2 : (α + k1 β M N) * (z t).1 ≤
        (α + k1 β M N) * lowR α β M N :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hfield : (field α β γ M N (z t)).1 =
        α * (1 - (z t).1) - k1 β M N * (z t).1 * (z t).2 := rfl
    rw [hfield]
    linarith

private theorem eventually_S_ge (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) (z : ℝ → ℝ × ℝ)
    (hz : IsIntegralCurveOn z (fun _ => field α β γ M N) (Set.Ici 0))
    (hz0 : z 0 ∈ square) : ∀ᶠ t in atTop, lowS β γ M N ≤ (z t).2 := by
  have hk2 := pos_k2 β M N hβ hM hN
  have hmem := mem_square_of_mem_Ici α β γ M N hα hβ hγ hM hN z hz hz0
  have hck : γ + k2 β M N ≠ 0 := ne_of_gt (by positivity)
  have hL : (γ + k2 β M N) * lowS β γ M N = γ / 2 := by
    unfold lowS
    field_simp
  apply MathlibExt.Analysis.ODE.BarrierDissipation.eventually_ge_of_deriv_ge
    (t₀ := 0) (L := lowS β γ M N) (c := γ / 2) (f := fun t => (z t).2)
    (f' := fun t => (field α β γ M N (z t)).2)
  · positivity
  · intro t ht
    have hw := hz t (le_of_lt ht)
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
    have hd := hw.hasDerivAt hnhds
    exact HasFDerivAt.comp_hasDerivAt t
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z t)) hd
  · intro t ht hle
    have hRt := hmem t ht.le
    obtain ⟨⟨hR0, hR1⟩, ⟨hS0, -⟩⟩ := (mem_square_iff (z t)).mp hRt
    have hle1 : k2 β M N * (z t).1 * (z t).2 ≤ k2 β M N * 1 * (z t).2 := by
      have h := mul_le_mul_of_nonneg_right hR1 (mul_nonneg hk2.le hS0)
      linarith
    have hle2 : (γ + k2 β M N) * (z t).2 ≤
        (γ + k2 β M N) * lowS β γ M N :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hfield : (field α β γ M N (z t)).2 =
        γ * (1 - (z t).2) - k2 β M N * (z t).1 * (z t).2 := rfl
    rw [hfield]
    linarith

private theorem tendsto_equilibrium (α β γ M N : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) (z : ℝ → ℝ × ℝ)
    (hz : IsIntegralCurveOn z (fun _ => field α β γ M N) (Set.Ici 0))
    (hz0 : z 0 ∈ square) :
    Filter.Tendsto z Filter.atTop (𝓝 (equilibrium α β γ M N)) := by
  have hmem := mem_square_of_mem_Ici α β γ M N hα hβ hγ hM hN z hz hz0
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1
    (eventually_R_ge α β γ M N hα hβ hγ hM hN z hz hz0)
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.1
    (eventually_S_ge α β γ M N hα hβ hγ hM hN z hz hz0)
  set c := max T₁ (max T₂ 1) with hc
  have hc1 : 1 ≤ c := le_max_of_le_right (le_max_right _ _)
  have hcT₁ : T₁ ≤ c := le_max_left _ _
  have hcT₂ : T₂ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcpos : 0 < c := lt_of_lt_of_le one_pos hc1
  set u : ℝ → Fin 2 → ℝ := fun t => prodEquiv.symm (z (t + c)) with hu
  have hzU := integralCurveOn_symm α β γ M N hz
  have hu_int : IsIntegralCurveOn u (fun _ => F α β γ M N) (Set.Ici 0) := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have htc : 0 ≤ t + c := by linarith [hcpos]
    have hwt := hzU (t + c) htc
    have hpos : 0 < t + c := by linarith [hcpos]
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 (t + c) := Ici_mem_nhds hpos
    have hd := hwt.hasDerivAt hnhds
    have hshift := HasDerivAt.comp_add_const t c hd
    exact hshift.hasDerivWithinAt
  have hδR := pos_lowR α β M N hα hβ hM hN
  have hδS := pos_lowS β γ M N hβ hγ hM hN
  set δ := min (lowR α β M N) (lowS β γ M N) with hδ
  have hδpos : 0 < δ := lt_min hδR hδS
  have hK : ∀ t, 0 ≤ t → u t ∈ Set.Icc (fun _ => δ) (fun _ => 1) := by
    intro t ht
    have hR := hT₁ (t + c) (by linarith [hcT₁, ht])
    have hS := hT₂ (t + c) (by linarith [hcT₂, ht])
    have hmem' := hmem (t + c) (by linarith [hcpos, ht])
    obtain ⟨⟨-, hR1⟩, ⟨-, hS1⟩⟩ := (mem_square_iff (z (t + c))).mp hmem'
    constructor
    · intro i
      fin_cases i
      · exact le_trans (min_le_left _ _) hR
      · exact le_trans (min_le_right _ _) hS
    · intro i
      fin_cases i
      · exact hR1
      · exact hS1
  have hU : IsOpen {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have hKU : Set.Icc (fun _ => δ) (fun _ => 1) ⊆
      {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} := by
    intro z hz
    obtain ⟨hlo, -⟩ := hz
    exact ⟨lt_of_lt_of_le hδpos (hlo 0), lt_of_lt_of_le hδpos (hlo 1)⟩
  have hFreg : ContDiffOn ℝ 1 (F α β γ M N)
      {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} :=
    (contDiff_F α β γ M N).contDiffOn.mono (Set.subset_univ _)
  obtain ⟨p, hpK, hp0, hlim⟩ :=
    MathlibExt.Analysis.ODE.PlanarCompetitive.exists_tendsto_of_competitive hU
      hFreg (competitive α β γ M N hβ hM hN)
      isCompact_Icc hKU hu_int hK
  have hpbox : prodEquiv p ∈ square := by
    have hδnn : 0 ≤ δ := le_of_lt hδpos
    have hpIcc : p ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
      obtain ⟨hlo, hhi⟩ := hpK
      constructor
      · intro i
        exact le_trans hδnn (hlo i)
      · exact hhi
    exact mem_square_of_mem_box p hpIcc
  have hfp : field α β γ M N (prodEquiv p) = 0 := by
    rw [← F_prodEquiv]
    exact congrArg prodEquiv hp0
  have hpe : prodEquiv p = equilibrium α β γ M N :=
    eq_equilibrium_of_field_eq_zero α β γ M N hα hβ hγ hM hN (prodEquiv p)
      hpbox hfp
  have hγlim : Filter.Tendsto (fun t => prodEquiv.symm (z t)) Filter.atTop (𝓝 p) := by
    have h2 : Filter.Tendsto (fun t => u (t + -c)) Filter.atTop (𝓝 p) :=
      hlim.comp (tendsto_atTop_add_const_right Filter.atTop (-c)
        Filter.tendsto_id)
    have hev : (fun t => u (t + -c)) =ᶠ[Filter.atTop]
        (fun t => prodEquiv.symm (z t)) := by
      filter_upwards with t
      simp only [hu]
      have htc : t + -c + c = t := by ring
      rw [htc]
    exact h2.congr' hev
  have hcomp : Filter.Tendsto (fun t => prodEquiv (prodEquiv.symm (z t)))
      Filter.atTop (𝓝 (prodEquiv p)) :=
    (prodEquiv.continuous.tendsto p).comp hγlim
  rw [hpe] at hcomp
  simpa [prodEquiv.apply_symm_apply] using hcomp

private theorem eq_equilibrium_of_periodic (α β γ M N : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) (z : ℝ → ℝ × ℝ)
    (hz : IsIntegralCurveOn z (fun _ => field α β γ M N) (Set.Ici 0))
    (hz0 : z 0 ∈ square) (T : ℝ) (hT : 0 < T)
    (hper : ∀ t : ℝ, 0 ≤ t → z (t + T) = z t) (t : ℝ) (ht : 0 ≤ t) :
    z t = equilibrium α β γ M N := by
  have hper' : ∀ (n : ℕ) (s : ℝ), 0 ≤ s → z (s + n * T) = z s := by
    intro n
    induction n with
    | zero => intro s _; simp
    | succ n ih =>
        intro s hs
        have hnn : 0 ≤ s + n * T := by positivity
        have h := hper (s + n * T) hnn
        rw [show s + ((n + 1 : ℕ) : ℝ) * T = s + n * T + T by
          rw [Nat.cast_add, Nat.cast_one]; ring, h, ih s hs]
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1
    (eventually_R_ge α β γ M N hα hβ hγ hM hN z hz hz0)
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.1
    (eventually_S_ge α β γ M N hα hβ hγ hM hN z hz hz0)
  have hδR := pos_lowR α β M N hα hβ hM hN
  have hδS := pos_lowS β γ M N hβ hγ hM hN
  have hpos : ∀ s, 0 ≤ s → 0 < (z s).1 ∧ 0 < (z s).2 := by
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_gt ((max T₁ T₂ - s) / T)
    have hdiv : max T₁ T₂ - s < n * T := (div_lt_iff₀ hT).mp hn
    have hge : max T₁ T₂ ≤ s + n * T := by linarith
    have heq := hper' n s hs
    rw [← heq]
    exact ⟨lt_of_lt_of_le hδR (hT₁ _ (le_trans (le_max_left _ _) hge)),
      lt_of_lt_of_le hδS (hT₂ _ (le_trans (le_max_right _ _) hge))⟩
  have hzU := integralCurveOn_symm α β γ M N hz
  have hU : IsOpen {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have hFreg : ContDiffOn ℝ 1 (F α β γ M N)
      {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} :=
    (contDiff_F α β γ M N).contDiffOn.mono (Set.subset_univ _)
  have hγU : ∀ s, 0 ≤ s → (fun t => prodEquiv.symm (z t)) s ∈
      {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} := by
    intro s hs
    obtain ⟨h1, h2⟩ := hpos s hs
    exact ⟨h1, h2⟩
  have hperU : ∀ s, 0 ≤ s → (fun t => prodEquiv.symm (z t)) (s + T) =
      (fun t => prodEquiv.symm (z t)) s :=
    fun s hs => congrArg prodEquiv.symm (hper s hs)
  have hconst :=
    MathlibExt.Analysis.ODE.PlanarCompetitive.eq_of_periodic_of_competitive
      hU hFreg (competitive α β γ M N hβ hM hN) hzU hγU hT hperU
  have hzconst : ∀ s, 0 ≤ s → z s = z 0 := by
    intro s hs
    have h := congrArg prodEquiv (hconst s hs)
    simpa [prodEquiv.apply_symm_apply] using h
  have hfone : field α β γ M N (z 0) = 0 := by
    have hw1 := hz 1 (le_of_lt one_pos)
    have hnhds1 : Set.Ici (0 : ℝ) ∈ 𝓝 (1 : ℝ) := Ici_mem_nhds one_pos
    have hd1 := hw1.hasDerivAt hnhds1
    have hconst1 : z =ᶠ[𝓝 (1 : ℝ)] fun _ => z 0 := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with s hs
      exact hzconst s hs.le
    have hd0 : HasDerivAt z 0 1 :=
      hconst1.hasDerivAt_iff.2 (hasDerivAt_const 1 (z 0))
    have heq := hd1.unique hd0
    have hz10 : z 1 = z 0 := hzconst 1 one_pos.le
    rw [hz10] at heq
    exact heq
  have hz0eq : z 0 = equilibrium α β γ M N :=
    eq_equilibrium_of_field_eq_zero α β γ M N hα hβ hγ hM hN (z 0) hz0
      hfone
  rw [hzconst t ht]
  exact hz0eq

/-- **Global attraction in the nest–trail food-exchange model.** For positive constant rates
`α`, `β`, `γ` and positive trail and nest populations `M`, `N`, the closed square `[0,1]²` is
positively invariant. The displayed point is its unique equilibrium, every initial point in
the square has a solution for all forward time, and every such solution converges to that
equilibrium. A forward solution with a positive period is identically the equilibrium for
nonnegative times, so constant-rate exchange has no nonconstant periodic motion.

Population sizes are represented by positive real numbers, including positive integer counts
via coercion; positivity makes both population ratios well-defined. Integral curves use
one-sided derivatives at the endpoints of their time intervals. The complementary fractions
are `I = 1 - R` and `F = 1 - S`. Pheromone feedback modulating `γ` in the source's
four-dimensional extension is explanatory context.

Source: A. Valentine, D. M. Gordon and A. Bizyaeva, "Mixed-feedback oscillations in the foraging
dynamics of arboreal turtle ants", 2025 IEEE 64th Conference on Decision and Control (CDC),
3806–3811, Section 2 and Theorems 3.1, 4.1–4.2, doi:10.1109/cdc57313.2025.11312995
(arXiv:2504.11551). -/
public theorem global_stability (α β γ M N : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) :
    let f := field α β γ M N
    let e := equilibrium α β γ M N
    (e ∈ square ∧ f e = 0) ∧
      (∀ x ∈ square, f x = 0 → x = e) ∧
      (∀ x₀ ∈ square, ∃ z : ℝ → ℝ × ℝ,
        z 0 = x₀ ∧ IsIntegralCurveOn z (fun _ => f) (Set.Ici 0)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ z : ℝ → ℝ × ℝ,
        IsIntegralCurveOn z (fun _ => f) (Set.Icc 0 T) → z 0 ∈ square →
          ∀ t ∈ Set.Icc 0 T, z t ∈ square) ∧
      (∀ z : ℝ → ℝ × ℝ, IsIntegralCurveOn z (fun _ => f) (Set.Ici 0) → z 0 ∈ square →
        Tendsto z atTop (𝓝 e) ∧
          ∀ T : ℝ, 0 < T → (∀ t : ℝ, 0 ≤ t → z (t + T) = z t) →
            ∀ t : ℝ, 0 ≤ t → z t = e) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact mem_square_equilibrium α β γ M N hα hβ hγ hM hN
  · exact field_equilibrium α β γ M N hα hβ hγ hM hN
  · intro x hx hfx
    exact eq_equilibrium_of_field_eq_zero α β γ M N hα hβ hγ hM hN x hx hfx
  · intro x₀ hx₀
    exact exists_solution α β γ M N hα hβ hγ hM hN x₀ hx₀
  · intro T hT z hz hz0 t ht
    exact invariant_Icc α β γ M N hα hβ hγ hM hN T z hz hz0 t ht
  · intro z hz hz0
    refine ⟨?_, ?_⟩
    · exact tendsto_equilibrium α β γ M N hα hβ hγ hM hN z hz hz0
    · intro T hT hper t ht
      exact eq_equilibrium_of_periodic α β γ M N hα hβ hγ hM hN z hz hz0 T
        hT hper t ht

end WantedExt.Biology.NestTrailFoodExchangeWanted
