/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Module.ContinuousMap.ScalarMultiplierOperators
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Scalar functions on the original continuous-coefficient right modules

A nonreal two-point scalar function acts on the canonical coefficient self-module.
The checks distinguish its adjoint, the positive Gram value and right matrix
multiplication order. Further cases use a nonzero coefficient in C₀(ℕ, ℂ), an
infinite bounded-sequence coefficient algebra, zero coefficients and an empty base.
All vector and coefficient norms are the existing supremum and C-star norms.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Topology RightActions ZeroAtInfty CStarModule.Right
open scoped ComplexOrder BoundedContinuousFunction
open CStarModule.ContinuousMap.ScalarMultiplier
open Filter

namespace ScalarMultiplierSmoke

universe uX uB uE

-- The scalar unit needs no unit, nontriviality or separability of the coefficient algebra.
example {X : Type uX} [TopologicalSpace X] [CompactSpace X]
    {B : Type uB} [NonUnitalCStarAlgebra B]
    [PartialOrder (C(X, B))ᵐᵒᵖ] [StarOrderedRing (C(X, B))ᵐᵒᵖ]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul (C(X, B))ᵐᵒᵖ E] [CStarModule (C(X, B))ᵐᵒᵖ E] [CompleteSpace E] (x : E) :
    starAlgHom (B := B) (E := E) (1 : C(X, ℂ)) x = x := by
  change operator (B := B) (1 : C(X, ℂ)) x = x
  rw [operator_apply (B := B), apply_one (B := B)]

/-- The concrete two-point base has its discrete topology. -/
private instance twoPointTopology : TopologicalSpace (Fin 2) := ⊥

/-- Every function on the concrete two-point base is continuous. -/
private instance twoPointDiscrete : DiscreteTopology (Fin 2) := ⟨rfl⟩

/-- The empty base carries its unique discrete topology. -/
private instance emptyTopology : TopologicalSpace (Fin 0) := ⊥

/-- The empty base is discrete. -/
private instance emptyDiscrete : DiscreteTopology (Fin 0) := ⟨rfl⟩

/-- Use the stock spectral order on the actual opposite coefficient algebra. -/
private instance coefficientOrder (X : Type uX) [TopologicalSpace X] [CompactSpace X]
    (B : Type uB) [NonUnitalCStarAlgebra B] : PartialOrder (C(X, B))ᵐᵒᵖ :=
  CStarAlgebra.spectralOrder _

/-- The same stock spectral order is star-compatible, including for zero coefficients. -/
private instance coefficientStarOrder (X : Type uX) [TopologicalSpace X] [CompactSpace X]
    (B : Type uB) [NonUnitalCStarAlgebra B] : StarOrderedRing (C(X, B))ᵐᵒᵖ :=
  CStarAlgebra.spectralOrderedRing _

/-- Two actual values define a continuous function on the discrete base. -/
private def pair {Y : Type*} [TopologicalSpace Y] (a b : Y) : C(Fin 2, Y) :=
  ⟨fun s => if s = 0 then a else b, continuous_of_discreteTopology⟩

/-- The two scalar values have different phases and magnitudes. -/
private def scalars : C(Fin 2, ℂ) := pair Complex.I 2

/-- In the canonical self-module, the constructed action has its expected pointwise value. -/
private theorem operator_apply_at {X : Type uX} [TopologicalSpace X] [CompactSpace X]
    {B : Type uB} [NonUnitalCStarAlgebra B] (f : C(X, ℂ)) (v : C(X, B)) (s : X) :
    operator (B := B) f v s = f s • v s := by
  rw [operator_apply (B := B)]
  suffices h : apply (B := B) f v = coefficientWeight (B := B) f v by
    simpa only [coefficientWeight_apply (B := B)] using congrArg (fun w : C(X, B) => w s) h
  apply CStarModule.ext_rightInner (B := C(X, B))
  intro z
  apply _root_.ContinuousMap.ext
  intro t
  rw [rightInner_apply (B := B)]
  simp only [CStarModule.Right.rightInner_self, _root_.ContinuousMap.mul_apply,
    _root_.ContinuousMap.star_apply, coefficientWeight_apply (B := B)]
  exact (mul_smul_comm _ _ _).symm

-- This accepts every nonunital coefficient algebra, with no separability assumption.
example {B : Type uB} [NonUnitalCStarAlgebra B] (b c : B) :
    operator (B := B) scalars (pair b c) 0 = Complex.I • b ∧
      operator (B := B) scalars (pair b c) 1 = (2 : ℂ) • c := by
  constructor <;> rw [operator_apply_at (B := B)] <;> simp [scalars, pair]

-- The actual star of the represented operator conjugates I, rather than leaving it fixed.
example :
    (star (starAlgHom (B := ℂ) (E := C(Fin 2, ℂ)) scalars)) (pair (1 + Complex.I) 2) 0 =
      1 - Complex.I ∧
    (star (starAlgHom (B := ℂ) (E := C(Fin 2, ℂ)) scalars)) (pair (1 + Complex.I) 2) 1 = 4 := by
  change (star (operator (B := ℂ) scalars)) (pair (1 + Complex.I) (2 : ℂ)) 0 = 1 - Complex.I ∧
    (star (operator (B := ℂ) scalars)) (pair (1 + Complex.I) (2 : ℂ)) 1 = 4
  rw [operator_star (B := ℂ)]
  constructor <;> rw [operator_apply_at (B := ℂ)] <;>
    norm_num [scalars, pair, smul_eq_mul, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

-- Compute the Gram values from the actual output vectors, not from a supplied Gram law.
example :
    CStarModule.rightInner (B := C(Fin 2, ℂ))
        (operator (B := ℂ) scalars (pair (1 + Complex.I) 2))
        (operator (B := ℂ) scalars (pair (1 + Complex.I) 2)) 0 = 2 ∧
      CStarModule.rightInner (B := C(Fin 2, ℂ))
        (operator (B := ℂ) scalars (pair (1 + Complex.I) 2))
        (operator (B := ℂ) scalars (pair (1 + Complex.I) 2)) 1 = 16 := by
  constructor <;>
    simp only [CStarModule.Right.rightInner_self, _root_.ContinuousMap.mul_apply,
      _root_.ContinuousMap.star_apply, operator_apply_at (B := ℂ)] <;>
    norm_num [scalars, pair, smul_eq_mul, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

-- The unchanged supremum norm sees the second point and gives exactly 2.
example : ‖operator (B := ℂ) scalars (pair (1 : ℂ) Complex.I)‖ = 2 := by
  apply le_antisymm
  · apply (_root_.ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 2)).2
    intro s
    rw [operator_apply_at (B := ℂ)]
    fin_cases s <;> norm_num [scalars, pair, norm_smul, Complex.norm_I]
  · have h := (operator (B := ℂ) scalars (pair (1 : ℂ) Complex.I)).norm_coe_le_norm (1 : Fin 2)
    rw [operator_apply_at (B := ℂ)] at h
    simpa [scalars, pair, norm_smul, Complex.norm_I] using h

/-- Standard matrix units in the stock operator-norm C-star matrix algebra. -/
private def matrixUnit (i j : Fin 2) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ))

-- e01·e10 is e00, whereas reversing the product gives e11.
example :
    operator (B := CStarMatrix (Fin 2) (Fin 2) ℂ) scalars (pair (matrixUnit 0 1) (matrixUnit 1 0) <•
        pair (matrixUnit 1 0) (matrixUnit 0 1)) 0 0 0 = Complex.I ∧
      operator (B := CStarMatrix (Fin 2) (Fin 2) ℂ) scalars
        (pair (matrixUnit 0 1) (matrixUnit 1 0) <•
        pair (matrixUnit 1 0) (matrixUnit 0 1)) 0 1 1 = 0 ∧
      operator (B := CStarMatrix (Fin 2) (Fin 2) ℂ) scalars
        (pair (matrixUnit 0 1) (matrixUnit 1 0) <•
        pair (matrixUnit 1 0) (matrixUnit 0 1)) 1 1 1 = 2 := by
  constructor
  · rw [operator_apply_at (B := CStarMatrix (Fin 2) (Fin 2) ℂ)]
    norm_num [CStarModule.Right.right_smul_self, _root_.ContinuousMap.mul_apply,
      scalars, pair, matrixUnit, CStarMatrix.smul_apply, CStarMatrix.mul_apply,
      Matrix.single_apply, Fin.sum_univ_two]
  · constructor <;> rw [operator_apply_at (B := CStarMatrix (Fin 2) (Fin 2) ℂ)] <;>
      norm_num [CStarModule.Right.right_smul_self, _root_.ContinuousMap.mul_apply,
        scalars, pair, matrixUnit, CStarMatrix.smul_apply, CStarMatrix.mul_apply,
        Matrix.single_apply, Fin.sum_univ_two]

/-- A nonzero finite-support coefficient belongs to the genuine nonunital C₀ algebra. -/
private def c0Spike : C₀(ℕ, ℂ) where
  toFun n := if n = 0 then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    have hne : ∀ᶠ n : ℕ in Filter.cocompact ℕ, n ≠ 0 := by
      filter_upwards [(isCompact_singleton : IsCompact ({0} : Set ℕ)).compl_mem_cocompact]
        with n hn
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hn
    have heq : (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) =ᶠ[Filter.cocompact ℕ]
        (fun _ => 0) := by
      filter_upwards [hne] with n hn
      simp only [hn, if_false]
    exact tendsto_const_nhds.congr' heq.symm

example :
    operator (B := C₀(ℕ, ℂ)) scalars (pair c0Spike ((2 : ℂ) • c0Spike)) 0 0 = Complex.I ∧
      operator (B := C₀(ℕ, ℂ)) scalars (pair c0Spike ((2 : ℂ) • c0Spike)) 1 0 = 4 ∧
      operator (B := C₀(ℕ, ℂ)) scalars (pair c0Spike ((2 : ℂ) • c0Spike)) 0 1 = 0 := by
  constructor
  · rw [operator_apply_at (B := C₀(ℕ, ℂ))]
    norm_num [scalars, pair, c0Spike, smul_eq_mul]
  · constructor <;> rw [operator_apply_at (B := C₀(ℕ, ℂ))] <;>
      norm_num [scalars, pair, c0Spike, smul_eq_mul]

-- The coefficient algebra of bounded sequences has no finite-dimensional or separability input.
example :
    operator (B := ℕ →ᵇ ℂ) scalars
        (_root_.ContinuousMap.const (Fin 2) (BoundedContinuousFunction.const ℕ Complex.I))
        0 100 = -1 ∧
      operator (B := ℕ →ᵇ ℂ) scalars
        (_root_.ContinuousMap.const (Fin 2) (BoundedContinuousFunction.const ℕ Complex.I)) 1 100 =
        2 * Complex.I := by
  constructor <;> rw [operator_apply_at (B := ℕ →ᵇ ℂ)] <;>
    norm_num [scalars, pair, smul_eq_mul, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

-- Zero coefficients support the unital scalar representation on their zero self-module.
example :
    starAlgHom (B := C(Fin 0, ℂ)) (E := C(Fin 2, C(Fin 0, ℂ))) scalars = 0 := by
  ext v : 1
  apply _root_.ContinuousMap.ext
  intro s
  apply _root_.ContinuousMap.ext
  intro i
  exact Fin.elim0 i

-- The compact base itself can be empty; no Nonempty instance is supplied.
example (f : C(Fin 0, ℂ)) : starAlgHom (B := ℂ) (E := C(Fin 0, ℂ)) f = 0 := by
  ext v : 1
  apply _root_.ContinuousMap.ext
  intro i
  exact Fin.elim0 i

end ScalarMultiplierSmoke
