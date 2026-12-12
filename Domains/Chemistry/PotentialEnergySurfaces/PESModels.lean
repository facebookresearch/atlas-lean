/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Shared definitions for potential energy surfaces

Definitions shared by the statements on potential energy surfaces, conical intersections and
transition states: the Hessian operator, the Morse index, nondegenerate critical points,
transition states and transition vectors, steepest-descent curves and their branches, local
level-set charts of embedded submanifolds, and the linear coupling forms of a degenerate pair
of eigenvalues of a family of real symmetric matrices.

All definitions are total; the hypotheses under which they carry their intended meaning are
stated in each docstring and are repeated as explicit hypotheses in the statements that use them.

Sources: J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press
(1963), §2 (index of a bilinear form, nondegenerate critical points); P. Pechukas, *On simple
saddle points of a potential surface, the conservation of nuclear symmetry along paths of
steepest descent, and the symmetry of transition states*, J. Chem. Phys. 64 (1976) 1516–1521,
<https://doi.org/10.1063/1.432370>; E. Teller, *The Crossing of Potential Surfaces*, J. Phys.
Chem. 41 (1937) 109–116, <https://doi.org/10.1021/j150379a010>.
-/

@[expose] public section

namespace Domains.Chemistry.PotentialEnergySurfaces

open Filter Topology Matrix

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Hessian operator `∇²V(x) = D(∇V)(x)` of a potential `V` at `x`, the Fréchet derivative of
the gradient field. For `V` of class `C²` near `x` it is a self-adjoint operator and
`⟪∇²V(x) v, w⟫ = D²V(x)[v, w]`. Outside the region where `V` is twice differentiable the
value is Lean's junk value of `fderiv`. -/
noncomputable def hessian (V : E → ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient V) x

/-- The Morse index of an operator `A`: the largest dimension of a subspace on which the quadratic
form `w ↦ ⟪A w, w⟫` is negative definite (Milnor's index of a bilinear form). For a self-adjoint
operator on a finite-dimensional space this is the number of negative eigenvalues counted with
multiplicity. In finite dimension the set of such dimensions is bounded by the dimension of the
space, so the supremum is attained. -/
noncomputable def morseIndex (A : E →L[ℝ] E) : ℕ :=
  sSup {k : ℕ | ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧
    ∀ w ∈ W, w ≠ 0 → inner ℝ (A w) w < 0}

/-- `x` is a nondegenerate critical point of `V`: the gradient vanishes, `∇V(x) = 0`, and the
Hessian operator `∇²V(x)` is invertible. -/
def IsNondegenerateCriticalPoint (V : E → ℝ) (x : E) : Prop :=
  gradient V x = 0 ∧ Function.Bijective (hessian V x)

/-- `x` is a transition state of `V`: a nondegenerate critical point of Morse index `1`
(a first-order saddle point). -/
def IsTransitionState (V : E → ℝ) (x : E) : Prop :=
  IsNondegenerateCriticalPoint V x ∧ morseIndex (hessian V x) = 1

/-- `v` is a transition vector of `V` at `x`: a unit eigenvector of the Hessian operator
`∇²V(x)` for a negative eigenvalue. At a transition state the negative eigenvalue is unique and
simple, so `v` is determined up to sign. -/
def IsTransitionVector (V : E → ℝ) (x v : E) : Prop :=
  ‖v‖ = 1 ∧ ∃ μ : ℝ, μ < 0 ∧ hessian V x v = μ • v

/-- `γ` is a steepest-descent curve of `V` in `U` on the time set `I`: for every `t ∈ I`,
`γ t ∈ U` and `γ` solves `γ'(t) = -∇V(γ(t))`. In mass-weighted coordinates these curves are the
intrinsic reaction coordinate paths. -/
def IsSteepestDescentOn (V : E → ℝ) (U : Set E) (I : Set ℝ) (γ : ℝ → E) : Prop :=
  ∀ t ∈ I, γ t ∈ U ∧ HasDerivAt γ (-gradient V (γ t)) t

/-- `γ` leaves `xstar` along the unit direction `v` on the time set `I`: `γ t ≠ xstar` for
`t ∈ I`, `γ t → xstar` as `t → -∞`, and the unit secant `(γ t - xstar) / ‖γ t - xstar‖` tends
to `v` as `t → -∞`. -/
def LeavesAlong (xstar v : E) (I : Set ℝ) (γ : ℝ → E) : Prop :=
  (∀ t ∈ I, γ t ≠ xstar) ∧ Tendsto γ atBot (𝓝 xstar) ∧
    Tendsto (fun t => ‖γ t - xstar‖⁻¹ • (γ t - xstar)) atBot (𝓝 v)

/-- The steepest-descent branch of `V` in `U` leaving `xstar` along the unit direction `v`: the
set of points `γ t` of steepest-descent curves `γ`, defined on a half-line `(-∞, b)`, that leave
`xstar` along `v` as `t → -∞`. -/
def descentBranch (V : E → ℝ) (U : Set E) (xstar v : E) : Set E :=
  {x | ∃ (b : ℝ) (γ : ℝ → E) (t : ℝ), t < b ∧ IsSteepestDescentOn V U (Set.Iio b) γ ∧
    LeavesAlong xstar v (Set.Iio b) γ ∧ γ t = x}

/-- The unstable set of `xstar` for the steepest-descent flow of `V` in `U`: the point `xstar`
together with all points of steepest-descent curves, defined on a half-line `(-∞, b)`, that tend
to `xstar` as `t → -∞`. -/
def unstableSet (V : E → ℝ) (U : Set E) (xstar : E) : Set E :=
  insert xstar {x | ∃ (b : ℝ) (γ : ℝ → E) (t : ℝ), t < b ∧
    IsSteepestDescentOn V U (Set.Iio b) γ ∧ Tendsto γ atBot (𝓝 xstar) ∧ γ t = x}

end Gradient

section Submanifold

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Near `p`, the set `S` is the zero set of a `C^k` submersion to `ℝ^c`: there are an open
`O ∋ p` and `F : X → ℝ^c`, of class `C^k` on `O` with surjective derivative at every point of
`O`, such that `S ∩ O = {x ∈ O | F x = 0}`. For `k ≥ 1` this is the regular-value description
of an embedded `C^k` submanifold of codimension `c` near `p` (when `p ∈ S`). -/
def IsLevelSetChartAt (k : WithTop ℕ∞) (S : Set X) (c : ℕ) (p : X) : Prop :=
  ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ ∃ F : X → EuclideanSpace ℝ (Fin c),
    ContDiffOn ℝ k F O ∧ (∀ x ∈ O, Function.Surjective (fderiv ℝ F x)) ∧
    S ∩ O = {x ∈ O | F x = 0}

/-- `S` is an embedded `C^k` submanifold of codimension `c`: it has a level-set chart
(`IsLevelSetChartAt`) at each of its points. -/
def IsEmbeddedSubmanifoldOfCodim (k : WithTop ℕ∞) (S : Set X) (c : ℕ) : Prop :=
  ∀ p ∈ S, IsLevelSetChartAt k S c p

/-- The linear vibronic coupling entry `h_ij(q) = ⟨u_i, DH(p)[q] u_j⟩` of a family `H` of
`n × n` real matrices at `p`, for vectors `u : Fin 2 → (Fin n → ℝ)` and a displacement `q`,
with the standard dot product on `ℝⁿ`. -/
noncomputable def couplingEntry {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X)
    (u : Fin 2 → Fin n → ℝ) (i j : Fin 2) (q : X) : ℝ :=
  u i ⬝ᵥ (Matrix.of (fderiv ℝ H p q) *ᵥ u j)

/-- The mean shift `s(q) = (h₁₁(q) + h₂₂(q)) / 2` of a degenerate pair (indices `0, 1`). -/
noncomputable def conicalShift {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X)
    (u : Fin 2 → Fin n → ℝ) (q : X) : ℝ :=
  (couplingEntry H p u 0 0 q + couplingEntry H p u 1 1 q) / 2

/-- The first splitting form `ℓ₁(q) = (h₁₁(q) - h₂₂(q)) / 2` of a degenerate pair. -/
noncomputable def conicalForm₁ {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X)
    (u : Fin 2 → Fin n → ℝ) (q : X) : ℝ :=
  (couplingEntry H p u 0 0 q - couplingEntry H p u 1 1 q) / 2

/-- The second splitting form `ℓ₂(q) = h₁₂(q)` of a degenerate pair. -/
noncomputable def conicalForm₂ {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X)
    (u : Fin 2 → Fin n → ℝ) (q : X) : ℝ :=
  couplingEntry H p u 0 1 q

/-- `u₀, u₁` are orthonormal (for the dot product on `ℝⁿ`) eigenvectors of `A` for the
eigenvalue `e`. -/
def IsOrthonormalEigenpair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : ℝ)
    (u : Fin 2 → Fin n → ℝ) : Prop :=
  (∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) ∧ ∀ i, A *ᵥ u i = e • u i

/-- The splitting forms `ℓ₁, ℓ₂` of the degenerate pair spanned by `u` are linearly independent
linear forms on the parameter space (the transversality condition). -/
def ConicalFormsIndependent {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X)
    (u : Fin 2 → Fin n → ℝ) : Prop :=
  ∀ a b : ℝ, (∀ q : X, a * conicalForm₁ H p u q + b * conicalForm₂ H p u q = 0) →
    a = 0 ∧ b = 0

/-- `p` is a transverse conical intersection of the family `H` of real symmetric matrices at the
eigenvalue `e`: `e` is a root of multiplicity exactly `2` of the characteristic polynomial of
`H p`, and for some orthonormal eigenvectors `u₀, u₁` of `e` the splitting forms are linearly
independent. Independence does not depend on the choice of orthonormal eigenbasis. -/
def IsTransverseConicalIntersectionAt {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X) (e : ℝ) :
    Prop :=
  Polynomial.rootMultiplicity e (Matrix.of (H p)).charpoly = 2 ∧
    ∃ u : Fin 2 → Fin n → ℝ, IsOrthonormalEigenpair (Matrix.of (H p)) e u ∧
      ConicalFormsIndependent H p u

end Submanifold

end Domains.Chemistry.PotentialEnergySurfaces
