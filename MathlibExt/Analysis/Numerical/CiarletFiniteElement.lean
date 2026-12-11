/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain

/-! # The Ciarlet finite element and its nodal interpolant -/

@[expose] public section

set_option autoImplicit false

open Set
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain

namespace MathlibExt.Analysis.Numerical

/-- The evaluation map taking a vector to the values of a finite set of linear functionals. -/
def evaluateDofs {P : Type*} [AddCommGroup P] [Module ℝ P]
    (S : Finset (P →ₗ[ℝ] ℝ)) : P →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi fun i : S => i.val

/-- A finite set of degrees of freedom is unisolvent on a finite-dimensional space exactly when
its cardinality is the dimension and common vanishing implies the vector is zero.

Source: S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
3rd ed., Springer, 2008, Lemma 3.1.4, p. 70, in the equivalent dual-basis formulation. -/
theorem bijective_evaluateDofs_iff {P : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] (S : Finset (P →ₗ[ℝ] ℝ)) :
    Function.Bijective (evaluateDofs S) ↔
      Module.finrank ℝ P = S.card ∧ (∀ v : P, (∀ i : S, i.val v = 0) → v = 0) := by
  constructor
  · intro h
    have hd := (LinearEquiv.ofBijective (evaluateDofs S) h).finrank_eq
    refine ⟨by simpa [Module.finrank_pi] using hd, fun v hv => h.injective ?_⟩
    ext i
    exact (hv i).trans (map_zero i.val).symm
  · rintro ⟨hdim, hzero⟩
    have hi : Function.Injective (evaluateDofs S) := by
      apply (LinearMap.ker_eq_bot (f := evaluateDofs S)).1
      apply LinearMap.ker_eq_bot'.2
      intro v hv
      exact hzero v fun i => congrFun hv i
    have hd : Module.finrank ℝ P = Module.finrank ℝ (S → ℝ) := by
      simpa [Module.finrank_pi] using hdim
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi⟩

/-- **Ciarlet finite element triple and unisolvence.** In dimension `d ≥ 1`, a cell `K` is the
closure of its nonempty bounded Lipschitz interior. The local space `P` is a real subspace of
functions `K → V` (with `V = ℝ` for scalar-valued elements). The finite set `Σ` of real linear
functionals on `P` is unisolvent: its evaluation map `v ↦ (σ v)_{σ ∈ Σ}` into `ℝ^Σ` is a linear
bijection. That `P` is finite-dimensional is derived here (the `FiniteDimensional` instance).

Source: P. G. Ciarlet, as reported by S. C. Brenner and L. R. Scott, *The Mathematical Theory
of Finite Element Methods*, 3rd ed., Springer, 2008, Definition 3.1.1, p. 69. The closed-cell
convention uses the linked bounded Lipschitz interior; the source describes the cell as having
piecewise smooth boundary. -/
structure CiarletFiniteElement (d : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The ambient dimension is positive. -/
  dimension_pos : 1 ≤ d
  /-- The cell on which the local functions are defined. -/
  cell : Set (EuclideanSpace ℝ (Fin d))
  /-- The cell has nonempty interior. -/
  interior_nonempty : (interior cell).Nonempty
  /-- The interior is an open bounded Lipschitz domain. -/
  interior_lipschitz : IsBoundedLipschitzDomain (interior cell)
  /-- The cell is the closure of its interior. -/
  closure_interior : closure (interior cell) = cell
  /-- The subspace of shape functions. -/
  localSpace : Submodule ℝ (cell → V)
  /-- The finite set of degrees of freedom. -/
  dofs : Finset (localSpace →ₗ[ℝ] ℝ)
  /-- The degrees of freedom identify the local space with its coordinate space. -/
  unisolvent : Function.Bijective (evaluateDofs dofs)

namespace CiarletFiniteElement

variable {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (F : CiarletFiniteElement d V)

/-- The linear equivalence from a shape function to its degrees of freedom. -/
noncomputable def evaluationEquiv : F.localSpace ≃ₗ[ℝ] (F.dofs → ℝ) :=
  LinearEquiv.ofBijective _ F.unisolvent

instance : FiniteDimensional ℝ F.localSpace := F.evaluationEquiv.symm.finiteDimensional

/-- The basis whose nodal coordinates are the given degrees of freedom (Brenner–Scott,
Definition 3.1.2, p. 70). -/
noncomputable def nodalBasis : Module.Basis F.dofs ℝ F.localSpace :=
  Module.Basis.ofEquivFun F.evaluationEquiv

/-- Each nodal basis function has value one under its own degree of freedom and zero under the
others (Brenner–Scott, Definition 3.1.2, p. 70). -/
theorem dof_nodalBasis [DecidableEq F.dofs] (i j : F.dofs) :
    j.val (F.nodalBasis i) = if i = j then 1 else 0 := by
  change F.evaluationEquiv (F.nodalBasis i) j = _
  rw [← Module.Basis.equivFun_ofEquivFun F.evaluationEquiv]
  exact (F.nodalBasis).equivFun_self i j

/-- The local interpolant. Let `W` be a space of functions on the cell that contains the local
space (`hW`), and for each degree of freedom `i` let `degs i` be a linear functional on `W` that
restricts to `i` on the local space (`_hdegs`): the degrees of freedom extended to `W`. The
interpolant maps `v ∈ W` to the shape function whose degrees of freedom are the values `degs i v`
(Brenner–Scott, Definition 3.3.1, p. 77). The finite element itself selects no extensions. The
value does not use `_hdegs`, which records that `degs` extends the degrees of freedom. -/
noncomputable def interpolant {W : Submodule ℝ (F.cell → V)} (hW : F.localSpace ≤ W)
    (degs : F.dofs → W →ₗ[ℝ] ℝ)
    (_hdegs : ∀ i : F.dofs, (degs i).comp (Submodule.inclusion hW) = i.val) :
    W →ₗ[ℝ] F.localSpace :=
  F.evaluationEquiv.symm.toLinearMap.comp (LinearMap.pi degs)

/-- The local interpolant is the sum of the extended degrees of freedom times their nodal basis
functions (Brenner–Scott, Eq. (3.3.2), p. 77). -/
theorem interpolant_apply {W : Submodule ℝ (F.cell → V)} (hW : F.localSpace ≤ W)
    (degs : F.dofs → W →ₗ[ℝ] ℝ)
    (hdegs : ∀ i : F.dofs, (degs i).comp (Submodule.inclusion hW) = i.val) (v : W) :
    F.interpolant hW degs hdegs v = ∑ i : F.dofs, degs i v • F.nodalBasis i := by
  classical
  rw [← (F.nodalBasis).sum_equivFun (F.interpolant hW degs hdegs v)]
  simp [nodalBasis, interpolant]

/-- Interpolation reproduces local shape functions: the interpolant of a shape function, viewed
in `W`, is that shape function (derived here). -/
theorem interpolant_inclusion {W : Submodule ℝ (F.cell → V)} (hW : F.localSpace ≤ W)
    (degs : F.dofs → W →ₗ[ℝ] ℝ)
    (hdegs : ∀ i : F.dofs, (degs i).comp (Submodule.inclusion hW) = i.val) (v : F.localSpace) :
    F.interpolant hW degs hdegs (Submodule.inclusion hW v) = v := by
  apply F.evaluationEquiv.injective
  funext i
  change F.evaluationEquiv (F.evaluationEquiv.symm
    (fun j => degs j (Submodule.inclusion hW v))) i = i.val v
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (hdegs i) v

end CiarletFiniteElement

end MathlibExt.Analysis.Numerical
