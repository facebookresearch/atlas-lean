/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Instances.LatticeQuotient
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tests for quotients of normed spaces by discrete lattices

These examples check the topology and manifold instances on `E ⧸ Γ`, the covering-map and chart
lemmas for the quotient map, the rank of a lattice in a complex vector space, and the cases of
complex tori of any dimension, of the one-dimensional tori of period pairs, of the Gaussian torus
`ℂⁿ ⧸ ℤ[i]ⁿ` and of the real torus `ℝⁿ ⧸ ℤⁿ`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.Manifold.Instances.LatticeQuotient

open scoped _root_.Manifold ContDiff

-- A complex torus `V ⧸ Γ` of any dimension is a compact connected complex manifold, and the lattice
-- has rank `2 dim_ℂ V`.
section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]

example : IsManifold 𝓘(ℂ, V) ω (V ⧸ Γ) := inferInstance
example : CompactSpace (V ⧸ Γ) := inferInstance
example : ConnectedSpace (V ⧸ Γ) := inferInstance
example : T2Space (V ⧸ Γ) := inferInstance
example : IsLocalDiffeomorph 𝓘(ℂ, V) 𝓘(ℂ, V) ω (Submodule.Quotient.mk : V → V ⧸ Γ) :=
  Submodule.Quotient.isLocalDiffeomorph_mk Γ
example : Module.finrank ℤ Γ = 2 * Module.finrank ℂ V := ZLattice.rank_eq_two_mul_finrank_complex Γ

-- The quotient map is a covering map and a local homeomorphism.
example : IsAddQuotientCoveringMap (Submodule.Quotient.mk : V → V ⧸ Γ) Γ.toAddSubgroup.op :=
  Submodule.Quotient.isAddQuotientCoveringMap_mk Γ
example : IsLocalHomeomorph (Submodule.Quotient.mk : V → V ⧸ Γ) :=
  Submodule.Quotient.isLocalHomeomorph_mk Γ

-- The inverse of the chart at `q` is the quotient map, and the chart picks a representative.
example (q : V ⧸ Γ) (z : V) : (chartAt V q).symm z = Submodule.Quotient.mk z :=
  Submodule.Quotient.symm_apply_of_mem_atlas Γ (chart_mem_atlas V q) z
example (q : V ⧸ Γ) : (Submodule.Quotient.mk (chartAt V q q) : V ⧸ Γ) = q :=
  Submodule.Quotient.mk_apply_of_mem_atlas Γ (chart_mem_atlas V q) (mem_chart_source V q)

end General

-- The one-dimensional tori `ℂ ⧸ L.lattice` of period pairs are covered.
example (L : PeriodPair) : IsManifold 𝓘(ℂ) ω (ℂ ⧸ L.lattice) := inferInstance
example (L : PeriodPair) : CompactSpace (ℂ ⧸ L.lattice) := inferInstance

-- The Gaussian torus `ℂⁿ ⧸ ℤ[i]ⁿ`, for the lattice spanned by the real basis `(eⱼ, i eⱼ)`.
/-- The real basis `(eⱼ, i eⱼ)` of `ℂⁿ`. -/
noncomputable def gaussianBasis (n : ℕ) : Module.Basis (Σ _ : Fin n, Fin 2) ℝ (Fin n → ℂ) :=
  Pi.basis fun _ => Complex.basisOneI

/-- The Gaussian lattice `ℤ[i]ⁿ ⊂ ℂⁿ`. -/
noncomputable abbrev gaussianLattice (n : ℕ) : Submodule ℤ (Fin n → ℂ) :=
  Submodule.span ℤ (Set.range (gaussianBasis n))

example (n : ℕ) : CompactSpace ((Fin n → ℂ) ⧸ gaussianLattice n) := inferInstance
example (n : ℕ) : IsManifold 𝓘(ℂ, Fin n → ℂ) ω ((Fin n → ℂ) ⧸ gaussianLattice n) := inferInstance
example (n : ℕ) : Module.finrank ℤ (gaussianLattice n) = 2 * n := by
  rw [ZLattice.rank_eq_two_mul_finrank_complex, Module.finrank_fin_fun]

-- The real torus `ℝⁿ ⧸ ℤⁿ` is a compact connected real-analytic manifold.
/-- The integer lattice `ℤⁿ ⊂ ℝⁿ`. -/
noncomputable abbrev integerLattice (n : ℕ) : Submodule ℤ (Fin n → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))

example (n : ℕ) : CompactSpace ((Fin n → ℝ) ⧸ integerLattice n) := inferInstance
example (n : ℕ) : ConnectedSpace ((Fin n → ℝ) ⧸ integerLattice n) := inferInstance
example (n : ℕ) : IsManifold 𝓘(ℝ, Fin n → ℝ) ω ((Fin n → ℝ) ⧸ integerLattice n) := inferInstance
example (n : ℕ) : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ω
    (Submodule.Quotient.mk : (Fin n → ℝ) → (Fin n → ℝ) ⧸ integerLattice n) :=
  Submodule.Quotient.contMDiff_mk _

end MathlibExtTest.Geometry.Manifold.Instances.LatticeQuotient
