/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.E8.Packing
import MathlibExt.Geometry.SpherePacking.LinearProgrammingBound

/-! Tests for periodic packings, the standard lattice, the `E₈` lattice and the positivity of a
Cohn–Elkies function at the origin. -/

open MathlibExt.Geometry MathlibExt.Geometry.SpherePacking MathlibExt.EuclideanLattice
open scoped Pointwise FourierTransform

-- A lattice packing has a single orbit of centers.
example {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {r : ℝ} (hr : 0 < r) (hΛ : ∀ v ∈ Λ, v ≠ 0 → r ≤ ‖v‖) :
    (latticePacking Λ hr hΛ).numReps = 1 :=
  PeriodicPacking.numReps_eq_one _ rfl

-- Scaling a periodic packing scales its lattice of periods and keeps its upper density.
example {d : ℕ} (S : PeriodicPacking d) {c : ℝ} (hc : 0 < c) :
    (S.scale hc).lattice = c • S.lattice :=
  rfl

example {d : ℕ} (S : PeriodicPacking d) {c : ℝ} (hc : 0 < c) :
    (S.scale hc).upperDensity = S.upperDensity :=
  EuclideanPacking.upperDensity_scale S.toEuclideanPacking hc

-- Every point has exactly one translate in the fundamental parallelepiped of a lattice basis.
example {d : ℕ} (S : PeriodicPacking d) (b : Module.Basis (Fin d) ℤ S.lattice)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! g : S.lattice, g +ᵥ x ∈ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _) :=
  S.unique_covers_fundamentalDomain b x

-- In dimension 8 the periodic and the general sphere-packing constants agree, and the `E₈`
-- packing bounds the periodic one below.
example : periodicPackingDensity 8 = euclideanPackingDensity 8 :=
  periodicPackingDensity_eq_euclideanPackingDensity (d := 8) (by norm_num)

example : ENNReal.ofReal (Real.pi ^ 4 / 384) ≤ periodicPackingDensity 8 := by
  rw [← upperDensity_E8Packing]
  exact le_iSup (fun S : PeriodicPacking 8 ↦ S.upperDensity) E8Packing

-- Integer vectors and the standard lattice.
example (k : Fin 3 → ℤ) : intVec k 1 = (k 1 : ℝ) :=
  intVec_apply k 1

example (n : Fin 2 → ℤ) :
    ((equivIntVec n : standardLattice 2) : EuclideanSpace ℝ (Fin 2)) = intVec n :=
  coe_equivIntVec n

-- The generator matrix of `E₈` is unimodular, its rows form the basis `E8Basis`, and the vectors
-- of `E₈` have even squared length.
example : (E8Matrix ℝ).det = 1 :=
  det_E8Matrix ℝ

example (i : Fin 8) : E8Basis ℝ i = (E8Matrix ℝ).row i :=
  E8Basis_apply i

example (v : Fin 8 → ℝ) (hv : v ∈ E8Submodule ℝ) : ∃ z : ℤ, Even z ∧ (z : ℝ) = v ⬝ᵥ v :=
  exists_even_eq_dotProduct_self_of_mem_E8Submodule v hv

-- A nonzero Schwartz function that is real with a real, nonnegative Fourier transform is
-- positive at the origin.
example {d : ℕ} {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ} (hne : f ≠ 0)
    (hReal : ∀ x, ((f x).re : ℂ) = f x) (hRealFourier : ∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x)
    (hpos : ∀ x, 0 ≤ (𝓕 f x).re) : 0 < (f 0).re :=
  re_apply_zero_pos_of_cohnElkies hne hReal hRealFourier hpos
