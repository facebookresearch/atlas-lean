/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import MathlibExt.Topology.Algebra.Projectivization

/-!
# Tests for the topology of projective spaces

These examples check that complex projective space is compact, path-connected, second countable
and Hausdorff, that real projective spaces of finite-dimensional normed spaces are compact,
path-connected Hausdorff spaces, and that the projective space of an infinite-dimensional Hilbert
space is Hausdorff. They also test membership in the affine open sets of the projective line,
use their covering, evaluate an affine coordinate (including its value `0` where the denominator
vanishes), use the minor criterion for equality of lines, and compute with the zero locus of a
homogeneous quadratic polynomial.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization
open _root_.Projectivization

namespace MathlibExtTest.Topology.Algebra.Projectivization

-- Complex projective space is compact, path-connected, second countable and Hausdorff.
example (n : ℕ) : CompactSpace (ℙ ℂ (Fin (n + 1) → ℂ)) := inferInstance

example (n : ℕ) : PathConnectedSpace (ℙ ℂ (Fin (n + 1) → ℂ)) := inferInstance

example (n : ℕ) : ConnectedSpace (ℙ ℂ (Fin (n + 1) → ℂ)) := inferInstance

example (n : ℕ) : SecondCountableTopology (ℙ ℂ (Fin (n + 1) → ℂ)) := inferInstance

example (n : ℕ) : T2Space (ℙ ℂ (Fin (n + 1) → ℂ)) := inferInstance

-- Real projective spaces of finite-dimensional normed spaces are compact, path-connected and
-- Hausdorff.
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] : CompactSpace (ℙ ℝ V) ∧ PathConnectedSpace (ℙ ℝ V) ∧ T2Space (ℙ ℝ V) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

-- The projective space of the infinite-dimensional Hilbert space `ℓ²` is Hausdorff.
example : T2Space (ℙ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := inferInstance

-- The affine coordinate `x₁ / x₀` of the point `[1 : z]` of the projective line is `z`.
example (z : ℂ) :
    ratio (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
      (ContinuousLinearMap.proj 1) (mk ℂ ![1, z] (by simp [funext_iff, Fin.forall_fin_two])) =
      z := by
  simp

-- The point `[1 : z]` lies in the affine open set of the first coordinate functional.
example (z : ℂ) : mk ℂ ![1, z] (by simp [funext_iff, Fin.forall_fin_two]) ∈
    affineOpen (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0) := by
  simp

-- The point `[0 : 1]` does not lie in it, but lies in that of the second coordinate functional.
example : mk ℂ ![0, 1] (by simp [funext_iff, Fin.forall_fin_two]) ∉
    affineOpen (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0) := by
  simp

example : mk ℂ ![0, 1] (by simp [funext_iff, Fin.forall_fin_two]) ∈
    affineOpen (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) := by
  simp

-- Outside the first affine open set, the first-chart coordinate `x₁ / x₀` takes the value `0`.
example :
    ratio (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
      (ContinuousLinearMap.proj 1) (mk ℂ ![0, 1] (by simp [funext_iff, Fin.forall_fin_two])) =
      0 := by
  simp

-- Every point of the projective line lies in one of the two affine open sets.
example (p : ℙ ℂ (Fin 2 → ℂ)) :
    p ∈ affineOpen (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0) ∨
      p ∈ affineOpen (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) := by
  have hp : p ∈ ⋃ i : Fin 2,
      affineOpen (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i) := by
    rw [iUnion_affineOpen_proj]
    exact Set.mem_univ p
  simpa [Fin.exists_fin_two] using hp

-- Proportional vectors span the same line, so all their `2 × 2` minors vanish.
example (v : Fin 2 → ℂ) (hv : v ≠ 0) (f g : (Fin 2 → ℂ) →L[ℂ] ℂ) :
    f v * g ((2 : ℂ) • v) = f ((2 : ℂ) • v) * g v :=
  (mk_eq_mk_iff_forall_dual hv (smul_ne_zero two_ne_zero hv)).1
    ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨2⁻¹, by simp [smul_smul]⟩) f g

private theorem isHomogeneous_X₀X₁ (F : MvPolynomial (Fin 3) ℂ)
    (hF : F ∈ ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 3) ℂ))) :
    ∃ d, F.IsHomogeneous d :=
  ⟨2, (Set.mem_singleton_iff.1 hF) ▸
    (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1)⟩

-- The point `[1 : 0 : 0]` lies on the zero locus of `x₀ x₁` in the complex projective plane.
example : mk ℂ ![1, 0, 0] (by simp [funext_iff, Fin.forall_fin_succ]) ∈
    zeroLocus ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 3) ℂ)) := by
  rw [mk_mem_zeroLocus isHomogeneous_X₀X₁]
  simp

-- This zero locus is compact.
example : IsCompact (zeroLocus ({MvPolynomial.X 0 * MvPolynomial.X 1} :
    Set (MvPolynomial (Fin 3) ℂ))) :=
  isCompact_zeroLocus isHomogeneous_X₀X₁

end MathlibExtTest.Topology.Algebra.Projectivization
