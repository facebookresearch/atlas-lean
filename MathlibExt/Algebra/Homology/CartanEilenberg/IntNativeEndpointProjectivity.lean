/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ProjectiveCyclesOpcycles
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntColumnQuasiIsoReduction
public import Lean.Elab.Tactic.Omega

/-!
# Projectivity of Cartan–Eilenberg endpoint objects

For each nonnegative resolution degree, the boundary and homology objects of the horizontal
row are projective. Their short exact sequences give projective cycles and opcycles. In the
integer chain convention, the outgoing image in degree `p` is the boundary object in degree `p
- 1`.

These projectivity results apply directly to the cycle and opcycle terms of the endpoint
resolutions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

private theorem nativeRowBoundaries_projective (n : ℕ) (p : ℤ) :
    Projective ((Q.bicomplex.flip.X (n : ℤ)).boundaries p) := by
  change Projective ((hBoundaries Q.bicomplex p).X n)
  obtain ⟨R, hR, _⟩ := Q.boundaries_resolution p
  have h := R.projective n
  rwa [hR] at h

private theorem nativeRowHomology_projective (n : ℕ) (p : ℤ) :
    Projective ((Q.bicomplex.flip.X (n : ℤ)).homology p) := by
  change Projective ((hHomologyCx Q.bicomplex p).X n)
  obtain ⟨R, hR, _⟩ := Q.homology_resolution p
  have h := R.projective n
  rwa [hR] at h

/-- The cycles in each horizontal row are projective by the boundary and homology resolution
fields. -/
theorem nativeRowCycles_projective (n : ℕ) (p : ℤ) :
    Projective ((Q.bicomplex.flip.X (n : ℤ)).cycles p) := by
  letI := Q.nativeRowBoundaries_projective n p
  letI := Q.nativeRowHomology_projective n p
  exact (Q.bicomplex.flip.X (n : ℤ)).projective_cycles_of_projective_boundaries_homology p

/-- The opcycles in each horizontal row are projective by its homology and the boundary in the
adjacent degree. -/
theorem nativeRowOpcycles_projective (n : ℕ) (p : ℤ) :
    Projective ((Q.bicomplex.flip.X (n : ℤ)).opcycles p) := by
  let K := Q.bicomplex.flip.X (n : ℤ)
  letI := Q.nativeRowHomology_projective n p
  letI := Q.nativeRowBoundaries_projective n (p - 1)
  letI : Projective (Abelian.image (K.d p ((ComplexShape.down ℤ).next p))) := by
    change Projective (Abelian.image (K.d p (p - 1)))
    have hprev : (ComplexShape.down ℤ).prev (p - 1) = p := by
      change p - 1 + 1 = p
      omega
    have h := Projective.of_iso (incomingImageKernelIso K (p - 1)).symm inferInstance
    simpa only [hprev] using h
  exact K.projective_opcycles_of_projective_homology_outgoingImage p

end CategoryTheory.CartanEilenbergResolutionInt

