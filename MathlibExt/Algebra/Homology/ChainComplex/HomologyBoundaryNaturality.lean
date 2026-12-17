/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveHomologySplitting

/-!
# Naturality of the original homology boundary corestriction

The native kernel map on homology boundaries commutes with the
original incoming differential. It induces a morphism of the
original cycle, degree object and outgoing-boundary short complexes.
No projective splitting is needed for these maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
    {K L : ChainComplex C ℤ}

/-- The native boundary map retains the original differential corestriction. -/
@[reassoc]
theorem homologyBoundaryProjection_naturality (f : K ⟶ L) (i j : ℤ) :
    homologyBoundaryProjection K i j ≫
        kernel.map (K.homologyπ j) (L.homologyπ j) (cyclesMap f j)
          (homologyMap f j) (homologyπ_naturality f j) =
      f.f i ≫ homologyBoundaryProjection L i j := by
  apply (cancel_mono (kernel.ι (L.homologyπ j))).mp
  apply (cancel_mono (L.iCycles j)).mp
  simpa only [Category.assoc, kernel.map, homologyBoundaryProjection,
    kernel.lift_ι_assoc, cyclesMap_i, toCycles_i_assoc, toCycles_i]
    using (f.comm i j).symm

/-- An arbitrary chain map acts on the same cycle and outgoing-boundary sequence. -/
def cycleBoundarySequenceMap (f : K ⟶ L) (i : ℤ) :
    cycleBoundarySequence K i ⟶ cycleBoundarySequence L i where
  τ₁ := cyclesMap f i
  τ₂ := f.f i
  τ₃ := kernel.map (K.homologyπ (i - 1)) (L.homologyπ (i - 1))
    (cyclesMap f (i - 1)) (homologyMap f (i - 1)) (homologyπ_naturality f (i - 1))
  comm₁₂ := cyclesMap_i f i
  comm₂₃ := (homologyBoundaryProjection_naturality f i (i - 1)).symm

end ChainComplex
