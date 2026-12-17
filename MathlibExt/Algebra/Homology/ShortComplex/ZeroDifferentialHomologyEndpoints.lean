/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Kernel and cokernel endpoints of homology

A zero incoming map makes the canonical cycles-to-homology projection an
isomorphism. A zero outgoing map makes the homology-to-opcycles inclusion
an isomorphism. The native kernel and cokernel comparisons then identify
homology with the actual remaining endpoint, retaining its original maps.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (S : ShortComplex C)

/-- **Kernel endpoint of zero-incoming homology.** When f=0, the canonical
projection identifies homology with the kernel of the original outgoing map g.

Source: derived here. -/
def homologyKernelIsoOfLeftZero (hf : S.f = 0) : S.homology ≅ kernel S.g := by
  letI : IsIso S.homologyπ := S.isIso_homologyπ hf
  exact (asIso S.homologyπ).symm ≪≫ S.cyclesIsoKernel

/-- **Original kernel inclusion.** The cycles projection followed by the
kernel-endpoint Iso and the kernel inclusion is the original cycles inclusion.

Source: derived here. -/
@[reassoc]
theorem homologyKernelIsoOfLeftZero_π (hf : S.f = 0) :
    S.homologyπ ≫ (S.homologyKernelIsoOfLeftZero hf).hom ≫ kernel.ι S.g = S.iCycles := by
  letI : IsIso S.homologyπ := S.isIso_homologyπ hf
  simp [homologyKernelIsoOfLeftZero, Category.assoc, cyclesIsoKernel]

/-- **Cokernel endpoint of zero-outgoing homology.** When g=0, the canonical
inclusion identifies homology with the cokernel of the original incoming map f.

Source: derived here. -/
def homologyCokernelIsoOfRightZero (hg : S.g = 0) : S.homology ≅ cokernel S.f := by
  letI : IsIso S.homologyι := S.isIso_homologyι hg
  exact asIso S.homologyι ≪≫ S.opcyclesIsoCokernel

/-- **Original cokernel projection.** The original projection followed by
the inverse endpoint Iso and the homology inclusion is the opcycles projection.

Source: derived here. -/
@[reassoc]
theorem homologyCokernelIsoOfRightZero_ι (hg : S.g = 0) :
    cokernel.π S.f ≫ (S.homologyCokernelIsoOfRightZero hg).inv ≫ S.homologyι =
      S.pOpcycles := by
  letI : IsIso S.homologyι := S.isIso_homologyι hg
  simp [homologyCokernelIsoOfRightZero, Category.assoc, opcyclesIsoCokernel]

end CategoryTheory.ShortComplex
