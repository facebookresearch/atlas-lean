/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernel
public import Mathlib.CategoryTheory.Balanced

/-!
# Degree-preserving cut obstructions from a cohomology comparison

The homology sequence identifies the cokernel of the map into
quotient-complex homology with the kernel of the following first-term
homology map. A comparison kernel that is killed by that following map
therefore embeds into this cokernel.

The obstruction lies in the same homology degree as the cokernel comparison in the same degree, even
though its connecting representative
lies in the following degree. All maps are constructed from short exact sequences and cochain maps;
no graded or infinity outcome
is an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.HomologySequence.ComparisonKernel

namespace CutObstruction

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- The descended connecting map is killed by first-term homology inclusion. -/
@[reassoc]
theorem connectingDesc_first_zero (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    connectingDesc S hS i j hij ≫ HomologicalComplex.homologyMap S.f j = 0 := by
  apply (cancel_epi (cokernel.π (HomologicalComplex.homologyMap S.g i))).1
  simp only [Category.assoc, connectingDesc_π_assoc, comp_zero]
  exact hS.δ_comp i j hij

/-- The connecting cokernel maps to the first-term homology kernel. -/
def connectingDescToFirstKernel (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    cokernelTerm S i ⟶ kernel (HomologicalComplex.homologyMap S.f j) :=
  kernel.lift _ (connectingDesc S hS i j hij) (connectingDesc_first_zero S hS i j hij)

@[reassoc]
theorem connectingDescToFirstKernel_ι (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    connectingDescToFirstKernel S hS i j hij ≫ kernel.ι (HomologicalComplex.homologyMap S.f j) =
      connectingDesc S hS i j hij := kernel.lift_ι _ _ _

/-- The cokernel projection recovers the connecting kernel lift. -/
@[reassoc]
theorem connectingDescToFirstKernel_π (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    cokernel.π (HomologicalComplex.homologyMap S.g i) ≫ connectingDescToFirstKernel S hS i j hij =
      kernel.lift (HomologicalComplex.homologyMap S.f j) (hS.δ i j hij) (hS.δ_comp i j hij) := by
  apply (cancel_mono (kernel.ι (HomologicalComplex.homologyMap S.f j))).1
  simp only [Category.assoc, connectingDescToFirstKernel_ι,
    connectingDesc_π, kernel.lift_ι]

theorem connectingDescToFirstKernel_mono (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    Mono (connectingDescToFirstKernel S hS i j hij) := by
  letI : Mono (connectingDesc S hS i j hij) := (extensionSequence_shortExact S hS i j hij).mono_f
  constructor
  intro Z f g hfg
  apply (cancel_mono (connectingDesc S hS i j hij)).1
  calc
    f ≫ connectingDesc S hS i j hij = (f ≫ connectingDescToFirstKernel S hS i j hij) ≫
        kernel.ι (HomologicalComplex.homologyMap S.f j) := by
      rw [Category.assoc, connectingDescToFirstKernel_ι]
    _ = (g ≫ connectingDescToFirstKernel S hS i j hij) ≫
        kernel.ι (HomologicalComplex.homologyMap S.f j) := by rw [hfg]
    _ = g ≫ connectingDesc S hS i j hij := by rw [Category.assoc, connectingDescToFirstKernel_ι]

theorem connectingDescToFirstKernel_epi (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    Epi (connectingDescToFirstKernel S hS i j hij) := by
  letI : Epi (kernel.lift (HomologicalComplex.homologyMap S.f j)
    (hS.δ i j hij) (hS.δ_comp i j hij)) := (hS.homology_exact₁ i j hij).epi_kernelLift
  exact epi_of_epi_fac (connectingDescToFirstKernel_π S hS i j hij)

/-- The absolute-tail obstruction is a same-degree cokernel, with its following kernel. -/
def connectingDescKernelIso (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    cokernelTerm S i ≅ kernel (HomologicalComplex.homologyMap S.f j) := by
  letI : Mono (connectingDescToFirstKernel S hS i j hij) := connectingDescToFirstKernel_mono S hS i j hij
  letI : Epi (connectingDescToFirstKernel S hS i j hij) := connectingDescToFirstKernel_epi S hS i j hij
  letI : IsIso (connectingDescToFirstKernel S hS i j hij) :=
    isIso_of_mono_of_epi (connectingDescToFirstKernel S hS i j hij)
  exact asIso (connectingDescToFirstKernel S hS i j hij)

@[reassoc]
theorem connectingDescKernelIso_π_ι (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    cokernel.π (HomologicalComplex.homologyMap S.g i) ≫ (connectingDescKernelIso S hS i j hij).hom ≫
      kernel.ι (HomologicalComplex.homologyMap S.f j) = hS.δ i j hij := by
  simp only [connectingDescKernelIso, asIso_hom, Category.assoc,
    connectingDescToFirstKernel_ι, connectingDesc_π]

variable {S T : ShortComplex (HomologicalComplex C c)}

/-- The absolute cut is the cokernel of the composite first-complex inclusion. -/
def cutSequence (φ : S ⟶ T) {B : HomologicalComplex C c} (u : T.X₁ ⟶ B) :
    ShortComplex (HomologicalComplex C c) :=
  ShortComplex.cokernelSequence (φ.τ₁ ≫ u)

theorem cutSequence_shortExact (φ : S ⟶ T) {B : HomologicalComplex C c} (u : T.X₁ ⟶ B)
    [Mono (φ.τ₁ ≫ u)] : (cutSequence φ u).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact _
    mono_f := inferInstance
    epi_g := inferInstance }

/-- The comparison kernel is killed by the composite absolute-cut inclusion. -/
@[reassoc]
theorem extraKernelReader_cut_zero (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    {B : HomologicalComplex C c} (u : T.X₁ ⟶ B) (i j : ι) (hij : c.Rel i j) :
    extraKernelReader φ hS i j hij ≫ HomologicalComplex.homologyMap (φ.τ₁ ≫ u) j = 0 := by
  rw [HomologicalComplex.homologyMap_comp, ← Category.assoc,
    extraKernelReader_comparison_zero φ hS hT i j hij, zero_comp]

/-- The comparison-kernel reader lifts to the following absolute-cut kernel. -/
def extraKernelToCutKernel (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    {B : HomologicalComplex C c} (u : T.X₁ ⟶ B) (i j : ι) (hij : c.Rel i j) :
    extraKernel φ i ⟶ kernel (HomologicalComplex.homologyMap (φ.τ₁ ≫ u) j) :=
  kernel.lift _ (extraKernelReader φ hS i j hij) (extraKernelReader_cut_zero φ hS hT u i j hij)

@[reassoc]
theorem extraKernelToCutKernel_ι (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    {B : HomologicalComplex C c} (u : T.X₁ ⟶ B) (i j : ι) (hij : c.Rel i j) :
    extraKernelToCutKernel φ hS hT u i j hij ≫ kernel.ι (HomologicalComplex.homologyMap (φ.τ₁ ≫ u) j) =
      extraKernelReader φ hS i j hij := kernel.lift_ι _ _ _

theorem extraKernelToCutKernel_mono (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    {B : HomologicalComplex C c} (u : T.X₁ ⟶ B) (i j : ι) (hij : c.Rel i j) :
    Mono (extraKernelToCutKernel φ hS hT u i j hij) := by
  letI : Mono (extraKernelReader φ hS i j hij) := extraKernelReader_mono φ hS i j hij
  constructor
  intro Z f g hfg
  apply (cancel_mono (extraKernelReader φ hS i j hij)).1
  calc
    f ≫ extraKernelReader φ hS i j hij = (f ≫ extraKernelToCutKernel φ hS hT u i j hij) ≫
        kernel.ι (HomologicalComplex.homologyMap (φ.τ₁ ≫ u) j) := by
      rw [Category.assoc, extraKernelToCutKernel_ι]
    _ = (g ≫ extraKernelToCutKernel φ hS hT u i j hij) ≫
        kernel.ι (HomologicalComplex.homologyMap (φ.τ₁ ≫ u) j) := by rw [hfg]
    _ = g ≫ extraKernelReader φ hS i j hij := by rw [Category.assoc, extraKernelToCutKernel_ι]

/-- The additional comparison term embeds into the same-degree finite-cut cohomology obstruction. -/
def extraKernelToCutCokernel (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    {B : HomologicalComplex C c} (u : T.X₁ ⟶ B) [Mono (φ.τ₁ ≫ u)]
    (i j : ι) (hij : c.Rel i j) :
    extraKernel φ i ⟶ cokernel (HomologicalComplex.homologyMap (cokernel.π (φ.τ₁ ≫ u)) i) :=
  extraKernelToCutKernel φ hS hT u i j hij ≫
    (connectingDescKernelIso (cutSequence φ u) (cutSequence_shortExact φ u) i j hij).inv

theorem extraKernelToCutCokernel_mono (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    {B : HomologicalComplex C c} (u : T.X₁ ⟶ B) [Mono (φ.τ₁ ≫ u)]
    (i j : ι) (hij : c.Rel i j) : Mono (extraKernelToCutCokernel φ hS hT u i j hij) := by
  letI : Mono (extraKernelToCutKernel φ hS hT u i j hij) := extraKernelToCutKernel_mono φ hS hT u i j hij
  unfold extraKernelToCutCokernel
  infer_instance

/-- The degree-preserving cokernel reader retains its exact following-degree connecting representative. -/
@[reassoc]
theorem extraKernelToCutCokernel_ι (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    {B : HomologicalComplex C c} (u : T.X₁ ⟶ B) [Mono (φ.τ₁ ≫ u)]
    (i j : ι) (hij : c.Rel i j) :
    extraKernelToCutCokernel φ hS hT u i j hij ≫
      (connectingDescKernelIso (cutSequence φ u) (cutSequence_shortExact φ u) i j hij).hom ≫
        kernel.ι (HomologicalComplex.homologyMap (φ.τ₁ ≫ u) j) = extraKernelReader φ hS i j hij := by
  rw [extraKernelToCutCokernel, Category.assoc, Iso.inv_hom_id_assoc, extraKernelToCutKernel_ι]

end CutObstruction

end HomologicalComplex.HomologySequence.ComparisonKernel
