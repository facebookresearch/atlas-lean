/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointCokernelAssembly
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Local functor preservation of original heterogeneous quotient diagrams

A zero-preserving functor gives the actual family-cokernel comparison.
Original individual cokernel preservation and preservation of their actual
wide-pushout diagram earn its invertibility. Coproduct preservation is not
an input: original target universality is reconstructed from those diagrams.

The index and category worlds remain independent; finite families use only
the indicated finite original colimits.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C} (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]

section Comparison

variable [HasCoproduct (fun i => F.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]

/-- Every zero-preserving functor gives the actual original family-cokernel comparison. -/
def wideJointCokernelComparison :
    cokernel (Sigma.desc (fun i => F.map (f i))) ⟶ F.obj (wideJointCokernel f Q) :=
  cokernel.desc _ (F.map (wideJointCokernelπ f Q))
    (by
      apply (familyCoproduct_comp_zero_iff (fun i => F.map (f i)) _).mpr
      intro i
      rw [← F.map_comp, wideJointCokernel_component_π, F.map_zero])

/-- The actual comparison retains the mapped original joint projection. -/
@[reassoc (attr := simp)]
theorem wideJointCokernelπ_comparison :
    cokernel.π (Sigma.desc (fun i => F.map (f i))) ≫ wideJointCokernelComparison F f Q =
      F.map (wideJointCokernelπ f Q) := cokernel.π_desc _ _ _

end Comparison

/-- Preserved individual quotient diagrams supply the actual mapped joint descent. -/
def wideJointMappedCokernelDesc (hQ : ∀ i, IsColimit (Q i))
    (hF : ∀ i, PreservesColimit (parallelPair (f i) 0) F)
    (hW : PreservesColimit
      (WidePushoutShape.wideSpan X (fun i => (Q i).pt) (fun i => (Q i).π)) F)
    {T : D} (a : F.obj X ⟶ T) (ha : ∀ i, F.map (f i) ≫ a = 0) :
    F.obj (wideJointCokernel f Q) ⟶ T := by
  letI := hW
  let ai : ∀ i, F.obj (Q i).pt ⟶ T := fun i => by
    letI := hF i
    exact (CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit (hQ i) F)
      a (ha i)).1
  have wi : ∀ i, F.map (Q i).π ≫ ai i = a := by
    intro i
    letI := hF i
    exact (CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit (hQ i) F)
      a (ha i)).2
  exact (isColimitOfPreserves F
    (colimit.isColimit (WidePushoutShape.wideSpan X (fun i => (Q i).pt)
      (fun i => (Q i).π)))).desc (WidePushoutShape.mkCocone a ai wi)

/-- The preserved original wide diagram keeps the actual joint-desc projection. -/
@[reassoc (attr := simp)]
theorem wideJointMappedCokernelπ_desc (hQ : ∀ i, IsColimit (Q i))
    (hF : ∀ i, PreservesColimit (parallelPair (f i) 0) F)
    (hW : PreservesColimit
      (WidePushoutShape.wideSpan X (fun i => (Q i).pt) (fun i => (Q i).π)) F)
    {T : D} (a : F.obj X ⟶ T) (ha : ∀ i, F.map (f i) ≫ a = 0) :
    F.map (wideJointCokernelπ f Q) ≫ wideJointMappedCokernelDesc F f Q hQ hF hW a ha = a := by
  letI := hW
  exact (isColimitOfPreserves F
    (colimit.isColimit (WidePushoutShape.wideSpan X (fun i => (Q i).pt)
      (fun i => (Q i).π)))).fac _ none

/-- Actual preservation of original individual cokernels makes the mapped head faithful. -/
theorem wideJointMappedCokernel_hom_ext (hQ : ∀ i, IsColimit (Q i))
    (hF : ∀ i, PreservesColimit (parallelPair (f i) 0) F)
    (hW : PreservesColimit
      (WidePushoutShape.wideSpan X (fun i => (Q i).pt) (fun i => (Q i).π)) F)
    {T : D} (a b : F.obj (wideJointCokernel f Q) ⟶ T)
    (h : F.map (wideJointCokernelπ f Q) ≫ a = F.map (wideJointCokernelπ f Q) ≫ b) :
    a = b := by
  letI := hW
  apply (isColimitOfPreserves F
    (colimit.isColimit (WidePushoutShape.wideSpan X (fun i => (Q i).pt)
      (fun i => (Q i).π)))).hom_ext
  rintro (_ | i)
  · exact h
  · letI := hF i
    letI := epi_of_isColimit_cofork (CokernelCofork.mapIsColimit (hQ i) F)
    apply (cancel_epi (F.map (Q i).π)).mp
    simpa only [← Category.assoc, ← F.map_comp, WidePushout.arrow_ι,
      wideJointCokernelπ] using h

section LocalIsomorphism

variable [HasCoproduct (fun i => F.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]

/-- The mapped original head gives a cokernel cofork for the actual mapped family. -/
def wideJointMappedCokernelCofork :
    CokernelCofork (Sigma.desc (fun i => F.map (f i))) :=
  CokernelCofork.ofπ (F.map (wideJointCokernelπ f Q))
    (by
      apply (familyCoproduct_comp_zero_iff (fun i => F.map (f i)) _).mpr
      intro i
      rw [← F.map_comp, wideJointCokernel_component_π, F.map_zero])

/-- Local original quotient and wide-diagram preservation earn the actual target cokernel. -/
def wideJointMappedCokernelCoforkIsColimit (hQ : ∀ i, IsColimit (Q i))
    (hF : ∀ i, PreservesColimit (parallelPair (f i) 0) F)
    (hW : PreservesColimit
      (WidePushoutShape.wideSpan X (fun i => (Q i).pt) (fun i => (Q i).π)) F) :
    IsColimit (wideJointMappedCokernelCofork F f Q) := by
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun a ha => wideJointMappedCokernelDesc F f Q hQ hF hW a
      ((familyCoproduct_comp_zero_iff (fun i => F.map (f i)) a).mp ha))
    (fun a ha => wideJointMappedCokernelπ_desc F f Q hQ hF hW a
      ((familyCoproduct_comp_zero_iff (fun i => F.map (f i)) a).mp ha)) ?_
  intro T a ha m hm
  apply wideJointMappedCokernel_hom_ext F f Q hQ hF hW
  rw [wideJointMappedCokernelπ_desc, hm]

/-- Preserved original finite quotient diagrams earn the actual native target isomorphism. -/
def wideJointCokernelLocalIso (hQ : ∀ i, IsColimit (Q i))
    (hF : ∀ i, PreservesColimit (parallelPair (f i) 0) F)
    (hW : PreservesColimit
      (WidePushoutShape.wideSpan X (fun i => (Q i).pt) (fun i => (Q i).π)) F) :
    F.obj (wideJointCokernel f Q) ≅ cokernel (Sigma.desc (fun i => F.map (f i))) :=
  (wideJointMappedCokernelCoforkIsColimit F f Q hQ hF hW).coconePointUniqueUpToIso
    (cokernelIsCokernel (Sigma.desc (fun i => F.map (f i))))

/-- The inverse earned local isomorphism is the original native family comparison. -/
theorem wideJointCokernelLocalIso_inv (hQ : ∀ i, IsColimit (Q i))
    (hF : ∀ i, PreservesColimit (parallelPair (f i) 0) F)
    (hW : PreservesColimit
      (WidePushoutShape.wideSpan X (fun i => (Q i).pt) (fun i => (Q i).π)) F) :
    (wideJointCokernelLocalIso F f Q hQ hF hW).inv = wideJointCokernelComparison F f Q := by
  apply (cancel_epi (cokernel.π (Sigma.desc (fun i => F.map (f i))))).mp
  rw [wideJointCokernelπ_comparison]
  exact (wideJointMappedCokernelCoforkIsColimit F f Q hQ hF hW).comp_coconePointUniqueUpToIso_inv
    (cokernelIsCokernel (Sigma.desc (fun i => F.map (f i)))) WalkingParallelPair.one

/-- Local original finite-colimit exactness proves invertibility of the actual family comparison. -/
theorem wideJointCokernelComparison_isIso (hQ : ∀ i, IsColimit (Q i))
    (hF : ∀ i, PreservesColimit (parallelPair (f i) 0) F)
    (hW : PreservesColimit
      (WidePushoutShape.wideSpan X (fun i => (Q i).pt) (fun i => (Q i).π)) F) :
    IsIso (wideJointCokernelComparison F f Q) := by
  rw [← wideJointCokernelLocalIso_inv F f Q hQ hF hW]
  infer_instance

end LocalIsomorphism

end CategoryTheory.Limits.JointEquations

