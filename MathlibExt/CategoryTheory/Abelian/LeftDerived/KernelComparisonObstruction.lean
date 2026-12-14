/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightExactKernelComparison
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact

/-!
# The first derived boundary of an epic kernel comparison

For a right exact additive functor `F` and an epimorphism `f : X ⟶ Y`, the
original left-derived boundary maps onto `kernel (kernelComparison f F)`.
The preceding map `L₁F(f)` presents this obstruction as its cokernel. If `X`
is projective, the boundary is an isomorphism from `L₁F(Y)` itself.

The boundary is the native horseshoe connecting map followed by the
canonical identification `L₀F ≅ F` and the actual kernel lift. No kernel
preservation or flatness hypothesis is used to construct it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.LeftDerivedDelta

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  {X Y : C} (f : X ⟶ Y) [Epi f]

private theorem kernelSequenceShortExact : (ShortComplex.kernelSequence f).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
    (by infer_instance) (by infer_instance)

/-- The original derived boundary, with its degree-zero target identified with `F`. -/
def kernelComparisonDelta : (F.leftDerived 1).obj Y ⟶ F.obj (kernel f) :=
  LDdelta F 0 (ShortComplex.kernelSequence f) (kernelSequenceShortExact f) ≫
    F.fromLeftDerivedZero.app (kernel f)

@[reassoc (attr := simp)]
theorem kernelComparisonDelta_comp_map_ι :
    kernelComparisonDelta F f ≫ F.map (kernel.ι f) = 0 := by
  obtain ⟨w, _⟩ := LDexact_A F 0 (ShortComplex.kernelSequence f)
    (kernelSequenceShortExact f)
  dsimp only [kernelComparisonDelta]
  rw [Category.assoc, ← F.fromLeftDerivedZero.naturality (kernel.ι f),
    ← Category.assoc, w, zero_comp]

@[reassoc (attr := simp)]
theorem kernelComparisonDelta_comp_comparison :
    kernelComparisonDelta F f ≫ kernelComparison f F = 0 := by
  apply (cancel_mono (kernel.ι (F.map f))).1
  simpa only [Category.assoc, kernelComparison_comp_ι, zero_comp] using
    kernelComparisonDelta_comp_map_ι F f

/-- The connecting map into the actual kernel of the original comparison. -/
def kernelComparisonBoundary :
    (F.leftDerived 1).obj Y ⟶ kernel (kernelComparison f F) :=
  kernel.lift _ (kernelComparisonDelta F f) (kernelComparisonDelta_comp_comparison F f)

@[reassoc (attr := simp)]
theorem kernelComparisonBoundary_ι :
    kernelComparisonBoundary F f ≫ kernel.ι (kernelComparison f F) =
      kernelComparisonDelta F f :=
  kernel.lift_ι _ _ _

/-- Identifying degree zero preserves the actual exact derived boundary segment. -/
theorem kernelComparisonDelta_exact :
    (ShortComplex.mk (kernelComparisonDelta F f) (F.map (kernel.ι f))
      (kernelComparisonDelta_comp_map_ι F f)).Exact := by
  obtain ⟨w, h⟩ := LDexact_A F 0 (ShortComplex.kernelSequence f)
    (kernelSequenceShortExact f)
  let A := ShortComplex.mk
    (LDdelta F 0 (ShortComplex.kernelSequence f) (kernelSequenceShortExact f))
    ((F.leftDerived 0).map (kernel.ι f)) w
  let B := ShortComplex.mk (kernelComparisonDelta F f) (F.map (kernel.ι f))
    (kernelComparisonDelta_comp_map_ι F f)
  let φ : A ⟶ B :=
    { τ₁ := 𝟙 _
      τ₂ := F.fromLeftDerivedZero.app (kernel f)
      τ₃ := F.fromLeftDerivedZero.app X
      comm₁₂ := by simp only [A, B, kernelComparisonDelta, id_comp]
      comm₂₃ := (F.fromLeftDerivedZero.naturality (kernel.ι f)).symm }
  haveI leftEpi : Epi φ.τ₁ := by change Epi (𝟙 _); infer_instance
  haveI middleIso : IsIso φ.τ₂ := by
    change IsIso (F.fromLeftDerivedZero.app (kernel f)); infer_instance
  haveI rightMono : Mono φ.τ₃ := by
    change Mono (F.fromLeftDerivedZero.app X); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 h

/-- The boundary onto the comparison obstruction is epic for every epic `f`. -/
theorem kernelComparisonBoundary_epi : Epi (kernelComparisonBoundary F f) := by
  let A := ShortComplex.mk (kernelComparisonDelta F f) (kernelComparison f F)
    (kernelComparisonDelta_comp_comparison F f)
  let B := ShortComplex.mk (kernelComparisonDelta F f) (F.map (kernel.ι f))
    (kernelComparisonDelta_comp_map_ι F f)
  let φ : A ⟶ B :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι (F.map f)
      comm₁₂ := by simp only [id_comp, comp_id]
      comm₂₃ := by simp only [id_comp, kernelComparison_comp_ι] }
  haveI leftEpi : Epi φ.τ₁ := by change Epi (𝟙 _); infer_instance
  haveI middleIso : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  haveI rightMono : Mono φ.τ₃ := by change Mono (kernel.ι (F.map f)); infer_instance
  have h : A.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (kernelComparisonDelta_exact F f)
  simpa only [A, kernelComparisonBoundary] using h.epi_kernelLift

@[reassoc (attr := simp)]
theorem leftDerived_map_comp_kernelComparisonBoundary :
    (F.leftDerived 1).map f ≫ kernelComparisonBoundary F f = 0 := by
  obtain ⟨w, _⟩ := LDexact_C F 0 (ShortComplex.kernelSequence f)
    (kernelSequenceShortExact f)
  apply (cancel_mono (kernel.ι (kernelComparison f F))).1
  simp only [Category.assoc, kernelComparisonBoundary_ι, zero_comp]
  dsimp only [kernelComparisonDelta]
  rw [← Category.assoc, w, zero_comp]

/-- The preceding derived map is the actual relation map for the obstruction. -/
theorem kernelComparisonBoundary_exact :
    (ShortComplex.mk ((F.leftDerived 1).map f) (kernelComparisonBoundary F f)
      (leftDerived_map_comp_kernelComparisonBoundary F f)).Exact := by
  obtain ⟨w, h⟩ := LDexact_C F 0 (ShortComplex.kernelSequence f)
    (kernelSequenceShortExact f)
  let A := ShortComplex.mk ((F.leftDerived 1).map f) (kernelComparisonBoundary F f)
    (leftDerived_map_comp_kernelComparisonBoundary F f)
  let B := ShortComplex.mk ((F.leftDerived 1).map f)
    (LDdelta F 0 (ShortComplex.kernelSequence f) (kernelSequenceShortExact f)) w
  let φ : A ⟶ B :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι (kernelComparison f F) ≫
        inv (F.fromLeftDerivedZero.app (kernel f))
      comm₁₂ := by simp only [id_comp, comp_id]
      comm₂₃ := by
        simp only [id_comp, ← Category.assoc, kernelComparisonBoundary_ι]
        simp only [kernelComparisonDelta, Category.assoc, IsIso.hom_inv_id, comp_id] }
  haveI leftEpi : Epi φ.τ₁ := by change Epi (𝟙 _); infer_instance
  haveI middleIso : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  haveI rightMono : Mono φ.τ₃ := by
    change Mono (kernel.ι (kernelComparison f F) ≫
      inv (F.fromLeftDerivedZero.app (kernel f)))
    infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h

/-- The native boundary realizes the obstruction as the cokernel of `L₁F(f)`. -/
def kernelComparisonBoundary_isCokernel :
    IsColimit (CokernelCofork.ofπ (kernelComparisonBoundary F f)
      (leftDerived_map_comp_kernelComparisonBoundary F f)) := by
  haveI boundaryEpi := kernelComparisonBoundary_epi F f
  exact (kernelComparisonBoundary_exact F f).gIsCokernel

/-- No vanishing of `L₁F(X)` is required for this quotient identification. -/
def kernelComparisonDerivedCokernelIso :
    cokernel ((F.leftDerived 1).map f) ≅ kernel (kernelComparison f F) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    (kernelComparisonBoundary_isCokernel F f)

@[reassoc (attr := simp)]
theorem cokernel_π_kernelComparisonDerivedCokernelIso_hom :
    cokernel.π ((F.leftDerived 1).map f) ≫ (kernelComparisonDerivedCokernelIso F f).hom =
      kernelComparisonBoundary F f := by
  simpa only [kernelComparisonDerivedCokernelIso] using
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
      (kernelComparisonBoundary_isCokernel F f) WalkingParallelPair.one

/-- Projectivity of the actual middle object makes the boundary monic. -/
theorem kernelComparisonBoundary_mono [Projective X] :
    Mono (kernelComparisonBoundary F f) := by
  obtain ⟨w, h⟩ := LDexact_C F 0 (ShortComplex.kernelSequence f)
    (kernelSequenceShortExact f)
  haveI deltaMono : Mono
      (LDdelta F 0 (ShortComplex.kernelSequence f) (kernelSequenceShortExact f)) :=
    h.mono_g ((Functor.isZero_leftDerived_obj_projective_succ F 0 X).eq_of_src _ _)
  haveI deltaIdentifiedMono : Mono (kernelComparisonDelta F f) := by
    dsimp only [kernelComparisonDelta]
    infer_instance
  dsimp only [kernelComparisonBoundary]
  infer_instance

/-- The first derived object is the obstruction when the original middle object is projective. -/
def kernelComparisonFirstDerivedIso [Projective X] :
    (F.leftDerived 1).obj Y ≅ kernel (kernelComparison f F) := by
  haveI boundaryEpi := kernelComparisonBoundary_epi F f
  haveI boundaryMono := kernelComparisonBoundary_mono F f
  haveI boundaryIso : IsIso (kernelComparisonBoundary F f) := isIso_of_mono_of_epi _
  exact asIso (kernelComparisonBoundary F f)

@[reassoc (attr := simp)]
theorem kernelComparisonFirstDerivedIso_hom_ι [Projective X] :
    (kernelComparisonFirstDerivedIso F f).hom ≫ kernel.ι (kernelComparison f F) =
      kernelComparisonDelta F f :=
  kernelComparisonBoundary_ι F f

/-- In a projective presentation, kernel preservation is equivalent to first derived vanishing. -/
theorem preservesKernel_iff_isZero_firstDerived [Projective X] :
    PreservesLimit (parallelPair f 0) F ↔ IsZero ((F.leftDerived 1).obj Y) := by
  rw [preservesKernel_iff_isZero_kernelComparison_kernel F f]
  constructor
  · intro h
    exact IsZero.of_iso h (kernelComparisonFirstDerivedIso F f)
  · intro h
    exact IsZero.of_iso h (kernelComparisonFirstDerivedIso F f).symm

section Naturality

variable {X' Y' : C} (g : X' ⟶ Y') [Epi g]
  (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g)

/-- A map of original epimorphisms induces the native map of their obstruction kernels. -/
def kernelComparisonObstructionMap :
    kernel (kernelComparison f F) ⟶ kernel (kernelComparison g F) :=
  kernel.map (kernelComparison f F) (kernelComparison g F)
    (F.map (kernel.map f g a b w))
    (kernel.map (F.map f) (F.map g) (F.map a) (F.map b)
      (by rw [← F.map_comp, w, F.map_comp]))
    (kernelComparison_comp_kernel_map (f := f) (G := F) g a b w)

@[reassoc (attr := simp)]
theorem kernelComparisonObstructionMap_ι :
    kernelComparisonObstructionMap F f g a b w ≫ kernel.ι (kernelComparison g F) =
      kernel.ι (kernelComparison f F) ≫ F.map (kernel.map f g a b w) :=
  kernel.lift_ι _ _ _

/-- The original horseshoe boundary commutes with a map of the original kernel sequences. -/
@[reassoc]
theorem kernelComparisonBoundary_naturality :
    (F.leftDerived 1).map b ≫ kernelComparisonBoundary F g =
      kernelComparisonBoundary F f ≫ kernelComparisonObstructionMap F f g a b w := by
  let φ : ShortComplex.kernelSequence f ⟶ ShortComplex.kernelSequence g :=
    { τ₁ := kernel.map f g a b w
      τ₂ := a
      τ₃ := b
      comm₁₂ := by simp only [ShortComplex.kernelSequence, kernel.map, kernel.lift_ι]
      comm₂₃ := w.symm }
  have h := LDdelta_natural F 0 (ShortComplex.kernelSequence g)
    (ShortComplex.kernelSequence f) φ (kernelSequenceShortExact g)
    (kernelSequenceShortExact f)
  apply (cancel_mono (kernel.ι (kernelComparison g F))).1
  simp only [Category.assoc, kernelComparisonBoundary_ι,
    kernelComparisonObstructionMap_ι, kernelComparisonBoundary_ι_assoc]
  dsimp only [kernelComparisonDelta]
  calc
    _ = LDdelta F 0 (ShortComplex.kernelSequence f) (kernelSequenceShortExact f) ≫
        (F.leftDerived 0).map (kernel.map f g a b w) ≫
          F.fromLeftDerivedZero.app (kernel g) := by
      simpa only [φ, Category.assoc] using
        congrArg (fun t => t ≫ F.fromLeftDerivedZero.app (kernel g)) h
    _ = _ := by
      rw [F.fromLeftDerivedZero.naturality (kernel.map f g a b w)]
      exact (Category.assoc _ _ _).symm

/-- The projective-presentation isomorphisms use the same natural boundary. -/
@[reassoc]
theorem kernelComparisonFirstDerivedIso_naturality [Projective X] [Projective X'] :
    (F.leftDerived 1).map b ≫ (kernelComparisonFirstDerivedIso F g).hom =
      (kernelComparisonFirstDerivedIso F f).hom ≫
        kernelComparisonObstructionMap F f g a b w :=
  kernelComparisonBoundary_naturality F f g a b w

end Naturality

end CategoryTheory.LeftDerivedDelta
