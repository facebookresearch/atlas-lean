/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.RingTheory.DifferentialGraded.CoradicalFiltration
public import MathlibExt.RingTheory.DifferentialGraded.TensorPowers

/-!
# Coradical stage subcomplexes

For a candidate `Δbar : C ⟶ C ⊗ C`, each fixed stage `n` is the categorical `kernel (redComulPowFrom Δbar (n + 1))` in
`CochainComplex (ModuleCat R) ℤ`, with its inclusion, kernel condition, lift,
computation, and uniqueness reusing the `kernel.*` API after the exact
`ReducedKernels` pattern. Differentials are preserved automatically by being a
kernel object, not by a separate `Hom.comm` reproof. Degreewise, the evaluation
functor's preserved-kernel comparison composed with `ModuleCat.kernelIsoKer`
identifies the stage component with the `IsInFilt` kernel submodule, giving a
usable bridge in both directions without claiming definitional equality. Only
the zero-to-one inclusion `F₀ ⊆ F₁` is proved, via the explicit inverse of
`CochainComplex.tensorIsoRight (HomologicalComplex.leftUnitor C).symm` and
`map_zero`. The source `(n + 1)` filtration convention is kept, so `F₀` is the
kernel of `Δbar` up to the degree-one iso.

## Maps and computation laws

* `IsInFilt.stageSubcomplex`: fixed stage as `kernel (redComulPowFrom Δbar (n+1))`.
* `IsInFilt.stageSubcomplexι`: inclusion `kernel.ι` of the stage.
* `IsInFilt.stageSubcomplex_condition`: kernel condition for the inclusion.
* `IsInFilt.stageSubcomplex_lift`: generic lift through the stage kernel.
* `IsInFilt.stageSubcomplex_lift_ι`: computation for the stage lift.
* `IsInFilt.stageSubcomplex_lift_unique`: uniqueness for the stage lift via the
  generic kernel universal property.
* `IsInFilt.stageIsoKer`: degreewise bridge `(eval i).obj stage ≅ ModuleCat.of ker`
  as `PreservesKernel.iso` composed with `ModuleCat.kernelIsoKer`.
* `IsInFilt.stage_apply_mem`: inclusion image satisfies `IsInFilt`.
* `IsInFilt.stage_exists_of_mem`: `IsInFilt` yields a stage preimage under inclusion.
* `IsInFilt.mono_zero_one`: `F₀ ⊆ F₁` via the iso inverse and `map_zero`.
* `IsConilpotent.exists_mem_stageSubcomplex`: elementwise exhaustion as a stage
  component preimage under inclusion.


-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- Fixed stage as the genuine categorical kernel of the canonical iterate.
Keeps the source `(n + 1)` convention, so `F₀` is the kernel of `Δbar` up to
the degree-one iso. -/
noncomputable def IsInFilt.stageSubcomplex
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ) :
    CochainComplex (ModuleCat R) ℤ :=
  kernel (redComulPowFrom Δbar (n + 1))

/-- Inclusion of the stage kernel. -/
noncomputable def IsInFilt.stageSubcomplexι
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ) :
    IsInFilt.stageSubcomplex Δbar n ⟶ C :=
  kernel.ι (redComulPowFrom Δbar (n + 1))

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Kernel condition: the stage inclusion followed by the iterate is zero. -/
theorem IsInFilt.stageSubcomplex_condition
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ) :
    IsInFilt.stageSubcomplexι Δbar n ≫ redComulPowFrom Δbar (n + 1) = 0 :=
  kernel.condition (redComulPowFrom Δbar (n + 1))

/-- Generic lift through the stage kernel. -/
noncomputable def IsInFilt.stageSubcomplex_lift
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ)
    {X : CochainComplex (ModuleCat R) ℤ} (f : X ⟶ C)
    (h : f ≫ redComulPowFrom Δbar (n + 1) = 0) :
    X ⟶ IsInFilt.stageSubcomplex Δbar n :=
  kernel.lift (redComulPowFrom Δbar (n + 1)) f h

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Computation for the stage-kernel lift. -/
theorem IsInFilt.stageSubcomplex_lift_ι
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ)
    {X : CochainComplex (ModuleCat R) ℤ} (f : X ⟶ C)
    (h : f ≫ redComulPowFrom Δbar (n + 1) = 0) :
    IsInFilt.stageSubcomplex_lift Δbar n f h ≫
      IsInFilt.stageSubcomplexι Δbar n = f :=
  kernel.lift_ι (redComulPowFrom Δbar (n + 1)) f h

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Uniqueness for the stage-kernel lift via the pinned generic kernel
universal property. -/
theorem IsInFilt.stageSubcomplex_lift_unique
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ)
    {X : CochainComplex (ModuleCat R) ℤ} (f : X ⟶ C)
    (h : f ≫ redComulPowFrom Δbar (n + 1) = 0)
    (g : X ⟶ IsInFilt.stageSubcomplex Δbar n)
    (hg : g ≫ IsInFilt.stageSubcomplexι Δbar n = f) :
    g = IsInFilt.stageSubcomplex_lift Δbar n f h := by
  unfold IsInFilt.stageSubcomplex IsInFilt.stageSubcomplex_lift
    IsInFilt.stageSubcomplexι at *
  have h1 : g ≫ kernel.ι (redComulPowFrom Δbar (n + 1)) =
      kernel.lift (redComulPowFrom Δbar (n + 1)) f h ≫
        kernel.ι (redComulPowFrom Δbar (n + 1)) := by
    rw [hg, kernel.lift_ι]
  exact Fork.IsLimit.hom_ext (kernelIsKernel (redComulPowFrom Δbar (n + 1))) h1

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Honest zero-to-one stage inclusion, without coassociativity.
From `(E.hom) (Δbar x) = 0` with `E` the `tensorIsoRight` iso, the explicit
inverse gives `Δbar x = 0`; then `map_zero` closes stage one. -/
theorem IsInFilt.mono_zero_one
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (i : ℤ) (x : ↥(C.X i))
    (h0 : IsInFilt Δbar 0 i x) : IsInFilt Δbar 1 i x := by
  have h0' : ((((redComulPowFrom Δbar (0 + 1)).f i)) x = 0) := h0
  change ((((redComulPowFrom Δbar (1 + 1)).f i)) x = 0)
  rw [redComulPowFrom_succ (n := 0)] at h0'
  rw [redComulPowFrom_succ (n := 1)] at ⊢
  have hEhom : (CochainComplex.tensorIsoRight
      ((HomologicalComplex.leftUnitor C).symm)).hom
      = HomologicalComplex.tensorHom (redComulPowFrom Δbar 0) (𝟙 C) := rfl
  rw [← hEhom] at h0'
  change (((CochainComplex.tensorIsoRight
      ((HomologicalComplex.leftUnitor C).symm)).hom.f i) (((Δbar).f i) x) = 0) at h0'
  have hy0 : (((CochainComplex.tensorIsoRight
      ((HomologicalComplex.leftUnitor C).symm)).hom.f i) (((Δbar).f i) x) = 0) :=
    h0'
  have hhom_inv := (CochainComplex.tensorIsoRight (C := C)
    ((HomologicalComplex.leftUnitor C).symm)).hom_inv_id
  have hy : ((((Δbar).f i)) x = 0) := by
    have h3 := congrArg (fun m => m (((Δbar).f i) x))
      (congrArg (fun N => N.f i) hhom_inv)
    change (((CochainComplex.tensorIsoRight
        ((HomologicalComplex.leftUnitor C).symm)).inv.f i)
        (((CochainComplex.tensorIsoRight
          ((HomologicalComplex.leftUnitor C).symm)).hom.f i) (((Δbar).f i) x))
        = (((Δbar).f i) x)) at h3
    have h4 : (((CochainComplex.tensorIsoRight
        ((HomologicalComplex.leftUnitor C).symm)).inv.f i)
        (((CochainComplex.tensorIsoRight
          ((HomologicalComplex.leftUnitor C).symm)).hom.f i) (((Δbar).f i) x))
        = (((Δbar).f i) x)) :=
      h3
    rw [hy0, map_zero] at h4
    exact h4.symm
  change (((HomologicalComplex.tensorHom (redComulPowFrom Δbar 1) (𝟙 C)).f i)
      (((Δbar).f i) x) = 0) at ⊢
  have hgoal : (((HomologicalComplex.tensorHom (redComulPowFrom Δbar 1) (𝟙 C)).f i)
      (((Δbar).f i) x) = 0) := by
    rw [hy, map_zero]
  exact hgoal

/-- Degreewise bridge: the evaluation functor's preserved-kernel comparison
composed with `ModuleCat.kernelIsoKer` identifies the stage component with the
`IsInFilt` kernel submodule. No definitional equality between the categorical
kernel component and the submodule is claimed. -/
noncomputable def IsInFilt.stageIsoKer
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ) (i : ℤ) :
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i).obj
      (IsInFilt.stageSubcomplex Δbar n) ≅
      ModuleCat.of R (((redComulPowFrom Δbar (n + 1)).f i).hom.ker) :=
  (PreservesKernel.iso
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i)
    (redComulPowFrom Δbar (n + 1))) ≪≫
  ModuleCat.kernelIsoKer ((redComulPowFrom Δbar (n + 1)).f i)

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Inclusion image lies in the stage predicate, via the kernel condition. -/
theorem IsInFilt.stage_apply_mem
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ) (i : ℤ)
    (y : ↥((IsInFilt.stageSubcomplex Δbar n).X i)) :
    IsInFilt Δbar n i (((IsInFilt.stageSubcomplexι Δbar n).f i) y) := by
  have hcond := IsInFilt.stageSubcomplex_condition Δbar n
  have hfi : ((IsInFilt.stageSubcomplexι Δbar n).f i) ≫
      ((redComulPowFrom Δbar (n + 1)).f i) = 0 := by
    have h := congrArg (fun φ => φ.f i) hcond
    rwa [HomologicalComplex.comp_f] at h
  have h0 : (((IsInFilt.stageSubcomplexι Δbar n).f i) ≫
      ((redComulPowFrom Δbar (n + 1)).f i)) y = 0 := by
    rw [hfi]
  exact h0

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- `IsInFilt` yields a stage preimage under inclusion, via the degreewise
bridge. Both directions are available without pretending the categorical kernel
component equals the submodule definitionally. -/
theorem IsInFilt.stage_exists_of_mem
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (n : ℕ) (i : ℤ)
    (x : ↥(C.X i)) (hx : IsInFilt Δbar n i x) :
    ∃ y : ↥((IsInFilt.stageSubcomplex Δbar n).X i),
      ((IsInFilt.stageSubcomplexι Δbar n).f i) y = x := by
  have hxmem : x ∈ (((redComulPowFrom Δbar (n + 1)).f i).hom.ker) := hx
  let e : ↥(ModuleCat.of R
    (((redComulPowFrom Δbar (n + 1)).f i).hom.ker)) := ⟨x, hxmem⟩
  let z : ↥(kernel (((redComulPowFrom Δbar (n + 1)).f i))) :=
    (ModuleCat.kernelIsoKer ((redComulPowFrom Δbar (n + 1)).f i)).inv e
  have h2 := ModuleCat.kernelIsoKer_inv_kernel_ι
    ((redComulPowFrom Δbar (n + 1)).f i)
  have hz : kernel.ι (((redComulPowFrom Δbar (n + 1)).f i)) z = x := by
    have happ := congrArg (fun m => m e) h2
    exact happ
  let y0 : ↥((HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i).obj
    (IsInFilt.stageSubcomplex Δbar n)) :=
    (PreservesKernel.iso
      (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i)
      (redComulPowFrom Δbar (n + 1))).inv z
  have h1 := PreservesKernel.iso_inv_ι
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i)
    (redComulPowFrom Δbar (n + 1))
  have hy : (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i).map
      (IsInFilt.stageSubcomplexι Δbar n) y0 =
      kernel.ι (((redComulPowFrom Δbar (n + 1)).f i)) z := by
    have happ := congrArg (fun m => m z) h1
    exact happ
  have hfinal : (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i).map
      (IsInFilt.stageSubcomplexι Δbar n) y0 = x :=
    hy.trans hz
  exact ⟨y0, hfinal⟩

variable [ComonObj C]

/-- Elementwise exhaustion as a stage component preimage under inclusion. -/
theorem IsConilpotent.exists_mem_stageSubcomplex
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsConilpotent η Δbar) (i : ℤ) (x : ↥(C.X i)) :
    ∃ n, ∃ y : ↥((IsInFilt.stageSubcomplex Δbar n).X i),
      ((IsInFilt.stageSubcomplexι Δbar n).f i) y = x := by
  obtain ⟨_, hexh⟩ := h
  obtain ⟨n, hn⟩ := hexh i x
  exact ⟨n, IsInFilt.stage_exists_of_mem Δbar n i x hn⟩

end CochainComplex
