/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import MathlibExt.Algebra.Homology.ShortComplex.BoundaryQuotientSequence
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Tactic.Abel

/-!
# Persistent classes and the kernel of a sequential lim¹ restriction

For a short exact sequence of inverse towers `I ⟶ B ⟶ D`, the Roos
differences give the native connecting map `limit D ⟶ lim¹ I`. Its lift
to `kernel (lim¹ I ⟶ lim¹ B)` is a cokernel of the original map
`limit B ⟶ limit D`. Thus persistent classes modulo compatible lifts
are identified with the kernel of the actual lim¹ restriction.

The construction uses exact countable products in an abelian category.
It preserves the original quotient projections and the native snake
connecting equation. No vanishing of that kernel is required.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits.SequentialPersistentLayer

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

private theorem productMap_zero (T U : ℕᵒᵖ ⥤ C) :
    sequentialProductMap (0 : T ⟶ U) = 0 := by
  apply Pi.hom_ext
  intro n
  simp only [sequentialProductMap_π, NatTrans.zero_app, comp_zero, zero_comp]

private theorem limOneMap_zero (T U : ℕᵒᵖ ⥤ C) :
    sequentialLimOneMap (0 : T ⟶ U) = 0 := by
  apply (cancel_epi (sequentialLimOneπ T)).1
  rw [sequentialLimOneπ_comp_map, productMap_zero, zero_comp, comp_zero]

private def sampledIndex : Discrete ℕ ⥤ ℕᵒᵖ :=
  Discrete.functor (fun n => op n)

private abbrev sampledProductFunctor : (ℕᵒᵖ ⥤ C) ⥤ C :=
  (whiskeringLeft (Discrete ℕ) ℕᵒᵖ C).obj sampledIndex ⋙
    lim (J := Discrete ℕ) (C := C)

private def sampledProductIso (T : ℕᵒᵖ ⥤ C) :
    sampledProductFunctor.obj T ≅ sequentialProduct T :=
  HasLimit.isoOfNatIso (Discrete.natIsoFunctor (F := sampledIndex ⋙ T))

private theorem sampledProductIso_π (T : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sampledProductIso T).hom ≫ Pi.π (fun n => T.obj (op n)) n =
      limit.π (sampledIndex ⋙ T) (Discrete.mk n) := by
  simp only [sampledProductIso, HasLimit.isoOfNatIso_hom_π,
    Discrete.natIsoFunctor_hom_app, Category.comp_id]

private theorem sampledProductIso_map {T U : ℕᵒᵖ ⥤ C} (η : T ⟶ U) :
    sampledProductFunctor.map η ≫ (sampledProductIso U).hom =
      (sampledProductIso T).hom ≫ sequentialProductMap η := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc]
  change limMap (Functor.whiskerLeft sampledIndex η) ≫
      (sampledProductIso U).hom ≫ Pi.π (fun n => U.obj (op n)) n = _
  simp only [Category.assoc, sampledProductIso_π, limMap_π,
    sequentialProductMap_π, Functor.whiskerLeft_app]

/-- The canonical product row of the original short complex of inverse towers. -/
def productRow (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C :=
  ShortComplex.mk (sequentialProductMap S.f) (sequentialProductMap S.g) (by
    rw [sequentialProductMap_comp, S.zero, productMap_zero])

private def sampledProductRowIso (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    S.map sampledProductFunctor ≅ productRow S :=
  ShortComplex.isoMk (sampledProductIso S.X₁) (sampledProductIso S.X₂)
    (sampledProductIso S.X₃) (sampledProductIso_map S.f).symm
    (sampledProductIso_map S.g).symm

/-- Exact countable products preserve the original short exact tower row. -/
theorem productRow_shortExact [CountableAB4Star C]
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (productRow S).ShortExact := by
  letI : sampledProductFunctor.PreservesHomology := inferInstance
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  exact ShortComplex.shortExact_of_iso (sampledProductRowIso S)
    (hS.map sampledProductFunctor)

/-- The native difference kernels and the maps induced by the original tower row. -/
def kernelRow (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C :=
  ShortComplex.mk
    (kernel.map (sequentialDifference S.X₁) (sequentialDifference S.X₂)
      (sequentialProductMap S.f) (sequentialProductMap S.f)
      (sequentialDifference_naturality S.f).symm)
    (kernel.map (sequentialDifference S.X₂) (sequentialDifference S.X₃)
      (sequentialProductMap S.g) (sequentialProductMap S.g)
      (sequentialDifference_naturality S.g).symm) (by
    apply (cancel_mono (kernel.ι (sequentialDifference S.X₃))).1
    simp only [Category.assoc, kernel.map, kernel.lift_ι,
      kernel.lift_ι_assoc, sequentialProductMap_comp,
      S.zero, productMap_zero, comp_zero, zero_comp])

/-- The actual sequential lim¹ objects and maps of the original tower row. -/
def limOneRow (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C :=
  ShortComplex.mk (sequentialLimOneMap S.f) (sequentialLimOneMap S.g) (by
    rw [← sequentialLimOneMap_comp, S.zero, limOneMap_zero])

/-- The canonical kernel inclusions form a map to the original product row. -/
def kernelRowInclusion (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    kernelRow S ⟶ productRow S :=
  ShortComplex.homMk (kernel.ι (sequentialDifference S.X₁))
    (kernel.ι (sequentialDifference S.X₂)) (kernel.ι (sequentialDifference S.X₃))
    (by simp only [kernelRow, productRow, kernel.map, kernel.lift_ι])
    (by simp only [kernelRow, productRow, kernel.map, kernel.lift_ι])

/-- The signed Roos differences form an endomorphism of the original product row. -/
def roosRowMap (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    productRow S ⟶ productRow S :=
  ShortComplex.homMk (sequentialDifference S.X₁) (sequentialDifference S.X₂)
    (sequentialDifference S.X₃) (sequentialDifference_naturality S.f).symm
    (sequentialDifference_naturality S.g).symm

/-- The original lim¹ quotient projections form a map from the product row. -/
def limOneRowProjection (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    productRow S ⟶ limOneRow S :=
  ShortComplex.homMk (sequentialLimOneπ S.X₁) (sequentialLimOneπ S.X₂)
    (sequentialLimOneπ S.X₃) (sequentialLimOneπ_comp_map S.f)
    (sequentialLimOneπ_comp_map S.g)

/-- The native snake datum for the original product row and its Roos differences. -/
def roosSnake [CountableAB4Star C]
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    ShortComplex.SnakeInput C where
  L₀ := kernelRow S
  L₁ := productRow S
  L₂ := productRow S
  L₃ := limOneRow S
  v₀₁ := kernelRowInclusion S
  v₁₂ := roosRowMap S
  v₂₃ := limOneRowProjection S
  w₀₂ := by
    apply ShortComplex.hom_ext <;>
      simp only [kernelRowInclusion, roosRowMap, ShortComplex.comp_τ₁,
        ShortComplex.comp_τ₂, ShortComplex.comp_τ₃, ShortComplex.zero_τ₁,
        ShortComplex.zero_τ₂, ShortComplex.zero_τ₃, kernel.condition]
  w₁₃ := by
    apply ShortComplex.hom_ext <;>
      simp only [limOneRowProjection, roosRowMap, ShortComplex.comp_τ₁,
        ShortComplex.comp_τ₂, ShortComplex.comp_τ₃, ShortComplex.zero_τ₁,
        ShortComplex.zero_τ₂, ShortComplex.zero_τ₃, sequentialDifference_comp_limOneπ]
  h₀ := by
    apply ShortComplex.isLimitOfIsLimitπ
    · change IsLimit (KernelFork.ofι (kernel.ι (sequentialDifference S.X₁))
        (kernel.condition _))
      exact kernelIsKernel _
    · change IsLimit (KernelFork.ofι (kernel.ι (sequentialDifference S.X₂))
        (kernel.condition _))
      exact kernelIsKernel _
    · change IsLimit (KernelFork.ofι (kernel.ι (sequentialDifference S.X₃))
        (kernel.condition _))
      exact kernelIsKernel _
  h₃ := by
    apply ShortComplex.isColimitOfIsColimitπ
    · change IsColimit (CokernelCofork.ofπ (cokernel.π (sequentialDifference S.X₁))
        (cokernel.condition _))
      exact cokernelIsCokernel _
    · change IsColimit (CokernelCofork.ofπ (cokernel.π (sequentialDifference S.X₂))
        (cokernel.condition _))
      exact cokernelIsCokernel _
    · change IsColimit (CokernelCofork.ofπ (cokernel.π (sequentialDifference S.X₃))
        (cokernel.condition _))
      exact cokernelIsCokernel _
  L₁_exact := (productRow_shortExact S hS).exact
  epi_L₁_g := (productRow_shortExact S hS).epi_g
  L₂_exact := (productRow_shortExact S hS).exact
  mono_L₂_f := (productRow_shortExact S hS).mono_f

private theorem limitKernel_naturality {T U : ℕᵒᵖ ⥤ C}
    [HasLimit T] [HasLimit U] (η : T ⟶ U) :
    (sequentialLimitKernelIso T).hom ≫
        kernel.map (sequentialDifference T) (sequentialDifference U)
          (sequentialProductMap η) (sequentialProductMap η)
          (sequentialDifference_naturality η).symm =
      limMap η ≫ (sequentialLimitKernelIso U).hom := by
  apply (cancel_mono (kernel.ι (sequentialDifference U))).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι,
    sequentialLimitKernelIso_hom_ι, sequentialLimitKernelIso_hom_ι_assoc,
    sequentialLimitToProduct_naturality]

variable [CountableAB4Star C]

/-- The native Roos connecting map on persistent quotient classes. -/
def connecting (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    [HasLimit S.X₃] : limit S.X₃ ⟶ sequentialLimOne S.X₁ :=
  (sequentialLimitKernelIso S.X₃).hom ≫ (roosSnake S hS).δ

theorem connecting_restriction_zero (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₃] :
    connecting S hS ≫ sequentialLimOneMap S.f = 0 := by
  simpa only [connecting, Category.assoc, comp_zero] using
    congrArg (fun a => (sequentialLimitKernelIso S.X₃).hom ≫ a)
      (roosSnake S hS).δ_L₃_f

/-- Persistent classes land in the kernel of the actual lim¹ inclusion. -/
def persistentClassMap (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    [HasLimit S.X₃] : limit S.X₃ ⟶ kernel (sequentialLimOneMap S.f) :=
  kernel.lift _ (connecting S hS) (connecting_restriction_zero S hS)

@[reassoc]
theorem persistentClassMap_ι (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₃] :
    persistentClassMap S hS ≫ kernel.ι (sequentialLimOneMap S.f) = connecting S hS :=
  kernel.lift_ι _ _ _

/-- The connecting equation uses the original product lift and lim¹ projection. -/
theorem connecting_eq (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    [HasLimit S.X₃] {W : C} (z : W ⟶ limit S.X₃)
    (b : W ⟶ sequentialProduct S.X₂) (a : W ⟶ sequentialProduct S.X₁)
    (hb : b ≫ sequentialProductMap S.g = z ≫ sequentialLimitToProduct S.X₃)
    (ha : a ≫ sequentialProductMap S.f = b ≫ sequentialDifference S.X₂) :
    z ≫ connecting S hS = a ≫ sequentialLimOneπ S.X₁ := by
  have h := (roosSnake S hS).δ_eq
    (z ≫ (sequentialLimitKernelIso S.X₃).hom) b a
    (by simpa only [Category.assoc, sequentialLimitKernelIso_hom_ι] using hb) ha
  simpa only [connecting, Category.assoc] using h

private theorem connecting_trace_zero (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₂] [HasLimit S.X₃] :
    limMap S.g ≫ connecting S hS = 0 := by
  unfold connecting
  rw [← Category.assoc, ← limitKernel_naturality S.g, Category.assoc]
  simpa only [comp_zero] using congrArg
    (fun a => (sequentialLimitKernelIso S.X₂).hom ≫ a)
    (roosSnake S hS).L₀_g_δ

/-- The original compatible-lift map followed by the persistent-class map is zero. -/
theorem trace_persistentClassMap_zero (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₂] [HasLimit S.X₃] :
    limMap S.g ≫ persistentClassMap S hS = 0 := by
  apply (cancel_mono (kernel.ι (sequentialLimOneMap S.f))).1
  rw [Category.assoc, persistentClassMap_ι, connecting_trace_zero, zero_comp]

/-- Compatible lifts, persistent classes, and the actual lim¹ restriction kernel. -/
def traceSequence (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    [HasLimit S.X₂] [HasLimit S.X₃] : ShortComplex C :=
  ShortComplex.mk (limMap S.g) (persistentClassMap S hS)
    (trace_persistentClassMap_zero S hS)

private def connectingSequenceIso (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₂] [HasLimit S.X₃] :
    (roosSnake S hS).L₁' ≅
      ShortComplex.mk (limMap S.g) (connecting S hS) (connecting_trace_zero S hS) :=
  ShortComplex.isoMk (sequentialLimitKernelIso S.X₂).symm
    (sequentialLimitKernelIso S.X₃).symm (Iso.refl _)
    (by
      apply (cancel_epi (sequentialLimitKernelIso S.X₂).hom).1
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
        Category.id_comp, Category.comp_id] using
        congrArg (fun a => a ≫ (sequentialLimitKernelIso S.X₃).inv)
          (limitKernel_naturality S.g).symm)
    (by simp only [connecting, Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id])

/-- The kernel of the persistent-class map is exactly the image of compatible lifts. -/
theorem traceSequence_exact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    [HasLimit S.X₂] [HasLimit S.X₃] : (traceSequence S hS).Exact := by
  let T := ShortComplex.mk (limMap S.g) (connecting S hS) (connecting_trace_zero S hS)
  let φ : traceSequence S hS ⟶ T :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι (sequentialLimOneMap S.f))
      (by simp only [traceSequence, T, Category.id_comp, Category.comp_id])
      (by simp only [traceSequence, T, Category.id_comp, persistentClassMap_ι])
  letI : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  letI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  letI : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (ShortComplex.exact_of_iso (connectingSequenceIso S hS) (roosSnake S hS).L₁'_exact)

private def restrictionSequenceIso (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₃] :
    (roosSnake S hS).L₂' ≅
      ShortComplex.mk (connecting S hS) (sequentialLimOneMap S.f)
        (connecting_restriction_zero S hS) :=
  ShortComplex.isoMk (sequentialLimitKernelIso S.X₃).symm (Iso.refl _) (Iso.refl _)
    (by simp only [connecting, Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id])
    (by simp only [Category.id_comp, Category.comp_id])

/-- Every lim¹ restriction-kernel class has a persistent representative. -/
theorem persistentClassMap_epi (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₃] : Epi (persistentClassMap S hS) := by
  have he := ShortComplex.exact_of_iso (restrictionSequenceIso S hS)
    (roosSnake S hS).L₂'_exact
  exact he.epi_kernelLift

/-- Persistent classes modulo the original compatible lifts are the actual lim¹ kernel. -/
def persistentQuotientIso (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    [HasLimit S.X₂] [HasLimit S.X₃] :
    (underCokernel (limit S.X₂)).obj (Under.mk (limMap S.g)) ≅
      kernel (sequentialLimOneMap S.f) := by
  letI := persistentClassMap_epi S hS
  exact (cokernelIsCokernel (limMap S.g)).coconePointUniqueUpToIso
    (traceSequence_exact S hS).gIsCokernel

@[reassoc]
theorem persistentQuotientIso_π (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₂] [HasLimit S.X₃] :
    cokernel.π (limMap S.g) ≫ (persistentQuotientIso S hS).hom =
      persistentClassMap S hS :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

@[reassoc]
theorem persistentQuotientIso_π_ι (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₂] [HasLimit S.X₃] :
    cokernel.π (limMap S.g) ≫ (persistentQuotientIso S hS).hom ≫
        kernel.ι (sequentialLimOneMap S.f) = connecting S hS := by
  rw [← Category.assoc, persistentQuotientIso_π, persistentClassMap_ι]

/-- The actual image-tower factor of an exact restriction into a quotient tower. -/
def restrictionFactor (S : ShortComplex (ℕᵒᵖ ⥤ C)) : S.X₁ ⟶ kernel S.g :=
  kernel.lift S.g S.f S.zero

@[reassoc]
theorem restrictionFactor_ι (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    restrictionFactor S ≫ kernel.ι S.g = S.f :=
  kernel.lift_ι _ _ _

/-- Exactness makes the actual restriction onto its image tower epimorphic. -/
theorem restrictionFactor_epi (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.Exact) :
    Epi (restrictionFactor S) := hS.epi_kernelLift

/-- An epimorphism makes the existing native kernel sequence short exact. -/
theorem kernelSequence_shortExact {X Y : C} (f : X ⟶ Y) (hf : Epi f) :
    (ShortComplex.kernelSequence f).ShortExact where
  exact := ShortComplex.kernelSequence_exact f
  mono_f := inferInstance
  epi_g := hf

/-- An epimorphism of towers with zero kernel lim¹ induces an actual lim¹ isomorphism. -/
def limOneOfEpiKernelIso {T U : ℕᵒᵖ ⥤ C} (η : T ⟶ U) (hη : Epi η)
    (hK : IsZero (sequentialLimOne (kernel η))) :
    sequentialLimOne T ≅ sequentialLimOne U := by
  let S := ShortComplex.kernelSequence η
  let hS := kernelSequence_shortExact η hη
  letI : Mono (sequentialLimOneMap η) :=
    ((limOneRow S).exact_iff_mono (hK.eq_zero_of_src _)).1 (roosSnake S hS).L₃_exact
  letI : Epi (sequentialProductMap η) := (productRow_shortExact S hS).epi_g
  letI hp : Epi (sequentialLimOneπ T ≫ sequentialLimOneMap η) := by
    rw [sequentialLimOneπ_comp_map]
    infer_instance
  letI : Epi (sequentialLimOneMap η) := epi_of_epi (sequentialLimOneπ T) _
  exact asIso (sequentialLimOneMap η)

@[simp]
theorem limOneOfEpiKernelIso_hom {T U : ℕᵒᵖ ⥤ C}
    (η : T ⟶ U) (hη : Epi η) (hK : IsZero (sequentialLimOne (kernel η))) :
    (limOneOfEpiKernelIso η hη hK).hom = sequentialLimOneMap η := rfl

/-- The image-tower factor has exactly the original restriction kernel. -/
def restrictionFactorKernelIso (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    kernel S.f ≅ kernel (restrictionFactor S) :=
  kernelIsoOfEq (restrictionFactor_ι S).symm ≪≫
    kernelCompMono (restrictionFactor S) (kernel.ι S.g)

/-- The actual epimorphic restriction onto its image tower induces the lim¹ comparison. -/
def restrictionToImageLimOneIso (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.Exact)
    (hK : Epi (sequentialDifference (kernel S.f))) :
    sequentialLimOne S.X₁ ≅ sequentialLimOne (kernel S.g) := by
  letI := hK
  have hz : IsZero (sequentialLimOne (kernel (restrictionFactor S))) :=
    ((sequentialLimOneFunctor (C := C)).mapIso (restrictionFactorKernelIso S)).isZero_iff.1
      (isZero_sequentialLimOne_of_epi (kernel S.f))
  exact limOneOfEpiKernelIso (restrictionFactor S) (restrictionFactor_epi S hS) hz

@[simp]
theorem restrictionToImageLimOneIso_hom (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.Exact) (hK : Epi (sequentialDifference (kernel S.f))) :
    (restrictionToImageLimOneIso S hS hK).hom = sequentialLimOneMap (restrictionFactor S) := rfl

/-- The image-tower comparison transports the original lim¹ restriction kernel. -/
def restrictionLimOneKernelIso (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.Exact) (hK : Epi (sequentialDifference (kernel S.f))) :
    kernel (sequentialLimOneMap S.f) ≅
      kernel (sequentialLimOneMap (kernel.ι S.g)) :=
  kernel.mapIso _ _ (restrictionToImageLimOneIso S hS hK) (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.comp_id, restrictionToImageLimOneIso_hom]
    rw [← sequentialLimOneMap_comp, restrictionFactor_ι])

/-- Persistent quotient classes modulo compatible lifts compute the kernel of
the original restriction, including when that restriction is not levelwise monic. -/
def exactRestrictionQuotientIso (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.Exact)
    (hg : Epi S.g) (hK : Epi (sequentialDifference (kernel S.f)))
    [HasLimit S.X₂] [HasLimit S.X₃] :
    (underCokernel (limit S.X₂)).obj (Under.mk (limMap S.g)) ≅
      kernel (sequentialLimOneMap S.f) :=
  persistentQuotientIso (ShortComplex.kernelSequence S.g) (kernelSequence_shortExact S.g hg) ≪≫
    (restrictionLimOneKernelIso S hS hK).symm

/-- The canonical persistent-class map to the kernel of the original restriction. -/
def exactRestrictionClassMap (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.Exact)
    (hg : Epi S.g) (hK : Epi (sequentialDifference (kernel S.f)))
    [HasLimit S.X₃] : limit S.X₃ ⟶ kernel (sequentialLimOneMap S.f) :=
  persistentClassMap (ShortComplex.kernelSequence S.g) (kernelSequence_shortExact S.g hg) ≫
    (restrictionLimOneKernelIso S hS hK).inv

@[reassoc]
theorem exactRestrictionQuotientIso_π (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.Exact)
    (hg : Epi S.g) (hK : Epi (sequentialDifference (kernel S.f)))
    [HasLimit S.X₂] [HasLimit S.X₃] :
    cokernel.π (limMap S.g) ≫ (exactRestrictionQuotientIso S hS hg hK).hom =
      exactRestrictionClassMap S hS hg hK := by
  simp only [exactRestrictionQuotientIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, persistentQuotientIso_π, exactRestrictionClassMap]

@[reassoc]
theorem exactRestrictionClassMap_ι (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.Exact)
    (hg : Epi S.g) (hK : Epi (sequentialDifference (kernel S.f)))
    [HasLimit S.X₃] :
    exactRestrictionClassMap S hS hg hK ≫ kernel.ι (sequentialLimOneMap S.f) =
      connecting (ShortComplex.kernelSequence S.g) (kernelSequence_shortExact S.g hg) ≫
        (restrictionToImageLimOneIso S hS hK).inv := by
  simp only [exactRestrictionClassMap, Category.assoc, restrictionLimOneKernelIso,
    kernel.mapIso_inv, kernel.map, kernel.lift_ι, persistentClassMap_ι_assoc]

/-- The original product lifts determine the persistent-class map even for
a nonmonic restriction; its boundary representative is unchanged. -/
theorem exactRestrictionClassMap_eq (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.Exact)
    (hg : Epi S.g) (hK : Epi (sequentialDifference (kernel S.f)))
    [HasLimit S.X₃] {W : C} (z : W ⟶ limit S.X₃)
    (b : W ⟶ sequentialProduct S.X₂) (a : W ⟶ sequentialProduct S.X₁)
    (hb : b ≫ sequentialProductMap S.g = z ≫ sequentialLimitToProduct S.X₃)
    (ha : a ≫ sequentialProductMap S.f = b ≫ sequentialDifference S.X₂) :
    z ≫ exactRestrictionClassMap S hS hg hK ≫ kernel.ι (sequentialLimOneMap S.f) =
      a ≫ sequentialLimOneπ S.X₁ := by
  rw [Category.assoc, exactRestrictionClassMap_ι, ← Category.assoc]
  have h := connecting_eq (ShortComplex.kernelSequence S.g) (kernelSequence_shortExact S.g hg) z b
    (a ≫ sequentialProductMap (restrictionFactor S)) hb (by
      rw [Category.assoc, sequentialProductMap_comp, restrictionFactor_ι]
      exact ha)
  rw [h]
  simp only [Category.assoc]
  rw [← sequentialLimOneπ_comp_map_assoc]
  change a ≫ (sequentialLimOneπ S.X₁ ≫
    ((restrictionToImageLimOneIso S hS hK).hom ≫ (restrictionToImageLimOneIso S hS hK).inv)) = _
  simp only [Iso.hom_inv_id, Category.comp_id]

/-- Quotienting compatible-trace classes by an actual boundary retains the
same lim¹ restriction kernel as the last object of the short exact sequence. -/
def boundaryPersistentSequence (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    [HasLimit S.X₃] {W : C} (a : W ⟶ kernel (persistentClassMap S hS)) :
    ShortComplex C :=
  ShortComplex.boundaryQuotientSequence (ShortComplex.kernelSequence (persistentClassMap S hS)) a

theorem boundaryPersistentSequence_shortExact (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₃] {W : C}
    (a : W ⟶ kernel (persistentClassMap S hS)) :
    (boundaryPersistentSequence S hS a).ShortExact :=
  ShortComplex.boundaryQuotientSequence_shortExact _
    (kernelSequence_shortExact (persistentClassMap S hS) (persistentClassMap_epi S hS)) a

@[reassoc]
theorem boundaryPersistentSequence_π_g (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) [HasLimit S.X₃] {W : C}
    (a : W ⟶ kernel (persistentClassMap S hS)) :
    cokernel.π (a ≫ kernel.ι (persistentClassMap S hS)) ≫
        (boundaryPersistentSequence S hS a).g = persistentClassMap S hS :=
  ShortComplex.boundaryQuotientSequence_π_g _ a

end CategoryTheory.Limits.SequentialPersistentLayer

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

private def projectiveDifferenceLift (T : ℕᵒᵖ ⥤ C)
    (hT : ∀ n : ℕ, Epi (T.map (homOfLE (Nat.le_succ n)).op))
    {P : C} [Projective P] (q : P ⟶ sequentialProduct T) :
    ∀ n : ℕ, P ⟶ T.obj (op n)
  | 0 => 0
  | n + 1 => by
    letI := hT n
    exact Projective.factorThru
      (projectiveDifferenceLift T hT q n - q ≫ Pi.π (fun n => T.obj (op n)) n)
      (T.map (homOfLE (Nat.le_succ n)).op)

private theorem projectiveDifferenceLift_succ (T : ℕᵒᵖ ⥤ C)
    (hT : ∀ n : ℕ, Epi (T.map (homOfLE (Nat.le_succ n)).op))
    {P : C} [Projective P] (q : P ⟶ sequentialProduct T) (n : ℕ) :
    projectiveDifferenceLift T hT q (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op =
      projectiveDifferenceLift T hT q n - q ≫ Pi.π (fun n => T.obj (op n)) n := by
  letI := hT n
  exact Projective.factorThru_comp _ _

/-- Epimorphic successor transitions give an epimorphic Roos difference
in a category with enough projectives, by a projective-presentation recursion. -/
theorem sequentialDifference_epi_of_epi_transitions [EnoughProjectives C]
    (T : ℕᵒᵖ ⥤ C)
    (hT : ∀ n : ℕ, Epi (T.map (homOfLE (Nat.le_succ n)).op)) :
    Epi (sequentialDifference T) := by
  let q := Projective.π (sequentialProduct T)
  let x := Pi.lift (projectiveDifferenceLift T hT q)
  have hx : x ≫ sequentialDifference T = q := by
    apply Pi.hom_ext
    intro n
    dsimp only [x]
    rw [Category.assoc, sequentialDifference_π, Preadditive.comp_sub]
    simp only [← Category.assoc, Pi.lift_π, projectiveDifferenceLift_succ]
    abel
  letI : Epi (x ≫ sequentialDifference T) := by
    rw [hx]
    exact inferInstanceAs (Epi (Projective.π (sequentialProduct T)))
  exact epi_of_epi x _

/-- The exact restriction quotient isomorphism applies when the original
kernel tower has epimorphic transitions. Enough projectives is used only
to prove its Roos difference epimorphic. -/
def exactRestrictionQuotientIsoOfEpiKernelTransitions
    [CountableAB4Star C] [EnoughProjectives C]
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.Exact) (hg : Epi S.g)
    (hK : ∀ n : ℕ, Epi ((kernel S.f).map (homOfLE (Nat.le_succ n)).op))
    [HasLimit S.X₂] [HasLimit S.X₃] :
    (underCokernel (limit S.X₂)).obj (Under.mk (limMap S.g)) ≅
      kernel (sequentialLimOneMap S.f) :=
  SequentialPersistentLayer.exactRestrictionQuotientIso S hS hg
    (sequentialDifference_epi_of_epi_transitions (kernel S.f) hK)

end CategoryTheory.Limits
