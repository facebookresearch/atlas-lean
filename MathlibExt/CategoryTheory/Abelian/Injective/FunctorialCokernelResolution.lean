/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Exact functorial injective cokernel steps

An exact natural short sequence `X → J(X) → Σ(X)` with injective `J(X)`
gives a functorial injective resolution. Its terms are `J(Σⁿ(X))` and its
differentials are the quotient map followed by the next augmentation.
The functors in each resolution degree preserve homology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- An exact natural injective presentation with an exact cokernel functor. -/
structure FunctorialInjectiveStep where
  cofree : C ⥤ C
  sigma : C ⥤ C
  [cofreeAdditive : cofree.Additive]
  [sigmaAdditive : sigma.Additive]
  [cofreePreservesHomology : cofree.PreservesHomology]
  [sigmaPreservesHomology : sigma.PreservesHomology]
  eta : 𝟭 C ⟶ cofree
  pi : cofree ⟶ sigma
  zero : ∀ X : C, eta.app X ≫ pi.app X = 0
  shortExact : ∀ X : C,
    (ShortComplex.mk (eta.app X) (pi.app X) (zero X)).ShortExact
  injective : ∀ X : C, Injective (cofree.obj X)

attribute [instance] FunctorialInjectiveStep.cofreeAdditive
  FunctorialInjectiveStep.sigmaAdditive
  FunctorialInjectiveStep.cofreePreservesHomology
  FunctorialInjectiveStep.sigmaPreservesHomology

namespace FunctorialInjectiveStep

variable {C} (M : FunctorialInjectiveStep C)

instance eta_mono (X : C) : Mono (M.eta.app X) := (M.shortExact X).mono_f
instance pi_epi (X : C) : Epi (M.pi.app X) := (M.shortExact X).epi_g

@[reassoc (attr := simp)]
theorem eta_pi (X : C) : M.eta.app X ≫ M.pi.app X = 0 := M.zero X

/-- The actual iterated cokernel functor. -/
def syzygyFunctor : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => syzygyFunctor M n ⋙ M.sigma

@[simp] theorem syzygyFunctor_zero : M.syzygyFunctor 0 = 𝟭 C := rfl
@[simp] theorem syzygyFunctor_succ (n : ℕ) :
    M.syzygyFunctor (n + 1) = M.syzygyFunctor n ⋙ M.sigma := rfl

instance syzygyFunctor_additive (n : ℕ) : (M.syzygyFunctor n).Additive := by
  induction n with
  | zero => change (𝟭 C).Additive; infer_instance
  | succ n ih =>
      letI := ih
      change (M.syzygyFunctor n ⋙ M.sigma).Additive
      infer_instance

instance cofree_preservesFiniteLimits : PreservesFiniteLimits M.cofree :=
  Functor.preservesFiniteLimits_of_preservesHomology M.cofree

instance cofree_preservesFiniteColimits : PreservesFiniteColimits M.cofree :=
  Functor.preservesFiniteColimits_of_preservesHomology M.cofree

instance sigma_preservesFiniteLimits : PreservesFiniteLimits M.sigma :=
  Functor.preservesFiniteLimits_of_preservesHomology M.sigma

instance sigma_preservesFiniteColimits : PreservesFiniteColimits M.sigma :=
  Functor.preservesFiniteColimits_of_preservesHomology M.sigma

instance syzygyFunctor_preservesFiniteLimits (n : ℕ) :
    PreservesFiniteLimits (M.syzygyFunctor n) := by
  induction n with
  | zero => change PreservesFiniteLimits (𝟭 C); infer_instance
  | succ n ih =>
      letI := ih
      change PreservesFiniteLimits (M.syzygyFunctor n ⋙ M.sigma)
      infer_instance

instance syzygyFunctor_preservesFiniteColimits (n : ℕ) :
    PreservesFiniteColimits (M.syzygyFunctor n) := by
  induction n with
  | zero => change PreservesFiniteColimits (𝟭 C); infer_instance
  | succ n ih =>
      letI := ih
      change PreservesFiniteColimits (M.syzygyFunctor n ⋙ M.sigma)
      infer_instance

/-- The functor in resolution degree `n`. -/
def termFunctor (n : ℕ) : C ⥤ C := M.syzygyFunctor n ⋙ M.cofree

instance termFunctor_additive (n : ℕ) : (M.termFunctor n).Additive := by
  dsimp only [termFunctor]
  infer_instance

instance termFunctor_preservesFiniteLimits (n : ℕ) :
    PreservesFiniteLimits (M.termFunctor n) := by
  dsimp only [termFunctor]
  infer_instance

instance termFunctor_preservesFiniteColimits (n : ℕ) :
    PreservesFiniteColimits (M.termFunctor n) := by
  dsimp only [termFunctor]
  infer_instance

instance termFunctor_preservesHomology (n : ℕ) :
    (M.termFunctor n).PreservesHomology := inferInstance

/-- The differential is the current quotient followed by the next augmentation. -/
def differential (X : C) (n : ℕ) :
    (M.termFunctor n).obj X ⟶ (M.termFunctor (n + 1)).obj X :=
  M.pi.app ((M.syzygyFunctor n).obj X) ≫
    M.eta.app ((M.syzygyFunctor (n + 1)).obj X)

theorem differential_comp_differential (X : C) (n : ℕ) :
    M.differential X n ≫ M.differential X (n + 1) = 0 := by
  simp only [differential, Category.assoc, eta_pi_assoc, comp_zero]

@[reassoc]
theorem differential_naturality {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (M.termFunctor n).map f ≫ M.differential Y n =
      M.differential X n ≫ (M.termFunctor (n + 1)).map f := by
  change M.cofree.map ((M.syzygyFunctor n).map f) ≫
      M.pi.app ((M.syzygyFunctor n).obj Y) ≫
      M.eta.app (M.sigma.obj ((M.syzygyFunctor n).obj Y)) =
    M.pi.app ((M.syzygyFunctor n).obj X) ≫
      M.eta.app (M.sigma.obj ((M.syzygyFunctor n).obj X)) ≫
      M.cofree.map (M.sigma.map ((M.syzygyFunctor n).map f))
  rw [M.pi.naturality_assoc, M.eta.naturality]

/-- The resolution differential as a natural transformation of the exact term functors. -/
def differentialNatTrans (n : ℕ) : M.termFunctor n ⟶ M.termFunctor (n + 1) where
  app X := M.differential X n
  naturality f := M.differential_naturality f n

/-- The cochain complex of the actual functorial injective resolution. -/
def cocomplex (X : C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => (M.termFunctor n).obj X) (M.differential X)
    (M.differential_comp_differential X)

@[simp] theorem cocomplex_X (X : C) (n : ℕ) :
    (M.cocomplex X).X n = (M.termFunctor n).obj X := rfl

@[simp] theorem cocomplex_d (X : C) (n : ℕ) :
    (M.cocomplex X).d n (n + 1) = M.differential X n :=
  CochainComplex.of_d _ _ n

/-- The natural morphism between the actual resolution complexes. -/
def cocomplexMap {X Y : C} (f : X ⟶ Y) : M.cocomplex X ⟶ M.cocomplex Y :=
  CochainComplex.ofHom (fun n => (M.termFunctor n).map f)
    (fun n => by simpa only [cocomplex_d] using M.differential_naturality f n)

@[simp] theorem cocomplexMap_f {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (M.cocomplexMap f).f n = (M.termFunctor n).map f := rfl

/-- Resolution as a genuine functor to nonnegative cochain complexes. -/
def resolutionFunctor : C ⥤ CochainComplex C ℕ where
  obj := M.cocomplex
  map := M.cocomplexMap
  map_id X := by ext n; exact (M.termFunctor n).map_id X
  map_comp f g := by ext n; exact (M.termFunctor n).map_comp f g

instance resolutionFunctor_additive : M.resolutionFunctor.Additive where
  map_add f g := by ext n; exact (M.termFunctor n).map_add f g

instance resolutionFunctor_preservesFiniteLimits : PreservesFiniteLimits M.resolutionFunctor :=
  ⟨by
    intros
    apply HomologicalComplex.preservesLimitsOfShape_of_eval
    intro n
    change PreservesLimitsOfShape _ (M.termFunctor n)
    infer_instance⟩

instance resolutionFunctor_preservesFiniteColimits : PreservesFiniteColimits M.resolutionFunctor :=
  ⟨by
    intros
    apply HomologicalComplex.preservesColimitsOfShape_of_eval
    intro n
    change PreservesColimitsOfShape _ (M.termFunctor n)
    infer_instance⟩

instance resolutionFunctor_preservesHomology : M.resolutionFunctor.PreservesHomology :=
  inferInstance

theorem eta_differential (X : C) : M.eta.app X ≫ M.differential X 0 = 0 := by
  simp only [differential, syzygyFunctor_zero, Functor.id_obj, eta_pi_assoc]

/-- The initial augmented short complex is exact. -/
theorem initial_exact (X : C) :
    (ShortComplex.mk (M.eta.app X) (M.differential X 0) (M.eta_differential X)).Exact := by
  let φ : ShortComplex.mk (M.eta.app X) (M.pi.app X) (M.zero X) ⟶
      ShortComplex.mk (M.eta.app X) (M.differential X 0) (M.eta_differential X) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := M.eta.app (M.sigma.obj X)
      comm₁₂ := by simp
      comm₂₃ := by simp [differential, syzygyFunctor] }
  have : Mono φ.τ₃ := inferInstanceAs (Mono (M.eta.app (M.sigma.obj X)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 (M.shortExact X).exact

/-- Consecutive resolution differentials form an exact short complex. -/
theorem differential_exact (X : C) (n : ℕ) :
    (ShortComplex.mk (M.differential X n) (M.differential X (n + 1))
      (M.differential_comp_differential X n)).Exact := by
  let Y := (M.syzygyFunctor (n + 1)).obj X
  let A := ShortComplex.mk (M.differential X n) (M.pi.app Y) (by
    simp only [differential, Category.assoc, eta_pi, comp_zero])
  let B := ShortComplex.mk (M.eta.app Y) (M.pi.app Y) (M.zero Y)
  let φ : A ⟶ B :=
    { τ₁ := M.pi.app ((M.syzygyFunctor n).obj X)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [A, B, differential, Y]
      comm₂₃ := by simp [A, B] }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (M.pi.app ((M.syzygyFunctor n).obj X)))
  have hA : A.Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (M.shortExact Y).exact
  let ψ : A ⟶ ShortComplex.mk (M.differential X n) (M.differential X (n + 1))
      (M.differential_comp_differential X n) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := M.eta.app (M.sigma.obj Y)
      comm₁₂ := by simp [A]
      comm₂₃ := by simp [A, differential, Y, syzygyFunctor] }
  have : Mono ψ.τ₃ := inferInstanceAs (Mono (M.eta.app (M.sigma.obj Y)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 hA

theorem cocomplex_exactAt_succ (X : C) (n : ℕ) : (M.cocomplex X).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
    cocomplex, CochainComplex.of_d] using M.differential_exact X n

/-- The actual augmentation from the degree-zero single complex. -/
def augmentation (X : C) : (CochainComplex.single₀ C).obj X ⟶ M.cocomplex X :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨M.eta.app X, by simpa only [cocomplex_d] using M.eta_differential X⟩

@[simp] theorem augmentation_f_zero (X : C) : (M.augmentation X).f 0 = M.eta.app X :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

@[reassoc]
theorem augmentation_naturality {X Y : C} (f : X ⟶ Y) :
    M.augmentation X ≫ M.cocomplexMap f =
      (CochainComplex.single₀ C).map f ≫ M.augmentation Y := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, augmentation_f_zero, cocomplexMap_f,
    termFunctor, syzygyFunctor_zero, Functor.comp_map, Functor.id_map,
    CochainComplex.single₀_map_f_zero]
  exact (M.eta.naturality f).symm

/-- The resolution is constructed from the displayed maps, with its quasi-isomorphism earned. -/
def injectiveResolution (X : C) : InjectiveResolution X where
  cocomplex := M.cocomplex X
  injective n := M.injective ((M.syzygyFunctor n).obj X)
  ι := M.augmentation X
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
        rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
        · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
            ⟨M.initial_exact X, inferInstance⟩
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp [augmentation]) (by simp [cocomplex])
        all_goals rfl
    | succ n =>
        rw [quasiIsoAt_iff_exactAt]
        · exact M.cocomplex_exactAt_succ X n
        · exact CochainComplex.exactAt_succ_single_obj _ _⟩

/-- Enough injectives follows from the actual natural presentation. -/
def enoughInjectives : EnoughInjectives C where
  presentation X := ⟨{ J := M.cofree.obj X, injective := M.injective X, f := M.eta.app X }⟩

/-- The bundled resolution morphism uses the natural term maps. -/
def injectiveResolutionHom {X Y : C} (f : X ⟶ Y) :
    InjectiveResolution.Hom (M.injectiveResolution X) (M.injectiveResolution Y) f where
  hom := M.cocomplexMap f
  ι_f_zero_comp_hom_f_zero := by
    simpa only [injectiveResolution, augmentation_f_zero, cocomplexMap_f, termFunctor,
      syzygyFunctor_zero, Functor.comp_map, Functor.id_map, CochainComplex.single₀_map_f_zero]
      using (M.eta.naturality f).symm

end FunctorialInjectiveStep
end CategoryTheory
