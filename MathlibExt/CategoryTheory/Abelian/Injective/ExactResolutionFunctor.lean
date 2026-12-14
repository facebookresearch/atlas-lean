/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Exact functorial injective resolutions from a natural short exact sequence

An exact additive injective-valued endofunctor I, together with an exact
successor S and a natural short exact sequence Id → I → S, gives an actual
functorial injective resolution. Its degree p term is I(S^p X), and its
adjacent differential is the quotient at S^p X followed by the next unit.
The resulting resolution functor is itself exact. All augmentation and
quasi-isomorphism fields are proved for these original objects and maps.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- Structural exact endofunctors and the original natural successor sequence. -/
structure ExactInjectiveSequence where
  /-- An exact additive endofunctor with injective values. -/
  I : C ⥤ C
  /-- The exact additive successor endofunctor. -/
  S : C ⥤ C
  [I_additive : I.Additive]
  [S_additive : S.Additive]
  [I_preservesHomology : I.PreservesHomology]
  [S_preservesHomology : S.PreservesHomology]
  /-- The original natural inclusion. -/
  η : 𝟭 C ⟶ I
  /-- The original natural quotient. -/
  π : I ⟶ S
  /-- The actual inclusion followed by the actual quotient vanishes. -/
  zero : ∀ X : C, η.app X ≫ π.app X = 0
  /-- The original sequence is short exact at every object. -/
  shortExact : ∀ X : C, (ShortComplex.mk (η.app X) (π.app X) (zero X)).ShortExact
  /-- Every original value of I is injective. -/
  injective : ∀ X : C, Injective (I.obj X)

attribute [instance] ExactInjectiveSequence.I_additive ExactInjectiveSequence.S_additive
  ExactInjectiveSequence.I_preservesHomology ExactInjectiveSequence.S_preservesHomology

/-- An exact additive resolution functor with its original natural augmentation. -/
structure ExactInjectiveResolutionFunctor where
  /-- The actual nonnegative cochain resolution functor. -/
  J : C ⥤ CochainComplex C ℕ
  [additive : J.Additive]
  [preservesHomology : J.PreservesHomology]
  /-- The natural augmentation from the degree-zero single complex. -/
  unit : CochainComplex.single₀ C ⟶ J
  /-- Its actual terms are injective. -/
  injective : ∀ X : C, ∀ p : ℕ, Injective ((J.obj X).X p)
  /-- Its actual augmentation is a quasi-isomorphism. -/
  quasiIso : ∀ X : C, QuasiIso (unit.app X)

attribute [instance] ExactInjectiveResolutionFunctor.additive
  ExactInjectiveResolutionFunctor.preservesHomology

namespace ExactInjectiveResolutionFunctor

variable {C} (D : ExactInjectiveResolutionFunctor C)

/-- The actual resolution selected by the functor, with no independent choice. -/
def resolution (X : C) : InjectiveResolution X where
  cocomplex := D.J.obj X
  injective := D.injective X
  ι := D.unit.app X
  quasiIso := D.quasiIso X

/-- The original functor map is a native morphism of the actual resolutions. -/
def resolutionHom {X Y : C} (f : X ⟶ Y) :
    InjectiveResolution.Hom (D.resolution X) (D.resolution Y) f where
  hom := D.J.map f
  ι_f_zero_comp_hom_f_zero := by
    have h := HomologicalComplex.congr_hom (D.unit.naturality f) 0
    simpa only [resolution, HomologicalComplex.comp_f,
      CochainComplex.single₀_map_f_zero] using h.symm

instance preservesFiniteLimits : PreservesFiniteLimits D.J :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance preservesFiniteColimits : PreservesFiniteColimits D.J :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end ExactInjectiveResolutionFunctor

namespace ExactInjectiveSequence

set_option backward.isDefEq.respectTransparency false

variable {C} (D : ExactInjectiveSequence C)

/-- The original graph/quotient composite vanishes after every postcomposition. -/
@[reassoc]
theorem η_π (X : C) : D.η.app X ≫ D.π.app X = 0 := D.zero X

instance η_mono (X : C) : Mono (D.η.app X) := (D.shortExact X).mono_f
instance π_epi (X : C) : Epi (D.π.app X) := (D.shortExact X).epi_g

instance I_preservesFiniteLimits : PreservesFiniteLimits D.I :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance I_preservesFiniteColimits : PreservesFiniteColimits D.I :=
  Functor.preservesFiniteColimits_of_preservesHomology _

instance S_preservesFiniteLimits : PreservesFiniteLimits D.S :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance S_preservesFiniteColimits : PreservesFiniteColimits D.S :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- Finite iterates of the actual exact successor functor. -/
def iterate : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | p + 1 => iterate p ⋙ D.S

/-- The actual p-th successor object. -/
abbrev iterateObj (X : C) (p : ℕ) : C := (D.iterate p).obj X

instance iterate_additive (p : ℕ) : (D.iterate p).Additive := by
  induction p with
  | zero => dsimp only [iterate]; infer_instance
  | succ p ih =>
    letI := ih
    dsimp only [iterate]
    infer_instance

instance iterate_preservesHomology (p : ℕ) : (D.iterate p).PreservesHomology := by
  induction p with
  | zero =>
    dsimp only [iterate]
    exact ((Functor.exact_tfae (𝟭 C)).out 4 3).mp
      (show PreservesFiniteLimits (𝟭 C) ∧ PreservesFiniteColimits (𝟭 C) from
        ⟨inferInstance, inferInstance⟩)
  | succ p ih =>
    letI := ih
    letI : PreservesFiniteLimits (D.iterate p) :=
      Functor.preservesFiniteLimits_of_preservesHomology _
    letI : PreservesFiniteColimits (D.iterate p) :=
      Functor.preservesFiniteColimits_of_preservesHomology _
    dsimp only [iterate]
    exact ((Functor.exact_tfae (D.iterate p ⋙ D.S)).out 4 3).mp
      (show PreservesFiniteLimits (D.iterate p ⋙ D.S) ∧
          PreservesFiniteColimits (D.iterate p ⋙ D.S) from
        ⟨inferInstance, inferInstance⟩)

instance iterate_preservesFiniteLimits (p : ℕ) : PreservesFiniteLimits (D.iterate p) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance iterate_preservesFiniteColimits (p : ℕ) : PreservesFiniteColimits (D.iterate p) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The p-th actual resolution term, as an exact additive functor. -/
abbrev termFunctor (p : ℕ) : C ⥤ C := D.iterate p ⋙ D.I

/-- The original nonnegative complex I(S^p X), with quotient-then-unit differential. -/
def resolutionComplex (X : C) : CochainComplex C ℕ :=
  CochainComplex.of (fun p => D.I.obj (D.iterateObj X p))
    (fun p => by
      change D.I.obj (D.iterateObj X p) ⟶ D.I.obj (D.S.obj (D.iterateObj X p))
      exact D.π.app (D.iterateObj X p) ≫ D.η.app (D.S.obj (D.iterateObj X p)))
    (fun p => by
      dsimp only [iterateObj, iterate, Functor.comp_obj]
      rw [Category.assoc, D.η_π_assoc, zero_comp, comp_zero])

/-- Its actual adjacent differential retains both structural maps. -/
@[simp]
theorem resolutionComplex_d (X : C) (p : ℕ) :
    (D.resolutionComplex X).d p (p + 1) =
      D.π.app (D.iterateObj X p) ≫ D.η.app (D.iterateObj X (p + 1)) := by
  simp only [resolutionComplex, CochainComplex.of_d, iterateObj, iterate, Functor.comp_obj]

/-- The structural sequence gives a strict functor on the original category. -/
def resolutionFunctor : C ⥤ CochainComplex C ℕ where
  obj := D.resolutionComplex
  map {X Y} f := CochainComplex.ofHom
    (fun p => (D.termFunctor p).map f) (fun p => by
      rw [D.resolutionComplex_d, D.resolutionComplex_d]
      change D.I.map ((D.iterate p).map f) ≫
          (D.π.app ((D.iterate p).obj Y) ≫ D.η.app (D.S.obj ((D.iterate p).obj Y))) =
        (D.π.app ((D.iterate p).obj X) ≫ D.η.app (D.S.obj ((D.iterate p).obj X))) ≫
          D.I.map (D.S.map ((D.iterate p).map f))
      have hη := D.η.naturality (D.S.map ((D.iterate p).map f))
      simp only [Functor.id_map] at hη
      rw [← Category.assoc, D.π.naturality, Category.assoc,
        hη, ← Category.assoc])
  map_id X := by
    ext p
    simp only [Functor.map_id, HomologicalComplex.id_f]
  map_comp f g := by
    ext p
    simp only [Functor.map_comp, HomologicalComplex.comp_f]

/-- Evaluation is the actual finite successor iterate followed by I. -/
theorem resolutionFunctor_eval (p : ℕ) :
    D.resolutionFunctor ⋙ HomologicalComplex.eval C (.up ℕ) p = D.termFunctor p := rfl

instance resolutionFunctor_additive : D.resolutionFunctor.Additive where
  map_add := by
    intro X Y f g
    ext p
    change (D.termFunctor p).map (f + g) =
      (D.termFunctor p).map f + (D.termFunctor p).map g
    exact Functor.map_add (D.termFunctor p)

/-- Every degree functor preserves the original short exact sequences. -/
theorem resolutionFunctor_map_shortExact (T : ShortComplex C) (hT : T.ShortExact) :
    (T.map D.resolutionFunctor).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro p
  change (T.map (D.termFunctor p)).ShortExact
  exact ((Functor.exact_tfae (D.termFunctor p)).out 4 1).mp
    (show PreservesFiniteLimits (D.termFunctor p) ∧
        PreservesFiniteColimits (D.termFunctor p) from
      ⟨inferInstance, inferInstance⟩) T hT

instance resolutionFunctor_preservesHomology : D.resolutionFunctor.PreservesHomology :=
  ((Functor.exact_tfae D.resolutionFunctor).out 1 3).mp
    (fun T hT => D.resolutionFunctor_map_shortExact T hT)

instance resolutionFunctor_preservesFiniteLimits : PreservesFiniteLimits D.resolutionFunctor :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance resolutionFunctor_preservesFiniteColimits : PreservesFiniteColimits D.resolutionFunctor :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The original unit kills the first actual differential. -/
theorem augmentation_zero (X : C) :
    D.η.app X ≫ (D.resolutionComplex X).d 0 1 = 0 := by
  rw [D.resolutionComplex_d]
  change D.η.app X ≫ (D.π.app X ≫ D.η.app (D.S.obj X)) = 0
  simpa only [zero_comp] using D.η_π_assoc X (D.η.app (D.S.obj X))

/-- The native single-complex universal property gives the actual augmentation. -/
def augmentation (X : C) :
    (CochainComplex.single₀ C).obj X ⟶ D.resolutionComplex X :=
  (CochainComplex.fromSingle₀Equiv (D.resolutionComplex X) X).symm
    ⟨D.η.app X, D.augmentation_zero X⟩

/-- Its degree-zero component is the original structural inclusion. -/
@[simp]
theorem augmentation_f_zero (X : C) : (D.augmentation X).f 0 = D.η.app X :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The same original inclusion is retained naturally on the entire resolution. -/
def augmentationNatTrans : CochainComplex.single₀ C ⟶ D.resolutionFunctor where
  app := D.augmentation
  naturality := by
    intro X Y f
    apply (CochainComplex.fromSingle₀Equiv (D.resolutionComplex Y) X).injective
    apply Subtype.ext
    change (((CochainComplex.single₀ C).map f) ≫ D.augmentation Y).f 0 =
      (D.augmentation X ≫ D.resolutionFunctor.map f).f 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      CochainComplex.single₀_map_f_zero, D.augmentation_f_zero, D.augmentation_f_zero]
    exact D.η.naturality f

private theorem exact_after_epi_mono (T : ShortComplex C) (hT : T.Exact)
    {X Y : C} (a : X ⟶ T.X₁) (b : T.X₃ ⟶ Y) [Epi a] [Mono b] :
    (ShortComplex.mk (a ≫ T.f) (T.g ≫ b) (by
      rw [Category.assoc, ← Category.assoc T.f T.g b, T.zero, zero_comp, comp_zero])).Exact := by
  let U := ShortComplex.mk (a ≫ T.f) T.g (by rw [Category.assoc, T.zero, comp_zero])
  let φ : U ⟶ T :=
    { τ₁ := a, τ₂ := 𝟙 _, τ₃ := 𝟙 _
      comm₁₂ := by simp only [U, Category.comp_id]
      comm₂₃ := by simp only [U, Category.comp_id, Category.id_comp] }
  have hU := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hT
  let V := ShortComplex.mk U.f (U.g ≫ b) (by
    rw [← Category.assoc, U.zero, zero_comp])
  let ψ : U ⟶ V :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := b
      comm₁₂ := by simp only [V, Category.comp_id, Category.id_comp]
      comm₂₃ := by simp only [V, Category.id_comp] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp hU

/-- Exactness of the original augmentation and first differential. -/
theorem firstSegment_exact (X : C) :
    (ShortComplex.mk (D.η.app X) ((D.resolutionComplex X).d 0 1)
      (D.augmentation_zero X)).Exact := by
  have h := exact_after_epi_mono
    (ShortComplex.mk (D.η.app X) (D.π.app X) (D.zero X)) (D.shortExact X).exact
    (𝟙 X) (D.η.app (D.S.obj X))
  simpa only [resolutionComplex, CochainComplex.of_X, CochainComplex.of_d,
    iterateObj, iterate, Functor.comp_obj, Functor.id_obj, Category.id_comp] using h

/-- Every positive degree is exact for the actual quotient-then-unit maps. -/
theorem resolutionComplex_exactAt_succ (X : C) (p : ℕ) :
    (D.resolutionComplex X).ExactAt (p + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ p (p + 1) ((p + 1) + 1) (by simp) (by simp)]
  haveI : Epi (D.π.app (D.iterateObj X p)) := D.π_epi _
  haveI : Mono (D.η.app (D.iterateObj X ((p + 1) + 1))) := D.η_mono _
  have h := exact_after_epi_mono
    (ShortComplex.mk (D.η.app (D.iterateObj X (p + 1)))
      (D.π.app (D.iterateObj X (p + 1))) (D.zero _)) (D.shortExact _).exact
    (D.π.app (D.iterateObj X p)) (D.η.app (D.iterateObj X ((p + 1) + 1)))
  simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
    resolutionComplex, CochainComplex.of_X, CochainComplex.of_d,
    iterateObj, iterate, Functor.comp_obj] using h

/-- The same original augmentation is a quasi-isomorphism in every degree. -/
theorem augmentation_quasiIso (X : C) : QuasiIso (D.augmentation X) := by
  constructor
  intro p
  cases p with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).mpr
        ⟨D.firstSegment_exact X, D.η_mono X⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp only [HomologicalComplex.shortComplexFunctor', Iso.refl_hom,
          D.augmentation_f_zero, Category.id_comp, Category.comp_id])
        (by simp only [HomologicalComplex.shortComplexFunctor', Iso.refl_hom,
          Category.id_comp, Category.comp_id])
    all_goals rfl
  | succ p =>
    rw [quasiIsoAt_iff_exactAt]
    · exact D.resolutionComplex_exactAt_succ X p
    · exact CochainComplex.exactAt_succ_single_obj _ _

/-- The original structural data supplies all fields of the exact resolution-functor API. -/
def toResolutionFunctor : ExactInjectiveResolutionFunctor C where
  J := D.resolutionFunctor
  unit := D.augmentationNatTrans
  injective X p := D.injective (D.iterateObj X p)
  quasiIso := D.augmentation_quasiIso

/-- A native injective resolution with exactly the original iterated objects and maps. -/
def resolution (X : C) : InjectiveResolution X := D.toResolutionFunctor.resolution X

end ExactInjectiveSequence

end CategoryTheory
