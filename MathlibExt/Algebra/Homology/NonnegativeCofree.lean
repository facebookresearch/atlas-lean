/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.CategoryTheory.Abelian.Injective.FunctorialCokernelResolution
public import Mathlib.Algebra.Homology.Double
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.Abel

/-!
# Cofree nonnegative cochain complexes

The complex `J(X)` has terms `Xⁿ ⊞ Xⁿ⁺¹` and differential `(a,b) ↦ (b,0)`.
A morphism into `J(X)` is determined by one arbitrary map into `Xⁿ` in each
degree. This coordinate description proves injectivity when the coefficients
of `X` are injective, without an infinite-product hypothesis.

The natural augmentation is `(id,d)`. Its cokernel is the signed tail with
terms `Xⁿ⁺¹` and differential `-d`, through an explicit cokernel comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace CochainComplex.Cofree

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The cofree complex on the underlying graded coefficients. -/
def obj (X : CochainComplex C ℕ) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => X.X n ⊞ X.X (n + 1))
    (fun _ => biprod.snd ≫ biprod.inl) (fun _ => by simp [Category.assoc])

@[simp] theorem obj_X (X : CochainComplex C ℕ) (n : ℕ) :
    (obj X).X n = X.X n ⊞ X.X (n + 1) := rfl

@[simp] theorem obj_d (X : CochainComplex C ℕ) (n : ℕ) :
    (obj X).d n (n + 1) = biprod.snd ≫ biprod.inl := CochainComplex.of_d _ _ n

/-- A family of degreewise first coordinates defines a unique map into the cofree complex. -/
def desc {X Y : CochainComplex C ℕ} (a : ∀ n, X.X n ⟶ Y.X n) : X ⟶ obj Y :=
  CochainComplex.ofHom (fun n => biprod.lift (a n) (X.d n (n + 1) ≫ a (n + 1)))
    (fun n => by
      apply biprod.hom_ext
      · simp only [obj_d, Category.assoc, biprod.inl_fst, Category.comp_id,
          biprod.lift_snd, biprod.lift_fst]
      · simp only [obj_d, Category.assoc, biprod.inl_snd, comp_zero,
          biprod.lift_snd, HomologicalComplex.d_comp_d_assoc])

@[simp] theorem desc_f {X Y : CochainComplex C ℕ} (a : ∀ n, X.X n ⟶ Y.X n) (n : ℕ) :
    (desc a).f n = biprod.lift (a n) (X.d n (n + 1) ≫ a (n + 1)) := rfl

@[reassoc (attr := simp)]
theorem desc_f_fst {X Y : CochainComplex C ℕ} (a : ∀ n, X.X n ⟶ Y.X n) (n : ℕ) :
    (desc a).f n ≫ biprod.fst = a n := by simp only [desc_f, biprod.lift_fst]

/-- The second coordinate is forced by the cochain-map equation. -/
@[reassoc]
theorem hom_f_snd {X Y : CochainComplex C ℕ} (f : X ⟶ obj Y) (n : ℕ) :
    f.f n ≫ biprod.snd = X.d n (n + 1) ≫ f.f (n + 1) ≫ biprod.fst := by
  have h := congrArg (fun a => a ≫ biprod.fst) (f.comm n (n + 1))
  simpa only [obj_d, Category.assoc, biprod.inl_fst, Category.comp_id] using h

theorem hom_ext {X Y : CochainComplex C ℕ} (f g : X ⟶ obj Y)
    (h : ∀ n, f.f n ≫ biprod.fst = g.f n ≫ biprod.fst) : f = g := by
  ext n
  apply biprod.hom_ext
  · exact h n
  · rw [hom_f_snd, hom_f_snd, h (n + 1)]

/-- The Hom coordinate universal property of the cofree complex. -/
def homEquiv (X Y : CochainComplex C ℕ) : (X ⟶ obj Y) ≃ (∀ n, X.X n ⟶ Y.X n) where
  toFun f n := f.f n ≫ biprod.fst
  invFun := desc
  left_inv f := by
    apply hom_ext
    intro n
    simp only [desc_f_fst]
  right_inv a := by funext n; exact desc_f_fst a n

@[simp] theorem homEquiv_comp {X Y Z : CochainComplex C ℕ}
    (f : X ⟶ Y) (g : Y ⟶ obj Z) (n : ℕ) :
    homEquiv X Z (f ≫ g) n = f.f n ≫ homEquiv Y Z g n := by
  simp only [homEquiv, HomologicalComplex.comp_f, Category.assoc]

/-- The cofree action on a cochain map is its diagonal coordinate matrix. -/
def map {X Y : CochainComplex C ℕ} (f : X ⟶ Y) : obj X ⟶ obj Y :=
  CochainComplex.ofHom (fun n => biprod.map (f.f n) (f.f (n + 1)))
    (fun n => by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [obj_d, Category.assoc])

@[simp] theorem map_f {X Y : CochainComplex C ℕ} (f : X ⟶ Y) (n : ℕ) :
    (map f).f n = biprod.map (f.f n) (f.f (n + 1)) := rfl

/-- The cofree functor on nonnegative cochain complexes. -/
def functor : CochainComplex C ℕ ⥤ CochainComplex C ℕ where
  obj := obj
  map := map
  map_id X := by ext n; simp only [map_f, HomologicalComplex.id_f, biprod.map_id]
  map_comp f g := by
    ext n
    simp only [map_f, HomologicalComplex.comp_f, biprod.map_comp]

instance functor_additive : (functor (C := C)).Additive where
  map_add f g := by
    ext n
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [functor, map, Category.assoc, Preadditive.add_comp, Preadditive.comp_add]

/-- The injectivity proof extends the arbitrary first coordinates separately. -/
instance obj_injective (Y : CochainComplex C ℕ) [∀ n, Injective (Y.X n)] : Injective (obj Y) where
  factors {X Z} g f _ := by
    have hm (n : ℕ) : Mono (f.f n) :=
      inferInstanceAs (Mono ((HomologicalComplex.eval C (ComplexShape.up ℕ) n).map f))
    let a (n : ℕ) : Z.X n ⟶ Y.X n := by
      letI := hm n
      exact Injective.factorThru (g.f n ≫ biprod.fst) (f.f n)
    refine ⟨desc a, ?_⟩
    apply hom_ext
    intro n
    simp only [HomologicalComplex.comp_f, Category.assoc, desc_f_fst]
    dsimp only [a]
    exact Injective.comp_factorThru _ _

/-- The natural augmentation has coordinates `(id,d)`. -/
def etaObj (X : CochainComplex C ℕ) : X ⟶ obj X := desc (fun n => 𝟙 (X.X n))

@[simp] theorem etaObj_f (X : CochainComplex C ℕ) (n : ℕ) :
    (etaObj X).f n = biprod.lift (𝟙 _) (X.d n (n + 1)) := by
  simp only [etaObj, desc_f, Category.comp_id]

@[reassoc]
theorem etaObj_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    etaObj X ≫ map f = f ≫ etaObj Y := by
  apply hom_ext
  intro n
  simp [map_f, etaObj_f, Category.assoc]

/-- The augmentation as a natural transformation. -/
def eta : 𝟭 (CochainComplex C ℕ) ⟶ functor where
  app := etaObj
  naturality f := (etaObj_naturality f).symm

/-- The signed tail is the explicit cokernel model of the augmentation. -/
def sigmaObj (X : CochainComplex C ℕ) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => X.X (n + 1)) (fun n => -X.d (n + 1) (n + 2))
    (fun n => by simp [Preadditive.neg_comp, Preadditive.comp_neg])

@[simp] theorem sigmaObj_X (X : CochainComplex C ℕ) (n : ℕ) :
    (sigmaObj X).X n = X.X (n + 1) := rfl

@[simp] theorem sigmaObj_d (X : CochainComplex C ℕ) (n : ℕ) :
    (sigmaObj X).d n (n + 1) = -X.d (n + 1) (n + 2) := CochainComplex.of_d _ _ n

def sigmaMap {X Y : CochainComplex C ℕ} (f : X ⟶ Y) : sigmaObj X ⟶ sigmaObj Y :=
  CochainComplex.ofHom (fun n => f.f (n + 1)) (fun n => by
    simp only [sigmaObj_d, Preadditive.comp_neg, Preadditive.neg_comp]
    exact congrArg Neg.neg (f.comm (n + 1) (n + 2)))

@[simp] theorem sigmaMap_f {X Y : CochainComplex C ℕ} (f : X ⟶ Y) (n : ℕ) :
    (sigmaMap f).f n = f.f (n + 1) := rfl

def sigmaFunctor : CochainComplex C ℕ ⥤ CochainComplex C ℕ where
  obj := sigmaObj
  map := sigmaMap
  map_id X := by ext n; rfl
  map_comp f g := by ext n; rfl

instance sigmaFunctor_additive : (sigmaFunctor (C := C)).Additive where
  map_add f g := by ext n; rfl

/-- The quotient morphism has coordinates `(-d,id)`. -/
def piObj (X : CochainComplex C ℕ) : obj X ⟶ sigmaObj X :=
  CochainComplex.ofHom (fun n => biprod.desc (-X.d n (n + 1)) (𝟙 _))
    (fun n => by
      apply biprod.hom_ext'
      · simp [obj_d, sigmaObj_d, Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg]
      · simp [obj_d, sigmaObj_d, Category.assoc])

@[simp] theorem piObj_f (X : CochainComplex C ℕ) (n : ℕ) :
    (piObj X).f n = biprod.desc (-X.d n (n + 1)) (𝟙 _) := rfl

@[reassoc]
theorem piObj_naturality {X Y : CochainComplex C ℕ} (f : X ⟶ Y) :
    map f ≫ piObj Y = piObj X ≫ sigmaMap f := by
  ext n
  apply biprod.hom_ext'
  · simpa only [HomologicalComplex.comp_f, map_f, piObj_f, sigmaMap_f,
      biprod.inl_map_assoc, biprod.inl_desc, Category.assoc, Preadditive.comp_neg,
      Preadditive.neg_comp] using congrArg Neg.neg (f.comm n (n + 1))
  · simp [map_f, piObj_f, sigmaMap_f, Category.assoc]

def pi : functor (C := C) ⟶ sigmaFunctor where
  app := piObj
  naturality := piObj_naturality

@[reassoc (attr := simp)]
theorem etaObj_piObj (X : CochainComplex C ℕ) : etaObj X ≫ piObj X = 0 := by
  ext n
  simp [etaObj_f, piObj_f, biprod.lift_desc]

def shortComplex (X : CochainComplex C ℕ) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (etaObj X) (piObj X) (etaObj_piObj X)

/-- The presentation splits after evaluation in each degree. -/
def degreeSplitting (X : CochainComplex C ℕ) (n : ℕ) :
    ((shortComplex X).map (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting where
  r := biprod.fst
  s := biprod.inr
  f_r := by simp [shortComplex, etaObj_f]
  s_g := by simp [shortComplex, piObj_f]
  id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [shortComplex, etaObj_f, piObj_f, Category.assoc,
        Preadditive.add_comp, Preadditive.comp_add]

theorem shortComplex_shortExact (X : CochainComplex C ℕ) : (shortComplex X).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (degreeSplitting X n).shortExact)

instance etaObj_mono (X : CochainComplex C ℕ) : Mono (etaObj X) :=
  (shortComplex_shortExact X).mono_f

instance piObj_epi (X : CochainComplex C ℕ) : Epi (piObj X) :=
  (shortComplex_shortExact X).epi_g

/-- The canonical comparison from the native cokernel to the signed tail. -/
def sigmaCokernelIso (X : CochainComplex C ℕ) : cokernel (etaObj X) ≅ sigmaObj X where
  hom := cokernel.desc (etaObj X) (piObj X) (etaObj_piObj X)
  inv := (shortComplex_shortExact X).exact.desc (cokernel.π (etaObj X)) (cokernel.condition _)
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (etaObj X))).1
    simp only [Category.assoc, cokernel.π_desc, ShortComplex.Exact.g_desc,
      Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (piObj X)).1
    simp only [Category.assoc, ShortComplex.Exact.g_desc_assoc,
      cokernel.π_desc, Category.comp_id]

@[reassoc (attr := simp)]
theorem cokernel_π_sigmaCokernelIso_hom (X : CochainComplex C ℕ) :
    cokernel.π (etaObj X) ≫ (sigmaCokernelIso X).hom = piObj X :=
  cokernel.π_desc _ _ _

theorem sigmaFunctor_map_shortExact (S : ShortComplex (CochainComplex C ℕ))
    (hS : S.ShortExact) : (S.map (sigmaFunctor (C := C))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  change (S.map (HomologicalComplex.eval C (ComplexShape.up ℕ) (n + 1))).ShortExact
  exact hS.map_of_exact _

instance sigmaFunctor_preservesHomology : (sigmaFunctor (C := C)).PreservesHomology :=
  (Functor.exact_tfae (sigmaFunctor (C := C))).out 1 3 |>.mp sigmaFunctor_map_shortExact

section InjectiveCoefficients

variable [∀ V : C, Injective V]

/-- Degreewise splittings show that the cofree functor preserves short exact sequences. -/
def mapDegreeSplitting (S : ShortComplex (CochainComplex C ℕ)) (hS : S.ShortExact) (n : ℕ) :
    ((S.map (functor (C := C))).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting := by
  let s := (hS.map_of_exact (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).splittingOfInjective
  let t := (hS.map_of_exact (HomologicalComplex.eval C (ComplexShape.up ℕ) (n + 1))).splittingOfInjective
  refine
    { r := biprod.map s.r t.r
      s := biprod.map s.s t.s
      f_r := ?_
      s_g := ?_
      id := ?_ }
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [functor, map, Category.assoc, s.f_r, t.f_r]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [functor, map, Category.assoc, s.s_g, t.s_g]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [functor, map, Category.assoc, Preadditive.add_comp, Preadditive.comp_add,
        s.id, t.id]

theorem functor_map_shortExact (S : ShortComplex (CochainComplex C ℕ)) (hS : S.ShortExact) :
    (S.map (functor (C := C))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (mapDegreeSplitting S hS n).shortExact)

instance functor_preservesHomology : (functor (C := C)).PreservesHomology :=
  (Functor.exact_tfae (functor (C := C))).out 1 3 |>.mp functor_map_shortExact

/-- The concrete cofree presentation supplies the general functorial resolution interface. -/
def stepModel : CategoryTheory.FunctorialInjectiveStep (CochainComplex C ℕ) where
  cofree := functor
  sigma := sigmaFunctor
  cofreeAdditive := inferInstance
  sigmaAdditive := inferInstance
  cofreePreservesHomology := inferInstance
  sigmaPreservesHomology := inferInstance
  eta := eta
  pi := pi
  zero := etaObj_piObj
  shortExact := shortComplex_shortExact
  injective X := by
    letI : ∀ n, Injective (X.X n) := fun n => inferInstance
    infer_instance

instance enoughInjectives : EnoughInjectives (CochainComplex C ℕ) :=
  (stepModel (C := C)).enoughInjectives

/-- The actual injective resolution of a nonnegative cochain complex. -/
def injectiveResolution (X : CochainComplex C ℕ) : InjectiveResolution X :=
  (stepModel (C := C)).injectiveResolution X

end InjectiveCoefficients
end CochainComplex.Cofree
