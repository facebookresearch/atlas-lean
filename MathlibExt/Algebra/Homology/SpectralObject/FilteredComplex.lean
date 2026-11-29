/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.SpectralObject.Basic
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.ComposableArrows.One
public import Mathlib.Order.WithBotTop

/-!
# Interval quotients of monomorphic complex diagrams

For composable monomorphisms `A → B → D` in an abelian category, the quotients form the short
exact sequence `B/A → D/A → D/B`. Its maps are the canonical cokernel maps. The proof uses
epimorphism refinements, so the objects of the category need not be projective.

This quotient sequence supplies the interval short exact sequences of a monomorphic diagram
of cochain complexes. Their cohomology boundaries give the spectral-object connecting maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- For composable maps `f : A → B`, `g : B → D` in an abelian category, the canonical
quotient sequence has objects `cokernel f`, `cokernel (f ≫ g)` and `cokernel g`. Its first
map is induced by `g`, and its second by the identity of `D`. -/
def cokernelCompositionSequence {A B D : C} (f : A ⟶ B) (g : B ⟶ D) : ShortComplex C :=
  ShortComplex.mk
    (cokernel.map f (f ≫ g) (𝟙 A) g (by simp only [Category.id_comp]))
    (cokernel.map (f ≫ g) g f (𝟙 D) (by simp only [Category.comp_id])) (by
      apply (cancel_epi (cokernel.π f)).1
      simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc,
        Category.id_comp, cokernel.condition, comp_zero])

/-- For composable monomorphisms `f : A → B` and `g : B → D` in an abelian category, the
canonical sequence `cokernel f → cokernel (f ≫ g) → cokernel g` is short exact. It is the
quotient sequence `B/A → D/A → D/B`, with no projectivity hypothesis on any object. -/
theorem cokernelCompositionSequence_shortExact {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) [Mono f] [Mono g] :
    (cokernelCompositionSequence f g).ShortExact := by
  let u : cokernel f ⟶ cokernel (f ≫ g) :=
    cokernel.map f (f ≫ g) (𝟙 A) g (by simp only [Category.id_comp])
  let v : cokernel (f ≫ g) ⟶ cokernel g :=
    cokernel.map (f ≫ g) g f (𝟙 D) (by simp only [Category.comp_id])
  have huπ : cokernel.π f ≫ u = g ≫ cokernel.π (f ≫ g) := by
    simp only [u, cokernel.map, cokernel.π_desc]
  have hvπ : cokernel.π (f ≫ g) ≫ v = cokernel.π g := by
    simp only [v, cokernel.map, cokernel.π_desc, Category.id_comp]
  have hu : Mono u := by
    apply Preadditive.mono_of_cancel_zero
    intro T x hx
    obtain ⟨T', π, hπ, y, hy⟩ :=
      surjective_up_to_refinements_of_epi (cokernel.π f) x
    let _ : Epi π := hπ
    have hkill : (y ≫ g) ≫ cokernel.π (f ≫ g) = 0 := by
      calc
        _ = y ≫ (g ≫ cokernel.π (f ≫ g)) := Category.assoc _ _ _
        _ = y ≫ (cokernel.π f ≫ u) := congrArg (fun q => y ≫ q) huπ.symm
        _ = (y ≫ cokernel.π f) ≫ u := (Category.assoc _ _ _).symm
        _ = (π ≫ x) ≫ u := congrArg (fun q => q ≫ u) hy.symm
        _ = π ≫ (x ≫ u) := Category.assoc _ _ _
        _ = 0 := by rw [hx, comp_zero]
    let z : T' ⟶ A := Abelian.monoLift (f ≫ g) (y ≫ g) hkill
    have hz : z ≫ f = y := by
      apply (cancel_mono g).1
      simpa only [z, Category.assoc] using
        Abelian.monoLift_comp (f ≫ g) (y ≫ g) hkill
    have hyzero : y ≫ cokernel.π f = 0 := by
      calc
        _ = (z ≫ f) ≫ cokernel.π f := congrArg (fun q => q ≫ cokernel.π f) hz.symm
        _ = z ≫ (f ≫ cokernel.π f) := Category.assoc _ _ _
        _ = 0 := by rw [cokernel.condition, comp_zero]
    apply (cancel_epi π).1
    simpa only [comp_zero] using hy.trans hyzero
  have hv : Epi v := epi_of_epi_fac hvπ
  have hExact : (cokernelCompositionSequence f g).Exact := by
    apply ((cokernelCompositionSequence f g).exact_iff_exact_up_to_refinements).2
    intro T x hx
    change x ≫ v = 0 at hx
    obtain ⟨T', π, hπ, y, hy⟩ :=
      surjective_up_to_refinements_of_epi (cokernel.π (f ≫ g)) x
    let _ : Epi π := hπ
    have hkill : y ≫ cokernel.π g = 0 := by
      calc
        _ = y ≫ (cokernel.π (f ≫ g) ≫ v) := congrArg (fun q => y ≫ q) hvπ.symm
        _ = (y ≫ cokernel.π (f ≫ g)) ≫ v := (Category.assoc _ _ _).symm
        _ = (π ≫ x) ≫ v := congrArg (fun q => q ≫ v) hy.symm
        _ = π ≫ (x ≫ v) := Category.assoc _ _ _
        _ = 0 := by rw [hx, comp_zero]
    let z : T' ⟶ B := Abelian.monoLift g y hkill
    refine ⟨T', π, hπ, z ≫ cokernel.π f, ?_⟩
    change π ≫ x = (z ≫ cokernel.π f) ≫ u
    calc
      _ = y ≫ cokernel.π (f ≫ g) := hy
      _ = (z ≫ g) ≫ cokernel.π (f ≫ g) :=
        congrArg (fun q => q ≫ cokernel.π (f ≫ g))
          (Abelian.monoLift_comp g y hkill).symm
      _ = z ≫ (g ≫ cokernel.π (f ≫ g)) := Category.assoc _ _ _
      _ = z ≫ (cokernel.π f ≫ u) := congrArg (fun q => z ≫ q) huπ.symm
      _ = _ := (Category.assoc _ _ _).symm
  exact ShortComplex.ShortExact.mk' hExact hu hv

/-- For a commutative triangle `f ≫ g = h`, the quotient maps give
`cokernel f → cokernel h → cokernel g`. The middle object is the cokernel of the specified
third arrow, so this construction is compatible with functors preserving composition. -/
def cokernelTriangleSequence {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D)
    (w : f ≫ g = h) : ShortComplex C :=
  ShortComplex.mk
    (cokernel.map f h (𝟙 A) g (by simpa only [Category.id_comp] using w))
    (cokernel.map h g f (𝟙 D) (by simpa only [Category.comp_id] using w.symm)) (by
      apply (cancel_epi (cokernel.π f)).1
      simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc,
        Category.id_comp, cokernel.condition, comp_zero])

/-- A commutative triangle of monomorphisms gives the short exact sequence of its three
quotients. Only the two composable arrows are assumed monic; the third equals their composite. -/
theorem cokernelTriangleSequence_shortExact {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D) (w : f ≫ g = h) [Mono f] [Mono g] :
    (cokernelTriangleSequence f g h w).ShortExact := by
  let e : cokernel (f ≫ g) ≅ cokernel h :=
    cokernel.mapIso (f ≫ g) h (Iso.refl A) (Iso.refl D)
      (by simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using w)
  let q : cokernelCompositionSequence f g ≅ cokernelTriangleSequence f g h w :=
    ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by
      apply (cancel_epi (cokernel.π f)).1
      simp only [cokernelCompositionSequence, cokernelTriangleSequence, e,
        Iso.refl_hom, cokernel.mapIso_hom, Category.id_comp, Category.assoc,
        cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc]) (by
      apply (cancel_epi (cokernel.π (f ≫ g))).1
      simp only [cokernelCompositionSequence, cokernelTriangleSequence, e,
        Iso.refl_hom, cokernel.mapIso_hom, Category.id_comp, Category.comp_id,
        Category.assoc, cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc])
  exact ShortComplex.shortExact_of_iso q (cokernelCompositionSequence_shortExact f g)

end CategoryTheory.Abelian

namespace CategoryTheory.Abelian.SpectralObject

universe uI vI

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type uI} [Category.{vI} ι]

/-- A diagram in an abelian category assigns to every interval arrow its quotient object.
A commuting square of interval arrows induces the canonical map of cokernels. -/
def intervalQuotientFunctor (F : ι ⥤ C) : ComposableArrows ι 1 ⥤ C where
  obj S := cokernel (F.map S.hom)
  map {S T} φ := cokernel.map (F.map S.hom) (F.map T.hom)
    (F.map (ComposableArrows.app' φ 0)) (F.map (ComposableArrows.app' φ 1)) (by
      have h : S.hom ≫ ComposableArrows.app' φ 1 =
          ComposableArrows.app' φ 0 ≫ T.hom :=
        ComposableArrows.naturality' φ 0 1
      exact (F.map_comp _ _).symm.trans ((F.congr_map h).trans (F.map_comp _ _)))
  map_id S := by
    apply (cancel_epi (cokernel.π (F.map S.hom))).1
    simp only [ComposableArrows.app', NatTrans.id_app, cokernel.map,
      cokernel.π_desc, Category.comp_id]
    have hId : F.map (𝟙 (S.obj' 1)) = 𝟙 (F.obj (S.obj' 1)) := F.map_id (S.obj' 1)
    exact (congrArg (fun q => q ≫ cokernel.π (F.map S.hom)) hId).trans
      (Category.id_comp _)
  map_comp {S T U} φ ψ := by
    apply (cancel_epi (cokernel.π (F.map S.hom))).1
    simp only [ComposableArrows.app', NatTrans.comp_app,
      CategoryTheory.Functor.map_comp, Category.assoc,
      cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc]

/-- The quotient projection is natural with respect to a commuting square of interval arrows.
The map between upper endpoints is the component at `1`. -/
@[reassoc]
theorem intervalQuotientFunctor_π_map (F : ι ⥤ C)
    {S T : ComposableArrows ι 1} (φ : S ⟶ T) :
    cokernel.π (F.map S.hom) ≫ (intervalQuotientFunctor F).map φ =
      F.map (φ.app 1) ≫ cokernel.π (F.map T.hom) := by
  simp only [intervalQuotientFunctor, cokernel.map, cokernel.π_desc,
    ComposableArrows.app']
  have hindex : (⟨1, by decide⟩ : Fin 2) = (1 : Fin 2) := by decide
  simp only [hindex]

/-- A diagram assigns a quotient short complex to every pair of composable interval arrows.
The three objects are the quotients of the first, composite and second arrow. -/
def intervalQuotientSequence (F : ι ⥤ C) (S : ComposableArrows ι 2) : ShortComplex C :=
  Abelian.cokernelTriangleSequence
    (F.map (S.map' 0 1)) (F.map (S.map' 1 2)) (F.map (S.map' 0 2))
    ((F.map_comp _ _).symm.trans (F.congr_map (S.map'_comp 0 1 2).symm))

/-- If all arrows of a diagram are mapped to monomorphisms, its interval quotient sequence
is short exact for every composable pair. -/
theorem intervalQuotientSequence_shortExact (F : ι ⥤ C)
    (hMono : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (S : ComposableArrows ι 2) : (intervalQuotientSequence F S).ShortExact := by
  let _ : Mono (F.map (S.map' 0 1)) := hMono _
  let _ : Mono (F.map (S.map' 1 2)) := hMono _
  exact Abelian.cokernelTriangleSequence_shortExact _ _ _ _

/-- A morphism of composable pairs gives the corresponding morphism between their quotient
sequences. The three components are canonical cokernel maps. -/
def intervalQuotientSequenceMap (F : ι ⥤ C)
    {S T : ComposableArrows ι 2} (φ : S ⟶ T) :
    intervalQuotientSequence F S ⟶ intervalQuotientSequence F T where
  τ₁ := (intervalQuotientFunctor F).map ((ComposableArrows.functorArrows ι 0 1 2).map φ)
  τ₂ := (intervalQuotientFunctor F).map ((ComposableArrows.functorArrows ι 0 2 2).map φ)
  τ₃ := (intervalQuotientFunctor F).map ((ComposableArrows.functorArrows ι 1 2 2).map φ)
  comm₁₂ := by
    apply (cancel_epi (cokernel.π (F.map (S.map' 0 1)))).1
    simp only [intervalQuotientFunctor, ComposableArrows.functorArrows,
      ComposableArrows.mk₁, ComposableArrows.Mk₁.map, ComposableArrows.hom,
      ComposableArrows.map', ComposableArrows.app', ComposableArrows.homMk₁,
      ComposableArrows.homMk, intervalQuotientSequence, Abelian.cokernelTriangleSequence,
      Category.assoc, cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc, Category.id_comp]
    have h : F.map (S.map' 1 2) ≫ F.map (ComposableArrows.app' φ 2) =
        F.map (ComposableArrows.app' φ 1) ≫ F.map (T.map' 1 2) :=
      (F.map_comp _ _).symm.trans
        ((F.congr_map (ComposableArrows.naturality' φ 1 2)).trans (F.map_comp _ _))
    simpa only [Category.assoc] using
      (congrArg
        (fun q : F.obj (S.obj' 1) ⟶ F.obj (T.obj' 2) =>
          q ≫ cokernel.π (F.map (T.map' 0 2))) h).symm
  comm₂₃ := by
    apply (cancel_epi (cokernel.π (F.map (S.map' 0 2)))).1
    simp only [intervalQuotientFunctor, ComposableArrows.functorArrows,
      ComposableArrows.mk₁, ComposableArrows.Mk₁.map, ComposableArrows.hom,
      ComposableArrows.map', ComposableArrows.app', ComposableArrows.homMk₁,
      ComposableArrows.homMk, intervalQuotientSequence, Abelian.cokernelTriangleSequence,
      Category.assoc, cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc, Category.id_comp]

/-- The first quotient-sequence map is induced by extending the upper interval endpoint. -/
theorem intervalQuotientSequence_f (F : ι ⥤ C) (S : ComposableArrows ι 2) :
    (intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 1 0 2 2).app S) =
      (intervalQuotientSequence F S).f := by
  apply (cancel_epi (cokernel.π (F.map (S.map' 0 1)))).1
  simp only [intervalQuotientFunctor, intervalQuotientSequence,
    Abelian.cokernelTriangleSequence, ComposableArrows.functorArrows,
    ComposableArrows.mapFunctorArrows, ComposableArrows.mk₁, ComposableArrows.Mk₁.map,
    ComposableArrows.homMk₁, ComposableArrows.homMk, ComposableArrows.hom,
    ComposableArrows.map', ComposableArrows.app', cokernel.map, cokernel.π_desc,
    Category.id_comp]

/-- The second quotient-sequence map is induced by increasing the lower interval endpoint. -/
theorem intervalQuotientSequence_g (F : ι ⥤ C) (S : ComposableArrows ι 2) :
    (intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 2 1 2 2).app S) =
      (intervalQuotientSequence F S).g := by
  apply (cancel_epi (cokernel.π (F.map (S.map' 0 2)))).1
  simp only [intervalQuotientFunctor, intervalQuotientSequence,
    Abelian.cokernelTriangleSequence, ComposableArrows.functorArrows,
    ComposableArrows.mapFunctorArrows, ComposableArrows.mk₁, ComposableArrows.Mk₁.map,
    ComposableArrows.homMk₁, ComposableArrows.homMk, ComposableArrows.hom,
    ComposableArrows.map', ComposableArrows.app', cokernel.map, cokernel.π_desc,
    CategoryTheory.Functor.map_id, Category.id_comp]
  change F.map (S.map' 2 2) ≫ cokernel.π (F.map (S.map' 1 2)) =
    cokernel.π (F.map (S.map' 1 2))
  rw [S.map'_self, F.map_id, Category.id_comp]

end CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The relative cochain complex between two ordered integer cuts of an extended-integer
filtration is the cokernel of the corresponding filtration inclusion. -/
abbrev intervalComplex (F : EInt ⥤ CochainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) :=
  cokernel (F.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab)))

/-- The canonical chain-map projection from the upper filtration piece to the relative complex. -/
def intervalComplexπ (F : EInt ⥤ CochainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) :
    F.obj (b : EInt) ⟶ intervalComplex F a b hab :=
  cokernel.π _

/-- Evaluation of the relative-complex cokernel cofork in degree `n`. Its point is the
degree-`n` object of the relative complex, and its projection is the component of the
canonical chain-map quotient projection. -/
def intervalComponentCofork (F : EInt ⥤ CochainComplex C ℤ)
    (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    CokernelCofork
      ((F.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))).f n) :=
  (CokernelCofork.ofπ (intervalComplexπ F a b hab) (cokernel.condition _)).map
    (HomologicalComplex.eval C (ComplexShape.up ℤ) n)

/-- The evaluated relative-complex cofork is a cokernel cofork because evaluation of complexes
preserves the finite colimit defining their cokernel. -/
def intervalComponentIsColimit (F : EInt ⥤ CochainComplex C ℤ)
    (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    IsColimit (intervalComponentCofork F a b hab n) :=
  CokernelCofork.mapIsColimit _ (cokernelIsCokernel _)
    (HomologicalComplex.eval C (ComplexShape.up ℤ) n)

end CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Abelian.SpectralObject

universe uI vI

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type uI} [Category.{vI} ι]

/-- A monomorphic diagram of integer cochain complexes gives a spectral object whose interval
cohomology is the cohomology of the corresponding quotient complex. Its boundary maps are
the canonical homology boundaries of the short exact quotient sequences. -/
def ofMonicComplexDiagram (F : ι ⥤ CochainComplex C ℤ)
    (hMono : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) : SpectralObject C ι where
  H n := intervalQuotientFunctor F ⋙
    HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  δ' n₀ n₁ h :=
    { app := fun S => (intervalQuotientSequence_shortExact F hMono S).δ n₀ n₁ h
      naturality := by
        intro S T φ
        change HomologicalComplex.homologyMap
            (intervalQuotientSequenceMap F φ).τ₃ n₀ ≫
              (intervalQuotientSequence_shortExact F hMono T).δ n₀ n₁ h =
          (intervalQuotientSequence_shortExact F hMono S).δ n₀ n₁ h ≫
            HomologicalComplex.homologyMap (intervalQuotientSequenceMap F φ).τ₁ n₁
        exact (HomologicalComplex.HomologySequence.δ_naturality
          (intervalQuotientSequenceMap F φ)
          (intervalQuotientSequence_shortExact F hMono S)
          (intervalQuotientSequence_shortExact F hMono T) n₀ n₁ h).symm }
  exact₁' n₀ n₁ h S := by
    change (ComposableArrows.mk₂
      ((intervalQuotientSequence_shortExact F hMono S).δ n₀ n₁ h)
      (HomologicalComplex.homologyMap ((intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 1 0 2 2).app S)) n₁)).Exact
    rw [intervalQuotientSequence_f]
    have hExact := (intervalQuotientSequence_shortExact F hMono S).homology_exact₁ n₀ n₁ h
    exact hExact.exact_toComposableArrows
  exact₂' n S := by
    change (ComposableArrows.mk₂
      (HomologicalComplex.homologyMap ((intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 1 0 2 2).app S)) n)
      (HomologicalComplex.homologyMap ((intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 2 1 2 2).app S)) n)).Exact
    rw [intervalQuotientSequence_f, intervalQuotientSequence_g]
    have hExact := (intervalQuotientSequence_shortExact F hMono S).homology_exact₂ n
    exact hExact.exact_toComposableArrows
  exact₃' n₀ n₁ h S := by
    change (ComposableArrows.mk₂
      (HomologicalComplex.homologyMap ((intervalQuotientFunctor F).map
        ((ComposableArrows.mapFunctorArrows ι 0 2 1 2 2).app S)) n₀)
      ((intervalQuotientSequence_shortExact F hMono S).δ n₀ n₁ h)).Exact
    rw [intervalQuotientSequence_g]
    have hExact := (intervalQuotientSequence_shortExact F hMono S).homology_exact₃ n₀ n₁ h
    exact hExact.exact_toComposableArrows

end CategoryTheory.Abelian.SpectralObject
