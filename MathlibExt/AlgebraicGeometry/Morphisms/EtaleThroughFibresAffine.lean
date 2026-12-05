/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Morphisms.EtaleLocus
public import MathlibExt.AlgebraicGeometry.Morphisms.FiberAffine
public import MathlibExt.RingTheory.Etale.PointwiseFiber

/-!
# Étaleness through the fibres: the affine case

For schemes `X` and `Y` over `S` and a morphism `f : X ⟶ Y` over `S`, `Over.fiberHom f s` is the
fibre map `f_s : X_s ⟶ Y_s` at a point `s` of `S`. The fibre `X_s` is the base change of `f` along
`Y_s ⟶ Y` (`Over.isPullback_fiberHom`), so `f_s` is locally of finite presentation when `f` is.

For ring maps `R → A → B` with `B` flat and of finite presentation over `A`, the morphism
`Spec B ⟶ Spec A` over `Spec R` is étale at a point `x` exactly when its fibre map over the image
of `x` in `Spec R` is étale at `x` (`Spec.mem_etaleLocus_iff_mem_etaleLocus_fiberHom`). Under
Mathlib's `Spec.fiberToSpecResidueFieldIso`, the fibre map is `Spec` of
`κ(r) ⊗[R] A → κ(r) ⊗[R] B` (`Spec.fiberToSpecResidueFieldIso_hom_left_fiberHom`), and the
ring-level criterion `Algebra.isEtaleAt_iff_isEtaleAt_fiber` concludes.

## Main results

* `AlgebraicGeometry.Over.isPullback_fiberHom`: `X_s` is the base change of `f` along `Y_s ⟶ Y`.
* `AlgebraicGeometry.Spec.mem_etaleLocus_iff_mem_etaleLocus_fiberHom`: the affine case.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

section Over

variable {S : Scheme.{u}} {X Y : Over S}

-- The map of fibres of `fiberMap_comp_fiberToSpecResidueField` and `fiberι_fiberMap_comp_apply`
-- (`MathlibExt/AlgebraicGeometry/Morphisms/FiberAffine.lean`), written for `X.hom` rather than
-- `f.left ≫ Y.hom`; its two lemmas below are the same one-line `pullback.lift` facts.
/-- The fibre map of a morphism of schemes over a base: for schemes `X` and `Y` over a scheme `S`,
a morphism `f : X ⟶ Y` over `S` and a point `s` of `S`, the morphism `f_s : X_s ⟶ Y_s` induced by
`f` between the fibres `X.hom.fiber s` and `Y.hom.fiber s` of `X` and `Y` over `s` (whose points
are the points of `X` and `Y` over `s`, by `Scheme.Hom.fiberHomeo`). -/
def Over.fiberHom (f : X ⟶ Y) (s : S) : X.hom.fiber s ⟶ Y.hom.fiber s :=
  pullback.map X.hom (S.fromSpecResidueField s) Y.hom (S.fromSpecResidueField s) f.left (𝟙 _)
    (𝟙 _) (by simp) (by simp)

private lemma fiberHom_snd (f : X ⟶ Y) (s : S) :
    Over.fiberHom f s ≫ pullback.snd Y.hom (S.fromSpecResidueField s) =
      pullback.snd X.hom (S.fromSpecResidueField s) := by
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

private lemma fiberHom_fst (f : X ⟶ Y) (s : S) :
    Over.fiberHom f s ≫ pullback.fst Y.hom (S.fromSpecResidueField s) =
      pullback.fst X.hom (S.fromSpecResidueField s) ≫ f.left := by
  exact pullback.lift_fst _ _ _

/-- The fibre over a point is the base change along the fibre of the target: for schemes `X` and
`Y` over a scheme `S`, a morphism `f : X ⟶ Y` over `S` and a point `s` of `S`, the square formed by
the fibre map `f_s : X_s ⟶ Y_s`, the inclusions `X_s ⟶ X` and `Y_s ⟶ Y` of the fibres and `f` is a
pullback square, so `X_s` is the base change of `f` along `Y_s ⟶ Y`. -/
theorem Over.isPullback_fiberHom (f : X ⟶ Y) (s : S) :
    IsPullback (Over.fiberHom f s) (X.hom.fiberι s) (Y.hom.fiberι s) f.left := by
  refine IsPullback.of_right ?_ (fiberHom_fst f s)
    (IsPullback.of_hasPullback Y.hom (S.fromSpecResidueField s)).flip
  rw [fiberHom_snd, Over.w f]
  exact (IsPullback.of_hasPullback X.hom (S.fromSpecResidueField s)).flip

-- The fibre map of a morphism locally of finite presentation is locally of finite presentation.
instance Over.locallyOfFinitePresentation_fiberHom (f : X ⟶ Y) [LocallyOfFinitePresentation f.left]
    (s : S) : LocallyOfFinitePresentation (Over.fiberHom f s) :=
  MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    (Over.isPullback_fiberHom f s).flip ‹_›

end Over

section Affine

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

private lemma specMap_algebraMap_comp :
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

-- The morphism `Spec B ⟶ Spec A` over `Spec R`.
private abbrev specOverHom :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap A B))) (specMap_algebraMap_comp R A B)

-- The fibre map `κ(r) ⊗[R] A → κ(r) ⊗[R] B`.
private abbrev fiberRingHom (r : PrimeSpectrum R) :
    r.asIdeal.Fiber A →+* r.asIdeal.Fiber B :=
  (Algebra.TensorProduct.map (AlgHom.id R r.asIdeal.ResidueField)
    (IsScalarTower.toAlgHom R A B)).toRingHom

/-- The affine fibre map: for ring maps `R → A → B` (with `IsScalarTower R A B`) and a prime `r` of
`R`, Mathlib's identifications `Spec.fiberToSpecResidueFieldIso` of the fibres of `Spec A` and
`Spec B` over `r` with `Spec (κ(r) ⊗[R] A)` and `Spec (κ(r) ⊗[R] B)` turn the fibre map at `r` of
`Spec B ⟶ Spec A` over `Spec R` into `Spec` of the ring map `κ(r) ⊗[R] A → κ(r) ⊗[R] B`. -/
theorem Spec.fiberToSpecResidueFieldIso_hom_left_fiberHom (r : PrimeSpectrum R) :
    Over.fiberHom (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))
        (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])) r ≫
      (Spec.fiberToSpecResidueFieldIso R A r).hom.left =
    (Spec.fiberToSpecResidueFieldIso R B r).hom.left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map
        (AlgHom.id R r.asIdeal.ResidueField) (IsScalarTower.toAlgHom R A B)).toRingHom) := by
  let eA := Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R A r)
  change _ ≫ eA.hom = _
  rw [← Iso.eq_comp_inv]
  have hA : eA.inv ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      ((Spec (.of R)).fromSpecResidueField r) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        A →ₐ[R] r.asIdeal.Fiber A).toRingHom) := by
    exact (Iso.inv_comp_eq eA).2
      (Spec.fiberToSpecResidueFieldIso_hom_left_specMap_includeRight R A r).symm
  have hB := Spec.fiberToSpecResidueFieldIso_hom_left_specMap_includeRight R B r
  have hring : CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        A →ₐ[R] r.asIdeal.Fiber A).toRingHom ≫
      CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R r.asIdeal.ResidueField)
        (IsScalarTower.toAlgHom R A B)).toRingHom =
      CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        B →ₐ[R] r.asIdeal.Fiber B).toRingHom := by
    ext a
    simp
  have hAk : eA.inv ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      ((Spec (.of R)).fromSpecResidueField r) =
      Spec.map (CommRingCat.ofHom (algebraMap r.asIdeal.ResidueField (r.asIdeal.Fiber A))) ≫
        (Spec.fiberToSpecResidueFieldIso R A r).inv.right :=
    Arrow.w (Spec.fiberToSpecResidueFieldIso R A r).inv
  have hBk : (Spec.fiberToSpecResidueFieldIso R B r).hom.left ≫
      Spec.map (CommRingCat.ofHom (algebraMap r.asIdeal.ResidueField (r.asIdeal.Fiber B))) =
      Scheme.Hom.fiberToSpecResidueField (Spec.map (CommRingCat.ofHom (algebraMap R B))) r ≫
        (Spec.fiberToSpecResidueFieldIso R B r).hom.right :=
    Arrow.w (Spec.fiberToSpecResidueFieldIso R B r).hom
  have hring2 : CommRingCat.ofHom (algebraMap r.asIdeal.ResidueField (r.asIdeal.Fiber A)) ≫
      CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R r.asIdeal.ResidueField)
        (IsScalarTower.toAlgHom R A B)).toRingHom =
      CommRingCat.ofHom (algebraMap r.asIdeal.ResidueField (r.asIdeal.Fiber B)) := by
    ext c
    simp
  have hright : (Spec.fiberToSpecResidueFieldIso R B r).hom.right ≫
      (Spec.fiberToSpecResidueFieldIso R A r).inv.right = 𝟙 _ :=
    Arrow.hom_inv_id_right (Spec.fiberToSpecResidueFieldIso R A r)
  have key1 : (Spec.fiberToSpecResidueFieldIso R B r).hom.left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R r.asIdeal.ResidueField)
        (IsScalarTower.toAlgHom R A B)).toRingHom) ≫ eA.inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        ((Spec (.of R)).fromSpecResidueField r) =
      Scheme.Hom.fiberι (Spec.map (CommRingCat.ofHom (algebraMap R B))) r ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    rw [hA, ← Spec.map_comp, hring, Spec.map_comp, ← Category.assoc, hB]
  have key2 : (Spec.fiberToSpecResidueFieldIso R B r).hom.left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R r.asIdeal.ResidueField)
        (IsScalarTower.toAlgHom R A B)).toRingHom) ≫ eA.inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        ((Spec (.of R)).fromSpecResidueField r) =
      Scheme.Hom.fiberToSpecResidueField (Spec.map (CommRingCat.ofHom (algebraMap R B))) r := by
    rw [hAk, ← Category.assoc (Spec.map _), ← Spec.map_comp, hring2, ← Category.assoc, hBk,
      Category.assoc, hright]
    exact Category.comp_id _
  apply pullback.hom_ext
  · refine (fiberHom_fst (specOverHom R A B) r).trans ?_
    simp only [Category.assoc]
    exact key1.symm
  · refine (fiberHom_snd (specOverHom R A B) r).trans ?_
    simp only [Category.assoc]
    exact key2.symm


private lemma formallyEtale_respectsIso' : RingHom.RespectsIso @RingHom.FormallyEtale := by
  refine RingHom.StableUnderComposition.respectsIso
    (fun _ _ _ _ _ _ f g hf hg => RingHom.FormallyEtale.comp hf hg) fun {R S} _ _ e => ?_
  let := e.toRingHom.toAlgebra
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)

-- The étale locus does not change under composition with an isomorphism of the target.
private lemma mem_etaleLocus_comp_isIso {X Y Z : Scheme.{u}} (g : X ⟶ Y) (e : Y ⟶ Z) [IsIso e]
    [LocallyOfFinitePresentation g] [LocallyOfFinitePresentation (g ≫ e)] (x : X) :
    x ∈ (g ≫ e).etaleLocus ↔ x ∈ g.etaleLocus := by
  rw [Scheme.Hom.mem_etaleLocus, Scheme.Hom.mem_etaleLocus, Scheme.Hom.stalkMap_comp]
  exact formallyEtale_respectsIso'.cancel_left_isIso (e.stalkMap (g x)) (g.stalkMap x)

private lemma etaleLocus_congr {X Y : Scheme.{u}} {g h : X ⟶ Y} (hgh : g = h)
    [LocallyOfFinitePresentation g] [LocallyOfFinitePresentation h] :
    g.etaleLocus = h.etaleLocus := by
  subst hgh
  rfl

/-- **Étaleness through the fibres, affine case.** Let `R → A → B` be ring maps (with
`IsScalarTower R A B`) such that `B` is flat and of finite presentation over `A`, and let `x` be a
point of `Spec B` with image `s` in `Spec R`. Then `Spec B ⟶ Spec A` is étale at `x` if and only if
its fibre map `(Spec B)_s ⟶ (Spec A)_s` over `s` is étale at the point corresponding to `x`
(`asFiber x`). -/
theorem Spec.mem_etaleLocus_iff_mem_etaleLocus_fiberHom [Module.Flat A B]
    [Algebra.FinitePresentation A B]
    [hAB : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    (x : PrimeSpectrum B) :
    x ∈ (Spec.map (CommRingCat.ofHom (algebraMap A B))).etaleLocus ↔
      (Spec.map (CommRingCat.ofHom (algebraMap R B))).asFiber x ∈
        @Scheme.Hom.etaleLocus _ _
          (Over.fiberHom (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))
            (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))
            (Spec.map (CommRingCat.ofHom (algebraMap A B)))
            (by
              change Spec.map _ ≫ Spec.map _ = Spec.map _
              rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]))
            (Spec.map (CommRingCat.ofHom (algebraMap R B)) x))
          (@Over.locallyOfFinitePresentation_fiberHom _ _ _ _ hAB _) := by
  let s : PrimeSpectrum R := Spec.map (CommRingCat.ofHom (algebraMap R B)) x
  let f := specOverHom R A B
  have : LocallyOfFinitePresentation f.left := hAB
  let := (fiberRingHom R A B s).toAlgebra
  let eA := Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R A s)
  let eB := Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R B s)
  have hsq : Over.fiberHom f s ≫ eA.hom =
      eB.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (s.asIdeal.Fiber A) (s.asIdeal.Fiber B))) :=
    Spec.fiberToSpecResidueFieldIso_hom_left_fiberHom R A B s
  have : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap (s.asIdeal.Fiber A) (s.asIdeal.Fiber B)))) := by
    have h : Spec.map (CommRingCat.ofHom (algebraMap (s.asIdeal.Fiber A) (s.asIdeal.Fiber B))) =
        eB.inv ≫ Over.fiberHom f s ≫ eA.hom := by
      rw [hsq, Iso.inv_hom_id_assoc]
    rw [h]
    infer_instance
  have : LocallyOfFinitePresentation (Over.fiberHom f s ≫ eA.hom) := inferInstance
  have : LocallyOfFinitePresentation (eB.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap (s.asIdeal.Fiber A) (s.asIdeal.Fiber B)))) :=
    inferInstance
  let z := (Spec.map (CommRingCat.ofHom (algebraMap R B))).asFiber x
  have hQ : (eB.hom z).asIdeal.comap
      (Algebra.TensorProduct.includeRight : B →ₐ[R] s.asIdeal.Fiber B).toRingHom = x.asIdeal := by
    refine (Spec.comap_includeRight_fiberToSpecResidueFieldIso R B s z).trans ?_
    exact congrArg PrimeSpectrum.asIdeal
      (Scheme.Hom.fiberι_asFiber (Spec.map (CommRingCat.ofHom (algebraMap R B))) x)
  have : (eB.hom z).asIdeal.IsPrime := PrimeSpectrum.isPrime (eB.hom z)
  have h1 := Spec.mem_etaleLocus_specMap_iff (R := A) (S := B) x
  have h2 := Algebra.isEtaleAt_iff_isEtaleAt_fiber (R := R) (A := A) (B := B) s.asIdeal x.asIdeal
    (eB.hom z).asIdeal hQ
  have h3 := Spec.mem_etaleLocus_specMap_iff (R := s.asIdeal.Fiber A) (S := s.asIdeal.Fiber B)
    (eB.hom z)
  have h4 : z ∈ (eB.hom ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap (s.asIdeal.Fiber A) (s.asIdeal.Fiber B)))).etaleLocus ↔
      eB.hom z ∈ (Spec.map (CommRingCat.ofHom
        (algebraMap (s.asIdeal.Fiber A) (s.asIdeal.Fiber B)))).etaleLocus := by
    rw [← Scheme.Hom.preimage_etaleLocus_eq]
    rfl
  have h5 : z ∈ (Over.fiberHom f s ≫ eA.hom).etaleLocus ↔ z ∈ (Over.fiberHom f s).etaleLocus :=
    mem_etaleLocus_comp_isIso _ _ z
  rw [etaleLocus_congr hsq] at h5
  exact h1.trans (h2.trans (h3.symm.trans (h4.symm.trans h5)))

end Affine

end AlgebraicGeometry
