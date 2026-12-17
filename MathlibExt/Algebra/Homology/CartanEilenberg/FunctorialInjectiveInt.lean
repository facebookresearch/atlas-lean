/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.FunctorialResolutionInt
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntModels

/-!
# Genuine functorial injective Cartan–Eilenberg resolutions

The native opposite of the exact injective-resolution functor supplies the
existing injective Cartan–Eilenberg record for every integer cochain complex.
The actual cochain bicomplex retains the original nonnegative resolution
terms, the original vertical differential and the original natural unit.
Exact term functors identify its actual cycles, boundaries, opcycles and
homology with injective original resolution terms.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.ExactInjectiveResolutionFunctor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : ExactInjectiveResolutionFunctor C)

/-- The actual injective Cartan–Eilenberg record, obtained through native opposite duality. -/
def cartanEilenberg (A : CochainComplex C ℤ) :
    CochainComplex.InjectiveCartanEilenbergResolutionInt A :=
  D.toProjectiveResolutionFunctor.cartanEilenberg A.op

/-- The actual cochain term retains the original injective-resolution term. -/
def cochainTermIso (A : CochainComplex C ℤ) (p : ℤ) (q : ℕ) :
    (((D.cartanEilenberg A).cochainBicomplex).X p).X (q : ℤ) ≅ (D.J.obj (A.X p)).X q :=
  ((D.toProjectiveResolutionFunctor.termFunctorIso q).app (Opposite.op (A.X p))).unop.symm

/-- The actual horizontal row retains the original exact term functor and
its original differential in every original degree. -/
def cochainRowIso (A : CochainComplex C ℤ) (q : ℕ) :
    (D.cartanEilenberg A).cochainBicomplex.flip.X (q : ℤ) ≅
      ((D.J ⋙ HomologicalComplex.eval C (ComplexShape.up ℕ) q).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj A :=
  HomologicalComplex.Hom.isoOfComponents (fun p => D.cochainTermIso A p q)
    (fun p p' _ => by
      have h := (D.toProjectiveResolutionFunctor.termFunctorIso q).inv.naturality
        (A.d p p').op
      have hu := congrArg (fun g : Opposite.op ((D.J.obj (A.X p')).X q) ⟶
        (D.toProjectiveResolutionFunctor.termFunctor q).obj (Opposite.op (A.X p)) =>
          g.unop) h
      simpa only [unop_comp] using hu)

/-- Native opposite duality preserves the actual adjacent vertical map
through the original term comparisons. -/
@[reassoc]
theorem cochainTermIso_vertical (A : CochainComplex C ℤ) (p : ℤ) (q : ℕ) :
    (D.cochainTermIso A p q).hom ≫ (D.J.obj (A.X p)).d q (q + 1) =
      (((D.cartanEilenberg A).cochainBicomplex).X p).d (q : ℤ) ((q + 1 : ℕ) : ℤ) ≫
        (D.cochainTermIso A p (q + 1)).hom := by
  have h := (D.toProjectiveResolutionFunctor.columnComplexIso A.op p).inv.comm (q + 1) q
  have hu := congrArg (fun g : Opposite.op ((D.J.obj (A.X p)).X (q + 1)) ⟶
    ((D.cartanEilenberg A).bicomplex.X p).X (q : ℤ) => g.unop) h
  simpa only [unop_comp] using hu.symm

/-- The actual row-zero cochain augmentation is the original natural unit. -/
@[reassoc]
theorem augmentation_comp_cochainTermIso_zero (A : CochainComplex C ℤ) (p : ℤ) :
    ((D.cartanEilenberg A).aug.f p).unop ≫ (D.cochainTermIso A p 0).hom =
      (D.unit.app (A.X p)).f 0 := by
  change ((D.toProjectiveResolutionFunctor.bicomplexAugmentation A.op).f p).unop ≫
    (D.cochainTermIso A p 0).hom = _
  rw [ExactProjectiveResolutionFunctor.bicomplexAugmentation_f]
  change (((D.toProjectiveResolutionFunctor.termFunctorIso 0).hom.app
    (Opposite.op (A.X p))) ≫ (D.projectiveAugmentation (Opposite.op (A.X p))).f 0).unop ≫
      (D.cochainTermIso A p 0).hom = _
  rw [D.projectiveAugmentation_f_zero]
  let e := (D.toProjectiveResolutionFunctor.termFunctorIso 0).app (Opposite.op (A.X p))
  change (e.hom ≫ ((D.unit.app (A.X p)).f 0).op).unop ≫ e.inv.unop = _
  rw [unop_comp, Category.assoc, ← unop_comp, e.inv_hom_id, unop_id, Category.comp_id]

/-- Every actual native-cycle object in a nonnegative resolution row is injective. -/
theorem cochainRow_cycles_injective_nat (A : CochainComplex C ℤ) (p : ℤ) (q : ℕ) :
    Injective (((D.cartanEilenberg A).cochainBicomplex.flip.X (q : ℤ)).cycles p) :=
  Injective.of_iso
    (((cyclesFunctor C (ComplexShape.up ℤ) p).mapIso (D.cochainRowIso A q)) ≪≫
      (A.sc p).mapCyclesIso (D.J ⋙ HomologicalComplex.eval C (ComplexShape.up ℕ) q)).symm
    (D.injective (A.cycles p) q)

/-- Every actual boundary kernel in a nonnegative resolution row is injective. -/
theorem cochainRow_boundaries_injective_nat (A : CochainComplex C ℤ) (p : ℤ) (q : ℕ) :
    Injective (((D.cartanEilenberg A).cochainBicomplex.flip.X (q : ℤ)).boundaries p) :=
  Injective.of_iso
    (((boundariesFunctor C (ComplexShape.up ℤ) p).mapIso (D.cochainRowIso A q)) ≪≫
      (mapBoundariesFunctorIso (D.J ⋙ HomologicalComplex.eval C (ComplexShape.up ℕ) q)
        (ComplexShape.up ℤ) p).app A).symm
    (D.injective (A.boundaries p) q)

/-- Every actual native-homology object in a nonnegative resolution row is injective. -/
theorem cochainRow_homology_injective_nat (A : CochainComplex C ℤ) (p : ℤ) (q : ℕ) :
    Injective (((D.cartanEilenberg A).cochainBicomplex.flip.X (q : ℤ)).homology p) :=
  Injective.of_iso
    (((homologyFunctor C (ComplexShape.up ℤ) p).mapIso (D.cochainRowIso A q)) ≪≫
      (mapHomologyFunctorIso p
        (D.J ⋙ HomologicalComplex.eval C (ComplexShape.up ℕ) q)).app A).symm
    (D.injective (A.homology p) q)

/-- Every actual native-opcycles object in a nonnegative resolution row is injective. -/
theorem cochainRow_opcycles_injective_nat (A : CochainComplex C ℤ) (p : ℤ) (q : ℕ) :
    Injective (((D.cartanEilenberg A).cochainBicomplex.flip.X (q : ℤ)).opcycles p) :=
  Injective.of_iso
    (((opcyclesFunctor C (ComplexShape.up ℤ) p).mapIso (D.cochainRowIso A q)) ≪≫
      (A.sc p).mapOpcyclesIso (D.J ⋙ HomologicalComplex.eval C (ComplexShape.up ℕ) q)).symm
    (D.injective (A.opcycles p) q)

/-- A negative actual resolution row is a zero complex, in every original degree. -/
theorem cochainRow_isZero_neg (A : CochainComplex C ℤ) (q : ℤ) (hq : q < 0) :
    IsZero ((D.cartanEilenberg A).cochainBicomplex.flip.X q) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  ext p
  change 𝟙 (Opposite.unop (((D.cartanEilenberg A).bicomplex.X p).X q)) = 0
  exact (IsZero.iff_id_eq_zero _).mp
    (IsZero.unop ((D.cartanEilenberg A).vanishes p q hq))

private theorem functor_isZero (F : CochainComplex C ℤ ⥤ C) [F.PreservesZeroMorphisms]
    (K : CochainComplex C ℤ) (hK : IsZero K) : IsZero (F.obj K) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  have h := congrArg (fun f : K ⟶ K => F.map f) ((IsZero.iff_id_eq_zero _).mp hK)
  simpa only [Functor.map_id, Functor.map_zero] using h

/-- All actual native-cycle objects in the complete integer resolution grid are injective. -/
theorem cochainRow_cycles_injective (A : CochainComplex C ℤ) (p q : ℤ) :
    Injective (((D.cartanEilenberg A).cochainBicomplex.flip.X q).cycles p) := by
  classical
  by_cases hq : ∃ n : ℕ, (n : ℤ) = q
  · obtain ⟨n, rfl⟩ := hq
    exact D.cochainRow_cycles_injective_nat A p n
  · apply IsZero.injective
    apply functor_isZero (cyclesFunctor C (ComplexShape.up ℤ) p)
    apply D.cochainRow_isZero_neg
    exact (ComplexShape.notMem_range_embeddingDownNatToInt_iff q).mp
      (by simpa only [ComplexShape.embeddingDownNatToInt, not_exists] using hq)

/-- All actual boundary kernels in the complete integer resolution grid are injective. -/
theorem cochainRow_boundaries_injective (A : CochainComplex C ℤ) (p q : ℤ) :
    Injective (((D.cartanEilenberg A).cochainBicomplex.flip.X q).boundaries p) := by
  classical
  by_cases hq : ∃ n : ℕ, (n : ℤ) = q
  · obtain ⟨n, rfl⟩ := hq
    exact D.cochainRow_boundaries_injective_nat A p n
  · apply IsZero.injective
    apply functor_isZero (boundariesFunctor C (ComplexShape.up ℤ) p)
    apply D.cochainRow_isZero_neg
    exact (ComplexShape.notMem_range_embeddingDownNatToInt_iff q).mp
      (by simpa only [ComplexShape.embeddingDownNatToInt, not_exists] using hq)

/-- All actual native-homology objects in the complete integer resolution grid are injective. -/
theorem cochainRow_homology_injective (A : CochainComplex C ℤ) (p q : ℤ) :
    Injective (((D.cartanEilenberg A).cochainBicomplex.flip.X q).homology p) := by
  classical
  by_cases hq : ∃ n : ℕ, (n : ℤ) = q
  · obtain ⟨n, rfl⟩ := hq
    exact D.cochainRow_homology_injective_nat A p n
  · apply IsZero.injective
    apply functor_isZero (homologyFunctor C (ComplexShape.up ℤ) p)
    apply D.cochainRow_isZero_neg
    exact (ComplexShape.notMem_range_embeddingDownNatToInt_iff q).mp
      (by simpa only [ComplexShape.embeddingDownNatToInt, not_exists] using hq)

/-- All actual native-opcycles objects in the complete integer resolution grid are injective. -/
theorem cochainRow_opcycles_injective (A : CochainComplex C ℤ) (p q : ℤ) :
    Injective (((D.cartanEilenberg A).cochainBicomplex.flip.X q).opcycles p) := by
  classical
  by_cases hq : ∃ n : ℕ, (n : ℤ) = q
  · obtain ⟨n, rfl⟩ := hq
    exact D.cochainRow_opcycles_injective_nat A p n
  · apply IsZero.injective
    apply functor_isZero (opcyclesFunctor C (ComplexShape.up ℤ) p)
    apply D.cochainRow_isZero_neg
    exact (ComplexShape.notMem_range_embeddingDownNatToInt_iff q).mp
      (by simpa only [ComplexShape.embeddingDownNatToInt, not_exists] using hq)

end CategoryTheory.ExactInjectiveResolutionFunctor

namespace CategoryTheory.ExactInjectiveSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : ExactInjectiveSequence C)

/-- Structural exact I/S data supplies the actual injective CE record on every integer cochain complex. -/
def cartanEilenberg (A : CochainComplex C ℤ) :
    CochainComplex.InjectiveCartanEilenbergResolutionInt A := D.toResolutionFunctor.cartanEilenberg A

/-- The actual vertical differential is the original quotient followed by
its original next unit, through the native term comparisons. -/
@[reassoc]
theorem cartanEilenberg_vertical (A : CochainComplex C ℤ) (p : ℤ) (q : ℕ) :
    (D.toResolutionFunctor.cochainTermIso A p q).hom ≫
        (D.π.app (D.iterateObj (A.X p) q) ≫ D.η.app (D.iterateObj (A.X p) (q + 1))) =
      (((D.cartanEilenberg A).cochainBicomplex).X p).d (q : ℤ) ((q + 1 : ℕ) : ℤ) ≫
        (D.toResolutionFunctor.cochainTermIso A p (q + 1)).hom := by
  have h := D.toResolutionFunctor.cochainTermIso_vertical A p q
  change (D.toResolutionFunctor.cochainTermIso A p q).hom ≫
    (D.resolutionComplex (A.X p)).d q (q + 1) = _ at h
  rw [D.resolutionComplex_d] at h
  exact h

/-- The actual augmentation retains the original natural structural unit. -/
@[reassoc]
theorem cartanEilenberg_augmentation (A : CochainComplex C ℤ) (p : ℤ) :
    ((D.cartanEilenberg A).aug.f p).unop ≫
        (D.toResolutionFunctor.cochainTermIso A p 0).hom = D.η.app (A.X p) := by
  have h := D.toResolutionFunctor.augmentation_comp_cochainTermIso_zero A p
  change ((D.cartanEilenberg A).aug.f p).unop ≫
    (D.toResolutionFunctor.cochainTermIso A p 0).hom = (D.augmentation (A.X p)).f 0 at h
  rw [D.augmentation_f_zero] at h
  exact h

end CategoryTheory.ExactInjectiveSequence
