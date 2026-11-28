/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Homology.CochainComplex.FilteredColimits
import MathlibExt.Algebra.Homology.CochainComplex.BoundedSingle
import MathlibExt.Algebra.Homology.CochainComplex.HomologyZeroRoof
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
meta import Mathlib.Tactic.FinCases

/-!
# A filtered matrix-module quotient and finite cochain factorization

The left regular module over `M₂(ℤ)` has an idempotent endomorphism given by right
multiplication by `E₁₁`. A filtered one-object diagram has identity and this endomorphism
as its two arrows. Its colimit is the proper left ideal consisting of the second column.
The cocone and its universal property are constructed from the actual projection.

Constant zero-differential integer cochains give a colimit diagram in every degree. The
finite complex concentrated in degree zero factors through it using a specified basis over
the noncommutative matrix ring. The projection preserves `E₀₁` and kills `E₁₀`; these also
test stage equality and show why the coefficient ring has genuine zero divisors. The
degree-zero good-truncation roof is checked on a nonzero matrix cohomology class.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace MathlibExtTest.NoncommutativeFilteredCochain

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private abbrev C := ModuleCat.{0} R
private abbrev V : C := ModuleCat.of R R
private abbrev T := ZMod 2
private abbrev J := SingleObj T
private abbrev star : J := SingleObj.star T

private def e01 : R := Matrix.single 0 1 1
private def e10 : R := Matrix.single 1 0 1
private def e11 : R := Matrix.single 1 1 1

private lemma e11_square : e11 * e11 = e11 := by simp [e11]
private lemma e01_e11 : e01 * e11 = e01 := by simp [e01, e11]
private lemma e10_e11 : e10 * e11 = 0 := by
  simp [e10, e11, Matrix.single_mul_single_of_ne]
private lemma e01_ne_zero : e01 ≠ 0 := by
  intro h
  have hh := congrArg (fun m : R => m 0 1) h
  simp [e01] at hh

private def rightMul (a : R) : V ⟶ V := ModuleCat.ofHom {
  toFun := fun x => x * a
  map_add' := fun x y => add_mul x y a
  map_smul' := fun r x => by simp only [smul_eq_mul, mul_assoc, RingHom.id_apply]
}

private abbrev e := rightMul e11
private lemma e_square : e ≫ e = e := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * e11) * e11 = x * e11
  rw [mul_assoc, e11_square]

private abbrev S : Submodule R R := LinearMap.range e.hom
private abbrev W : C := ModuleCat.of R S
private abbrev π : V ⟶ W := ModuleCat.ofHom e.hom.rangeRestrict

private lemma π_surjective : Function.Surjective π.hom := by
  intro y
  rcases y.property with ⟨x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

local instance : IsFiltered J where
  cocone_objs X Y := ⟨star, (0 : T), (0 : T), trivial⟩
  cocone_maps {X Y} f g := ⟨star, (0 : T), by simp [SingleObj.comp_as_mul]⟩
  nonempty := ⟨star⟩

attribute [local instance] Classical.propDecidable

private def moduleDiagram : J ⥤ C where
  obj _ := V
  map {X Y} a := if (a : T) = (0 : T) then e else 𝟙 V
  map_id X := by
    change (if (1 : T) = 0 then e else 𝟙 V) = 𝟙 V
    simp
  map_comp {X Y Z} a b := by
    change (if @Mul.mul T (inferInstance : Mul T) (b : T) (a : T) = (0 : T) then e else 𝟙 V) =
      (if (a : T) = (0 : T) then e else 𝟙 V) ≫ (if (b : T) = (0 : T) then e else 𝟙 V)
    fin_cases a <;> fin_cases b <;> simp [e_square]

private lemma invariant (s : Cocone moduleDiagram) :
    e ≫ s.ι.app star = s.ι.app star := by
  simpa [moduleDiagram] using s.w (0 : T)

private def moduleCocone : Cocone moduleDiagram where
  pt := W
  ι := {
    app _ := π
    naturality X Y a := by
      change (if (a : T) = (0 : T) then e else 𝟙 V) ≫ π = π
      by_cases ha : (a : T) = (0 : T)
      · rw [ite_eq_left ha]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (x * e11) * e11 = x * e11
        rw [mul_assoc, e11_square]
      · rw [ite_eq_right ha, Category.id_comp]
  }

private def moduleDesc (s : Cocone moduleDiagram) : W ⟶ s.pt :=
  ModuleCat.ofHom ((s.ι.app star).hom.comp S.subtype)

private lemma moduleDesc_fac (s : Cocone moduleDiagram) (j : J) :
    π ≫ moduleDesc s = s.ι.app j := by
  have hj : j = star := Subsingleton.elim _ _
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (s.ι.app star).hom (x * e11) = (s.ι.app star).hom x
  exact ConcreteCategory.congr_hom (invariant s) x

private def moduleIsColimit : IsColimit moduleCocone where
  desc := moduleDesc
  fac := moduleDesc_fac
  uniq s f h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, hx⟩ := π_surjective y
    have h₁ := ConcreteCategory.congr_hom (h star) x
    have h₂ := ConcreteCategory.congr_hom (moduleDesc_fac s star) x
    change f.hom (π.hom x) = (s.ι.app star).hom x at h₁
    change (moduleDesc s).hom (π.hom x) = (s.ι.app star).hom x at h₂
    rw [hx] at h₁ h₂
    exact h₁.trans h₂.symm

private abbrev K : CochainComplex C ℤ := { X := fun _ => V, d := fun _ _ => 0 }
private abbrev L : CochainComplex C ℤ := { X := fun _ => W, d := fun _ _ => 0 }
private def ke : K ⟶ K := { f := fun _ => e }
private def kπ : K ⟶ L := { f := fun _ => π }

private def diagram : J ⥤ CochainComplex C ℤ where
  obj _ := K
  map {X Y} a := if (a : T) = (0 : T) then ke else 𝟙 K
  map_id X := by
    change (if (1 : T) = 0 then ke else 𝟙 K) = 𝟙 K
    simp
  map_comp {X Y Z} a b := by
    have hh : ke ≫ ke = ke := by
      apply HomologicalComplex.hom_ext
      intro n
      exact e_square
    change (if @Mul.mul T (inferInstance : Mul T) (b : T) (a : T) = (0 : T) then ke else 𝟙 K) =
      (if (a : T) = (0 : T) then ke else 𝟙 K) ≫ (if (b : T) = (0 : T) then ke else 𝟙 K)
    fin_cases a <;> fin_cases b <;> simp [hh]

private def cocone : Cocone diagram where
  pt := L
  ι := {
    app _ := kπ
    naturality X Y a := by
      apply HomologicalComplex.hom_ext
      intro n
      by_cases ha : (a : T) = (0 : T)
      · simpa [diagram, moduleDiagram, ha, ke, kπ] using moduleCocone.w a
      · simpa [diagram, moduleDiagram, ha, kπ] using moduleCocone.w a
  }

private def evaluated (s : Cocone diagram) (n : ℤ) : Cocone moduleDiagram where
  pt := s.pt.X n
  ι := {
    app j := (s.ι.app j).f n
    naturality X Y a := by
      have h := congrArg (fun f : K ⟶ s.pt => f.f n) (s.w a)
      by_cases ha : (a : T) = (0 : T)
      · simpa [diagram, moduleDiagram, ha, ke] using h
      · simpa [diagram, moduleDiagram, ha] using h
  }

private def desc (s : Cocone diagram) : L ⟶ s.pt where
  f n := moduleIsColimit.desc (evaluated s n)
  comm' n m _ := by
    apply moduleIsColimit.hom_ext
    intro j
    have hfac : π ≫ moduleIsColimit.desc (evaluated s n) = (s.ι.app j).f n :=
      moduleIsColimit.fac (evaluated s n) j
    have hcomm : (s.ι.app j).f n ≫ s.pt.d n m = 0 := by
      have h := (s.ι.app j).comm n m
      change (s.ι.app j).f n ≫ s.pt.d n m = (0 : V ⟶ V) ≫ (s.ι.app j).f m at h
      exact h.trans zero_comp
    change π ≫ (moduleIsColimit.desc (evaluated s n) ≫ s.pt.d n m) =
      π ≫ ((0 : W ⟶ W) ≫ moduleIsColimit.desc (evaluated s m))
    calc
      _ = (π ≫ moduleIsColimit.desc (evaluated s n)) ≫ s.pt.d n m :=
        (Category.assoc _ _ _).symm
      _ = (s.ι.app j).f n ≫ s.pt.d n m := congrArg (fun a => a ≫ s.pt.d n m) hfac
      _ = (0 : V ⟶ s.pt.X m) := hcomm
      _ = _ := by rw [zero_comp, comp_zero]

private def isColimit : IsColimit cocone where
  desc := desc
  fac s j := by
    apply HomologicalComplex.hom_ext
    intro n
    exact moduleIsColimit.fac (evaluated s n) j
  uniq s f h := by
    apply HomologicalComplex.hom_ext
    intro n
    apply moduleIsColimit.hom_ext
    intro j
    have hh := congrArg (fun g : K ⟶ s.pt => g.f n) (h j)
    exact hh.trans (moduleIsColimit.fac (evaluated s n) j).symm

private abbrev A := ((CochainComplex.Bounded.single C 0).obj V).obj
private abbrev support : Finset ℤ := {0}
private abbrev I (_ : support) := Unit
private def basis (n : support) : Module.Basis (I n) R (A.X n) :=
  (Module.Basis.singleton Unit R).map
    (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 V n
      (Finset.mem_singleton.mp n.property)).toLinearEquiv.symm

private lemma outside (n : ℤ) (hn : n ∉ support) : IsZero (A.X n) :=
  HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 V n
    (by simpa [support] using hn)

private def f : A ⟶ L :=
  HomologicalComplex.mkHomFromSingle π (fun n _ => by simp)

example : (⨆ j : J, LinearMap.range
    ((moduleCocone.ι.app j).hom : moduleDiagram.obj j →ₗ[R] moduleCocone.pt)) =
      (⊤ : Submodule R moduleCocone.pt) :=
  ModuleCat.IsColimit.iSup_range_eq_top moduleIsColimit

example : ((cocone.ι.app star).f 0).hom e01 ≠ 0 := by
  intro h
  have hh := congrArg Subtype.val h
  change e01 * e11 = 0 at hh
  exact e01_ne_zero (e01_e11.symm.trans hh)

example : ((cocone.ι.app star).f 0).hom e10 =
    ((cocone.ι.app star).f 0).hom 0 := by
  apply Subtype.ext
  change e10 * e11 = 0 * e11
  rw [e10_e11, zero_mul]

example : ∃ (j : J) (a : star ⟶ j),
    ((diagram.map a).f 0).hom e10 = ((diagram.map a).f 0).hom 0 :=
  CochainComplex.exists_stage_eq_of_filtered_colimit_element isColimit e10 0 (by
    apply Subtype.ext
    change e10 * e11 = 0 * e11
    rw [e10_e11, zero_mul])

example : ∃ (j : J) (g : A ⟶ diagram.obj j), g ≫ cocone.ι.app j = f :=
  CochainComplex.exists_stage_cochain_factor_of_filtered_colimit_finite_bases
    isColimit f support I basis outside

example : e01 * e10 ≠ e10 * e01 := by
  intro h
  have hh := congrArg (fun m : R => m 0 0) h
  simp [e01, e10] at hh

example : e01 * e01 = 0 := by
  simp [e01, Matrix.single_mul_single_of_ne]

private abbrev h0Iso := singleObjHomologySelfIso (.up ℤ) 0 V
private abbrev normalizedRoof : A.homology 0 ⟶ A.homology 0 :=
  (isoOfQuasiIsoAt (A.ιTruncLE 0) 0).inv ≫
    homologyMap (CochainComplex.homologyZeroRoofHom A) 0 ≫
      (singleObjHomologySelfIso (.up ℤ) 0 (A.homology 0)).hom

example : h0Iso.hom.hom (normalizedRoof.hom (h0Iso.inv.hom e01)) = e01 := by
  have h := ConcreteCategory.congr_hom
    (CochainComplex.homologyZeroRoofHom_homology_identity A) (h0Iso.inv.hom e01)
  change normalizedRoof.hom (h0Iso.inv.hom e01) = h0Iso.inv.hom e01 at h
  exact (congrArg h0Iso.hom.hom h).trans
    (ConcreteCategory.congr_hom h0Iso.inv_hom_id e01)

end MathlibExtTest.NoncommutativeFilteredCochain
