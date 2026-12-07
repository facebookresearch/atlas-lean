/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DualNumber
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-! Over the zero tuple, the native dual-number augmentation on a positive-order tuple locus
leaves one arbitrary epsilon coefficient per label. This fiber, rather than the entire tuple
locus, detects injectivity and surjectivity of a coefficient map when a label is available. -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

private def dualCoeffHom {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {R S : C} (f : R ⟶ S) : dualNumberObj R ⟶ dualNumberObj S :=
  dualNumberObj.mk (dualNumberObj.fstHom R ≫ f) (dualNumberObj.sndHom R ≫ f)

private theorem mk_comp_dualCoeffHom {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {R S X : C} (a b : X ⟶ R) (f : R ⟶ S) :
    dualNumberObj.mk a b ≫ dualCoeffHom f = dualNumberObj.mk (a ≫ f) (b ≫ f) := by
  simp only [dualCoeffHom, dualNumberObj.comp_mk, dualNumberObj.mk_fstHom_assoc,
    dualNumberObj.mk_sndHom_assoc]

/-- A coefficient morphism acts on both coordinates of the native dual-number ring object. -/
def dualCoefficientMap {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
    {R S : CommRingObjCat C} (f : R ⟶ S) :
    CommRingObjCat.mk (dualNumberObj R.X) ⟶ CommRingObjCat.mk (dualNumberObj S.X) where
  hom := by exact dualCoeffHom f.hom
  isRingHom := by
    refine IsRingHom.ofPointLaws _
      (fun X ↦ by
        rw [dualNumberObj.one_eq_mk, mk_comp_dualCoeffHom, MonObj.one_comp,
          AddMonObj.zero_comp, ← dualNumberObj.one_eq_mk])
      (fun x y ↦ by
        rw [← dualNumberObj.mk_fstHom_sndHom x, ← dualNumberObj.mk_fstHom_sndHom y,
          dualNumberObj.mk_mul_mk, mk_comp_dualCoeffHom, mk_comp_dualCoeffHom,
          mk_comp_dualCoeffHom, dualNumberObj.mk_mul_mk, MonObj.mul_comp, AddMonObj.add_comp,
          MonObj.mul_comp, MonObj.mul_comp])
      (fun x y ↦ by
        rw [← dualNumberObj.mk_fstHom_sndHom x, ← dualNumberObj.mk_fstHom_sndHom y,
          dualNumberObj.mk_add_mk, mk_comp_dualCoeffHom, mk_comp_dualCoeffHom,
          mk_comp_dualCoeffHom, dualNumberObj.mk_add_mk, AddMonObj.add_comp, AddMonObj.add_comp])

variable {R S : CommRingObjCat (Type u)}

private abbrev point {X : Type u} (x : X) : 𝟙_ (Type u) ⟶ X := ↾fun _ ↦ x

private theorem point_injective {X : Type u} : Function.Injective (@point X) :=
  fun _ _ h ↦ ConcreteCategory.congr_hom h PUnit.unit

private theorem point_ext {X : Type u} {f g : 𝟙_ (Type u) ⟶ X}
    (h : f PUnit.unit = g PUnit.unit) : f = g := by
  ext t
  change PUnit at t
  cases t
  exact h

private def aug (R : CommRingObjCat (Type u)) : CommRingObjCat.mk (dualNumberObj R.X) ⟶ R :=
  ⟨dualNumberObj.fstHom R.X⟩

private def zeroTuple (R : CommRingObjCat (Type u)) (k n : ℕ) :
    𝟙_ (Type u) ⟶ higherInfinitesimalsTuple R.X k n :=
  lift R.X k n (fun _ ↦ 0) fun a ↦ by rw [Fin.prod_univ_succ]; exact zero_mul _

private theorem zeroTuple_coord (R : CommRingObjCat (Type u)) (k n : ℕ) (i : Fin n) :
    zeroTuple R k n ≫ coord R.X k n i = 0 := lift_coord R.X k n _ _ i

/-- The fiber over the zero tuple of the original higher-tuple map induced by the
constant-coefficient projection of the native dual numbers. -/
def DualZeroFiber (R : CommRingObjCat (Type u)) (k n : ℕ) : Type u := by
  exact {x : higherInfinitesimalsTuple (dualNumberObj R.X) k n //
    map k n (aug R) x = zeroTuple R k n PUnit.unit}

private theorem mem_fiber_iff {k n : ℕ} (x : higherInfinitesimalsTuple (dualNumberObj R.X) k n) :
    map k n (aug R) x = zeroTuple R k n PUnit.unit ↔
      ∀ i, point x ≫ coord (dualNumberObj R.X) k n i ≫ dualNumberObj.fstHom R.X = 0 := by
  have h (i : Fin n) :
      (point x ≫ map k n (aug R)) ≫ coord R.X k n i =
        point x ≫ coord (dualNumberObj R.X) k n i ≫ dualNumberObj.fstHom R.X := by
    rw [Category.assoc, map_coord]
    rfl
  constructor
  · intro eq i
    have e : point x ≫ map k n (aug R) = zeroTuple R k n := point_ext eq
    rw [← h, e, zeroTuple_coord]
  · intro eq
    have e : point x ≫ map k n (aug R) = zeroTuple R k n := hom_ext R.X k n fun i ↦ by
      rw [h, eq i, zeroTuple_coord]
    exact ConcreteCategory.congr_hom e PUnit.unit

private def epsTuple (k n : ℕ) (v : Fin n → R.X) :
    𝟙_ (Type u) ⟶ higherInfinitesimalsTuple (dualNumberObj R.X) (k + 1) n :=
  lift (dualNumberObj R.X) (k + 1) n (fun i ↦ dualNumberObj.mk 0 (point (v i))) fun a ↦ by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc, dualNumberObj.mk_mul_mk]
    simp only [mul_zero, zero_mul, add_zero, ← dualNumberObj.zero_eq_mk]

private theorem eps_coord (k n : ℕ) (v : Fin n → R.X) (i : Fin n) :
    epsTuple k n v ≫ coord (dualNumberObj R.X) (k + 1) n i = dualNumberObj.mk 0 (point (v i)) :=
  lift_coord (dualNumberObj R.X) (k + 1) n _ _ i

/-- At positive order, the original augmentation fiber above zero is equivalent to arbitrary
coefficient tuples. The inverse lifts the entries `0 + ε bᵢ` into the native tuple equalizer. -/
def dualZeroFiberEquiv (R : CommRingObjCat (Type u)) (k n : ℕ) :
    DualZeroFiber R (k + 1) n ≃ (Fin n → R.X) where
  toFun x i := by
    exact (point x.1 ≫ coord (dualNumberObj R.X) (k + 1) n i ≫
      dualNumberObj.sndHom R.X) PUnit.unit
  invFun v := by
    refine ⟨epsTuple k n v PUnit.unit, (mem_fiber_iff _).2 fun i ↦ ?_⟩
    have h : point (epsTuple k n v PUnit.unit) = epsTuple k n v := point_ext rfl
    rw [h, ← Category.assoc, eps_coord, dualNumberObj.mk_fstHom]
  left_inv x := by
    apply Subtype.ext
    apply point_injective
    rw [show point (epsTuple k n _ PUnit.unit) = epsTuple k n _ from point_ext rfl]
    apply hom_ext (dualNumberObj R.X) (k + 1) n
    intro i
    rw [eps_coord]
    apply dualNumberObj.hom_ext
    · rw [dualNumberObj.mk_fstHom, Category.assoc, (mem_fiber_iff x.1).1 x.2 i]
    · rw [dualNumberObj.mk_sndHom]
      exact point_ext rfl
  right_inv v := by
    funext i
    have h : point (epsTuple k n v PUnit.unit) = epsTuple k n v := point_ext rfl
    change (point (epsTuple k n v PUnit.unit) ≫ coord _ _ _ i ≫
      dualNumberObj.sndHom R.X) PUnit.unit = v i
    rw [h, ← Category.assoc, eps_coord, dualNumberObj.mk_sndHom]
    rfl

private theorem dual_map_fst (f : R ⟶ S) :
    (dualCoefficientMap f).hom ≫ dualNumberObj.fstHom S.X = dualNumberObj.fstHom R.X ≫ f.hom :=
  dualNumberObj.mk_fstHom _ _

private theorem dual_map_snd (f : R ⟶ S) :
    (dualCoefficientMap f).hom ≫ dualNumberObj.sndHom S.X = dualNumberObj.sndHom R.X ≫ f.hom :=
  dualNumberObj.mk_sndHom _ _

/-- The original tuple map for the dual-number coefficient map restricts to the fibers
of the two augmentations over their respective zero tuples. -/
def dualZeroFiberMap (k n : ℕ) (f : R ⟶ S) : DualZeroFiber R k n → DualZeroFiber S k n := by
  intro x
  change {x : higherInfinitesimalsTuple (dualNumberObj R.X) k n //
    map k n (aug R) x = zeroTuple R k n PUnit.unit} at x
  refine ⟨map k n (dualCoefficientMap f) x.1, (mem_fiber_iff _).2 fun i ↦ ?_⟩
  have hz := (mem_fiber_iff x.1).1 x.2 i
  have h : point (map k n (dualCoefficientMap f) x.1) =
      point x.1 ≫ map k n (dualCoefficientMap f) := point_ext rfl
  rw [h, Category.assoc, map_coord_assoc, dual_map_fst, ← Category.assoc
    (coord (dualNumberObj R.X) k n i), ← Category.assoc, hz, AddMonObj.zero_comp]

/-- On epsilon coefficients the restricted native map is literally coordinatewise application
of the original coefficient morphism. -/
theorem dualZeroFiberEquiv_map (k n : ℕ) (f : R ⟶ S) (x : DualZeroFiber R (k + 1) n)
    (i : Fin n) :
    dualZeroFiberEquiv S k n (dualZeroFiberMap (k + 1) n f x) i =
      f.hom (dualZeroFiberEquiv R k n x i) := by
  unfold dualZeroFiberEquiv dualZeroFiberMap
  change {x : higherInfinitesimalsTuple (dualNumberObj R.X) (k + 1) n //
    map (k + 1) n (aug R) x = zeroTuple R (k + 1) n PUnit.unit} at x
  change (point (map (k + 1) n (dualCoefficientMap f) x.1) ≫
    coord (dualNumberObj S.X) (k + 1) n i ≫ dualNumberObj.sndHom S.X) PUnit.unit = _
  have h : point (map (k + 1) n (dualCoefficientMap f) x.1) =
      point x.1 ≫ map (k + 1) n (dualCoefficientMap f) := point_ext rfl
  rw [h, Category.assoc, map_coord_assoc, dual_map_snd]
  rfl

/-- At positive order and inhabited arity, the restricted map is injective exactly when
the original coefficient morphism is injective. -/
theorem dualZeroFiberMap_injective_iff (k n : ℕ) [Nonempty (Fin n)] (f : R ⟶ S) :
    Function.Injective (dualZeroFiberMap (k + 1) n f) ↔ Function.Injective f.hom := by
  let eR := dualZeroFiberEquiv R k n
  let eS := dualZeroFiberEquiv S k n
  constructor
  · intro h a b hab
    let x := eR.symm (fun _ ↦ a)
    let y := eR.symm (fun _ ↦ b)
    have eq : dualZeroFiberMap (k + 1) n f x = dualZeroFiberMap (k + 1) n f y := by
      apply eS.injective
      funext i
      simp only [eS, dualZeroFiberEquiv_map, x, y, eR, Equiv.apply_symm_apply, hab]
    let ⟨i⟩ := ‹Nonempty (Fin n)›
    have h' := congrFun (congrArg eR (h eq)) i
    simpa only [x, y, Equiv.apply_symm_apply] using h'
  · intro h x y eq
    apply eR.injective
    funext i
    apply h
    have h' := congrFun (congrArg eS eq) i
    simpa only [eS, dualZeroFiberEquiv_map] using h'

/-- At positive order and inhabited arity, the restricted map is surjective exactly when
the original coefficient morphism is surjective. -/
theorem dualZeroFiberMap_surjective_iff (k n : ℕ) [Nonempty (Fin n)] (f : R ⟶ S) :
    Function.Surjective (dualZeroFiberMap (k + 1) n f) ↔ Function.Surjective f.hom := by
  classical
  let eR := dualZeroFiberEquiv R k n
  let eS := dualZeroFiberEquiv S k n
  constructor
  · intro h b
    obtain ⟨x, hx⟩ := h (eS.symm (fun _ ↦ b))
    let ⟨i⟩ := ‹Nonempty (Fin n)›
    refine ⟨eR x i, ?_⟩
    have h' := congrFun (congrArg eS hx) i
    simpa only [eS, dualZeroFiberEquiv_map, Equiv.apply_symm_apply] using h'
  · intro h y
    let v (i : Fin n) := Classical.choose (h (eS y i))
    refine ⟨eR.symm v, eS.injective ?_⟩
    funext i
    simpa only [eS, dualZeroFiberEquiv_map, eR, Equiv.apply_symm_apply] using
      (Classical.choose_spec (h (eS y i)))

end CategoryTheory.higherInfinitesimalsTuple
