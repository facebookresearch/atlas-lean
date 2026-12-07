/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFactorMaps
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Joint injectivity of selected higher tuple factor maps

A selected product map is injective exactly when the maps out of each source
factor jointly separate its native tuple points. Omitted factors must be
subsingletons: all the other factors can be held at their zero tuple.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {I J : Type} {P Q : CommRingObjCat Type}
  {R : I → CommRingObjCat Type} {S : J → CommRingObjCat Type}

local notation "D[" R "," k "," n "]" => higherInfinitesimalsTuple (CommRingObjCat.X R) k n

private noncomputable def zeroPoint (A : CommRingObjCat Type) (k n : ℕ) : D[A,k,n] :=
  lift A.X k n (fun _ ↦ (0 : PUnit ⟶ A.X))
    (fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) rfl) PUnit.unit

/-- The actual carrier-level selected factor map on higher tuples in `Type` is injective
if and only if, for each source label, all selected occurrences of that label jointly
separate the points of its native tuple locus. -/
theorem injective_indexedSelectedFactorMap_iff (choose : J → I)
    (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j)
    (hp : IsLimit (Fan.mk P.X (fun i ↦ (p i).hom)))
    (hq : IsLimit (Fan.mk Q.X (fun j ↦ (q j).hom))) (r : ∀ j, R (choose j) ⟶ S j)
    (k n : ℕ) :
    Function.Injective (map k n (indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq)) ↔
      ∀ i (x y : D[R i,k,n]),
        (∀ j (h : choose j = i),
          map k n (r j) (cast (congrArg (fun l ↦ D[R l,k,n]) h.symm) x) =
            map k n (r j) (cast (congrArg (fun l ↦ D[R l,k,n]) h.symm) y)) → x = y := by
  classical
  let f := map k n (indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq)
  let es := indexedProductRingIso k n p hp ≪≫ Types.productIso (fun i ↦ D[R i,k,n])
  let et := indexedProductRingIso k n q hq ≪≫ Types.productIso (fun j ↦ D[S j,k,n])
  have hread (z : D[P,k,n]) (j : J) : et.hom (f z) j = map k n (r j) (es.hom z (choose j)) := by
    have h : f ≫ et.hom ≫ (↾fun a ↦ a j) =
        es.hom ≫ (↾fun a ↦ a (choose j)) ≫ map k n (r j) := by
      change f ≫ (indexedProductRingIso k n q hq).hom ≫
        (Types.productIso (fun l ↦ D[S l,k,n])).hom ≫ (↾fun a ↦ a j) =
        (indexedProductRingIso k n p hp).hom ≫
        (Types.productIso (fun l ↦ D[R l,k,n])).hom ≫ (↾fun a ↦ a (choose j)) ≫ map k n (r j)
      simp only [Types.productIso_hom_comp_eval, reassoc_of% Types.productIso_hom_comp_eval, f]
      rw [indexedProductRingIso_selectedFactorMap_assoc choose p q hq r k n hp, Pi.map'_comp_π]
    exact ConcreteCategory.congr_hom h z
  constructor
  · intro hinj i x y hxy
    let z : ∀ l, D[R l,k,n] := fun l ↦ zeroPoint (R l) k n
    let u := Function.update z i x
    let v := Function.update z i y
    have hsection (a : ∀ l, D[R l,k,n]) : es.hom (es.inv a) = a :=
      ConcreteCategory.congr_hom es.inv_hom_id a
    have hh : et.hom (f (es.inv u)) = et.hom (f (es.inv v)) := by
      funext j
      rw [hread, hread, hsection, hsection]
      by_cases hji : choose j = i
      · subst i
        simpa only [u, v, Function.update_self, cast_eq] using hxy j rfl
      · rw [show u (choose j) = z (choose j) from Function.update_of_ne hji _ _,
            show v (choose j) = z (choose j) from Function.update_of_ne hji _ _]
    have he := congrArg es.hom (hinj ((ConcreteCategory.bijective_of_isIso et.hom).1 hh))
    rw [hsection, hsection] at he
    simpa only [u, v, Function.update_self] using congrFun he i
  · intro h x y hxy
    apply (ConcreteCategory.bijective_of_isIso es.hom).1
    funext i
    apply h i
    intro j hj
    subst i
    exact (hread x j).symm.trans ((congrArg (fun z ↦ et.hom z j) hxy).trans (hread y j))

/-- An unselected source factor of an injective selected tuple map must be a subsingleton. -/
theorem subsingleton_of_unselected_indexedFactor (choose : J → I)
    (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j)
    (hp : IsLimit (Fan.mk P.X (fun i ↦ (p i).hom)))
    (hq : IsLimit (Fan.mk Q.X (fun j ↦ (q j).hom))) (r : ∀ j, R (choose j) ⟶ S j)
    (k n : ℕ) (i : I) (hi : ∀ j, choose j ≠ i)
    (h : Function.Injective (map k n (indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq))) :
    Subsingleton D[R i,k,n] :=
  ⟨fun x y ↦ (injective_indexedSelectedFactorMap_iff choose p q hp hq r k n).mp h i x y
    (fun j hj ↦ (hi j hj).elim)⟩

end CategoryTheory.higherInfinitesimalsTuple
