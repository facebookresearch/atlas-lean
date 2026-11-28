/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferArbitraryTransitivity
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferNorm
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Transfer through two index-two subgroup steps

For the product of two order-two groups, the kernel of the first projection is another
order-two group. Inside it, the kernel of the identity homomorphism is the trivial subgroup.
The two transversal cardinalities are proved to be two. With trivial integer coefficients,
the product-transversal raw cochain transfer sends one to four in every degree, including
zero and three, by the actual successive-transfer law. The subgroup-image coefficient
comparison fixes the nonzero integer three.
-/

open CategoryTheory groupCohomology
open scoped BigOperators
noncomputable section
set_option autoImplicit false

namespace SchreierIndexTwoTowerTests

private abbrev C := Multiplicative (ZMod 2)
private abbrev G := C × C
private abbrev projection : G →* C := MonoidHom.fst C C
private abbrev H := projection.ker
private instance : Fintype H := Fintype.ofFinite H
private abbrev K := (MonoidHom.id H).ker
private def T : H.RightTransversal := default
private def S : K.RightTransversal := default

private instance : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) (T.2.finite_right)
private instance : Fintype (S : Set H) :=
  @Fintype.ofFinite (S : Set H) (S.2.finite_right)

private def subgroupCoordinate : H ≃ C where
  toFun h := h.1.2
  invFun x := ⟨(1, x), rfl⟩
  left_inv h := by
    apply Subtype.ext
    exact Prod.ext h.2.symm rfl
  right_inv _ := rfl

private lemma T_card : Fintype.card (T : Set G) = 2 :=
  (Fintype.card_congr (rightTransversalEquivCodomain projection
    (fun x => ⟨(x, 1), rfl⟩) T)).trans (by decide)

private lemma S_card : Fintype.card (S : Set H) = 2 :=
  (Fintype.card_congr (rightTransversalEquivCodomain (MonoidHom.id H)
    (fun h => ⟨h, rfl⟩) S)).trans
      ((Fintype.card_congr subgroupCoordinate).trans (by decide))

private abbrev A : Rep ℤ G := Rep.trivial ℤ G ℤ
private abbrev J := K.map H.subtype

private lemma transfer_S (n : ℕ) (h : Fin n → H) :
    corestrictionCochain (Rep.res H.subtype A) S n (fun _ => (1 : ℤ)) h = 2 := by
  rw [corestrictionCochain_apply]
  change (∑ _ : (S : Set H), (1 : ℤ)) = 2
  rw [Finset.sum_const, Finset.card_univ, S_card]
  rfl

private lemma transfer_T (n : ℕ) (g : Fin n → G) :
    corestrictionCochain A T n (fun _ => (2 : ℤ)) g = 4 := by
  rw [corestrictionCochain_apply]
  change (∑ _ : (T : Set G), (2 : ℤ)) = 4
  rw [Finset.sum_const, Finset.card_univ, T_card]
  rfl

private lemma product_value (n : ℕ) (g : Fin n → G) :
    corestrictionCochain A (S.product T) n (fun _ : Fin n → J => (1 : ℤ)) g = 4 := by
  have h := congrFun
    (corestrictionCochain_product A S T n (fun _ : Fin n → J => (1 : ℤ))) g
  change corestrictionCochain A (S.product T) n (fun _ : Fin n → J => (1 : ℤ)) g =
    corestrictionCochain A T n
      (corestrictionCochain (Rep.res H.subtype A) S n (fun _ => (1 : ℤ))) g at h
  have hs : corestrictionCochain (Rep.res H.subtype A) S n (fun _ => (1 : ℤ)) =
      (fun _ => (2 : ℤ)) := funext (transfer_S n)
  rw [hs] at h
  exact h.trans (transfer_T n g)

example : Fintype.card (T : Set G) = 2 := T_card
example : Fintype.card (S : Set H) = 2 := S_card

example : (mapSubtypeResIso (H := H) (K := K) A).hom (3 : ℤ) = (3 : ℤ) :=
  mapSubtypeResIso_hom_apply A 3

example :
    corestrictionCochain A (S.product T) 0 (fun _ => (1 : ℤ)) (fun i => i.elim0) = 4 :=
  product_value 0 _

example : corestrictionCochain A (S.product T) 3 (fun _ => (1 : ℤ)) (fun _ => 1) = 4 :=
  product_value 3 _

example : corestrictionCochain A (S.product T) 3 (fun _ => (1 : ℤ)) ≠ 0 := by
  intro h
  have he := congrFun h (fun _ : Fin 3 => (1 : G))
  rw [product_value] at he
  exact (by norm_num : (4 : ℤ) ≠ 0) he

end SchreierIndexTwoTowerTests
