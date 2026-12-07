/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordReflection
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DualNumber
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Multiplicity criterion for the dual augmentation at intermediate arity

A word's first-order coefficient at a label is its occurrence count times the
product obtained by removing one occurrence. Repeated labels can therefore cancel
in the coefficient ring even when that shorter product is nonzero.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

private theorem fst_finset_prod {S J : Type*} [CommRing S] (s : Finset J)
    (x : J → DualNumber S) :
    TrivSqZeroExt.fst (∏ i ∈ s, x i) = ∏ i ∈ s, TrivSqZeroExt.fst (x i) :=
  map_prod (TrivSqZeroExt.fstHom S S S) _ _

private theorem snd_finset_prod {S J : Type*} [CommRing S] [DecidableEq J] (s : Finset J)
    (x : J → DualNumber S) :
    TrivSqZeroExt.snd (∏ i ∈ s, x i) =
      ∑ i ∈ s, TrivSqZeroExt.snd (x i) * ∏ j ∈ s.erase i, TrivSqZeroExt.fst (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, DualNumber.snd_mul, ih, fst_finset_prod, Finset.mul_sum,
      Finset.sum_insert hi, Finset.erase_insert hi, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h ↦ hi (Finset.mem_of_mem_erase h))]
    ac_rfl

local notation "occ[" w "," i "]" => Finset.card (Finset.filter (fun j ↦ w j = i) Finset.univ)

private abbrev coefficient {S J K : Type*} [CommRing S] [Fintype J] [Fintype K]
    [DecidableEq K] (a : K → S) (w : J → K) (i : K) : S :=
  (occ[w,i] : S) * a i ^ (occ[w,i] - 1) * ∏ l ∈ Finset.univ.erase i, a l ^ occ[w,l]

private theorem word_snd {S J K : Type*} [CommRing S] [Fintype J] [Fintype K]
    [DecidableEq K] (a b : K → S) (w : J → K) :
    TrivSqZeroExt.snd (∏ j, (⟨a (w j), b (w j)⟩ : DualNumber S)) =
      ∑ i, b i * coefficient a w i := by
  let x (i : K) : DualNumber S := ⟨a i, b i⟩
  have pack : (∏ i, x i ^ occ[w,i]) = ∏ j, x (w j) := by
    simpa only [Finset.prod_const] using Finset.prod_fiberwise' Finset.univ w x
  change (∏ j, x (w j)).snd = _
  rw [← pack, snd_finset_prod]
  apply Finset.sum_congr rfl
  intro i _
  have hs (i : K) (m : ℕ) : TrivSqZeroExt.snd (x i ^ m) =
      (m : S) * (a i ^ (m - 1) * b i) := by
    rw [TrivSqZeroExt.snd_pow]
    change m • (a i ^ m.pred * b i) = _
    rw [nsmul_eq_mul, Nat.pred_eq_sub_one]
  have hf (i : K) (m : ℕ) : TrivSqZeroExt.fst (x i ^ m) = a i ^ m :=
    TrivSqZeroExt.fst_pow (x i) m
  simp only [coefficient, hs, hf]
  ac_rfl

local notation "aug[" R "]" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom (CommRingObjCat.X R)) :
    CommRingObjCat.mk (dualNumberObj (CommRingObjCat.X R)) ⟶ R)
local notation "inc[" A "," k "," n "]" =>
  (polynomialLocus.ι A (Int.castRingHom (𝟙_ _ ⟶ A)) (higherInfinitesimalEquations k n) :
    higherInfinitesimalsTuple A k n ⟶ ∏ᶜ fun _ : Fin n ↦ A)

/-- At intermediate arity `2 ≤ n ≤ k`, the native dual-augmentation square in `Type` is
cartesian exactly when every scalar tuple satisfying the words of length `k + 1` has
zero coefficient at each label of each word. For a label occurring `m` times this
coefficient is `m` times the product with its exponent lowered by one. The scalars
belong to the canonical ring of global elements, with no condition on characteristic. -/
theorem isPullback_dualAugmentation_iff_word_multiplicities (R : CommRingObjCat (Type u))
    (k n : ℕ) (_hmin : 2 ≤ n) (_hmax : n ≤ k) :
    IsPullback (map k n (aug[R])) (inc[dualNumberObj R.X,k,n]) (inc[R.X,k,n])
      (Limits.Pi.map fun _ : Fin n ↦ dualNumberObj.fstHom R.X) ↔
      ∀ a : Fin n → (𝟙_ (Type u) ⟶ R.X),
        (∀ w : Fin (k + 1) → Fin n, (∏ j, a (w j)) = 0) →
        ∀ (w : Fin (k + 1) → Fin n) (i : Fin n),
          (occ[w,i] : 𝟙_ (Type u) ⟶ R.X) * a i ^ (occ[w,i] - 1) *
            (∏ l ∈ Finset.univ.erase i, a l ^ occ[w,l]) = 0 := by
  rw [isPullback_map_iff_reflects_words]
  constructor
  · intro reflect a ha w i
    let P := 𝟙_ (Type u)
    let b (l : Fin n) : P ⟶ R.X := if l = i then 1 else 0
    let x (l : Fin n) : P ⟶ dualNumberObj R.X := dualNumberObj.mk (a l) (b l)
    have hx (v : Fin (k + 1) → Fin n) : (∏ j, x (v j) ≫ (aug[R]).hom) = 0 := by
      have he (l : Fin n) : x l ≫ (aug[R]).hom = a l := dualNumberObj.mk_fstHom _ _
      simpa only [he] using ha v
    let E := dualNumberObj.homRingEquiv R.X P
    have h := congrArg E (reflect P x hx w)
    rw [map_prod, map_zero] at h
    have hpair (l : Fin n) : E (x l) = (⟨a l, b l⟩ : DualNumber (P ⟶ R.X)) :=
      dualNumberObj.homRingEquiv_mk _ _
    simp only [hpair] at h
    have hcoeff := congrArg TrivSqZeroExt.snd h
    rw [word_snd, TrivSqZeroExt.snd_zero, Finset.sum_eq_single i] at hcoeff
    · simpa only [b, ite_eq_left rfl, one_mul] using hcoeff
    · intro l _ hl
      simp only [b, ite_eq_right hl, zero_mul]
    · simp
  · intro vanish T x hx w
    apply ConcreteCategory.hom_ext
    intro t
    let P := 𝟙_ (Type u)
    let pt : P ⟶ T := ↾fun _ ↦ t
    let r : (T ⟶ R.X) →+* (P ⟶ R.X) := ((yonedaCommRingObj R.X).map pt.op).hom
    let d : (T ⟶ dualNumberObj R.X) →+* (P ⟶ dualNumberObj R.X) :=
      ((yonedaCommRingObj (dualNumberObj R.X)).map pt.op).hom
    let E := dualNumberObj.homRingEquiv R.X P
    let a (i : Fin n) := (E (d (x i))).fst
    let b (i : Fin n) := (E (d (x i))).snd
    have av (i : Fin n) : a i = r (x i ≫ (aug[R]).hom) :=
      Category.assoc pt (x i) (dualNumberObj.fstHom R.X)
    have ha (v : Fin (k + 1) → Fin n) : (∏ j, a (v j)) = 0 := by
      simp only [av, ← map_prod, hx v, map_zero]
    have hpair (i : Fin n) : E (d (x i)) = (⟨a i, b i⟩ : DualNumber (P ⟶ R.X)) :=
      TrivSqZeroExt.ext rfl rfl
    have hz : (∏ j, E (d (x (w j)))) = 0 := by
      apply TrivSqZeroExt.ext
      · rw [fst_finset_prod, TrivSqZeroExt.fst_zero]
        exact ha w
      · simp only [hpair, word_snd, TrivSqZeroExt.snd_zero]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [show coefficient a w i = 0 from vanish a ha w i, mul_zero]
    have ht : d (∏ j, x (w j)) = d 0 := by
      apply E.injective
      rw [map_prod, map_prod, map_zero, map_zero]
      exact hz
    exact ConcreteCategory.congr_hom ht PUnit.unit

end CategoryTheory.higherInfinitesimalsTuple
