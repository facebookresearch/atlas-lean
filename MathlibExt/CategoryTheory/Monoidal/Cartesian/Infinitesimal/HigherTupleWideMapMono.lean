/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiberFactorMap

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiberFactorMap
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Monicity of fixed-base maps on wide higher-tuple pullbacks

A collision in a factor can be converted to a collision over the zero tuple:
a nonzero nilpotent coordinate difference in the joint kernel has a nonzero
square-zero power. One coordinate then suffices to build a native word tuple.
-/

public noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

open Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj MonObj AddMonObj

universe u v w

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {P Q A : CommRingObjCat C} {R S : I → CommRingObjCat C}
  {f : ∀ i, R i ⟶ A} {g : ∀ i, S i ⟶ A}
  {b : P ⟶ A} {p : ∀ i, P ⟶ R i} {b' : Q ⟶ A} {p' : ∀ i, Q ⟶ S i}
  (hw : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  {hw' : ∀ i, (p' i).hom ≫ (g i).hom = b'.hom}
  (h' : IsLimit (WidePullbackCone.mk b'.hom (fun i ↦ (p' i).hom) hw'))
  (q : ∀ i, R i ⟶ S i) (over : ∀ i, q i ≫ g i = f i)

variable (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (S i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S i).X)]
  [∀ i, HasTupleEqualizer[(S i).X,k,n]]
  [HasProduct (fun _ : Fin n ↦ P.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)]
  [HasTupleEqualizer[Q.X,k,n]]

local notation "L[" X "]" => higherInfinitesimalsTuple X k n

private theorem squareWitness {U V W : Type*} [Ring U] [Ring V] [Ring W]
    (f : U →+* V) (g : U →+* W) (a : U) (ha : IsNilpotent a)
    (hne : a ≠ 0) (hf : f a = 0) (hg : g a = 0) :
    ∃ b, b ≠ 0 ∧ b ^ 2 = 0 ∧ f b = 0 ∧ g b = 0 := by
  obtain ⟨s, hs⟩ := ha
  have force (h : ∀ b, b ^ 2 = 0 → f b = 0 → g b = 0 → b = 0) : a = 0 := by
    have aux (l : ℕ) : a ^ l = 0 → a = 0 := by
      induction l with
      | zero =>
        intro h₁
        have h₀ : (1 : U) = 0 := by simpa only [pow_zero] using h₁
        exact (one_mul a).symm.trans (by rw [h₀, zero_mul])
      | succ l ih =>
        intro hl
        cases l with
        | zero => simpa only [zero_add, pow_one] using hl
        | succ l =>
          apply ih
          apply h
          · rw [sq, ← pow_add, show l + 1 + (l + 1) = (l + 1 + 1) + l by omega,
              pow_add, hl, zero_mul]
          · rw [map_pow, hf, zero_pow (Nat.succ_ne_zero _)]
          · rw [map_pow, hg, zero_pow (Nat.succ_ne_zero _)]
    exact aux s hs
  by_contra hn
  apply hne
  apply force
  intro b hb hfb hgb
  by_contra hnb
  exact hn ⟨b, hnb, hb, hfb, hgb⟩

include hw over in
/-- The native fixed-base carrier lift induces a monic higher-tuple map exactly
when each original factor tuple map is monic. No lifts of arbitrary base tuples
into the other factors are required. -/
theorem mono_widePullbackRingTupleMap_iff
    (h : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hw)) :
    ∃ (φ : P ⟶ Q) (hc : ∀ i, ((p i).hom ≫ (q i).hom) ≫ (g i).hom = b.hom),
      φ.hom = WidePullbackCone.IsLimit.lift h' b.hom (fun i ↦ (p i).hom ≫ (q i).hom) hc ∧
        (Mono (map k n φ) ↔ ∀ i, Mono (map k n (q i))) := by
  let φ := ringLift hw h' q over
  let limitP := widePullbackRingIsLimit k n f b p hw h
  let limitQ := widePullbackRingIsLimit k n g b' p' hw' h'
  have baseMap : map k n φ ≫ map k n b' = map k n b := tupleLift_base hw h' q over k n
  have factorMap (i : I) : map k n φ ≫ map k n (p' i) =
      map k n (p i) ≫ map k n (q i) := tupleLift_π hw h' q over k n i
  refine ⟨φ, compatible hw q over, rfl, ?_⟩
  constructor
  · intro hmono i
    refine ⟨fun {T} x y hxy ↦ ?_⟩
    classical
    apply hom_ext (R i).X k n
    intro c
    by_contra hne
    let a := x ≫ coord (R i).X k n c
    let b₀ := y ≫ coord (R i).X k n c
    let fT : (T ⟶ (R i).X) →+* (T ⟶ A.X) := ((yonedaCommRing.map (f i)).app (op T)).hom
    let qT : (T ⟶ (R i).X) →+* (T ⟶ (S i).X) := ((yonedaCommRing.map (q i)).app (op T)).hom
    have hk : qT a = qT b₀ := by
      change a ≫ (q i).hom = b₀ ≫ (q i).hom
      simpa only [a, b₀, Category.assoc, map_coord] using
        congrArg (fun u : T ⟶ L[(S i).X] ↦ u ≫ coord (S i).X k n c) hxy
    have hcomp : (q i).hom ≫ (g i).hom = (f i).hom :=
      congrArg (fun u : R i ⟶ A ↦ u.hom) (over i)
    have hf : fT a = fT b₀ := by
      change a ≫ (f i).hom = b₀ ≫ (f i).hom
      rw [← hcomp, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun u : T ⟶ (S i).X ↦ u ≫ (g i).hom) hk
    have ha : IsNilpotent a := ⟨k + 1, coord_pow (R i).X k n x c⟩
    have hb : IsNilpotent b₀ := ⟨k + 1, coord_pow (R i).X k n y c⟩
    have order : 2 ≤ k + 1 := by
      by_cases hz : k = 0
      · have ha' : a = 0 := by simpa only [hz, zero_add, pow_one] using coord_pow (R i).X k n x c
        have hb' : b₀ = 0 := by
          have e := coord_pow (R i).X k n y c
          simpa only [hz, zero_add, pow_one] using e
        exact (hne (ha'.trans hb'.symm)).elim
      · omega
    obtain ⟨d, hd, hd₂, hfd, hqd⟩ := squareWitness fT qT (a - b₀)
      ((Commute.all a b₀).isNilpotent_sub ha hb) (sub_ne_zero.mpr hne)
      (by rw [map_sub, hf, sub_self]) (by rw [map_sub, hk, sub_self])
    let zeroAt (E : CommRingObjCat C) [HasProduct (fun _ : Fin n ↦ E.X)]
        [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ E.X)] [HasTupleEqualizer[E.X,k,n]] :
        T ⟶ L[E.X] := lift E.X k n (fun _ ↦ 0) fun w ↦
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) rfl
    have zeroMap {E F : CommRingObjCat C} [HasProduct (fun _ : Fin n ↦ E.X)]
        [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ E.X)] [HasTupleEqualizer[E.X,k,n]]
        [HasProduct (fun _ : Fin n ↦ F.X)]
        [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ F.X)] [HasTupleEqualizer[F.X,k,n]]
        (u : E ⟶ F) : zeroAt E ≫ map k n u = zeroAt F := by
      apply hom_ext F.X k n
      intro j
      dsimp only [zeroAt]
      rw [Category.assoc, map_coord, ← Category.assoc, lift_coord, lift_coord]
      exact map_zero ((yonedaCommRing.map u).app (op T)).hom
    let entry (j : Fin n) : T ⟶ (R i).X := if j = c then d else 0
    have words (w : Fin (k + 1) → Fin n) : (∏ j, entry (w j)) = 0 := by
      by_cases h : ∀ j, w j = c
      · simp only [entry, h, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le order
        rw [hm, pow_add, hd₂, zero_mul]
      · push Not at h
        obtain ⟨j, hj⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [entry, ite_eq_right hj])
    let spike := lift (R i).X k n entry words
    have spikeBase : spike ≫ map k n (f i) = zeroAt A := by
      apply hom_ext A.X k n
      intro j
      dsimp only [spike, zeroAt]
      rw [Category.assoc, map_coord, ← Category.assoc, lift_coord, lift_coord]
      change fT (entry j) = 0
      by_cases hj : j = c
      · simpa only [entry, hj, ite_true] using hfd
      · simp only [entry, ite_eq_right hj, map_zero]
    have spikeTarget : spike ≫ map k n (q i) = zeroAt (S i) := by
      apply hom_ext (S i).X k n
      intro j
      dsimp only [spike, zeroAt]
      rw [Category.assoc, map_coord, ← Category.assoc, lift_coord, lift_coord]
      change qT (entry j) = 0
      by_cases hj : j = c
      · simpa only [entry, hj, ite_true] using hqd
      · simp only [entry, ite_eq_right hj, map_zero]
    let v := Function.update (fun j ↦ zeroAt (R j)) i spike
    have hv (j : I) : v j ≫ map k n (f j) = zeroAt A := by
      by_cases hj : j = i
      · subst j
        dsimp only [v]
        rw [Function.update_self, spikeBase]
      · dsimp only [v]
        rw [Function.update_of_ne hj, zeroMap]
    let l : T ⟶ L[P.X] := WidePullbackCone.IsLimit.lift limitP (zeroAt A) v hv
    let l₀ : T ⟶ L[P.X] := WidePullbackCone.IsLimit.lift limitP (zeroAt A) (fun j ↦ zeroAt (R j))
      (fun j ↦ zeroMap (f j))
    have lb : l ≫ map k n b = zeroAt A := WidePullbackCone.IsLimit.lift_base limitP _ _ _
    have l₀b : l₀ ≫ map k n b = zeroAt A := WidePullbackCone.IsLimit.lift_base limitP _ _ _
    have lp (j : I) : l ≫ map k n (p j) = v j :=
      WidePullbackCone.IsLimit.lift_π limitP _ _ _ j
    have l₀p (j : I) : l₀ ≫ map k n (p j) = zeroAt (R j) :=
      WidePullbackCone.IsLimit.lift_π limitP _ _ _ j
    have collision : l ≫ map k n φ = l₀ ≫ map k n φ := by
      apply WidePullbackCone.IsLimit.hom_ext limitQ
      · change (l ≫ map k n φ) ≫ map k n b' = (l₀ ≫ map k n φ) ≫ map k n b'
        rw [Category.assoc, Category.assoc, baseMap, lb, l₀b]
      · intro j
        change (l ≫ map k n φ) ≫ map k n (p' j) = (l₀ ≫ map k n φ) ≫ map k n (p' j)
        rw [Category.assoc, Category.assoc, factorMap, ← Category.assoc l, ← Category.assoc l₀,
          lp, l₀p]
        dsimp only [v]
        by_cases hj : j = i
        · subst j
          rw [Function.update_self, spikeTarget, zeroMap]
        · rw [Function.update_of_ne hj]
    have e := congrArg (fun u : T ⟶ L[P.X] ↦ (u ≫ map k n (p i)) ≫ coord (R i).X k n c)
      (hmono.right_cancellation l l₀ collision)
    change (l ≫ map k n (p i)) ≫ coord (R i).X k n c =
      (l₀ ≫ map k n (p i)) ≫ coord (R i).X k n c at e
    rw [lp, l₀p] at e
    dsimp only [v] at e
    rw [Function.update_self] at e
    dsimp only [spike, zeroAt] at e
    rw [lift_coord, lift_coord] at e
    exact hd (by simpa only [entry, ite_true] using e)
  · intro m
    refine ⟨fun {T} x y e ↦ ?_⟩
    apply WidePullbackCone.IsLimit.hom_ext limitP
    · change x ≫ map k n b = y ≫ map k n b
      simpa only [Category.assoc, baseMap] using congrArg (· ≫ map k n b') e
    · intro i
      change x ≫ map k n (p i) = y ≫ map k n (p i)
      apply (m i).right_cancellation
      simpa only [Category.assoc, factorMap] using congrArg (· ≫ map k n (p' i)) e

end CategoryTheory.higherInfinitesimalsTuple
