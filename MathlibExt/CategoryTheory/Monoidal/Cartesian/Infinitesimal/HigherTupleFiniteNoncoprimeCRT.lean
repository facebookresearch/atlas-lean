/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleNoncoprimeCRT
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleNoncoprimeCRT
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Finite noncoprime Chinese remaindering for higher tuples

A tuple over the least common multiple restricts to a family whose two
restrictions modulo each pairwise gcd agree. Coordinatewise remaindering
reconstructs the tuple: all word equations can be checked after restriction.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

private theorem gcd_finsetLcm {I : Type*} (M : I → ℕ) (s : Finset I) (m : ℕ)
    (hM : ∀ i, M i ≠ 0) (hm : m ≠ 0) :
    Nat.gcd (s.lcm M) m = s.lcm (fun i ↦ Nat.gcd (M i) m) := by
  have hL : s.lcm M ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ ↦ hM i
  have hg (a : ℕ) : Nat.gcd a m ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hm)).ne'
  apply Nat.eq_of_factorization_eq (hg _) (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ hg (M i))
  intro p
  rw [Nat.factorization_gcd hL hm, Finsupp.inf_apply,
    Finset.factorization_lcm (fun i _ ↦ hM i), Finset.sup_inf_distrib_right,
    Finset.factorization_lcm (fun i _ ↦ hg (M i))]
  apply Finset.sup_congr rfl
  intro i _
  rw [Nat.factorization_gcd (hM i) hm, Finsupp.inf_apply]

private theorem modEq_finsetLcm {I : Type*} (M : I → ℕ) (s : Finset I) {a b : ℕ}
    (h : ∀ i ∈ s, a ≡ b [MOD M i]) : a ≡ b [MOD s.lcm M] := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.lcm_empty] using (Nat.modEq_one : a ≡ b [MOD 1])
  | insert i s hi ih =>
    rw [Finset.lcm_insert, lcm_eq_nat_lcm]
    exact Nat.mod_lcm (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem finite_remainder {I : Type*} (M x : I → ℕ) (hM : ∀ i, M i ≠ 0)
    (h : ∀ i j, x i ≡ x j [MOD Nat.gcd (M i) (M j)]) (s : Finset I) :
    ∃ a : ℕ, ∀ i ∈ s, a ≡ x i [MOD M i] := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | insert i s hi ih =>
    obtain ⟨a, ha⟩ := ih
    have hcompat : a ≡ x i [MOD Nat.gcd (s.lcm M) (M i)] := by
      rw [gcd_finsetLcm M s (M i) hM (hM i)]
      exact modEq_finsetLcm _ s fun j hj ↦
        ((ha j hj).of_dvd (Nat.gcd_dvd_left _ _)).trans (h j i)
    let c := Nat.chineseRemainder' hcompat
    refine ⟨c.val, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact c.property.2
    · exact (c.property.1.of_dvd (Finset.dvd_lcm hj)).trans (ha j hj)

variable {I : Type} [Fintype I] (M : I → ℕ)

local notation "LCM[" M "]" => (Finset.univ.lcm M : ℕ)
local notation "G[" M "," i "," j "]" => Nat.gcd (M i) (M j)
local notation "p[" M "," i "]" =>
  ZMod.castHom (Finset.dvd_lcm (f := M) (Finset.mem_univ i)) (ZMod (M i))
local notation "g₁[" M "," i "," j "]" =>
  ZMod.castHom (Nat.gcd_dvd_left (M i) (M j)) (ZMod G[M,i,j])
local notation "g₂[" M "," i "," j "]" =>
  ZMod.castHom (Nat.gcd_dvd_right (M i) (M j)) (ZMod G[M,i,j])

private theorem exists_residue (hM : ∀ i, M i ≠ 0) (x : ∀ i, ZMod (M i))
    (h : ∀ i j, g₁[M,i,j] (x i) = g₂[M,i,j] (x j)) :
    ∃ z : ZMod LCM[M], ∀ i, p[M,i] z = x i := by
  have : ∀ i, NeZero (M i) := fun i ↦ ⟨hM i⟩
  obtain ⟨a, ha⟩ := finite_remainder M (fun i ↦ (x i).val) hM
    (fun i j ↦ val_modEq (M i) (M j) (x i) (x j) (h i j)) Finset.univ
  refine ⟨a, fun i ↦ ?_⟩
  rw [map_natCast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha i (Finset.mem_univ i))).trans
    (ZMod.natCast_zmod_val (x i))

private theorem finite_residue_ext (hM : ∀ i, M i ≠ 0) {x y : ZMod LCM[M]}
    (h : ∀ i, p[M,i] x = p[M,i] y) : x = y := by
  have : NeZero LCM[M] := ⟨Finset.lcm_ne_zero_iff.mpr fun i _ ↦ hM i⟩
  have hmod : x.val ≡ y.val [MOD LCM[M]] := modEq_finsetLcm M Finset.univ fun i _ ↦ by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [← map_natCast (p[M,i]), ← map_natCast (p[M,i]),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact h i
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_natCast_iff x.val y.val LCM[M]).mpr hmod

variable (k r : ℕ) {T : Type}
  [CommRingObj (C := Type) (ZMod LCM[M])]
  [∀ i, CommRingObj (C := Type) (ZMod (M i))]
  [∀ i j, CommRingObj (C := Type) (ZMod G[M,i,j])]
  [∀ i, IsRingHom (↾(p[M,i]) : ZMod LCM[M] ⟶ ZMod (M i))]
  [∀ i j, IsRingHom (↾(g₁[M,i,j]) : ZMod (M i) ⟶ ZMod G[M,i,j])]
  [∀ i j, IsRingHom (↾(g₂[M,i,j]) : ZMod (M j) ⟶ ZMod G[M,i,j])]

local notation "D[" n "]" => higherInfinitesimalsTuple (ZMod n) k r
local notation "rc[" X "," Y "," f "]" =>
  (CommRingObjCat.Hom.mk (↾f) : CommRingObjCat.mk (ZMod X) ⟶ CommRingObjCat.mk (ZMod Y))
local notation "res[" i "]" => rc[LCM[M],M i,p[M,i]]
local notation "left[" i "," j "]" => rc[M i,G[M,i,j],g₁[M,i,j]]
local notation "right[" i "," j "]" => rc[M j,G[M,i,j],g₂[M,i,j]]

/-- The family of native higher tuples agreeing under their reductions to each pairwise gcd. -/
abbrev FiniteCRTTupleFamily (T : Type) :=
  {x : ∀ i, T ⟶ D[M i] // ∀ i j, x i ≫ map k r left[i,j] = x j ≫ map k r right[i,j]}

/-- Native higher tuples modulo the finite least common multiple are precisely the
compatible families, with the forward map given by the actual divisor reductions. -/
def finiteNoncoprimeCRTTupleEquiv (hM : ∀ i, M i ≠ 0) :
    (T ⟶ D[LCM[M]]) ≃ FiniteCRTTupleFamily M k r T := by
  let forward (z : T ⟶ D[LCM[M]]) : FiniteCRTTupleFamily M k r T :=
    ⟨fun i ↦ z ≫ map k r res[i], by
      intro i j
      have hc : res[i] ≫ left[i,j] = res[j] ≫ right[i,j] :=
        CommRingObjCat.hom_ext (congrArg
          (fun m : ZMod LCM[M] →+* ZMod G[M,i,j] ↦ (↾m : ZMod LCM[M] ⟶ ZMod G[M,i,j]))
          (RingHom.ext_zmod (g₁[M,i,j].comp p[M,i]) (g₂[M,i,j].comp p[M,j])))
      rw [Category.assoc, Category.assoc, ← map_comp, ← map_comp, hc]⟩
  have compat (x : FiniteCRTTupleFamily M k r T) (c : Fin r) (t : T) (i j : I) :
      g₁[M,i,j] (((x.val i) ≫ coord (ZMod (M i)) k r c) t) =
        g₂[M,i,j] (((x.val j) ≫ coord (ZMod (M j)) k r c) t) := by
    have h := congrArg (fun z : T ⟶ D[G[M,i,j]] ↦ z ≫ coord (ZMod G[M,i,j]) k r c)
      (x.property i j)
    rw [Category.assoc, Category.assoc, map_coord, map_coord] at h
    exact ConcreteCategory.congr_hom h t
  let a (x : FiniteCRTTupleFamily M k r T) (c : Fin r) : T ⟶ ZMod LCM[M] :=
    ↾fun t ↦ (exists_residue M hM (fun i ↦ (x.val i ≫ coord (ZMod (M i)) k r c) t)
      (compat x c t)).choose
  have read (x : FiniteCRTTupleFamily M k r T) (c : Fin r) (i : I) :
      a x c ≫ (res[i]).hom = x.val i ≫ coord (ZMod (M i)) k r c :=
    ConcreteCategory.ext_apply fun t ↦
      (exists_residue M hM (fun i ↦ (x.val i ≫ coord (ZMod (M i)) k r c) t)
        (compat x c t)).choose_spec i
  have words (x : FiniteCRTTupleFamily M k r T) (w : Fin (k + 1) → Fin r) :
      (∏ j, a x (w j)) = 0 := by
    apply ConcreteCategory.ext_apply
    intro t
    apply finite_residue_ext M hM
    intro i
    let f : (T ⟶ ZMod LCM[M]) →+* (T ⟶ ZMod (M i)) :=
      ((yonedaCommRing.map (res[i])).app (op T)).hom
    have h : f (∏ j, a x (w j)) = f 0 := by
      rw [map_prod, map_zero]
      have eq (j : Fin (k + 1)) : f (a x (w j)) = x.val i ≫ coord (ZMod (M i)) k r (w j) :=
        read x (w j) i
      simpa only [eq] using prod_coord (ZMod (M i)) k r (x.val i) w
    exact ConcreteCategory.congr_hom h t
  let backward (x : FiniteCRTTupleFamily M k r T) : T ⟶ D[LCM[M]] :=
    lift (ZMod LCM[M]) k r (a x) (words x)
  have back_proj (x : FiniteCRTTupleFamily M k r T) (i : I) :
      backward x ≫ map k r res[i] = x.val i := by
    apply hom_ext (ZMod (M i)) k r
    intro c
    change (lift (ZMod LCM[M]) k r (a x) (words x) ≫ map k r res[i]) ≫
      coord (ZMod (M i)) k r c = _
    rw [Category.assoc, map_coord, ← Category.assoc, lift_coord]
    exact read x c i
  refine ⟨forward, backward, ?_, ?_⟩
  · intro z
    apply hom_ext (ZMod LCM[M]) k r
    intro c
    apply ConcreteCategory.ext_apply
    intro t
    apply finite_residue_ext M hM
    intro i
    have h := congrArg (fun w : T ⟶ D[M i] ↦ w ≫ coord (ZMod (M i)) k r c)
      (back_proj (forward z) i)
    change (backward (forward z) ≫ map k r res[i]) ≫ coord (ZMod (M i)) k r c =
      (z ≫ map k r res[i]) ≫ coord (ZMod (M i)) k r c at h
    rw [Category.assoc, Category.assoc, map_coord] at h
    exact ConcreteCategory.congr_hom h t
  · intro x
    apply Subtype.ext
    funext i
    exact back_proj x i

end CategoryTheory.higherInfinitesimalsTuple
