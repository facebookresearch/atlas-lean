/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Noncoprime Chinese remaindering for higher tuples

The higher-tuple locus over the least common multiple of two positive moduli is the
pullback of their tuple loci over the greatest common divisor. The inverse recombines
each pair of compatible coordinates by the ordinary noncoprime Chinese remainder theorem.
-/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "L[" m "," n "]" => ZMod (Nat.lcm m n)
local notation "G[" m "," n "]" => ZMod (Nat.gcd m n)
local notation "p₀[" m "," n "]" => ZMod.castHom (Nat.dvd_lcm_left m n) (ZMod m)
local notation "p₁[" m "," n "]" => ZMod.castHom (Nat.dvd_lcm_right m n) (ZMod n)
local notation "q₀[" m "," n "]" => ZMod.castHom (Nat.gcd_dvd_left m n) G[m,n]
local notation "q₁[" m "," n "]" => ZMod.castHom (Nat.gcd_dvd_right m n) G[m,n]

variable (m n : ℕ) [NeZero m] [NeZero n]

private theorem val_modEq (x : ZMod m) (y : ZMod n) (h : q₀[m,n] x = q₁[m,n] y) :
    x.val ≡ y.val [MOD Nat.gcd m n] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← map_natCast (q₀[m,n]), ← map_natCast (q₁[m,n]),
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  exact h

/-- Reconstruct the residue modulo `lcm m n` from compatible residues modulo `m` and `n`. -/
def noncoprimeCRTRecombine (x : ZMod m) (y : ZMod n) (h : q₀[m,n] x = q₁[m,n] y) : L[m,n] :=
  (Nat.chineseRemainder' (val_modEq m n x y h)).val

private theorem recombine₀ (x : ZMod m) (y : ZMod n) (h : q₀[m,n] x = q₁[m,n] y) :
    p₀[m,n] (noncoprimeCRTRecombine m n x y h) = x := by
  unfold noncoprimeCRTRecombine
  rw [map_natCast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Nat.chineseRemainder' (val_modEq m n x y h)).property.1).trans (ZMod.natCast_zmod_val x)

private theorem recombine₁ (x : ZMod m) (y : ZMod n) (h : q₀[m,n] x = q₁[m,n] y) :
    p₁[m,n] (noncoprimeCRTRecombine m n x y h) = y := by
  unfold noncoprimeCRTRecombine
  rw [map_natCast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Nat.chineseRemainder' (val_modEq m n x y h)).property.2).trans (ZMod.natCast_zmod_val y)

omit [NeZero m] [NeZero n] in
private theorem residue_ext {a b : L[m,n]} (h₀ : p₀[m,n] a = p₀[m,n] b)
    (h₁ : p₁[m,n] a = p₁[m,n] b) : a = b := by
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective b
  rw [map_intCast, map_intCast] at h₀ h₁
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub u v _).mpr
  exact Int.coe_lcm_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub u v _).mp h₀)
    ((ZMod.intCast_eq_intCast_iff_dvd_sub u v _).mp h₁)

omit [NeZero m] [NeZero n] in
private theorem residue_comm : (q₀[m,n]).comp (p₀[m,n]) = (q₁[m,n]).comp (p₁[m,n]) :=
  RingHom.ext_zmod _ _

private abbrev boolFamily {α : Sort*} (a b : α) (i : Bool) : α := Bool.rec a b i

local notation "rc[" X "," Y "," f "]" =>
  (CommRingObjCat.Hom.mk (↾f) : CommRingObjCat.mk X ⟶ CommRingObjCat.mk Y)

variable [CommRingObj (C := Type) L[m,n]] [CommRingObj (C := Type) G[m,n]]
  [CommRingObj (C := Type) (ZMod m)] [CommRingObj (C := Type) (ZMod n)]
  [IsRingHom (↾(p₀[m,n]) : L[m,n] ⟶ ZMod m)]
  [IsRingHom (↾(p₁[m,n]) : L[m,n] ⟶ ZMod n)]
  [IsRingHom (↾(q₀[m,n]) : ZMod m ⟶ G[m,n])]
  [IsRingHom (↾(q₁[m,n]) : ZMod n ⟶ G[m,n])]

private abbrev rings (i : Bool) : CommRingObjCat Type :=
  boolFamily (CommRingObjCat.mk (ZMod m)) (CommRingObjCat.mk (ZMod n)) i

private abbrev toGcd (i : Bool) : rings m n i ⟶ CommRingObjCat.mk G[m,n] :=
  Bool.rec (motive := fun i ↦ rings m n i ⟶ CommRingObjCat.mk G[m,n])
    rc[ZMod m,G[m,n],q₀[m,n]] rc[ZMod n,G[m,n],q₁[m,n]] i

private abbrev fromLcm (i : Bool) : CommRingObjCat.mk L[m,n] ⟶ rings m n i :=
  Bool.rec (motive := fun i ↦ CommRingObjCat.mk L[m,n] ⟶ rings m n i)
    rc[L[m,n],ZMod m,p₀[m,n]] rc[L[m,n],ZMod n,p₁[m,n]] i

private abbrev ringBase := fromLcm m n false ≫ toGcd m n false

omit [NeZero m] [NeZero n] in
private theorem ringComm (i : Bool) :
    (fromLcm m n i).hom ≫ (toGcd m n i).hom = (ringBase m n).hom := by
  cases i
  · rfl
  · exact congrArg (fun a : L[m,n] →+* G[m,n] ↦ (↾a : L[m,n] ⟶ G[m,n]))
      (residue_comm m n).symm

private def carrierLimit : IsLimit (WidePullbackCone.mk (ringBase m n).hom
    (fun i ↦ (fromLcm m n i).hom) (ringComm m n)) := by
  let f := fun i ↦ (toGcd m n i).hom
  let leg (s : WidePullbackCone f) (t : s.pt) :
      q₀[m,n] (s.π false t) = q₁[m,n] (s.π true t) :=
    ConcreteCategory.congr_hom ((s.condition false).trans (s.condition true).symm) t
  let assemble (s : WidePullbackCone f) : s.pt ⟶ L[m,n] :=
    ↾fun t ↦ noncoprimeCRTRecombine m n (s.π false t) (s.π true t) (leg s t)
  have h₀ (s : WidePullbackCone f) : assemble s ≫ (fromLcm m n false).hom = s.π false :=
    ConcreteCategory.ext_apply fun t ↦ recombine₀ m n _ _ (leg s t)
  have h₁ (s : WidePullbackCone f) : assemble s ≫ (fromLcm m n true).hom = s.π true :=
    ConcreteCategory.ext_apply fun t ↦ recombine₁ m n _ _ (leg s t)
  refine WidePullbackCone.IsLimit.mk _ assemble ?_ ?_ ?_
  · intro s
    change assemble s ≫ (ringBase m n).hom = s.base
    rw [← ringComm m n false, ← Category.assoc, h₀]
    exact s.condition false
  · intro s i
    cases i
    · exact h₀ s
    · exact h₁ s
  · intro s a _ ha
    apply ConcreteCategory.ext_apply
    intro t
    apply residue_ext m n
    · exact ConcreteCategory.congr_hom ((ha false).trans (h₀ s).symm) t
    · exact ConcreteCategory.congr_hom ((ha true).trans (h₁ s).symm) t

variable (k r : ℕ)

local notation "D[" X "]" => higherInfinitesimalsTuple X k r
local notation "left[" m "," n "]" => map k r rc[ZMod m,G[m,n],q₀[m,n]]
local notation "right[" m "," n "]" => map k r rc[ZMod n,G[m,n],q₁[m,n]]
local notation "res₀[" m "," n "]" => map k r rc[L[m,n],ZMod m,p₀[m,n]]
local notation "res₁[" m "," n "]" => map k r rc[L[m,n],ZMod n,p₁[m,n]]

omit [NeZero m] [NeZero n] in
private theorem tupleComm : res₀[m,n] ≫ left[m,n] = res₁[m,n] ≫ right[m,n] := by
  rw [← map_comp, ← map_comp]
  exact congrArg (map k r) (CommRingObjCat.hom_ext (ringComm m n true).symm)

private def tupleLimit : IsLimit (PullbackCone.mk _ _ (tupleComm m n k r)) := by
  letI (i : Bool) : CommRingObj ((rings m n i).X) := (rings m n i).commRingObj
  let u := widePullbackRingIsLimit k r (toGcd m n) (ringBase m n) (fromLcm m n)
    (ringComm m n) (carrierLimit m n)
  let legs (s : PullbackCone left[m,n] right[m,n]) (i : Bool) : s.pt ⟶ D[(rings m n i).X] :=
    Bool.rec (motive := fun i ↦ s.pt ⟶ D[(rings m n i).X]) s.fst s.snd i
  let compat (s : PullbackCone left[m,n] right[m,n]) (i : Bool) :
      legs s i ≫ map k r (toGcd m n i) = s.fst ≫ left[m,n] := by
    cases i
    · rfl
    · exact s.condition.symm
  let assemble (s : PullbackCone left[m,n] right[m,n]) : s.pt ⟶ D[L[m,n]] :=
    WidePullbackCone.IsLimit.lift u (s.fst ≫ left[m,n]) (legs s) (compat s)
  have h₀ (s : PullbackCone left[m,n] right[m,n]) : assemble s ≫ res₀[m,n] = s.fst :=
    WidePullbackCone.IsLimit.lift_π u _ _ _ false
  have h₁ (s : PullbackCone left[m,n] right[m,n]) : assemble s ≫ res₁[m,n] = s.snd :=
    WidePullbackCone.IsLimit.lift_π u _ _ _ true
  refine PullbackCone.IsLimit.mk _ assemble h₀ h₁ ?_
  intro s a ha hb
  apply WidePullbackCone.IsLimit.hom_ext u
  · change a ≫ map k r (ringBase m n) = assemble s ≫ map k r (ringBase m n)
    rw [map_comp, ← Category.assoc, ← Category.assoc, ha, h₀]
  · intro i
    cases i
    · exact ha.trans (h₀ s).symm
    · exact hb.trans (h₁ s).symm

/-- The tuple locus modulo the least common multiple is the binary pullback of the two
residue tuple maps to the locus modulo the greatest common divisor. -/
def noncoprimeCRTHigherTupleIso : D[L[m,n]] ≅ pullback left[m,n] right[m,n] :=
  (tupleLimit m n k r).conePointUniqueUpToIso (limit.isLimit _)

/-- The two forward projections of the comparison are the native residue tuple maps. -/
theorem noncoprimeCRTHigherTupleIso_hom_fst_snd :
    (noncoprimeCRTHigherTupleIso m n k r).hom ≫ pullback.fst left[m,n] right[m,n] = res₀[m,n] ∧
    (noncoprimeCRTHigherTupleIso m n k r).hom ≫ pullback.snd left[m,n] right[m,n] = res₁[m,n] :=
  ⟨IsLimit.conePointUniqueUpToIso_hom_comp (tupleLimit m n k r) (limit.isLimit _) .left,
    IsLimit.conePointUniqueUpToIso_hom_comp (tupleLimit m n k r) (limit.isLimit _) .right⟩

/-- The inverse reads each coordinate by recombining the two original factor coordinates
whose reductions agree modulo the greatest common divisor. -/
theorem noncoprimeCRTHigherTupleIso_inv_coord (x : pullback left[m,n] right[m,n]) (j : Fin r) :
    coord L[m,n] k r j ((noncoprimeCRTHigherTupleIso m n k r).inv x) =
      noncoprimeCRTRecombine m n
        (coord (ZMod m) k r j ((pullback.fst left[m,n] right[m,n]) x))
        (coord (ZMod n) k r j ((pullback.snd left[m,n] right[m,n]) x)) (by
          have h := congrArg (· ≫ coord G[m,n] k r j)
            (pullback.condition (f := left[m,n]) (g := right[m,n]))
          rw [Category.assoc, Category.assoc, map_coord, map_coord] at h
          exact ConcreteCategory.congr_hom h x) := by
  have h₀ : (noncoprimeCRTHigherTupleIso m n k r).inv ≫ res₀[m,n] = pullback.fst _ _ :=
    IsLimit.conePointUniqueUpToIso_inv_comp (tupleLimit m n k r) (limit.isLimit _) .left
  have h₁ : (noncoprimeCRTHigherTupleIso m n k r).inv ≫ res₁[m,n] = pullback.snd _ _ :=
    IsLimit.conePointUniqueUpToIso_inv_comp (tupleLimit m n k r) (limit.isLimit _) .right
  apply residue_ext m n
  · rw [recombine₀]
    have h := congrArg (· ≫ coord (ZMod m) k r j) h₀
    rw [Category.assoc, map_coord] at h
    exact ConcreteCategory.congr_hom h x
  · rw [recombine₁]
    have h := congrArg (· ≫ coord (ZMod n) k r j) h₁
    rw [Category.assoc, map_coord] at h
    exact ConcreteCategory.congr_hom h x

end CategoryTheory.higherInfinitesimalsTuple
