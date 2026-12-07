/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleNoncoprimeCRT

/-!
# Coordinate selection and noncoprime CRT for higher tuples

Selecting coordinates modulo the least common multiple commutes with the two residue
projections. The selected residue tuples are compared over the selected tuple modulo the
greatest common divisor, by the native map of pullbacks.
-/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "L[" m "," n "]" => ZMod (Nat.lcm m n)
local notation "G[" m "," n "]" => ZMod (Nat.gcd m n)
local notation "c₀[" m "," n "]" => ZMod.castHom (Nat.dvd_lcm_left m n) (ZMod m)
local notation "c₁[" m "," n "]" => ZMod.castHom (Nat.dvd_lcm_right m n) (ZMod n)
local notation "q₀[" m "," n "]" => ZMod.castHom (Nat.gcd_dvd_left m n) G[m,n]
local notation "q₁[" m "," n "]" => ZMod.castHom (Nat.gcd_dvd_right m n) G[m,n]
local notation "rc[" X "," Y "," f "]" =>
  (CommRingObjCat.Hom.mk (↾f) : CommRingObjCat.mk X ⟶ CommRingObjCat.mk Y)

variable (m n : ℕ) [NeZero m] [NeZero n]
  [CommRingObj (C := Type) L[m,n]] [CommRingObj (C := Type) G[m,n]]
  [CommRingObj (C := Type) (ZMod m)] [CommRingObj (C := Type) (ZMod n)]
  [IsRingHom (↾(c₀[m,n]) : L[m,n] ⟶ ZMod m)]
  [IsRingHom (↾(c₁[m,n]) : L[m,n] ⟶ ZMod n)]
  [IsRingHom (↾(q₀[m,n]) : ZMod m ⟶ G[m,n])]
  [IsRingHom (↾(q₁[m,n]) : ZMod n ⟶ G[m,n])]
  (k r s : ℕ) (labels : Fin s → Fin r)

local notation "leftLeg" => rc[ZMod m,G[m,n],q₀[m,n]]
local notation "rightLeg" => rc[ZMod n,G[m,n],q₁[m,n]]
local notation "pick" => pullback.map (map k r leftLeg) (map k r rightLeg)
  (map k s leftLeg) (map k s rightLeg)
  (select (ZMod m) k labels) (select (ZMod n) k labels) (select G[m,n] k labels)
  (map_select k r leftLeg labels) (map_select k r rightLeg labels)

/-- The forward noncoprime CRT comparison commutes with selection of any list of labels,
including repetitions. On the compatible residue tuples the arrow is `pullback.map` of the
three native selectors on the two residues and their common reduction. -/
theorem noncoprimeCRTHigherTupleIso_select :
    select L[m,n] k labels ≫ (noncoprimeCRTHigherTupleIso m n k s).hom =
      (noncoprimeCRTHigherTupleIso m n k r).hom ≫ pick := by
  have hr := noncoprimeCRTHigherTupleIso_hom_fst_snd m n k r
  have hs := noncoprimeCRTHigherTupleIso_hom_fst_snd m n k s
  apply pullback.hom_ext
  · simp only [Category.assoc, hs.1, pullback.lift_fst, reassoc_of% hr.1,
      map_select k r rc[L[m,n],ZMod m,c₀[m,n]] labels]
  · simp only [Category.assoc, hs.2, pullback.lift_snd, reassoc_of% hr.2,
      map_select k r rc[L[m,n],ZMod n,c₁[m,n]] labels]

end CategoryTheory.higherInfinitesimalsTuple
