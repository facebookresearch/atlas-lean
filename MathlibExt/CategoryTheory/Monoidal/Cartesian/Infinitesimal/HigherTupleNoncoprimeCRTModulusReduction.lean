/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleNoncoprimeCRT

/-!
# Divisor naturality for the noncoprime higher-tuple CRT

Reducing both moduli induces reductions on their least common multiple and greatest
common divisor. The CRT comparison commutes with the resulting map of compatible
pairs in the binary pullbacks of the native higher-tuple loci.
-/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "cast[" d "," a "]" => ZMod.castHom d (ZMod a)
local notation "ringCast[" a "," b "," d "]" =>
  (CommRingObjCat.Hom.mk (↾(ZMod.castHom d (ZMod a))) :
    CommRingObjCat.mk (ZMod b) ⟶ CommRingObjCat.mk (ZMod a))
local notation "divG[" m "," n "," dm "," dn "]" =>
  Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left m n) dm) (dvd_trans (Nat.gcd_dvd_right m n) dn)
local notation "divL[" M "," N "," dm "," dn "]" =>
  Nat.lcm_dvd (dvd_trans dm (Nat.dvd_lcm_left M N)) (dvd_trans dn (Nat.dvd_lcm_right M N))

variable {m n M N : ℕ} (dm : m ∣ M) (dn : n ∣ N)
  [NeZero m] [NeZero n] [NeZero M] [NeZero N]
  [CommRingObj (C := Type) (ZMod m)] [CommRingObj (C := Type) (ZMod n)]
  [CommRingObj (C := Type) (ZMod M)] [CommRingObj (C := Type) (ZMod N)]
  [CommRingObj (C := Type) (ZMod (Nat.gcd m n))]
  [CommRingObj (C := Type) (ZMod (Nat.gcd M N))]
  [CommRingObj (C := Type) (ZMod (Nat.lcm m n))]
  [CommRingObj (C := Type) (ZMod (Nat.lcm M N))]
  [IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n))) :
    ZMod m ⟶ ZMod (Nat.gcd m n))]
  [IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n))) :
    ZMod n ⟶ ZMod (Nat.gcd m n))]
  [IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_left M N) (ZMod (Nat.gcd M N))) :
    ZMod M ⟶ ZMod (Nat.gcd M N))]
  [IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_right M N) (ZMod (Nat.gcd M N))) :
    ZMod N ⟶ ZMod (Nat.gcd M N))]
  [IsRingHom (↾(ZMod.castHom (Nat.dvd_lcm_left m n) (ZMod m)) : ZMod (Nat.lcm m n) ⟶ ZMod m)]
  [IsRingHom (↾(ZMod.castHom (Nat.dvd_lcm_right m n) (ZMod n)) : ZMod (Nat.lcm m n) ⟶ ZMod n)]
  [IsRingHom (↾(ZMod.castHom (Nat.dvd_lcm_left M N) (ZMod M)) : ZMod (Nat.lcm M N) ⟶ ZMod M)]
  [IsRingHom (↾(ZMod.castHom (Nat.dvd_lcm_right M N) (ZMod N)) : ZMod (Nat.lcm M N) ⟶ ZMod N)]
  [IsRingHom (↾(ZMod.castHom dm (ZMod m)) : ZMod M ⟶ ZMod m)]
  [IsRingHom (↾(ZMod.castHom dn (ZMod n)) : ZMod N ⟶ ZMod n)]
  [IsRingHom (↾(ZMod.castHom divG[m,n,dm,dn] (ZMod (Nat.gcd m n))) :
    ZMod (Nat.gcd M N) ⟶ ZMod (Nat.gcd m n))]
  [IsRingHom (↾(ZMod.castHom divL[M,N,dm,dn] (ZMod (Nat.lcm m n))) :
    ZMod (Nat.lcm M N) ⟶ ZMod (Nat.lcm m n))]

variable (k r : ℕ)

local notation "gl[" a "," b "]" =>
  map k r ringCast[Nat.gcd a b,a,Nat.gcd_dvd_left a b]
local notation "gr[" a "," b "]" =>
  map k r ringCast[Nat.gcd a b,b,Nat.gcd_dvd_right a b]
local notation "red[" a "," b "," d "]" => map k r ringCast[a,b,d]

/-- The original noncoprime CRT comparison commutes with simultaneous divisor reduction.
Both gcd and lcm divisibilities follow from the two factor divisibilities. -/
theorem noncoprimeCRTHigherTupleIso_cast :
    red[Nat.lcm m n,Nat.lcm M N,divL[M,N,dm,dn]] ≫ (noncoprimeCRTHigherTupleIso m n k r).hom =
      (noncoprimeCRTHigherTupleIso M N k r).hom ≫
        pullback.map gl[M,N] gr[M,N] gl[m,n] gr[m,n] red[m,M,dm] red[n,N,dn]
          red[Nat.gcd m n,Nat.gcd M N,divG[m,n,dm,dn]]
          (by
            rw [← map_comp, ← map_comp]
            apply congrArg (map k r)
            apply CommRingObjCat.hom_ext
            exact congrArg (fun f : ZMod M →+* ZMod (Nat.gcd m n) ↦
              (↾f : ZMod M ⟶ ZMod (Nat.gcd m n))) (RingHom.ext_zmod
                ((cast[divG[m,n,dm,dn],Nat.gcd m n]).comp
                  (cast[Nat.gcd_dvd_left M N,Nat.gcd M N]))
                ((cast[Nat.gcd_dvd_left m n,Nat.gcd m n]).comp (cast[dm,m]))))
          (by
            rw [← map_comp, ← map_comp]
            apply congrArg (map k r)
            apply CommRingObjCat.hom_ext
            exact congrArg (fun f : ZMod N →+* ZMod (Nat.gcd m n) ↦
              (↾f : ZMod N ⟶ ZMod (Nat.gcd m n))) (RingHom.ext_zmod
                ((cast[divG[m,n,dm,dn],Nat.gcd m n]).comp
                  (cast[Nat.gcd_dvd_right M N,Nat.gcd M N]))
                ((cast[Nat.gcd_dvd_right m n,Nat.gcd m n]).comp (cast[dn,n])))) := by
  have source := noncoprimeCRTHigherTupleIso_hom_fst_snd M N k r
  have target := noncoprimeCRTHigherTupleIso_hom_fst_snd m n k r
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
    rw [target.1, ← Category.assoc (noncoprimeCRTHigherTupleIso M N k r).hom, source.1,
      ← map_comp, ← map_comp]
    apply congrArg (map k r)
    apply CommRingObjCat.hom_ext
    exact congrArg (fun f : ZMod (Nat.lcm M N) →+* ZMod m ↦ (↾f : ZMod (Nat.lcm M N) ⟶ ZMod m))
      (RingHom.ext_zmod
        ((cast[Nat.dvd_lcm_left m n,m]).comp (cast[divL[M,N,dm,dn],Nat.lcm m n]))
        ((cast[dm,m]).comp (cast[Nat.dvd_lcm_left M N,M])))
  · simp only [Category.assoc, pullback.lift_snd]
    rw [target.2, ← Category.assoc (noncoprimeCRTHigherTupleIso M N k r).hom, source.2,
      ← map_comp, ← map_comp]
    apply congrArg (map k r)
    apply CommRingObjCat.hom_ext
    exact congrArg (fun f : ZMod (Nat.lcm M N) →+* ZMod n ↦ (↾f : ZMod (Nat.lcm M N) ⟶ ZMod n))
      (RingHom.ext_zmod
        ((cast[Nat.dvd_lcm_right m n,n]).comp (cast[divL[M,N,dm,dn],Nat.lcm m n]))
        ((cast[dn,n]).comp (cast[Nat.dvd_lcm_right M N,N])))

end CategoryTheory.higherInfinitesimalsTuple
