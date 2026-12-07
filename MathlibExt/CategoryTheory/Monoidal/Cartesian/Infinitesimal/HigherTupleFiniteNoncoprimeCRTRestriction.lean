/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT

/-!
# Restriction of finite noncoprime higher-tuple CRT families

Reindexing a finite compatible family uses the original pairwise gcd equations.
Recombining the restricted family agrees with first recombining the full family
and then reducing the tuple modulo the least common multiple of the retained moduli.
The label map can repeat or omit moduli, including selecting none.
-/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {I J : Type} [Fintype I] [Fintype J] (M : I → ℕ) (select : J → I)

local notation "LCM[" m "]" => (Finset.univ.lcm m : ℕ)

local notation "selectedDvd" =>
  Finset.lcm_dvd (s := Finset.univ) (f := M ∘ select)
    (fun j _ ↦ Finset.dvd_lcm (f := M) (Finset.mem_univ (select j)))

variable (model : ∀ q : ℕ, CommRingObj (C := Type) (ZMod q))
  (ringCasts : letI := model; ∀ (a b : ℕ) (h : a ∣ b),
    IsRingHom (↾(ZMod.castHom h (ZMod a)) : ZMod b ⟶ ZMod a))
  (k r : ℕ) {T : Type}

/-- Restrict the actual residue family; each pair retains its original gcd condition. -/
@[expose]
def finiteCRTTupleFamilyRestrict : letI := model; letI := ringCasts
    FiniteCRTTupleFamily M k r T → FiniteCRTTupleFamily (M ∘ select) k r T :=
  fun x ↦ ⟨fun j ↦ x.val (select j), fun i j ↦ x.property (select i) (select j)⟩

local notation "D[" q "]" => higherInfinitesimalsTuple (ZMod q) k r
local notation "castRing[" a "," b "," h "]" =>
  (CommRingObjCat.Hom.mk (↾(ZMod.castHom h (ZMod a))) :
    CommRingObjCat.mk (ZMod b) ⟶ CommRingObjCat.mk (ZMod a))
local notation "red" => castRing[LCM[M ∘ select],LCM[M],selectedDvd]

variable (hM : ∀ i, M i ≠ 0)

local notation "full" => finiteNoncoprimeCRTTupleEquiv M k r hM
local notation "small" => finiteNoncoprimeCRTTupleEquiv (M ∘ select) k r (fun j ↦ hM (select j))

/-- On higher tuples, restriction of the original compatible family is reduction to the
selected least common multiple followed by the original comparison for that family. -/
theorem finiteNoncoprimeCRTTupleEquiv_restrict :
    letI := model; letI := ringCasts
    ∀ z : T ⟶ D[LCM[M]],
      finiteCRTTupleFamilyRestrict M select model ringCasts k r (full z) =
        small (z ≫ map k r red) := by
  let _ := model
  let _ := ringCasts
  intro z
  apply Subtype.ext
  funext j
  let hp : M (select j) ∣ LCM[M] := Finset.dvd_lcm (Finset.mem_univ (select j))
  let hs : M (select j) ∣ LCM[M ∘ select] := Finset.dvd_lcm (Finset.mem_univ j)
  let a : CommRingObjCat.mk (ZMod LCM[M]) ⟶ CommRingObjCat.mk (ZMod LCM[M ∘ select]) := red
  let b : CommRingObjCat.mk (ZMod LCM[M ∘ select]) ⟶ CommRingObjCat.mk (ZMod (M (select j))) :=
    castRing[M (select j),LCM[M ∘ select],hs]
  let d : CommRingObjCat.mk (ZMod LCM[M]) ⟶ CommRingObjCat.mk (ZMod (M (select j))) :=
    castRing[M (select j),LCM[M],hp]
  have hc : a ≫ b = d := by
    apply CommRingObjCat.hom_ext
    exact congrArg (fun f : ZMod LCM[M] →+* ZMod (M (select j)) ↦
      (↾f : ZMod LCM[M] ⟶ ZMod (M (select j))))
        (ZMod.castHom_comp hs (selectedDvd))
  change z ≫ map k r d = (z ≫ map k r a) ≫ map k r b
  rw [Category.assoc, ← map_comp, hc]

/-- Recombining the actual restricted family agrees with reducing the tuple recombined
from the entire family, using the two original inverse equivalences. -/
theorem finiteNoncoprimeCRTTupleEquiv_symm_restrict :
    letI := model; letI := ringCasts
    ∀ x : FiniteCRTTupleFamily M k r T,
      (small).symm (finiteCRTTupleFamilyRestrict M select model ringCasts k r x) =
        (full).symm x ≫ map k r red := by
  let _ := model
  let _ := ringCasts
  intro x
  have h := finiteNoncoprimeCRTTupleEquiv_restrict M select model ringCasts k r hM ((full).symm x)
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg (small).symm h).trans (Equiv.symm_apply_apply _ _)

end CategoryTheory.higherInfinitesimalsTuple
