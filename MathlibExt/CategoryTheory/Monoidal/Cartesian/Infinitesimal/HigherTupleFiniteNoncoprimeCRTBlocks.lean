/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT

/-!
# Grouping compatible higher tuples by their block least common multiples

Each block is recombined by the original finite noncoprime CRT. Compatibility of the
flattened family ensures agreement modulo the gcd of any two block moduli.
-/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {I : Type} {J : I → Type} [Fintype I] [∀ i, Fintype (J i)]
  (M : Sigma J → ℕ)

local notation "LCM[" m "]" => (Finset.univ.lcm m : ℕ)
local notation "moduli[" M "," i "]" => (fun j : J i ↦ M (Sigma.mk i j))
local notation "blocks[" M "]" => (fun i : I ↦ LCM[moduli[M,i]])

private theorem block_dvd_flat (i : I) : LCM[moduli[M,i]] ∣ LCM[M] :=
  Finset.lcm_dvd fun (j : J i) _ ↦ Finset.dvd_lcm (f := M) (Finset.mem_univ (Sigma.mk i j))

private theorem flat_dvd_grouped : LCM[M] ∣ LCM[blocks[M]] := by
  apply Finset.lcm_dvd
  rintro ⟨i, j⟩ _
  exact dvd_trans (Finset.dvd_lcm (f := moduli[M,i]) (Finset.mem_univ j))
    (Finset.dvd_lcm (f := blocks[M]) (Finset.mem_univ i))

private theorem grouped_dvd_flat : LCM[blocks[M]] ∣ LCM[M] :=
  Finset.lcm_dvd fun i _ ↦ block_dvd_flat M i

omit [Fintype I] in
private theorem block_ne_zero (hM : ∀ ij, M ij ≠ 0) (i : I) : LCM[moduli[M,i]] ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr fun j _ ↦ hM ⟨i, j⟩

variable (model : ∀ q : ℕ, CommRingObj (C := Type) (ZMod q))
  (ringCasts : letI := model; ∀ (a b : ℕ) (h : a ∣ b),
    IsRingHom (↾(ZMod.castHom h (ZMod a)) : ZMod b ⟶ ZMod a))
  (k n : ℕ) (hM : ∀ ij, M ij ≠ 0) {T : Type}

local notation "D[" q "]" => higherInfinitesimalsTuple (ZMod q) k n
local notation "ring[" a "," b "," h "]" =>
  (CommRingObjCat.Hom.mk (↾(ZMod.castHom h (ZMod a))) :
    CommRingObjCat.mk (ZMod b) ⟶ CommRingObjCat.mk (ZMod a))
local notation "flat" => finiteNoncoprimeCRTTupleEquiv M k n hM
local notation "inner[" i "]" =>
  finiteNoncoprimeCRTTupleEquiv moduli[M,i] k n (fun j ↦ hM (Sigma.mk i j))
local notation "outer" => finiteNoncoprimeCRTTupleEquiv blocks[M] k n (block_ne_zero M hM)
local notation "family[" x "," i "]" =>
  (Subtype.mk (fun j ↦ Subtype.val x (Sigma.mk i j))
    (fun j l ↦ Subtype.property x (Sigma.mk i j) (Sigma.mk i l)) :
    FiniteCRTTupleFamily moduli[M,i] k n T)
local notation "read[" i "]" => ring[LCM[moduli[M,i]],LCM[M],block_dvd_flat M i]
local notation "regroup" => ring[LCM[blocks[M]],LCM[M],grouped_dvd_flat M]
local notation "flatten" => ring[LCM[M],LCM[blocks[M]],flat_dvd_grouped M]

private theorem cast_comp (a b c : ℕ) (hab : a ∣ b) (hbc : b ∣ c) :
    letI := model; letI := ringCasts
    let first : CommRingObjCat.mk (ZMod c) ⟶ CommRingObjCat.mk (ZMod b) := ring[b,c,hbc]
    let second : CommRingObjCat.mk (ZMod b) ⟶ CommRingObjCat.mk (ZMod a) := ring[a,b,hab]
    first ≫ second = ring[a,c,dvd_trans hab hbc] := by
  let _ := model
  let _ := ringCasts
  exact CommRingObjCat.hom_ext (congrArg
    (fun f : ZMod c →+* ZMod a ↦ (↾f : ZMod c ⟶ ZMod a)) (ZMod.castHom_comp hab hbc))

private theorem inner_read : letI := model; letI := ringCasts
    ∀ (x : FiniteCRTTupleFamily M k n T) (i : I),
      (inner[i]).symm family[x,i] = (flat).symm x ≫ map k n read[i] := by
  let _ := model
  let _ := ringCasts
  intro x i
  apply (inner[i]).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  funext j
  let hj : M ⟨i, j⟩ ∣ LCM[moduli[M,i]] := Finset.dvd_lcm (Finset.mem_univ j)
  let hf : M ⟨i, j⟩ ∣ LCM[M] := Finset.dvd_lcm (f := M) (Finset.mem_univ (Sigma.mk i j))
  change x.val ⟨i, j⟩ = ((flat).symm x ≫ map k n read[i]) ≫
    map k n ring[M ⟨i, j⟩,LCM[moduli[M,i]],hj]
  rw [Category.assoc, ← map_comp, cast_comp model ringCasts]
  have h := congrArg (fun x : FiniteCRTTupleFamily M k n T ↦ x.val ⟨i, j⟩)
    ((flat).apply_symm_apply x)
  change (flat).symm x ≫ map k n ring[M ⟨i, j⟩,LCM[M],hf] = x.val ⟨i, j⟩ at h
  exact h.symm

private theorem grouped_read : letI := model; letI := ringCasts
    ∀ (z : T ⟶ D[LCM[M]]) (i : I), ((outer) (z ≫ map k n regroup)).val i =
      z ≫ map k n read[i] := by
  let _ := model
  let _ := ringCasts
  intro z i
  let hi : LCM[moduli[M,i]] ∣ LCM[blocks[M]] := Finset.dvd_lcm (Finset.mem_univ i)
  change (z ≫ map k n regroup) ≫ map k n ring[LCM[moduli[M,i]],LCM[blocks[M]],hi] = _
  rw [Category.assoc, ← map_comp, cast_comp model ringCasts]

include hM in
/-- Recombine each block by the original inverse CRT. The original cross-block
observations imply that the resulting tuples agree modulo each pair of block LCMs' gcd. -/
def finiteNoncoprimeCRTTupleBlocks : letI := model; letI := ringCasts
    FiniteCRTTupleFamily M k n T → FiniteCRTTupleFamily blocks[M] k n T := by
  let _ := model
  let _ := ringCasts
  intro x
  let z := (flat).symm x
  have h (i : I) : (inner[i]).symm family[x,i] = ((outer) (z ≫ map k n regroup)).val i :=
    (inner_read M model ringCasts k n hM x i).trans (grouped_read M model ringCasts k n hM z i).symm
  refine ⟨fun i ↦ (inner[i]).symm family[x,i], ?_⟩
  intro i j
  dsimp only
  rw [h i, h j]
  exact ((outer) (z ≫ map k n regroup)).property i j

/-- The original outer inverse on the actual block recombinations, reduced from the
LCM of the block LCMs to the equal flattened LCM, is the original flattened inverse. -/
theorem finiteNoncoprimeCRTTupleEquiv_symm_blocks : letI := model; letI := ringCasts
    let hFlat : LCM[M] ∣ LCM[blocks[M]] := by
      apply Finset.lcm_dvd
      rintro ⟨i, j⟩ _
      exact dvd_trans (Finset.dvd_lcm (f := moduli[M,i]) (Finset.mem_univ j))
        (Finset.dvd_lcm (f := blocks[M]) (Finset.mem_univ i))
    ∀ x : FiniteCRTTupleFamily M k n T,
      (finiteNoncoprimeCRTTupleEquiv blocks[M] k n (fun i ↦
          Finset.lcm_ne_zero_iff.mpr (fun (j : J i) _ ↦ hM (Sigma.mk i j)))).symm
          (finiteNoncoprimeCRTTupleBlocks M model ringCasts k n hM x) ≫
        map k n ring[LCM[M],LCM[blocks[M]],hFlat] = (flat).symm x := by
  let _ := model
  let _ := ringCasts
  intro hFlat x
  change (outer).symm (finiteNoncoprimeCRTTupleBlocks M model ringCasts k n hM x) ≫
    map k n flatten = (flat).symm x
  have h : finiteNoncoprimeCRTTupleBlocks M model ringCasts k n hM x =
      (outer) ((flat).symm x ≫ map k n regroup) := by
    apply Subtype.ext
    funext i
    change (inner[i]).symm family[x,i] = _
    rw [inner_read M model ringCasts k n hM, grouped_read M model ringCasts k n hM]
  rw [h, Equiv.symm_apply_apply, Category.assoc, ← map_comp, cast_comp model ringCasts]
  have e : ring[LCM[M],LCM[M],dvd_trans (flat_dvd_grouped M) (grouped_dvd_flat M)] =
      𝟙 (CommRingObjCat.mk (ZMod LCM[M])) := by
    apply CommRingObjCat.hom_ext
    exact congrArg (fun f : ZMod LCM[M] →+* ZMod LCM[M] ↦ (↾f : ZMod LCM[M] ⟶ ZMod LCM[M]))
      ZMod.castHom_self
  rw [e, map_id, Category.comp_id]

end CategoryTheory.higherInfinitesimalsTuple
