/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.SignDiscriminant
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

noncomputable section
open Set Function SheetSign FundamentalGroup Equiv
namespace SignDiscriminantTest

private instance : LocallyPathConnectedSpace UnitAddCircle :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.locallyPathConnectedSpace
private abbrev power (k : ℕ) (z : UnitAddCircle) := k.succ • z
private lemma cov (k : ℕ) : IsCoveringMap (power k) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) k.succ).isCoveringMap
private def roots (k : ℕ) : Numbering (power k) k.succ 0 := by
  let f (i : ZMod k.succ) : power k ⁻¹' {0} := ⟨ZMod.toAddCircle i, by
    change k.succ • ZMod.toAddCircle i = 0
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]⟩
  refine Equiv.ofBijective f ⟨fun _ _ h ↦ ZMod.toAddCircle_injective _ (congrArg Subtype.val h), ?_⟩
  rintro ⟨z, hz⟩; obtain ⟨i, _, hi⟩ := (AddCircle.nsmul_eq_zero_iff (Nat.succ_pos k)).mp hz
  refine ⟨(i : ZMod k.succ), Subtype.ext ?_⟩
  change ZMod.toAddCircle (i : ZMod k.succ) = z
  rw [ZMod.toAddCircle_natCast]; simpa only [mul_one] using hi
private def loop := AddCircle.zsmulLoop 1 0 1
private def gen : FundamentalGroup UnitAddCircle 0 := .of (.mk loop)
private lemma increment (k : ℕ) (i : Fin k.succ) :
    (cov k).monodromy gen.asHom (roots k i) = roots k (finRotate k.succ i) := by
  let l : C(unitInterval, UnitAddCircle) :=
    ⟨fun t ↦ (roots k i).val + ↑((t : ℝ) / k.succ), by fun_prop⟩
  have lifts : power k ∘ l = loop := by
    funext t; change k.succ • ((roots k i).val + ↑((t : ℝ) / k.succ)) = _
    rw [nsmul_add, show k.succ • (roots k i).val = 0 from (roots k i).property, zero_add,
      ← AddCircle.coe_nsmul]
    change ((k.succ • ((t : ℝ) / k.succ) : ℝ) : UnitAddCircle) =
      ((((1 : ℤ) • ((t : ℝ) * 1)) + 0 : ℝ) : UnitAddCircle)
    congr 1; simp only [nsmul_eq_mul, one_zsmul, mul_one, add_zero]; field_simp
  apply Subtype.ext
  have he := (cov k).monodromy_eq_apply_one (γ := loop) (e := roots k i) (Γ := l)
    lifts (by simp [l])
  refine he.trans ?_
  change ZMod.toAddCircle (N := k.succ) i + ↑((1 : ℝ) / k.succ) =
    ZMod.toAddCircle (N := k.succ) (finRotate k.succ i)
  rw [finRotate_apply]; change _ = ZMod.toAddCircle (N := k.succ) ((show ZMod k.succ from i) + 1)
  rw [map_add]; apply congrArg (ZMod.toAddCircle (N := k.succ) i + ·)
  simpa only [Nat.cast_one] using (ZMod.toAddCircle_natCast (N := k.succ) 1).symm
private lemma generator_sign (k : ℕ) : character (cov k) (roots k) gen = (-1 : ℤˣ) ^ k := by
  rw [character_apply]
  have e : (roots k).symm.permCongr ((cov k).monodromyPerm 0 gen) = finRotate k.succ := by
    apply Equiv.ext; intro i
    change (roots k).symm ((cov k).monodromy gen.asHom (roots k i)) = _
    rw [increment, Equiv.symm_apply_apply]
  simp [e]
private lemma powers (g : FundamentalGroup UnitAddCircle 0) :
    g = gen ^ AddCircle.windingNumber g := by
  let w := AddCircle.windingNumberIso (0 : UnitAddCircle)
  apply w.injective; rw [map_zpow]; apply Multiplicative.toAdd.injective
  have h₁ : (w gen).toAdd = 1 := AddCircle.windingNumber_zsmulLoop 0 1
  rw [toAdd_zpow, h₁]; simp [w, AddCircle.windingNumber]

-- A positive circuit on the degree-(k+1) cover is a (k+1)-cycle. Every loop is a power of it.
example (k : ℕ) (g : FundamentalGroup UnitAddCircle 0) :
    character (cov k) (roots k) g = ((-1 : ℤˣ) ^ k) ^ AddCircle.windingNumber g := by
  conv_lhs => rw [powers g, map_zpow, generator_sign]

-- Odd degree splits, including the identity cover; even degree has a connecting lifted loop.
example (j : ℕ) : ∃ h : UnitAddCircle × ℤˣ ≃ₜ Space (power (2 * j)) (2 * j + 1),
    proj ∘ h = Prod.fst := by
  apply (split_iff (cov _) (roots _)).mpr; intro g
  conv_lhs => rw [powers g, map_zpow, generator_sign, pow_mul]
  simp

example (j : ℕ) : PathConnectedSpace (Space (power (2 * j + 1)) (2 * j + 2)) := by
  apply (pathConnected_iff (cov _) (roots _)).mpr; refine ⟨gen, ?_⟩
  rw [generator_sign, pow_succ, pow_mul]; simp

-- A square fiber product has even induced permutations, including if the starting cover does not.
example : ∃ h : UnitAddCircle × ℤˣ ≃ₜ Space (common (power 3) (power 3)) 16,
    proj ∘ h = Prod.fst := by
  let a := productOrder (roots 3) (roots 3)
  apply (split_iff (common_cov (cov 3) (cov 3)) a).mpr; intro g
  rw [product_character (cov 3) (cov 3) (roots 3) (roots 3) a g, Int.units_mul_self]

-- On the mixed product, by contrast, the odd sign of the double cover survives.
example : character (common_cov (cov 1) (cov 2)) (productOrder (roots 1) (roots 2)) gen = -1 := by
  rw [product_character (cov 1) (cov 2) (roots 1) (roots 2), generator_sign, generator_sign]; decide

-- Swapping two slots negates the orientation, not the point in the original cover.
example : tag ((Equiv.swap (0 : Fin 3) 1).trans (roots 2)) (-1) = tag (roots 2) 1 := by
  rw [tag_permute, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]; simp

-- In degree zero there is only one unsigned ordering, but still two signed choices.
private def empty : Fin 0 → Unit := fun _ ↦ ()
private def emptyOrder : Numbering empty 0 () := Equiv.equivOfIsEmpty _ _
example : Nat.card (proj (p := empty) (n := 0) ⁻¹' {()}) = 2 := degree emptyOrder
example : tag emptyOrder 1 ≠ tag emptyOrder (-1) := (tag_inj emptyOrder).ne (by decide)

end SignDiscriminantTest
