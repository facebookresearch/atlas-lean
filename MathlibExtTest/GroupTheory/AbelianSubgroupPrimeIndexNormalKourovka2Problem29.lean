/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AbelianSubgroupPrimeIndexNormalKourovka2Problem29
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.NormNum

open MathlibExt.GroupTheory.AbelianSubgroupPrimeIndexNormalKourovka2Problem29Wanted
open RegularWreathProduct
open scoped BigOperators

-- The quotient group in the witness has order 60, less than even the smallest lamp group.
example : Nat.card (alternatingGroup (Fin 5)) < Nat.card (Fin 6 → ZMod 2) := by
  rw [nat_card_alternatingGroup, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_zmod]
  decide

-- In particular a quotient of order two cannot be obtained from the perfect factor.
example (f : alternatingGroup (Fin 5) →* Multiplicative (ZMod 2)) :
    ¬ Function.Surjective f := by
  intro hf
  let : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  let : Group.IsPerfect (Multiplicative (ZMod 2)) := Group.IsPerfect.ofSurjective hf
  have h : Subsingleton (Multiplicative (ZMod 2)) :=
    Group.IsPerfect.subsingleton_of_isMulCommutative
  have heq := h.elim (Multiplicative.ofAdd (0 : ZMod 2)) (Multiplicative.ofAdd 1)
  exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg Multiplicative.toAdd heq)

-- On a two-element translation orbit, a zero-one lamp has sum one; a constant one lamp has
-- sum zero. These values are computed without the augmentation map or the refutation theorem.
example :
    (∑ x : ZMod 2, if x = 1 then (1 : ZMod 2) else 0) = 1 ∧
    (∑ _ : ZMod 2, (1 : ZMod 2)) = 0 := by
  constructor
  · simp
  · simpa only [Finset.sum_const, Finset.card_univ, ZMod.card] using
      (show 2 • (1 : ZMod 2) = 0 by decide)

example :
    wreathAugmentation (AddMonoidHom.id (ZMod 2))
      (⟨Pi.mulSingle (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd 1),
        Multiplicative.ofAdd 1⟩ : Multiplicative (ZMod 2) ≀ᵣ Multiplicative (ZMod 2)) =
      Multiplicative.ofAdd 1 := by
  rw [wreathAugmentation_single, AddMonoidHom.id_apply]

-- Both indices contribute: the lamps have values 1 and 2 in ZMod 5, so the sum is 3.
example :
    wreathAugmentation (AddMonoidHom.id (ZMod 5))
      (⟨fun x => Multiplicative.ofAdd (if x = 1 then 1 else 2), 1⟩ :
        Multiplicative (ZMod 5) ≀ᵣ Multiplicative (ZMod 2)) = Multiplicative.ofAdd 3 := by
  rw [wreathAugmentation_apply]
  decide +kernel

-- Use the same lamps and indexing group as the wreath-product counterexample.
private abbrev LampConfig := ∀ p : ↥(60 : ℕ).primeFactors, Fin 6 → ZMod p.val
private abbrev WitnessGroup := Multiplicative LampConfig ≀ᵣ alternatingGroup (Fin 5)

local notation "π" => (rightHom : WitnessGroup →* alternatingGroup (Fin 5))

private def doubleSwap : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
    decide)⟩

-- The cyclic lift of (0 1)(2 3) is outside the base but inside the 2-coordinate kernel.
example :
    let H := Subgroup.zpowers (inl doubleSwap : WitnessGroup)
    IsMulCommutative H ∧ ¬ H ≤ (π).ker ∧
      ∃ N : Subgroup WitnessGroup, N.Normal ∧ N ≠ ⊤ ∧ H ≤ N := by
  classical
  refine ⟨inferInstance, ?_, ?_⟩
  · intro h
    have heq : π (inl doubleSwap : WitnessGroup) = 1 :=
      MonoidHom.mem_ker.mp (h (Subgroup.mem_zpowers _))
    rw [fun_id] at heq
    have h0 := congrArg (fun q : alternatingGroup (Fin 5) => q.val 0) heq
    simp [doubleSwap, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 2)
        (by decide : (0 : Fin 5) ≠ 3)] at h0
  · let p : ↥(60 : ℕ).primeFactors :=
      ⟨2, Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩⟩
    let φ : LampConfig →+ (Fin 6 → ZMod 2) :=
      { toFun := fun a => a p, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨(wreathAugmentation φ).ker, inferInstance, ?_, ?_⟩
    · intro htop
      let a : LampConfig := fun _ _ => 1
      let g : WitnessGroup := ⟨Pi.mulSingle 1 (Multiplicative.ofAdd a), 1⟩
      have hg : g ∈ (wreathAugmentation φ).ker := by rw [htop]; exact Subgroup.mem_top _
      have heq : Multiplicative.ofAdd (φ a) = 1 :=
        (wreathAugmentation_single φ 1 a (1 : alternatingGroup (Fin 5))).symm.trans
          (MonoidHom.mem_ker.mp hg)
      exact (by decide : (1 : ZMod 2) ≠ 0)
        (congrArg (fun v : Multiplicative (Fin 6 → ZMod 2) => v.toAdd 0) heq)
    · apply Subgroup.zpowers_le.mpr
      apply MonoidHom.mem_ker.mpr
      simp [wreathAugmentation_apply]

-- Modulo any normal overgroup of the base, the lifted A₅ surjects onto the quotient.
example (N : Subgroup WitnessGroup) [N.Normal] (hN : (π).ker ≤ N) : ¬ N.index.Prime := by
  intro hp
  let q := QuotientGroup.mk' N
  have hsurj : Function.Surjective (q.comp inl) := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    refine ⟨π g, ?_⟩
    have hbase : g * (inl (π g))⁻¹ ∈ (π).ker := MonoidHom.mem_ker.mpr (by simp)
    have hkill : q (g * (inl (π g))⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (hN hbase)
    rw [map_mul, map_inv, mul_inv_eq_one] at hkill
    exact hkill.symm
  let : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  let : Group.IsPerfect (WitnessGroup ⧸ N) := Group.IsPerfect.ofSurjective hsurj
  let : Fact N.index.Prime := ⟨hp⟩
  let : IsMulCommutative (WitnessGroup ⧸ N) :=
    (isCyclic_of_prime_card N.index_eq_card.symm).isMulCommutative
  let : Subsingleton (WitnessGroup ⧸ N) := Group.IsPerfect.subsingleton_of_isMulCommutative
  exact hp.ne_one (N.index_eq_card.trans Nat.card_unique)

example : ¬ abelianInProperNormalIffPrimeIndex := abelianInProperNormalIffPrimeIndex_refuted
