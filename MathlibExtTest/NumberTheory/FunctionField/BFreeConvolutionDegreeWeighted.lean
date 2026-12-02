/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.FunctionField.BFreeConvolution

/-! # Tests for the degree-weighted Möbius divisor sum -/

namespace MathlibExtTest.NumberTheory.FunctionField.BFreeConvolutionDegreeWeighted

open MetaMathlibExt Polynomial UniqueFactorizationMonoid

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

-- Write `x = X` and `y = X + 1` over `𝔽₂`. For `f = x²y`, the terms of nonzero weight
-- come from `x`, `y` and `xy`: their weights are `-1/2`, `-1/2` and `2/4`, respectively.
-- Independently, the two distinct prime factors give `(1/2)^2 * (-1 - 1)` on the right.
example :
    let f : (ZMod 2)[X] := X ^ 2 * (X - C 1)
    (∑ᶠ g ∈ {g : (ZMod 2)[X] | g.Monic ∧ g ∣ f},
      (moebius g : ℝ) * g.natDegree / (Fintype.card (ZMod 2) : ℝ) ^ g.natDegree) = -1 / 2 ∧
    (∏ᶠ p ∈ {p : (ZMod 2)[X] | p.Monic ∧ Irreducible p ∧ p ∣ f},
      (1 - 1 / (Fintype.card (ZMod 2) : ℝ) ^ p.natDegree)) *
      (∑ᶠ p ∈ {p : (ZMod 2)[X] | p.Monic ∧ Irreducible p ∧ p ∣ f},
        (p.natDegree : ℝ) / (1 - (Fintype.card (ZMod 2) : ℝ) ^ p.natDegree)) = -1 / 2 := by
  classical
  let x : (ZMod 2)[X] := X
  let y : (ZMod 2)[X] := X - C 1
  intro f
  have hf : f = x ^ 2 * y := rfl
  have hxm : x.Monic := monic_X
  have hym : y.Monic := monic_X_sub_C 1
  have hxi : Irreducible x := irreducible_X
  have hyi : Irreducible y := irreducible_X_sub_C 1
  have hxdeg : x.natDegree = 1 := natDegree_X
  have hydeg : y.natDegree = 1 := natDegree_X_sub_C 1
  have hxydeg : (x * y).natDegree = 2 := by
    rw [natDegree_mul hxm.ne_zero hym.ne_zero, hxdeg, hydeg]
  have hnd : ¬ x ∣ y := by simp [x, y, X_dvd_iff]
  have hxy : x ≠ y := fun h => hnd (h ▸ dvd_rfl)
  have hxxy : x ≠ x * y := by
    intro h
    have hd := congrArg natDegree h
    rw [hxdeg, hxydeg] at hd
    omega
  have hyxy : y ≠ x * y := by
    intro h
    have hd := congrArg natDegree h
    rw [hydeg, hxydeg] at hd
    omega
  have hxd : x ∣ f := hf ▸ (dvd_pow_self x (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have hyd : y ∣ f := hf ▸ dvd_mul_left _ _
  have hxyd : x * y ∣ f := ⟨x, by rw [hf]; ring⟩
  have hpr : {p : (ZMod 2)[X] | p.Monic ∧ Irreducible p ∧ p ∣ f} = {x, y} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm, hi, hd⟩
      rw [hf] at hd
      rcases hi.prime.dvd_mul.mp hd with h | h
      · have h' := hi.prime.dvd_of_dvd_pow h
        exact Or.inl (eq_of_monic_of_dvd_of_natDegree_le hm hxm h'
          (natDegree_le_of_dvd (hi.dvd_symm hxi h') hm.ne_zero)).symm
      · exact Or.inr (eq_of_monic_of_dvd_of_natDegree_le hm hym h
          (natDegree_le_of_dvd (hi.dvd_symm hyi h) hm.ne_zero)).symm
    · rintro (rfl | rfl)
      · exact ⟨hxm, hxi, hxd⟩
      · exact ⟨hym, hyi, hyd⟩
  constructor
  · let w : (ZMod 2)[X] → ℝ := fun g =>
      (moebius g : ℝ) * g.natDegree / (Fintype.card (ZMod 2) : ℝ) ^ g.natDegree
    let s : Finset (ZMod 2)[X] := {x, y, x * y}
    change (∑ᶠ g ∈ {g : (ZMod 2)[X] | g.Monic ∧ g ∣ f}, w g) = -1 / 2
    rw [finsum_mem_eq_sum_of_subset (t := s)]
    · have hmoebius := (hxi.isRelPrime_iff_not_dvd.mpr hnd).moebius_mul
      rw [hxi.moebius_eq, hyi.moebius_eq] at hmoebius
      rw [show s = insert x {y, x * y} from rfl, Finset.sum_insert (by simp [hxy, hxxy]),
        Finset.sum_pair hyxy]
      norm_num [w, hxi.moebius_eq, hyi.moebius_eq, hmoebius, hxdeg, hydeg, hxydeg, ZMod.card]
    · intro g hg
      obtain ⟨⟨hm, hd⟩, hwt⟩ := hg
      have hsq : Squarefree g := by
        by_contra hn
        exact hwt (by simp [w, moebius_of_not_squarefree hn])
      let t := (normalizedFactors g).toFinset
      have hmem : t ∈ ({x, y} : Finset (ZMod 2)[X]).powerset := by
        apply Finset.mem_powerset.mpr
        intro p hp
        obtain ⟨hi, hm', hd'⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp
          (Multiset.mem_toFinset.mp hp)
        have h : p ∈ {p : (ZMod 2)[X] | p.Monic ∧ Irreducible p ∧ p ∣ f} :=
          ⟨hm', hi, hd'.trans hd⟩
        simpa [hpr] using h
      have hgprod : t.prod id = g := by
        change (normalizedFactors g).toFinset.prod id = g
        rw [← Finset.prod_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
          ((squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq),
          prod_normalizedFactors_eq hm.ne_zero, hm.normalize_eq_self]
      have hcases : t = ∅ ∨ t = {y} ∨ {x} = t ∨ {x, y} = t := by
        simpa [Finset.powerset_insert, or_assoc] using hmem
      rcases hcases with h | h | h | h
      · rw [h] at hgprod
        simp at hgprod
        exact (hwt (by simp [← hgprod, w])).elim
      · simp [s, ← hgprod, h]
      · simp [s, ← hgprod, ← h]
      · simp [s, ← hgprod, ← h, Finset.prod_pair hxy]
    · intro g hg
      simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨hxm, hxd⟩
      · exact ⟨hym, hyd⟩
      · exact ⟨hxm.mul hym, hxyd⟩
  · rw [hpr, finprod_mem_pair hxy, finsum_mem_pair hxy]
    norm_num [hxdeg, hydeg, ZMod.card]

-- The public equality also applies to the empty product of primes at `f = 1`.
example :
    ∑ᶠ g ∈ {g : (ZMod 2)[X] | g.Monic ∧ g ∣ 1},
      (moebius g : ℝ) * g.natDegree / (Fintype.card (ZMod 2) : ℝ) ^ g.natDegree = 0 := by
  have h : {p : (ZMod 2)[X] | p.Monic ∧ Irreducible p ∧ p ∣ 1} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun p hp => hp.2.1.not_isUnit (isUnit_of_dvd_one hp.2.2)
  rw [monic_sum_moebius_mul_natDegree_div_norm monic_one, h]
  simp

end MathlibExtTest.NumberTheory.FunctionField.BFreeConvolutionDegreeWeighted
