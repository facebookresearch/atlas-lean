/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.FunctionField.BFreeConvolution

/-! # Tests for Möbius convolution and degree-weighted sums over monic divisors -/

open Polynomial UniqueFactorizationMonoid MetaMathlibExt

namespace MetaMathlibExt.monicDirichletConv_bFreeIndicator_moebius

private noncomputable def exponents (p : ℚ[X]) : ℕ :=
  open Classical in if p = X then 2 else 1

private theorem exponents_ne_zero (p : ℚ[X]) : exponents p ≠ 0 := by
  unfold exponents
  split <;> decide

private theorem eq_one_or_eq_of_monic_dvd_irreducible {r p : ℚ[X]}
    (hr : r.Monic) (hp : p.Monic) (hi : Irreducible p) (hd : r ∣ p) : r = 1 ∨ r = p := by
  rcases hi.dvd_iff.mp hd with hu | hassoc
  · exact Or.inl (hr.isUnit_iff.mp hu)
  · exact Or.inr (Polynomial.eq_of_monic_of_associated hr hp hassoc.symm)

-- The unit has only one monic preimage, whose Möbius value is 1.
example : ∑ᶠ r ∈ {r : ℚ[X] | r.Monic ∧ kappaPow exponents r = 1}, (moebius r : ℂ) = 1 := by
  have h : {r : ℚ[X] | r.Monic ∧ kappaPow exponents r = 1} = {1} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hm, he⟩ => hm.isUnit_iff.mp (isUnit_of_dvd_one ?_), ?_⟩
    · rw [← he]
      exact dvd_kappaPow exponents (fun p _ _ => exponents_ne_zero p) hm
    · rintro rfl
      exact ⟨monic_one, kappaPow_one exponents⟩
  rw [h, finsum_mem_singleton, moebius_one, Int.cast_one]

-- X is below its threshold of 2, so there is no monic preimage.
example : ∑ᶠ r ∈ {r : ℚ[X] | r.Monic ∧ kappaPow exponents r = X}, (moebius r : ℂ) = 0 := by
  classical
  have h : {r : ℚ[X] | r.Monic ∧ kappaPow exponents r = X} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro r ⟨hm, he⟩
    have hd : r ∣ X := he ▸ dvd_kappaPow exponents (fun p _ _ => exponents_ne_zero p) hm
    rcases eq_one_or_eq_of_monic_dvd_irreducible hm monic_X irreducible_X hd with rfl | rfl
    · exact irreducible_X.ne_one (by simpa [kappaPow_one] using he.symm)
    · rw [kappaPow_of_irreducible exponents monic_X irreducible_X] at he
      have hdeg := congrArg natDegree he
      norm_num [exponents, natDegree_pow] at hdeg
  rw [h, finsum_mem_empty]

-- The other linear prime has threshold 1 and contributes its Möbius value -1.
example : ∑ᶠ r ∈ {r : ℚ[X] | r.Monic ∧ kappaPow exponents r = X - C 1}, (moebius r : ℂ) = -1 := by
  classical
  let p : ℚ[X] := X - C 1
  have hpm : p.Monic := monic_X_sub_C 1
  have hpi : Irreducible p := irreducible_X_sub_C 1
  have hne : p ≠ X := by
    intro h
    have hc := congrArg (fun f : ℚ[X] => f.coeff 0) h
    norm_num [p] at hc
  have h : {r : ℚ[X] | r.Monic ∧ kappaPow exponents r = p} = {p} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm, he⟩
      have hd : r ∣ p := he ▸ dvd_kappaPow exponents (fun q _ _ => exponents_ne_zero q) hm
      rcases eq_one_or_eq_of_monic_dvd_irreducible hm hpm hpi hd with rfl | rfl
      · exact (hpi.ne_one (by simpa [kappaPow_one] using he.symm)).elim
      · rfl
    · rintro rfl
      exact ⟨hpm, by rw [kappaPow_of_irreducible exponents hpm hpi]; simp [exponents, hne]⟩
  change (∑ᶠ r ∈ {r : ℚ[X] | r.Monic ∧ kappaPow exponents r = p}, (moebius r : ℂ)) = -1
  rw [h, finsum_mem_singleton, hpi.moebius_eq]
  norm_num

-- Keep a client of the convolution formula as well as its concrete preimage checks.
example (κ : ℚ[X] → ℕ) (hκ : ∀ p : ℚ[X], p.Monic → Irreducible p → κ p ≠ 0)
    {f : ℚ[X]} (hf : f.Monic) :
    monicDirichletConv ({g : ℚ[X] | IsBFree κ g}.indicator 1) (fun g => (moebius g : ℂ)) f =
      ∑ᶠ r ∈ {r : ℚ[X] | r.Monic ∧ kappaPow κ r = f}, (moebius r : ℂ) :=
  monicDirichletConv_bFreeIndicator_moebius κ hκ hf

end MetaMathlibExt.monicDirichletConv_bFreeIndicator_moebius

namespace MathlibExtTest.NumberTheory.FunctionField.BFreeConvolution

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

-- Over 𝔽₂, the only nonzero terms for X² come from 1 and X. The prime X contributes once.
example :
    (∑ᶠ g ∈ {g : (ZMod 2)[X] | g.Monic ∧ g ∣ X ^ 2},
      (moebius g : ℝ) / (Fintype.card (ZMod 2) : ℝ) ^ g.natDegree) = 1 / 2 ∧
    (∏ᶠ p ∈ {p : (ZMod 2)[X] | p.Monic ∧ Irreducible p ∧ p ∣ X ^ 2},
      (1 - 1 / (Fintype.card (ZMod 2) : ℝ) ^ p.natDegree)) = 1 / 2 := by
  classical
  let x : (ZMod 2)[X] := X
  have hi : Irreducible x := irreducible_X
  have hxd : x ∣ x ^ 2 := dvd_pow_self _ (by decide)
  have hcases {g : (ZMod 2)[X]} (hm : g.Monic) (hd : g ∣ x) : g = 1 ∨ g = x := by
    rcases hi.dvd_iff.mp hd with hu | ha
    · exact Or.inl (hm.isUnit_iff.mp hu)
    · exact Or.inr (Polynomial.eq_of_monic_of_associated hm monic_X ha.symm)
  constructor
  · let s : Finset (ZMod 2)[X] := {1, x}
    let w (g : (ZMod 2)[X]) : ℝ := (moebius g : ℝ) / (Fintype.card (ZMod 2) : ℝ) ^ g.natDegree
    change (∑ᶠ g ∈ {g | g.Monic ∧ g ∣ x ^ 2}, w g) = 1 / 2
    rw [finsum_mem_eq_sum_of_subset (t := s)]
    · rw [show s = {1, x} from rfl, Finset.sum_pair hi.ne_one.symm]
      norm_num [w, x, moebius_one, irreducible_X.moebius_eq, ZMod.card]
    · intro g hg
      obtain ⟨⟨hm, hd⟩, hw⟩ := hg
      have hsq : Squarefree g := by
        by_contra hsq
        exact hw (by simp [w, moebius_of_not_squarefree hsq])
      rcases hcases hm ((hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd) with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro g hg
      simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact ⟨monic_one, one_dvd _⟩
      · exact ⟨monic_X, hxd⟩
  · have h : {p : (ZMod 2)[X] | p.Monic ∧ Irreducible p ∧ p ∣ X ^ 2} = {x} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hm, hp, hd⟩ => ?_, fun he => he.symm ▸ ⟨monic_X, hi, hxd⟩⟩
      exact (hcases hm (hp.prime.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
    rw [h, finprod_mem_singleton]
    norm_num [x, ZMod.card]

-- The empty Euler product at f = 1 agrees with its independently known unit term.
example :
    (∑ᶠ g ∈ {g : (ZMod 2)[X] | g.Monic ∧ g ∣ 1},
      (moebius g : ℝ) / (Fintype.card (ZMod 2) : ℝ) ^ g.natDegree) = 1 := by
  have h : {p : (ZMod 2)[X] | p.Monic ∧ Irreducible p ∧ p ∣ 1} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun p hp => hp.2.1.not_isUnit (isUnit_of_dvd_one hp.2.2)
  rw [monic_sum_moebius_div_norm monic_one, h, finprod_mem_empty]

end MathlibExtTest.NumberTheory.FunctionField.BFreeConvolution
