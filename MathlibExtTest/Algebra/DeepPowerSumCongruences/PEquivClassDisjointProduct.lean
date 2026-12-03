/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClassDisjointProduct
import Mathlib.Tactic.NormNum

/-! # Tests for disjoint products of $p$-equivalence class sums -/

open MetaMathlibExt

private def doubleOne : Nat.Partition (({1, 1} : Multiset ℕ).sum) :=
  ⟨{1, 1}, by decide, by decide⟩

private def singleTwo : Nat.Partition (({1, 1} : Multiset ℕ).sum) :=
  ⟨{2}, by decide, by decide⟩

private def singleThree : Nat.Partition (({3} : Multiset ℕ).sum) :=
  ⟨{3}, by decide, by decide⟩

private theorem class_doubleOne : pEquivClass 2 ({1, 1} : Multiset ℕ) = {doubleOne, singleTwo} := by
  classical
  have hall : (Finset.univ : Finset (({1, 1} : Multiset ℕ).sum.Partition)) =
      {doubleOne, singleTwo} := by
    symm
    apply Finset.eq_univ_of_forall
    intro a
    have hsum : a.parts.sum = 2 := a.parts_sum
    by_cases h2 : 2 ∈ a.parts
    · have h := congrArg Multiset.sum (Multiset.cons_erase h2)
      rw [Multiset.sum_cons, hsum] at h
      have hz : (a.parts.erase 2).sum = 0 := by omega
      have he : a.parts.erase 2 = 0 := Multiset.eq_zero_of_forall_notMem fun u hu =>
        (Nat.ne_of_gt (a.parts_pos (Multiset.mem_of_mem_erase hu)))
          (Multiset.sum_eq_zero_iff.mp hz u hu)
      have ha : a = singleTwo := Nat.Partition.ext (by
        change a.parts = 2 ::ₘ 0
        simpa only [he] using (Multiset.cons_erase h2).symm)
      simp [ha]
    · have hparts : a.parts = Multiset.replicate a.parts.card 1 :=
        Multiset.eq_replicate_card.mpr fun u hu => by
          have hpos := a.parts_pos hu
          have hle : u ≤ 2 := a.le_of_mem_parts hu
          have hne : u ≠ 2 := fun he => h2 (he ▸ hu)
          omega
      have he := congrArg Multiset.sum hparts
      simp only [hsum, Multiset.sum_replicate, nsmul_eq_mul, mul_one] at he
      change 2 = a.parts.card at he
      have ha : a = doubleOne := Nat.Partition.ext (hparts.trans (by rw [← he]; rfl))
      simp [ha]
  have he : Relation.EqvGen (IsPSplitting 2) singleTwo.parts ({1, 1} : Multiset ℕ) :=
    (Relation.EqvGen.rel _ _ (isPSplitting_replicate_singleton 2 (u := 1) le_rfl)).symm
  rw [pEquivClass, hall]
  exact Finset.filter_eq_self.mpr fun a ha => by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Relation.EqvGen.refl _
    · rwa [Finset.mem_singleton.mp ha]

private theorem class_singleThree : pEquivClass 2 ({3} : Multiset ℕ) = {singleThree} := by
  classical
  have invariant {s t : Multiset ℕ} (h : Relation.EqvGen (IsPSplitting 2) s t) :
      s = {3} ↔ t = {3} := by
    induction h with
    | rel s t h =>
      obtain ⟨u, hu, hm, rfl⟩ := h
      constructor
      · intro h
        have hc := congrArg Multiset.card h
        simp at hc
      · intro h
        subst t
        have hmul : 2 * u = 3 := Multiset.mem_singleton.mp hm
        omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  ext a
  simp only [pEquivClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => Nat.Partition.ext ((invariant h).mpr rfl),
    fun ha => ha ▸ Relation.EqvGen.refl _⟩

private noncomputable def atOnes := MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))

private theorem eval_doubleOne : atOnes (pEquivClassSum (Fin 2) 2 {1, 1}) = 1 := by
  have hne : doubleOne ≠ singleTwo := by decide
  rw [pEquivClassSum, class_doubleOne, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton]
  norm_num [atOnes, doubleOne, singleTwo, MvPolynomial.smul_eval, MvPolynomial.psum,
    Finset.sum_const, Multiset.toFinset_cons]

private theorem eval_singleThree : atOnes (pEquivClassSum (Fin 2) 2 {3}) = 2 / 3 := by
  rw [pEquivClassSum, class_singleThree, Finset.sum_singleton]
  norm_num [atOnes, singleThree, MvPolynomial.smul_eval, MvPolynomial.psum, Finset.sum_const]

-- Both sides are nonempty. At p = 2, (1,1) and (2) have opposite signs; the
-- independent class enumeration above gives 2 - 1 = 1 at (x₀, x₁) = (1, 1).
example : atOnes (pEquivClassSum (Fin 2) 2 ({1, 1} + {3})) = 2 / 3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := (pEquivClassSum_add_of_disjoint (Fin 2) (p := 2)
    (s := {1, 1}) (t := {3}) (by decide) (by decide) (by decide)).1
  rw [h, map_mul, eval_doubleOne, eval_singleThree, one_mul]

-- The distinct-part product must keep both copies of 1, not collapse them to one.
example : atOnes (pEquivClassSum (Fin 2) 2 {1, 1, 3}) = 2 / 3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := (pEquivClassSum_add_of_disjoint (Fin 2) (p := 2)
    (s := {1, 1, 3}) (t := 0) (by decide) (by decide) (by decide)).2
  have hsupport : ({1, 1, 3} : Multiset ℕ).toFinset = {1, 3} := by decide
  rw [h, hsupport, Finset.prod_insert (by decide), Finset.prod_singleton]
  have h₁ : Multiset.replicate (({1, 1, 3} : Multiset ℕ).count 1) 1 = {1, 1} := by decide
  have h₃ : Multiset.replicate (({1, 1, 3} : Multiset ℕ).count 3) 3 = {3} := by decide
  rw [h₁, h₃, map_mul, eval_doubleOne, eval_singleThree, one_mul]

-- Empty multisets and even an empty finite variable set are allowed.
example : pEquivClassSum (Fin 0) 2 0 = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using (pEquivClassSum_add_of_disjoint (Fin 0) (p := 2)
    (s := 0) (t := 0) (by simp) (by simp) (by simp)).2
