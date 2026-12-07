/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.ArithmeticalStructureCoconutTree

/-!
# Tests for smooth arithmetical structures on coconut trees
-/

open MetaMathlibExt

private theorem adj_leaf_path {p s : ℕ} (j : Fin s) (i : Fin p) :
    (coconutTree p s).Adj (.inr j) (.inl i) ↔ i.val + 1 = p := by
  rw [SimpleGraph.adj_comm, coconutTree_adj_inl_inr]

-- The leaf labels 2, 3, 3 have collective gcd one even though two coincide.
example {g : ℕ} (h₂ : g ∣ 2) (h₃ : g ∣ 3) : g = 1 := by
  let d : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim (fun _ => 2) ![3, 2, 2]
  let r : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim ![2, 4, 6] ![2, 3, 3]
  have ha : IsArithmeticalStructure (coconutTree 3 3) d r := by
    refine isArithmeticalStructure_iff_fintype.mpr ⟨by decide, by decide, ?_, ?_⟩
    · intro v
      rw [Fintype.sum_sum_type]
      rcases v with i | i <;> fin_cases i <;>
        simp [Fin.sum_univ_three, d, r, coconutTree_adj_inl_inl, coconutTree_adj_inl_inr,
          coconutTree_not_adj_inr_inr, adj_leaf_path]
    · intro k hk
      have hd : k ∣ Nat.gcd 2 3 := Nat.dvd_gcd (hk (.inl 0)) (hk (.inr 1))
      exact Nat.dvd_one.mp hd
  have h : IsSmoothCoconut 3 3 d r := (ha.isSmoothCoconut_iff (by decide)).mpr
    ⟨by decide, (ha.coconut_tfae.out 1 3).mp (by decide)⟩
  apply h.eq_one_of_dvd_leaves
  intro j
  fin_cases j <;> first | exact h₂ | exact h₃

-- With no leaves, a smooth structure would make zero equal to one.
example {p : ℕ} {d r : Fin p ⊕ Fin 0 → ℕ} : ¬ IsSmoothCoconut p 0 d r := by
  intro h
  exact Nat.zero_ne_one (h.eq_one_of_dvd_leaves (g := 0) fun j => Fin.elim0 j)

private abbrev onePathD : Fin 1 ⊕ Fin 2 → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)

private abbrev onePathLabels : Fin 1 ⊕ Fin 2 → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

private theorem onePathSmooth : IsSmoothCoconut 1 2 onePathD onePathLabels := by
  have ha : IsArithmeticalStructure (coconutTree 1 2) onePathD onePathLabels := by
    refine isArithmeticalStructure_iff_fintype.mpr
      ⟨by decide, by decide, ?_, fun g hg => Nat.dvd_one.mp (hg (.inr 0))⟩
    intro v
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
    rcases v with i | i <;> fin_cases i <;>
      simp [onePathD, onePathLabels, coconutTree_adj_inl_inr, coconutTree_not_adj_inr_inr,
        adj_leaf_path]
  have hm := (ha.coconut_tfae.out 1 3).mp (by decide)
  exact (ha.isSmoothCoconut_iff (by decide)).mpr ⟨by decide, hm⟩

-- When p = 1 the centre has no predecessor, and the leaf sum equals the centre's r-label.
example : ∃ d r : Fin 1 ⊕ Fin 2 → ℕ,
    IsSmoothCoconut 1 2 d r ∧ d (.inl 0) ≤ 1 ∧ (∑ j, r (.inr j)) ≤ r (.inl 0) := by
  have hcenter : onePathD (.inl 0) ≤ 1 := onePathSmooth.center_le_one_of_two (by decide)
  refine ⟨onePathD, onePathLabels, onePathSmooth, hcenter, Nat.le_of_not_gt ?_⟩
  intro hsum
  exact (Nat.not_lt_of_ge hcenter) ((onePathSmooth.one_lt_center_iff (by decide)).mpr hsum)

-- The equal leaf sum and centre label give the immediate-stop boundary case.
example : 1 = euclideanChainLength 2 2 - 1 := by
  simpa [Fin.sum_univ_two, onePathLabels] using
    onePathSmooth.eq_euclideanChainLength_sub_one (by decide)

private abbrev twoPathLabels : Fin 2 ⊕ Fin 3 → ℕ := Sum.elim ![1, 2] (fun _ => 1)

private theorem twoPathArith :
    IsArithmeticalStructure (coconutTree 2 3) (fun _ => 2) twoPathLabels := by
  refine isArithmeticalStructure_iff_fintype.mpr
    ⟨by decide, by decide, ?_, fun g hg => Nat.dvd_one.mp (hg (.inr 0))⟩
  intro v
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
  rcases v with i | i <;> fin_cases i <;>
    simp [twoPathLabels, coconutTree_adj_inl_inl, coconutTree_adj_inl_inr,
      coconutTree_not_adj_inr_inr, adj_leaf_path]

private theorem twoPathSmooth : IsSmoothCoconut 2 3 (fun _ => 2) twoPathLabels := by
  exact (twoPathArith.isSmoothCoconut_iff (by decide)).mpr
    ⟨by decide, (twoPathArith.coconut_tfae.out 1 3).mp (fun _ _ => le_rfl)⟩

-- On a two-vertex path the first r-label is strictly below the centre's r-label.
example : ∃ d r : Fin 2 ⊕ Fin 3 → ℕ,
    IsSmoothCoconut 2 3 d r ∧ r (.inl 1) < ∑ j, r (.inr j) ∧ r (.inl 0) < r (.inl 1) := by
  have hmono := ((twoPathArith.isSmoothCoconut_iff (by decide)).mp twoPathSmooth).2
  exact ⟨fun _ => 2, twoPathLabels, twoPathSmooth,
    (twoPathSmooth.one_lt_center_iff (by decide)).mp (by decide),
    hmono (show (0 : Fin 2) < 1 by decide)⟩

-- Unlike the equal-argument case, this chain has an intermediate nonzero remainder.
example : euclideanChainLength 3 2 - 1 = 2 := by
  simp [euclideanChainLength_of_ne_zero, euclideanChainLength_zero]

example : 2 = euclideanChainLength 3 2 - 1 := by
  simpa [Fin.sum_univ_three, twoPathLabels] using
    twoPathSmooth.eq_euclideanChainLength_sub_one (by decide)

-- The gaps can increase even when the central d-label is one.
example : ∃ d r : Fin 3 ⊕ Fin 3 → ℕ,
    IsArithmeticalStructure (coconutTree 3 3) d r ∧ d (.inl 2) = 1 ∧
      StrictMono (fun i : Fin 3 => r (.inl i)) ∧
      (r (.inl 1) : ℤ) - r (.inl 0) ≤ (r (.inl 2) : ℤ) - r (.inl 1) := by
  let d : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim ![2, 3, 1] (fun _ => 5)
  let r : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim ![1, 2, 5] (fun _ => 1)
  have h : IsArithmeticalStructure (coconutTree 3 3) d r := by
    refine isArithmeticalStructure_iff_fintype.mpr
      ⟨by decide, by decide, ?_, fun g hg => Nat.dvd_one.mp (hg (.inr 0))⟩
    intro v
    rw [Fintype.sum_sum_type]
    rcases v with i | i <;> fin_cases i <;>
      simp [Fin.sum_univ_three, d, r, coconutTree_adj_inl_inl, coconutTree_adj_inl_inr,
        coconutTree_not_adj_inr_inr, adj_leaf_path]
  have hd : ∀ i : Fin 3, i.val + 1 < 3 → 2 ≤ d (.inl i) := by decide
  refine ⟨d, r, h, rfl, (h.coconut_tfae.out 1 3).mp hd, ?_⟩
  have hgaps := (h.coconut_tfae.out 1 2).mp hd
  exact hgaps.2 0 (by decide)
