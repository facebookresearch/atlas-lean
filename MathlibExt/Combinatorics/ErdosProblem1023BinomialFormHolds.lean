/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Finset.SubfamilyUnionFree
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import MathlibExt.Combinatorics.SetFamily.UnionFreeCentralBinomial

/-!
# The binomial form of Erdős Problem 1023

The maximum size `F` of a subfamily-union-free family is asymptotically equivalent
to the middle binomial coefficient. The proof combines the middle-layer lower
bound with Kleitman's upper bound for pairwise union-free families.

Source: Erdős Problems #1023, https://www.erdosproblems.com/1023;
Erdős Problems #447 (Kleitman [Kl71]), https://www.erdosproblems.com/447.
-/

@[expose] public section

open Filter
open MathlibExt.Combinatorics.UnionFreeFamiliesErdosProblem447Wanted
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1023Wanted

/-- `F n` is the maximal size of a family of subsets of `{1, …, n}` such
that no set in this family is the union of other members of the family. -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {m | ∃ S ⊆ (Finset.Icc 1 n).powerset, S.SubfamilyUnionFree ∧ S.card = m}

/-- The binomial form for `F` (established). -/
def binomialForm : Prop :=
  (fun n : ℕ => (F n : ℝ)) ~[atTop]
    (fun n : ℕ => (n.choose (n / 2) : ℝ))

private theorem middle_le_F (n : ℕ) : n.choose (n / 2) ≤ F n := by
  classical
  let L := (Finset.Icc 1 n).powersetCard (n / 2)
  have hL : L.SubfamilyUnionFree := by
    intro A hA T hT hne hsup
    obtain ⟨B, hB⟩ := hne
    have hBA : B ⊆ A := hsup ▸ Finset.le_sup (f := id) hB
    have hBF := Finset.mem_erase.mp (hT hB)
    apply hBF.1
    apply Finset.eq_of_subset_of_card_le hBA
    exact (Finset.mem_powersetCard.mp hA).2.trans_le
      (Finset.mem_powersetCard.mp hBF.2).2.ge
  refine le_csSup ⟨(Finset.Icc 1 n).powerset.card, ?_⟩ ⟨L, ?_, hL, ?_⟩
  · rintro m ⟨S, hS, -, rfl⟩
    exact Finset.card_le_card hS
  · intro A hA
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1
  · simp [L]

private theorem F_le_max (n : ℕ) : F n ≤ maxUnionFreeSize n := by
  classical
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, by simp [Finset.SubfamilyUnionFree], rfl⟩
  · rintro m ⟨S, hS, huf, rfl⟩
    let e : Fin n ↪ ℕ := ⟨fun i => i.val + 1, fun i j h => Fin.ext (Nat.add_right_cancel h)⟩
    have hground : (Finset.univ : Finset (Fin n)).map e = Finset.Icc 1 n := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨i, rfl⟩
        change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n
        have := i.isLt
        omega
      · intro hx
        refine ⟨⟨x - 1, by omega⟩, ?_⟩
        change x - 1 + 1 = x
        omega
    let G := (Finset.univ : Finset (Finset (Fin n))).filter fun A => A.map e ∈ S
    have hG : IsUnionFree G := by
      intro A hA B hB C hC _ hAC hBC hU
      have hA' := (Finset.mem_filter.mp hA).2
      have hB' := (Finset.mem_filter.mp hB).2
      have hC' := (Finset.mem_filter.mp hC).2
      have hAC' : A.map e ≠ C.map e := fun h => hAC (Finset.map_injective e h)
      have hBC' : B.map e ≠ C.map e := fun h => hBC (Finset.map_injective e h)
      have hT : {A.map e, B.map e} ⊆ S.erase (C.map e) := by
        intro X hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hAC', hA'⟩
        · exact Finset.mem_erase.mpr ⟨hBC', hB'⟩
      apply huf (C.map e) hC' _ hT (by simp)
      rw [Finset.sup_insert, Finset.sup_singleton]
      change A.map e ∪ B.map e = C.map e
      rw [← Finset.map_union, hU]
    have hcover : S ⊆ G.image (fun A => A.map e) := by
      intro A hA
      have hsub := Finset.mem_powerset.mp (hS hA)
      rw [← hground] at hsub
      obtain ⟨B, -, hB⟩ := Finset.subset_map_iff.mp hsub
      refine Finset.mem_image.mpr ⟨B, ?_, hB.symm⟩
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, ← hB]
      exact hA
    calc S.card ≤ (G.image (fun A => A.map e)).card := Finset.card_le_card hcover
      _ ≤ G.card := Finset.card_image_le
      _ ≤ maxUnionFreeSize n := by
        refine le_csSup ⟨Fintype.card (Finset (Fin n)), ?_⟩ ⟨G, hG, rfl⟩
        rintro k ⟨H, -, rfl⟩
        exact Finset.card_le_univ H

/--
Resolved true: binomialForm follows from Kleitman's 447 bound plus the middle-layer lower bound
(SubfamilyUnionFree forbids A = union of a nonempty subfamily of other members, so an antichain
qualifies); exactAsymptotic (c = sqrt(2/pi)) and thetaBound follow from Stirling. All three
targets hold. This records external mathematics; no external Lean proof was replayed or imported
by this migration. This target holds: F(n) ~ binom(n, floor(n/2)): upper bound from Kleitman's
solution of Erdős Problem 447 (a family with no member a union of others has no A ∪ B = C),
lower bound from the middle layer; recorded at erdosproblems.com/1023 and /447. Source: Erdős
Problems #1023, https://www.erdosproblems.com/1023; Erdős Problems #447 (Kleitman [Kl71]),
https://www.erdosproblems.com/447. Moved from `OpenConjectures/Combinatorics/ErdosProblem1023`.
-/
public theorem binomialForm_holds : binomialForm := by
  have hpos (n : ℕ) : (0 : ℝ) < n.choose (n / 2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  apply (Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun n => (hpos n).ne')).mpr
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun n => ?_, fun x hx => ?_⟩
  · apply hx.trans_le
    apply (le_div_iff₀ (hpos n)).mpr
    rw [one_mul]
    change (n.choose (n / 2) : ℝ) ≤ (F n : ℝ)
    exact_mod_cast middle_le_F n
  · filter_upwards
      [maxUnionFreeSizeCentralBinomial_holds
        ((x - 1) / 2) (by linarith)] with n hn
    apply (div_lt_iff₀ (hpos n)).mpr
    have hF : (F n : ℝ) ≤ maxUnionFreeSize n := by
      exact_mod_cast F_le_max n
    exact (hF.trans hn).trans_lt (mul_lt_mul_of_pos_right (by linarith) (hpos n))

end MathlibExt.Combinatorics.ErdosProblem1023Wanted
