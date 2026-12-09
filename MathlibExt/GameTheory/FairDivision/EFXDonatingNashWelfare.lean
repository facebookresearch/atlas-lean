/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare
public import MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EFX with high Nash welfare by donating items

WORK IN PROGRESS
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.EFXDonatingNashWelfare

open Finset
open scoped NNReal
open MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*}

/-! ### Bundle values -/

section Values

variable {v : ι → γ → ℝ}

private theorem bundleValue_nonneg (hv : ∀ i g, 0 ≤ v i g) (a : ι) (S : Finset γ) :
    0 ≤ bundleValue v a S :=
  sum_nonneg fun g _ => hv a g

private theorem bundleValue_mono (hv : ∀ i g, 0 ≤ v i g) (a : ι) {S T : Finset γ}
    (h : S ⊆ T) : bundleValue v a S ≤ bundleValue v a T :=
  sum_le_sum_of_subset_of_nonneg h fun g _ _ => hv a g

private theorem bundleValue_union [DecidableEq γ] (a : ι) {S T : Finset γ} (h : Disjoint S T) :
    bundleValue v a (S ∪ T) = bundleValue v a S + bundleValue v a T :=
  sum_union h

private theorem bundleValue_sdiff [DecidableEq γ] (a : ι) {S T : Finset γ} (h : S ⊆ T) :
    bundleValue v a (T \ S) = bundleValue v a T - bundleValue v a S := by
  rw [eq_sub_iff_add_eq, bundleValue, bundleValue, bundleValue, sum_sdiff h]

private theorem mem_bundle' [Fintype γ] {κ : Type*} [DecidableEq κ] (A : γ → κ) (k : κ) (g : γ) :
    g ∈ bundle A k ↔ A g = k := by
  simp [bundle]

end Values

variable [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]

/-! ### Moving trimmed bundles along a matching -/

section Path

variable {v : ι → γ → ℝ} {X : γ → ι}

-- `a` holds bundle `b` in the matching `M`.
private def Holds (M : ι → Option ι) (b a : ι) : Prop := M a = some b

-- The bundles reached from `j` by passing repeatedly from a bundle to its holder.
private noncomputable def chain (M : ι → Option ι) (j : ι) : Finset ι := by
  classical
  exact univ.filter fun b => Relation.ReflTransGen (Holds M) j b

omit [DecidableEq ι] [DecidableEq γ] [Fintype γ] in
private theorem mem_chain {M : ι → Option ι} {j b : ι} :
    b ∈ chain M j ↔ Relation.ReflTransGen (Holds M) j b := by
  classical
  simp [chain]

-- If the holder of bundle `j` is not `j`, and every bundle that nobody holds is untouched, then
-- giving up the trimmed bundle `Z j` costs agent `j` less than half of its value at a maximum
-- Nash welfare allocation `X` in which every agent has positive value: otherwise moving the
-- trimmed bundles of the chain of holders from `j` would raise the Nash welfare.
private theorem half_le (hv : ∀ i g, 0 ≤ v i g) (hX : IsMaxNashWelfare v X)
    (hpos : ∀ i, 0 < value v X i) (Z : ι → Finset γ) (M : ι → Option ι)
    (hsub : ∀ b, Z b ⊆ bundle X b)
    (hinj : ∀ a a' b, M a = some b → M a' = some b → a = a')
    (hedge : ∀ a b, M a = some b → b ≠ a → bundleValue v a (Z a) < bundleValue v a (Z b))
    (hfree : ∀ b, (∀ a, M a ≠ some b) → Z b = bundle X b)
    {i j : ι} (hij : i ≠ j) (hMi : M i = some j) :
    value v X j ≤ 2 * bundleValue v j (Z j) := by
  classical
  by_contra hlt
  push Not at hlt
  set T := chain M j with hT
  -- Structure of the chain.
  have hjT : j ∈ T := mem_chain.2 Relation.ReflTransGen.refl
  have hclosed : ∀ a b, b ∈ T → M a = some b → a ∈ T := fun a b hb hab =>
    mem_chain.2 ((mem_chain.1 hb).tail hab)
  have hback : ∀ a ∈ T, a ≠ j → ∃ b ∈ T, M a = some b := by
    intro a ha hne
    rcases Relation.ReflTransGen.cases_tail (mem_chain.1 ha) with h | ⟨b, hb, hab⟩
    · exact absurd h hne
    · exact ⟨b, mem_chain.2 hb, hab⟩
  -- Holders.
  let held : ι → Prop := fun b => ∃ a, M a = some b
  have hjheld : held j := ⟨i, hMi⟩
  let holder : ι → ι := fun b => if h : held b then Classical.choose h else b
  have hholder : ∀ b, held b → M (holder b) = some b := fun b hb => by
    simp only [holder, hb, ↓reduceDIte]
    exact Classical.choose_spec hb
  have hholder_eq : ∀ a b, M a = some b → holder b = a := fun a b hab =>
    hinj _ _ _ (hholder b ⟨a, hab⟩) hab
  -- The new allocation: every held trimmed bundle of the chain goes to its holder.
  let moved : γ → Prop := fun g => X g ∈ T ∧ held (X g) ∧ g ∈ Z (X g)
  let Y : γ → ι := fun g => if moved g then holder (X g) else X g
  -- The goods that agent `a` receives.
  let gain : ι → Finset γ := fun a => (M a).elim ∅ fun b => if b ∈ T then Z b else ∅
  let lose : ι → Finset γ := fun a => if a ∈ T ∧ held a then Z a else ∅
  have hbundleY : ∀ a, bundle Y a = (bundle X a \ lose a) ∪ gain a := by
    intro a
    ext g
    simp only [mem_bundle', mem_union, mem_sdiff, Y]
    by_cases hm : moved g
    · simp only [hm, ↓reduceIte]
      obtain ⟨hXT, hheld, hgZ⟩ := hm
      constructor
      · intro h
        right
        have hMa : M a = some (X g) := h ▸ hholder _ hheld
        simp [gain, hMa, hXT, hgZ]
      · rintro (⟨hXa, hl⟩ | hgain)
        · exfalso
          apply hl
          subst hXa
          simp [lose, hXT, hheld, hgZ]
        · cases hMa : M a with
          | none => simp [gain, hMa] at hgain
          | some b =>
            simp only [gain, hMa, Option.elim] at hgain
            split_ifs at hgain with hbT
            · have hXb : X g = b := (mem_bundle' X b g).1 (hsub b hgain)
              subst hXb
              exact hholder_eq a _ hMa
            · simp at hgain
    · simp only [hm, ↓reduceIte]
      constructor
      · intro hXa
        left
        refine ⟨hXa, fun hl => hm ?_⟩
        subst hXa
        simp only [lose] at hl
        split_ifs at hl with h
        · exact ⟨h.1, h.2, hl⟩
        · simp at hl
      · rintro (⟨hXa, -⟩ | hgain)
        · exact hXa
        · exfalso
          cases hMa : M a with
          | none => simp [gain, hMa] at hgain
          | some b =>
            simp only [gain, hMa, Option.elim] at hgain
            split_ifs at hgain with hbT
            · have hXb : X g = b := (mem_bundle' X b g).1 (hsub b hgain)
              exact hm ⟨hXb ▸ hbT, hXb ▸ ⟨a, hMa⟩, hXb ▸ hgain⟩
            · simp at hgain
  have hlose_sub : ∀ a, lose a ⊆ bundle X a := fun a => by
    simp only [lose]
    split_ifs
    · exact hsub a
    · exact empty_subset _
  have hdisj : ∀ a, Disjoint (bundle X a \ lose a) (gain a) := by
    intro a
    rw [Finset.disjoint_left]
    intro g hg hgain
    obtain ⟨hgX, hgl⟩ := mem_sdiff.1 hg
    cases hMa : M a with
    | none => simp [gain, hMa] at hgain
    | some b =>
      simp only [gain, hMa, Option.elim] at hgain
      split_ifs at hgain with hbT
      · have hXb : X g = b := (mem_bundle' X b g).1 (hsub b hgain)
        have hXa : X g = a := (mem_bundle' X a g).1 hgX
        have hab : a = b := hXa.symm.trans hXb
        subst hab
        have hh : held a := ⟨a, hMa⟩
        exact hgl (by simp [lose, hbT, hh, hgain])
      · simp at hgain
  have hvalueY : ∀ a, value v Y a =
      value v X a - bundleValue v a (lose a) + bundleValue v a (gain a) := by
    intro a
    rw [value, hbundleY, bundleValue_union a (hdisj a), bundleValue_sdiff a (hlose_sub a)]
    rfl
  -- Agents outside the chain keep their bundles.
  have hout : ∀ a, a ∉ T → value v Y a = value v X a := by
    intro a ha
    have hl : lose a = ∅ := by simp [lose, ha]
    have hg : gain a = ∅ := by
      cases hMa : M a with
      | none => simp [gain, hMa]
      | some b =>
        have hbT : b ∉ T := fun hb => ha (hclosed a b hb hMa)
        simp [gain, hMa, hbT]
    rw [hvalueY, hl, hg]
    simp [bundleValue]
  -- Agents of the chain other than `j` do not lose, and those whose own bundle is free gain more
  -- than their value.
  have hin : ∀ a ∈ T, a ≠ j →
      value v X a ≤ value v Y a ∧ (¬ held a → 2 * value v X a < value v Y a) := by
    intro a ha hne
    obtain ⟨b, hbT, hMa⟩ := hback a ha hne
    have hg : gain a = Z b := by simp [gain, hMa, hbT]
    by_cases hh : held a
    · have hl : lose a = Z a := by simp [lose, ha, hh]
      refine ⟨?_, fun h => absurd hh h⟩
      rw [hvalueY, hl, hg]
      by_cases hba : b = a
      · subst hba
        linarith
      · linarith [hedge a b hMa hba]
    · have hl : lose a = ∅ := by simp [lose, hh]
      have hba : b ≠ a := fun hba => hh ⟨a, hba ▸ hMa⟩
      have hZa : Z a = bundle X a := hfree a fun a' ha' => hh ⟨a', ha'⟩
      have h1 := hedge a b hMa hba
      rw [hZa] at h1
      have h0 : bundleValue v a ∅ = 0 := bundleValue_empty v a
      have hval : value v Y a = value v X a + bundleValue v a (Z b) := by
        rw [hvalueY, hl, hg, h0, sub_zero]
      refine ⟨?_, fun _ => ?_⟩
      · rw [hval]
        linarith [bundleValue_nonneg hv a (Z b)]
      · rw [hval]
        have : value v X a = bundleValue v a (bundle X a) := rfl
        linarith
  -- The value of `j`.
  have hlj : lose j = Z j := by simp [lose, hjT, hjheld]
  have hNW : nashWelfare v X < nashWelfare v Y := by
    by_cases hcyc : ∃ b ∈ T, M j = some b
    · -- `j` receives a bundle of the chain: everybody weakly gains and `j` strictly.
      obtain ⟨b, hbT, hMj⟩ := hcyc
      have hbj : b ≠ j := by
        rintro rfl
        exact hij (hinj _ _ _ hMi hMj)
      have hg : gain j = Z b := by simp [gain, hMj, hbT]
      have hjlt : value v X j < value v Y j := by
        rw [hvalueY, hlj, hg]
        linarith [hedge j b hMj hbj]
      apply Finset.prod_lt_prod₀ (fun a _ => hpos a) (fun a _ => ?_) ⟨j, mem_univ _, hjlt⟩
      by_cases ha : a ∈ T
      · by_cases haj : a = j
        · exact haj ▸ hjlt.le
        · exact (hin a ha haj).1
      · exact (hout a ha).ge
    · -- Otherwise `j` only gives up its trimmed bundle, and some agent of the chain gains more
      -- than twice its value.
      push Not at hcyc
      have hgj : gain j = ∅ := by
        cases hMj : M j with
        | none => simp [gain, hMj]
        | some b =>
          simp only [gain, hMj, Option.elim]
          split_ifs with hb
          · exact absurd hMj (hcyc b hb)
          · rfl
      have hYj : value v Y j = value v X j - bundleValue v j (Z j) := by
        rw [hvalueY, hlj, hgj, bundleValue_empty, add_zero]
      -- A gainer: an agent of the chain, other than `j`, whose own bundle nobody holds.
      obtain ⟨g, hgT, hgj', hgfree⟩ : ∃ g ∈ T, g ≠ j ∧ ¬ held g := by
        by_contra hno
        push Not at hno
        let D := T.filter fun a => ∃ b ∈ T, M a = some b
        have hD : D ⊆ T.erase j := by
          intro a ha
          obtain ⟨haT, b, hbT, hMa⟩ := mem_filter.1 ha
          refine mem_erase.2 ⟨?_, haT⟩
          rintro rfl
          exact hcyc b hbT hMa
        have hcard : T.card ≤ D.card := by
          refine Finset.card_le_card_of_injOn holder (fun b hb => ?_) (fun b hb b' hb' h => ?_)
          · have hbh : held b := by
              by_cases hbj : b = j
              · exact hbj ▸ hjheld
              · exact hno b hb hbj
            exact mem_filter.2 ⟨hclosed _ b hb (hholder b hbh), b, hb, hholder b hbh⟩
          · have hbh : held b := by
              by_cases hbj : b = j
              · exact hbj ▸ hjheld
              · exact hno b hb hbj
            have hbh' : held b' := by
              by_cases hbj : b' = j
              · exact hbj ▸ hjheld
              · exact hno b' hb' hbj
            have := hholder b hbh
            rw [h, hholder b' hbh'] at this
            exact (Option.some_injective _ this).symm
        have h1 := card_erase_lt_of_mem hjT
        have h2 := card_le_card hD
        omega
      have hgain := (hin g hgT hgj').2 hgfree
      -- Compare the products.
      have hrest : ∏ a ∈ (univ.erase g).erase j, value v X a ≤
          ∏ a ∈ (univ.erase g).erase j, value v Y a := by
        refine Finset.prod_le_prod₀ (fun a _ => (hpos a).le) fun a ha => ?_
        have haj : a ≠ j := (mem_erase.1 ha).1
        by_cases haT : a ∈ T
        · exact (hin a haT haj).1
        · exact (hout a haT).ge
      have hjg : j ∈ univ.erase g := mem_erase.2 ⟨hgj'.symm, mem_univ _⟩
      have hsplit : ∀ f : ι → ℝ, ∏ a, f a = (∏ a ∈ (univ.erase g).erase j, f a) * f j * f g := by
        intro f
        rw [prod_erase_mul _ _ hjg, prod_erase_mul _ _ (mem_univ g)]
      rw [nashWelfare, nashWelfare, hsplit, hsplit (value v Y)]
      have hrest_pos : 0 < ∏ a ∈ (univ.erase g).erase j, value v X a :=
        prod_pos fun a _ => hpos a
      have hpair : value v X j * value v X g < value v Y j * value v Y g := by
        rw [hYj]
        have hj0 := hpos j
        have hg0 := hpos g
        nlinarith
      have hYpair_pos : 0 < value v Y j * value v Y g := (mul_pos (hpos j) (hpos g)).trans hpair
      calc (∏ a ∈ (univ.erase g).erase j, value v X a) * value v X j * value v X g
          = (∏ a ∈ (univ.erase g).erase j, value v X a) * (value v X j * value v X g) := by ring
        _ < (∏ a ∈ (univ.erase g).erase j, value v X a) * (value v Y j * value v Y g) :=
            mul_lt_mul_of_pos_left hpair hrest_pos
        _ ≤ (∏ a ∈ (univ.erase g).erase j, value v Y a) * (value v Y j * value v Y g) :=
            mul_le_mul_of_nonneg_right hrest hYpair_pos.le
        _ = _ := by ring
  -- Every agent keeps a positive value, so the new allocation contradicts maximality.
  have hYpos : ∀ a, 0 < value v Y a := by
    intro a
    by_cases ha : a ∈ T
    · by_cases haj : a = j
      · subst haj
        rw [hvalueY, hlj]
        have := bundleValue_nonneg hv a (gain a)
        have := bundleValue_nonneg hv a (Z a)
        linarith
      · exact (hpos a).trans_le (hin a ha haj).1
    · exact (hout a ha) ▸ hpos a
  have hall : ∀ C : γ → ι, (∀ a, 0 < value v C a) → positiveAgents v C = univ := fun C hC => by
    ext a
    simp [mem_positiveAgents, hC a]
  have hle := (hX Y).2 (by rw [hall Y hYpos, hall X hpos])
  rw [positiveWelfare_eq_nashWelfare v Y hYpos, positiveWelfare_eq_nashWelfare v X hpos] at hle
  exact absurd hle (not_le.2 hNW)

end Path

end MathlibExt.GameTheory.FairDivision.EFXDonatingNashWelfare
