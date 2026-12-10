/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare
public import MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.GameTheory.FairDivision.PositiveGoods
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EFX with high Nash welfare by donating items

With additive valuations, a maximum Nash welfare allocation can be trimmed into a partial
allocation that is EFX and Pareto optimal among the allocations of the goods it keeps, losing at
most a factor `2 ^ (1 - 1 / n)` of Nash welfare (`exists_isEFX_subset_nashWelfare`), and this
factor cannot be improved (`exists_isEFX_nashWelfare_le`).

## Main results

* `exists_isEFX_subset_nashWelfare`: EFX with high Nash welfare by donating items.
* `exists_isEFX_nashWelfare_le`: the factor `2 ^ (1 - 1/n)` cannot be improved.

## Implementation notes

The proof follows Caragiannis, Gravin and Huang's Algorithm 1, in a form driven by invariants (the
source also shows that the algorithm runs in polynomial time, which is not stated here). A
state consists of trimmed bundles `Z b ⊆ X b`, one per agent `b` of the maximum Nash welfare
allocation `X`, and a partial matching of the agents to them. Every matched pair is an edge of
their EFX feasibility graph: the bundle is EFX-feasible for the agent and, unless it is the agent's
own, better for the agent than its own trimmed bundle. The invariants also ask that every bundle
nobody holds be untouched, that every agent value its own trimmed bundle at least half as much as
its bundle in `X`, and that some bundle be untouched. From an unmatched agent `i`, a step
* matches `i` to a free bundle that is an edge for it, or
* gives `i` back its own bundle, if that bundle is EFX-feasible for `i`, or
* otherwise removes from some bundle `Z j` the good `c` for which `Z j \ {c}` is worth the most to
  `i`, and matches `i` to it in place of its holder (the source's robust demand).

Each step decreases the goods left, then the agents not matched to their own bundles, then the
unmatched agents, in lexicographic order.

The half bound for a trimmed bundle `Z j` (the source's Lemma 2) does not decompose the matchings
into paths and cycles. It follows the chain of holders from `Z j`: the agent holding it, the agent
holding that agent's bundle, and so on. If `Z j` were worth less than half of `X j` to `j`, every
held trimmed bundle of the chain could move to its holder. If `j` itself holds a bundle of the
chain, then `j` gains strictly and nobody loses. Otherwise `j` keeps more than half of its value,
and a count shows that some agent of the chain other than `j` has an own bundle that nobody holds;
that agent keeps its whole bundle and gains a better one, so its value more than doubles. Either
way the Nash welfare would increase.

At the end every agent is matched. Moving every trimmed bundle along the matching would be a
Pareto improvement of `X` unless every agent holds its own bundle
(`isParetoOptimal_of_isMaxNashWelfare`). The bound follows from the half invariant and the untouched
bundle. When some agent has value `0` at `X`, every allocation has Nash welfare `0`, and the empty
partial allocation works.

The lower bound uses the source's instance: `n - 1` large goods worth `1` to everyone, one good
worth `1 - ε` to each agent, and small goods. In an EFX partial allocation some agent gets no large
good, and its value is below `1`; so an agent with a large good holds nothing else, and every agent
has value at most `1`. The allocation of the source's proof has Nash welfare at least
`2 ^ (1 - 1/n) (1 - ε)`, since `(2 - ε) ^ (n - 1) (1 - ε) ≥ 2 ^ (n - 1) (1 - ε) ^ n`; the source's
step at this point uses a reversed Bernoulli inequality.

## References

* I. Caragiannis, N. Gravin and X. Huang, *Envy-freeness up to any item with high Nash welfare:
  the virtue of donating items*, EC 2019; numbering of arXiv:1902.04319v1 (the version read),
  <https://arxiv.org/abs/1902.04319>: §3, Theorem 1; §4, Algorithm 1, Lemmas 1 and 2, Claim 6
  and Theorem 2.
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

private theorem bundleValue_union [DecidableEq γ] (a : ι) {S T : Finset γ} (h : Disjoint S T) :
    bundleValue v a (S ∪ T) = bundleValue v a S + bundleValue v a T :=
  sum_union h

private theorem bundleValue_sdiff [DecidableEq γ] (a : ι) {S T : Finset γ} (h : S ⊆ T) :
    bundleValue v a (T \ S) = bundleValue v a T - bundleValue v a S := by
  rw [eq_sub_iff_add_eq, bundleValue, bundleValue, bundleValue, sum_sdiff h]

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

omit [DecidableEq γ] in
-- If the holder of bundle `j` is not `j`, and every bundle that nobody holds is untouched, then
-- the trimmed bundle `Z j` keeps at least half of agent `j`'s value at a maximum Nash welfare
-- allocation `X` in which every agent has positive value: otherwise moving the trimmed bundles of
-- the chain of holders from `j` would raise the Nash welfare.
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
    simp only [bundle, mem_filter, mem_univ, true_and, mem_union, mem_sdiff, Y]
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
            · have hXb : X g = b := (mem_filter.1 (hsub b hgain)).2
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
            · have hXb : X g = b := (mem_filter.1 (hsub b hgain)).2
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
      · have hXb : X g = b := (mem_filter.1 (hsub b hgain)).2
        have hXa : X g = a := (mem_filter.1 hgX).2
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

/-! ### The trimming process -/

section Process

variable (v : ι → γ → ℝ) (X : γ → ι)

-- `Z b` is EFX-feasible for agent `a`, and better for `a` than its own trimmed bundle `Z a`
-- unless `b = a`.
private def Edge (Z : ι → Finset γ) (a b : ι) : Prop :=
  (∀ k, ∀ g ∈ Z k, bundleValue v a ((Z k).erase g) ≤ bundleValue v a (Z b)) ∧
    (b ≠ a → bundleValue v a (Z a) < bundleValue v a (Z b))

-- The invariants of the process: trimmed bundles `Z b ⊆ X b` and a partial matching `M` of the
-- agents to them by edges, every bundle that nobody holds is untouched, every agent values its
-- own trimmed bundle at least half as much as its bundle in `X`, and some bundle is untouched.
private structure Inv (Z : ι → Finset γ) (M : ι → Option ι) : Prop where
  sub : ∀ b, Z b ⊆ bundle X b
  inj : ∀ a a' b, M a = some b → M a' = some b → a = a'
  edge : ∀ a b, M a = some b → Edge v Z a b
  free : ∀ b, (∀ a, M a ≠ some b) → Z b = bundle X b
  half : ∀ b, value v X b ≤ 2 * bundleValue v b (Z b)
  untouched : ∃ u, Z u = bundle X u

-- The measure of the process: goods left, then agents not matched to their own bundles, then
-- unmatched agents.
private def measure (Z : ι → Finset γ) (M : ι → Option ι) : ℕ × ℕ × ℕ :=
  (∑ b, (Z b).card, Fintype.card ι - (univ.filter fun a => M a = some a).card,
    Fintype.card ι - (univ.filter fun a => M a ≠ none).card)

private def Lt (p q : ℕ × ℕ × ℕ) : Prop := Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) p q

private theorem lt_wellFounded : WellFounded Lt :=
  WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt)

omit [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] in
-- If every bundle is held, every agent is matched.
private theorem all_matched [Finite ι] {M : ι → Option ι} (hall : ∀ b, ∃ a, M a = some b) (a : ι) :
    M a ≠ none := by
  choose h hh using hall
  have hinjh : Function.Injective h := fun b b' e => by
    have h1 := hh b
    rw [e, hh b'] at h1
    exact (Option.some_injective _ h1).symm
  obtain ⟨b, rfl⟩ := (Finite.injective_iff_surjective.1 hinjh) a
  rw [hh b]
  exact Option.some_ne_none b

variable {v X}

omit [Fintype ι] [Fintype γ] [DecidableEq ι] in
-- An edge stays an edge when bundles other than its target are trimmed.
private theorem Edge.mono (hv : ∀ i g, 0 ≤ v i g) {Z Z' : ι → Finset γ} {a b : ι}
    (h : Edge v Z a b) (hZ : ∀ k, Z' k ⊆ Z k) (hb : Z' b = Z b) : Edge v Z' a b := by
  refine ⟨fun k g hg => ?_, fun hba => ?_⟩
  · calc bundleValue v a ((Z' k).erase g) ≤ bundleValue v a ((Z k).erase g) :=
          monotone_bundleValue a (hv a) (erase_subset_erase g (hZ k))
      _ ≤ bundleValue v a (Z b) := h.1 k g (hZ k hg)
      _ = bundleValue v a (Z' b) := by rw [hb]
  · calc bundleValue v a (Z' a) ≤ bundleValue v a (Z a) := monotone_bundleValue a (hv a) (hZ a)
      _ < bundleValue v a (Z b) := h.2 hba
      _ = bundleValue v a (Z' b) := by rw [hb]

-- One step of the process from a state with an unmatched agent.
private theorem exists_step (hv : ∀ i g, 0 ≤ v i g) (hX : IsMaxNashWelfare v X)
    (hpos : ∀ i, 0 < value v X i) {Z : ι → Finset γ} {M : ι → Option ι} (h : Inv v X Z M)
    {i : ι} (hi : M i = none) :
    ∃ Z' M', Inv v X Z' M' ∧ Lt (measure Z' M') (measure Z M) := by
  classical
  have hcard_id : ∀ M : ι → Option ι,
      (univ.filter fun a => M a = some a).card ≤ Fintype.card ι := fun M => card_le_univ _
  have hcard_m : ∀ M : ι → Option ι,
      (univ.filter fun a => M a ≠ none).card ≤ Fintype.card ι := fun M => card_le_univ _
  by_cases hA : ∃ b, (∀ a, M a ≠ some b) ∧ Edge v Z i b
  · -- Match `i` to a free bundle.
    obtain ⟨b, hbfree, hedge⟩ := hA
    set M' := Function.update M i (some b) with hM'
    have hM'eq : ∀ a c, M' a = some c ↔ (a = i ∧ c = b) ∨ (a ≠ i ∧ M a = some c) := by
      intro a c
      by_cases hai : a = i
      · subst hai
        simp [hM', eq_comm]
      · simp [hM', hai]
    refine ⟨Z, M', ⟨h.sub, fun a a' c ha ha' => ?_, fun a c ha => ?_, fun c hc => ?_, h.half,
      h.untouched⟩, ?_⟩
    · rcases (hM'eq a c).1 ha with ⟨ha1, hc1⟩ | ⟨-, hMa⟩ <;>
        rcases (hM'eq a' c).1 ha' with ⟨ha2, hc2⟩ | ⟨-, hMa'⟩
      · exact ha1.trans ha2.symm
      · subst hc1
        exact absurd hMa' (hbfree a')
      · subst hc2
        exact absurd hMa (hbfree a)
      · exact h.inj a a' c hMa hMa'
    · rcases (hM'eq a c).1 ha with ⟨rfl, rfl⟩ | ⟨-, ha⟩
      · exact hedge
      · exact h.edge a c ha
    · refine h.free c fun a ha => ?_
      by_cases hai : a = i
      · rw [hai, hi] at ha
        simp at ha
      · exact hc a ((hM'eq a c).2 (Or.inr ⟨hai, ha⟩))
    · -- One more agent is matched, and no identity pair is lost.
      have hm : (univ.filter fun a => M' a ≠ none).card =
          (univ.filter fun a => M a ≠ none).card + 1 := by
        have : (univ.filter fun a => M' a ≠ none) =
            insert i (univ.filter fun a => M a ≠ none) := by
          ext a
          by_cases hai : a = i
          · subst hai
            simp [hM']
          · simp [hM', hai]
        rw [this, card_insert_of_notMem (by simp [hi])]
      have hid : (univ.filter fun a => M a = some a).card ≤
          (univ.filter fun a => M' a = some a).card := by
        refine card_le_card fun a ha => ?_
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        by_cases hai : a = i
        · rw [hai, hi] at ha
          simp at ha
        · exact (hM'eq a a).2 (Or.inr ⟨hai, ha⟩)
      have hm' := hcard_m M'
      have hid' := hcard_id M'
      unfold Lt measure
      rcases hid.lt_or_eq with hlt | heq
      · exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
      · rw [heq]
        exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  push Not at hA
  by_cases hB : Edge v Z i i
  · -- Give `i` its own bundle, taken from its holder.
    have hheld : ∃ k, M k = some i := by
      by_contra hno
      push Not at hno
      exact hA i hno hB
    obtain ⟨k, hk⟩ := hheld
    have hki : k ≠ i := by
      rintro rfl
      rw [hi] at hk
      simp at hk
    set M' := Function.update (Function.update M k none) i (some i) with hM'
    have hM'eq : ∀ a c, M' a = some c ↔ (a = i ∧ c = i) ∨ (a ≠ i ∧ a ≠ k ∧ M a = some c) := by
      intro a c
      by_cases hai : a = i
      · subst hai
        simp [hM', eq_comm]
      · by_cases hak : a = k
        · subst hak
          simp [hM', hai]
        · simp [hM', hai, hak]
    refine ⟨Z, M', ⟨h.sub, fun a a' c ha ha' => ?_, fun a c ha => ?_, fun c hc => ?_, h.half,
      h.untouched⟩, ?_⟩
    · rcases (hM'eq a c).1 ha with ⟨ha1, hc1⟩ | ⟨-, hak, hMa⟩ <;>
        rcases (hM'eq a' c).1 ha' with ⟨ha2, hc2⟩ | ⟨-, hak', hMa'⟩
      · exact ha1.trans ha2.symm
      · subst hc1
        exact absurd (h.inj _ _ _ hMa' hk) hak'
      · subst hc2
        exact absurd (h.inj _ _ _ hMa hk) hak
      · exact h.inj a a' c hMa hMa'
    · rcases (hM'eq a c).1 ha with ⟨rfl, rfl⟩ | ⟨-, -, ha⟩
      · exact hB
      · exact h.edge a c ha
    · refine h.free c fun a ha => ?_
      by_cases hai : a = i
      · rw [hai, hi] at ha
        simp at ha
      by_cases hak : a = k
      · rw [hak, hk] at ha
        cases ha
        exact hc i ((hM'eq i i).2 (Or.inl ⟨rfl, rfl⟩))
      · exact hc a ((hM'eq a c).2 (Or.inr ⟨hai, hak, ha⟩))
    · -- One more identity pair, and as many matched agents.
      have hm : (univ.filter fun a => M' a ≠ none).card =
          (univ.filter fun a => M a ≠ none).card := by
        have : (univ.filter fun a => M' a ≠ none) =
            insert i ((univ.filter fun a => M a ≠ none).erase k) := by
          ext a
          by_cases hai : a = i
          · subst hai
            simp [hM']
          · by_cases hak : a = k
            · subst hak
              simp [hM', Function.update_apply, hai]
            · simp [hM', hai, hak]
        rw [this, card_insert_of_notMem (by simp [hi]), card_erase_of_mem (by simp [hk])]
        have : 0 < (univ.filter fun a => M a ≠ none).card := card_pos.2 ⟨k, by simp [hk]⟩
        omega
      have hid : (univ.filter fun a => M' a = some a).card =
          (univ.filter fun a => M a = some a).card + 1 := by
        have : (univ.filter fun a => M' a = some a) =
            insert i (univ.filter fun a => M a = some a) := by
          ext a
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          rw [hM'eq a a]
          by_cases hai : a = i
          · simp [hai]
          · by_cases hak : a = k
            · subst hak
              simp only [hai, false_and, ne_eq, not_true_eq_false, and_false, false_or, hk]
              exact ⟨False.elim, fun h' => hki (Option.some_injective _ h').symm⟩
            · simp [hai, hak]
        rw [this, card_insert_of_notMem (by simp [hi])]
      have hid' := hcard_id M'
      unfold Lt measure
      rw [hm]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
  · -- Trim the robust demand of `i`: remove from a bundle `Z j` the good `c` that leaves `i` the
    -- most value.
    obtain ⟨k₀, g₀, hg₀, hviol⟩ : ∃ k₀, ∃ g₀ ∈ Z k₀,
        bundleValue v i (Z i) < bundleValue v i ((Z k₀).erase g₀) := by
      by_contra hno
      push Not at hno
      exact hB ⟨hno, fun h' => absurd rfl h'⟩
    set P : Finset (ι × γ) := (univ ×ˢ univ).filter fun p => p.2 ∈ Z p.1 with hP
    have hPne : P.Nonempty := ⟨(k₀, g₀), by simp [hP, hg₀]⟩
    obtain ⟨⟨j, c⟩, hjcP, hmax⟩ :=
      exists_max_image P (fun p => bundleValue v i ((Z p.1).erase p.2)) hPne
    have hcj : c ∈ Z j := by simpa [hP] using hjcP
    have hmax' : ∀ k, ∀ g ∈ Z k,
        bundleValue v i ((Z k).erase g) ≤ bundleValue v i ((Z j).erase c) := fun k g hg =>
      hmax (k, g) (by simp [hP, hg])
    have hbest : bundleValue v i (Z i) < bundleValue v i ((Z j).erase c) :=
      hviol.trans_le (hmax' k₀ g₀ hg₀)
    have hji : j ≠ i := by
      rintro rfl
      have := monotone_bundleValue j (hv j) (erase_subset c (Z j))
      linarith
    have hedgeij : Edge v Z i j :=
      ⟨fun k g hg => (hmax' k g hg).trans (monotone_bundleValue i (hv i) (erase_subset c (Z j))),
        fun _ => hbest.trans_le (monotone_bundleValue i (hv i) (erase_subset c (Z j)))⟩
    obtain ⟨k, hk⟩ : ∃ k, M k = some j := by
      by_contra hno
      push Not at hno
      exact hA j hno hedgeij
    have hki : k ≠ i := by
      rintro rfl
      rw [hi] at hk
      simp at hk
    set Z' := Function.update Z j ((Z j).erase c) with hZ'
    have hZ'j : Z' j = (Z j).erase c := by simp [hZ']
    have hZ'ne : ∀ b, b ≠ j → Z' b = Z b := fun b hb => by simp [hZ', hb]
    have hZ'sub : ∀ b, Z' b ⊆ Z b := fun b => by
      by_cases hb : b = j
      · subst hb
        rw [hZ'j]
        exact erase_subset _ _
      · rw [hZ'ne b hb]
    set M' := Function.update (Function.update M k none) i (some j) with hM'
    have hM'eq : ∀ a c', M' a = some c' ↔ (a = i ∧ c' = j) ∨ (a ≠ i ∧ a ≠ k ∧ M a = some c') := by
      intro a c'
      by_cases hai : a = i
      · subst hai
        simp [hM', eq_comm]
      · by_cases hak : a = k
        · subst hak
          simp [hM', hai]
        · simp [hM', hai, hak]
    have hinj' : ∀ a a' b, M' a = some b → M' a' = some b → a = a' := by
      intro a a' b ha ha'
      rcases (hM'eq a b).1 ha with ⟨ha1, hb1⟩ | ⟨-, hak, hMa⟩ <;>
        rcases (hM'eq a' b).1 ha' with ⟨ha2, hb2⟩ | ⟨-, hak', hMa'⟩
      · exact ha1.trans ha2.symm
      · subst hb1
        exact absurd (h.inj _ _ _ hMa' hk) hak'
      · subst hb2
        exact absurd (h.inj _ _ _ hMa hk) hak
      · exact h.inj a a' b hMa hMa'
    have hedge' : ∀ a b, M' a = some b → Edge v Z' a b := by
      intro a b ha
      rcases (hM'eq a b).1 ha with ⟨hai, hbj⟩ | ⟨-, hak, hMa⟩
      · rw [hai, hbj]
        refine ⟨fun k' g hg => ?_, fun _ => ?_⟩
        · by_cases hk' : k' = j
          · rw [hk']
            rw [hk'] at hg
            exact monotone_bundleValue i (hv i) (erase_subset g _)
          · rw [hZ'ne k' hk'] at hg ⊢
            rw [hZ'j]
            exact hmax' k' g hg
        · rw [hZ'ne i (Ne.symm hji), hZ'j]
          exact hbest
      · have hbj : b ≠ j := by
          rintro rfl
          exact hak (h.inj _ _ _ hMa hk)
        exact (h.edge a b hMa).mono hv hZ'sub (hZ'ne b hbj)
    have hfree' : ∀ b, (∀ a, M' a ≠ some b) → Z' b = bundle X b := by
      intro b hb
      have hbj : b ≠ j := fun hbj => hb i ((hM'eq i b).2 (Or.inl ⟨rfl, hbj⟩))
      rw [hZ'ne b hbj]
      refine h.free b fun a ha => ?_
      by_cases hai : a = i
      · rw [hai, hi] at ha
        simp at ha
      by_cases hak : a = k
      · rw [hak, hk] at ha
        exact hbj (Option.some_injective _ ha).symm
      · exact hb a ((hM'eq a b).2 (Or.inr ⟨hai, hak, ha⟩))
    have hsub' : ∀ b, Z' b ⊆ bundle X b := fun b => (hZ'sub b).trans (h.sub b)
    refine ⟨Z', M', ⟨hsub', hinj', hedge', hfree', fun b => ?_, ?_⟩, ?_⟩
    · -- The half bound for the trimmed bundle comes from the maximality of `X`.
      by_cases hbj : b = j
      · subst hbj
        exact half_le hv hX hpos Z' M' hsub' hinj' (fun a b' ha hb' => (hedge' a b' ha).2 hb')
          hfree' hji.symm ((hM'eq i b).2 (Or.inl ⟨rfl, rfl⟩))
      · rw [hZ'ne b hbj]
        exact h.half b
    · -- A bundle that nobody held stays untouched.
      obtain ⟨u, hu⟩ : ∃ u, ∀ a, M a ≠ some u := by
        by_contra hno
        push Not at hno
        exact all_matched hno i hi
      have huj : u ≠ j := fun huj => hu k (huj ▸ hk)
      exact ⟨u, by rw [hZ'ne u huj]; exact h.free u hu⟩
    · -- One good fewer.
      have hcard : ∀ b, (Z' b).card + (if b = j then 1 else 0) = (Z b).card := fun b => by
        by_cases hb : b = j
        · subst hb
          rw [hZ'j, card_erase_of_mem hcj]
          simp only [↓reduceIte]
          have : 0 < (Z b).card := card_pos.2 ⟨c, hcj⟩
          omega
        · simp only [hZ'ne b hb, hb, ↓reduceIte, add_zero]
      have hsum : ∑ b, (Z' b).card + 1 = ∑ b, (Z b).card := by
        rw [← sum_congr rfl fun b _ => hcard b, sum_add_distrib, sum_ite_eq' univ j]
        simp
      unfold Lt measure
      exact Prod.Lex.left _ _ (by omega)

-- From any state, the process reaches a state in which every agent is matched.
private theorem exists_final (hv : ∀ i g, 0 ≤ v i g) (hX : IsMaxNashWelfare v X)
    (hpos : ∀ i, 0 < value v X i) :
    ∀ p : ℕ × ℕ × ℕ, ∀ (Z : ι → Finset γ) (M : ι → Option ι), measure Z M = p →
      Inv v X Z M → ∃ Z' M', Inv v X Z' M' ∧ ∀ a, M' a ≠ none := by
  intro p
  induction p using lt_wellFounded.induction with
  | _ p ih =>
    intro Z M hp h
    by_cases hall : ∀ a, M a ≠ none
    · exact ⟨Z, M, h, hall⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨Z', M', h', hlt⟩ := exists_step hv hX hpos h hi
      exact ih _ (hp ▸ hlt) Z' M' rfl h'

-- When every agent is matched, every agent holds its own bundle: otherwise moving the trimmed
-- bundles along the matching would be a Pareto improvement of `X`.
private theorem eq_self_of_matched (hv : ∀ i g, 0 ≤ v i g) (hX : IsMaxNashWelfare v X)
    {Z : ι → Finset γ} {M : ι → Option ι} (h : Inv v X Z M) (hall : ∀ a, M a ≠ none)
    (a : ι) : M a = some a := by
  classical
  let σ : ι → ι := fun a => (M a).get (Option.isSome_iff_ne_none.2 (hall a))
  have hσ : ∀ a, M a = some (σ a) := fun a => by simp [σ]
  have hσinj : Function.Injective σ := fun a a' e =>
    h.inj a a' (σ a) (hσ a) (by rw [e]; exact hσ a')
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσinj)
  have he : ∀ b, σ (e.symm b) = b := fun b => e.apply_symm_apply b
  let Y : γ → ι := fun g => if g ∈ Z (X g) then e.symm (X g) else X g
  have hbundle : ∀ a, bundle Y a = (bundle X a \ Z a) ∪ Z (σ a) := by
    intro a
    ext g
    have hZX : ∀ b, g ∈ Z b → X g = b := fun b hgb => (mem_filter.1 (h.sub b hgb)).2
    simp only [bundle, mem_filter, mem_univ, true_and, mem_union, mem_sdiff, Y]
    by_cases hg : g ∈ Z (X g)
    · simp only [hg, ↓reduceIte]
      constructor
      · intro hga
        have : X g = σ a := by rw [← hga, he]
        exact Or.inr (this ▸ hg)
      · rintro (⟨hXa, hgZ⟩ | hgσ)
        · exact absurd (hXa ▸ hg) hgZ
        · rw [hZX _ hgσ]
          exact e.symm_apply_apply a
    · simp only [hg, ↓reduceIte]
      constructor
      · intro hXa
        exact Or.inl ⟨hXa, fun hgZ => hg (hXa ▸ hgZ)⟩
      · rintro (⟨hXa, -⟩ | hgσ)
        · exact hXa
        · exact absurd ((hZX _ hgσ) ▸ hgσ) hg
  have hdisj : ∀ a, Disjoint (bundle X a \ Z a) (Z (σ a)) := by
    intro a
    rw [Finset.disjoint_left]
    intro g hg hgσ
    obtain ⟨hgX, hgZ⟩ := mem_sdiff.1 hg
    have hXg : X g = σ a := (mem_filter.1 (h.sub _ hgσ)).2
    have hXa : X g = a := (mem_filter.1 hgX).2
    exact hgZ (by rw [← hXa.symm.trans hXg] at hgσ; exact hgσ)
  have hvalue : ∀ a, value v Y a = value v X a - bundleValue v a (Z a) +
      bundleValue v a (Z (σ a)) := by
    intro a
    rw [value, hbundle, bundleValue_union a (hdisj a), bundleValue_sdiff a (h.sub a)]
    rfl
  by_contra hne
  have hσa : σ a ≠ a := fun e' => hne (by rw [hσ a, e'])
  apply isParetoOptimal_of_isMaxNashWelfare v hv hX
  refine ⟨Y, fun b => ?_, a, ?_⟩
  · rw [hvalue]
    by_cases hb : σ b = b
    · rw [hb]
      linarith
    · linarith [(h.edge b (σ b) (hσ b)).2 hb]
  · rw [hvalue]
    linarith [(h.edge a (σ a) (hσ a)).2 hσa]

end Process

/-! ### EFX with high Nash welfare -/

-- The valuation profile of additive nonnegative valuations.
def additiveProfile (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    PartialEFXAllocation.ValuationProfile ι γ :=
  ⟨fun i S => ⟨bundleValue v i S, sum_nonneg fun g _ => hv i g⟩,
    fun i _ _ h => sum_le_sum_of_subset_of_nonneg h fun g _ _ => hv i g,
    fun i => NNReal.eq (by simp only [bundleValue, sum_empty]; rfl)⟩

section Welfare

variable {v : ι → γ → ℝ}

omit [DecidableEq γ] in
-- The Nash welfare of every allocation is at most that of a maximum Nash welfare allocation in
-- which every agent has positive value.
private theorem nashWelfare_le (hv : ∀ i g, 0 ≤ v i g) {X : γ → ι} (hX : IsMaxNashWelfare v X)
    (hpos : ∀ i, 0 < value v X i) (B : γ → ι) : nashWelfare v B ≤ nashWelfare v X := by
  have hall : ∀ C : γ → ι, (∀ a, 0 < value v C a) → positiveAgents v C = univ := fun C hC => by
    ext a
    simp [mem_positiveAgents, hC a]
  by_cases hB : ∀ a, 0 < value v B a
  · have hle := (hX B).2 (by rw [hall B hB, hall X hpos])
    rwa [positiveWelfare_eq_nashWelfare v B hB, positiveWelfare_eq_nashWelfare v X hpos] at hle
  · push Not at hB
    obtain ⟨a, ha⟩ := hB
    have ha0 : value v B a = 0 := le_antisymm ha (bundleValue_nonneg hv a _)
    rw [nashWelfare, prod_eq_zero (mem_univ a) ha0]
    exact prod_nonneg fun i _ => (hpos i).le

omit [DecidableEq γ] in
-- If some agent has value `0` at the maximum Nash welfare allocation `X`, then every allocation
-- gives some agent value `0`.
private theorem nashWelfare_eq_zero (hv : ∀ i g, 0 ≤ v i g) {X : γ → ι}
    (hX : IsMaxNashWelfare v X) (hpos : ¬ ∀ i, 0 < value v X i) (B : γ → ι) :
    nashWelfare v B = 0 := by
  by_cases hB : ∀ a, 0 < value v B a
  · exfalso
    apply hpos
    have hcard := (hX B).1
    have hB' : positiveAgents v B = univ := by
      ext a
      simp [mem_positiveAgents, hB a]
    rw [hB', card_univ] at hcard
    have hX' : positiveAgents v X = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) hcard)
    intro i
    exact (mem_positiveAgents v X i).1 (hX' ▸ mem_univ i)
  · push Not at hB
    obtain ⟨a, ha⟩ := hB
    exact prod_eq_zero (mem_univ a) (le_antisymm ha (bundleValue_nonneg hv a _))

-- The `n`-th root form of `P ≤ 2 ^ (n - 1) * Q`.
private theorem rpow_le_of_le_two_pow {n : ℕ} (hn : 0 < n) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : P ≤ 2 ^ (n - 1) * Q) :
    P ^ ((n : ℝ)⁻¹) ≤ 2 ^ (1 - (n : ℝ)⁻¹) * Q ^ ((n : ℝ)⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc P ^ ((n : ℝ)⁻¹) ≤ (2 ^ (n - 1) * Q) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow hP h (inv_nonneg.2 hn'.le)
    _ = ((2 : ℝ) ^ (n - 1)) ^ ((n : ℝ)⁻¹) * Q ^ ((n : ℝ)⁻¹) :=
        Real.mul_rpow (by positivity) hQ
    _ = 2 ^ (1 - (n : ℝ)⁻¹) * Q ^ ((n : ℝ)⁻¹) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp

end Welfare

/-- **EFX with high Nash welfare by donating items.** Let agents have additive valuations
$v_i(S) = \sum_{g \in S} v_i(g)$ with $v_i(g) \ge 0$, and let there be at least one agent. For
every maximum Nash welfare allocation $X$ of the goods there is a partial allocation $Y$, one that
may leave goods unallocated, such that:
* $Y_i \subseteq X_i$ for every agent $i$;
* $Y$ is EFX: $v_i(Y_i) \ge v_i(Y_j \setminus \{g\})$ for all agents $i, j$ and goods $g \in Y_j$;
* $Y$ is Pareto optimal among the partial allocations of the goods it keeps: no partial allocation
  of goods of $\bigcup_i Y_i$ gives every agent at least its value under $Y$ and some agent more;
* $2^{1 - 1/n} \cdot \mathrm{NW}(Y) \ge \mathrm{NW}(B)$ for every allocation $B$ of all the goods,
  where $n$ is the number of agents and $\mathrm{NW}(Z) = \bigl(\prod_i v_i(Z_i)\bigr)^{1/n}$ is
  the Nash welfare of a partial allocation $Z$; so $2^{1 - 1/n} \cdot \mathrm{NW}(Y) \ge
  \mathrm{opt}(M)$, the maximum Nash welfare over the allocations of all the goods $M$;
* if every agent has positive value at $X$, then $v_i(X_i) \le 2 \, v_i(Y_i)$ for every agent $i$.

Here a maximum Nash welfare allocation is one that maximizes the number of agents with positive
value and, among those, the product of their values (`IsMaxNashWelfare`), and EFX is
`partialEFXPredicate` for the valuation profile of the additive valuations.

Source's version: Caragiannis, Gravin and Huang show this for positive valuations $v_i(g) > 0$,
with $Y$ the output of their Algorithm 1 started from an allocation $X$ maximizing the Nash welfare
of all the agents. The case of values $0$ is derived here: the proof needs only that every agent
has positive value at $X$, and otherwise the empty partial allocation has the first four
properties.

Source: I. Caragiannis, N. Gravin and X. Huang, *Envy-freeness up to any item with high Nash
welfare: the virtue of donating items*, Proceedings of the 2019 ACM Conference on Economics and
Computation (EC 2019); numbering of arXiv:1902.04319v1 (the version read),
<https://arxiv.org/abs/1902.04319>: §4, Algorithm 1, Lemmas 1 and 2, Claim 6 and Theorem 2
(pp. 6–11). -/
theorem exists_isEFX_subset_nashWelfare [Nonempty ι] (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (X : γ → ι) (hX : IsMaxNashWelfare v X) :
    ∃ Y : PartialEFXAllocation.PartialAllocation ι γ,
      (∀ i, Y.val i ⊆ bundle X i) ∧
      (PartialEFXAllocation.partialEFXPredicate (additiveProfile v hv) Y).val ∧
      (∀ W : PartialEFXAllocation.PartialAllocation ι γ,
        univ.biUnion W.val ⊆ univ.biUnion Y.val →
        (∀ i, bundleValue v i (Y.val i) ≤ bundleValue v i (W.val i)) →
        ∀ i, bundleValue v i (W.val i) ≤ bundleValue v i (Y.val i)) ∧
      (∀ B : γ → ι, nashWelfare v B ^ ((Fintype.card ι : ℝ)⁻¹) ≤
        2 ^ (1 - (Fintype.card ι : ℝ)⁻¹) *
          (∏ i, bundleValue v i (Y.val i)) ^ ((Fintype.card ι : ℝ)⁻¹)) ∧
      ((∀ i, 0 < value v X i) → ∀ i, value v X i ≤ 2 * bundleValue v i (Y.val i)) := by
  classical
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  by_cases hpos : ∀ i, 0 < value v X i
  · -- Run the trimming process from `X`.
    have h0 : Inv v X (fun b => bundle X b) (fun _ => none) :=
      { sub := fun b => subset_rfl
        inj := fun a a' b ha => by simp at ha
        edge := fun a b ha => by simp at ha
        free := fun b _ => rfl
        half := fun b => by
          have := bundleValue_nonneg hv b (bundle X b)
          change bundleValue v b (bundle X b) ≤ 2 * bundleValue v b (bundle X b)
          linarith
        untouched := ⟨Classical.arbitrary ι, rfl⟩ }
    obtain ⟨Z, M, h, hall⟩ := exists_final hv hX hpos _ _ _ rfl h0
    have hself := eq_self_of_matched hv hX h hall
    have hdisj : Pairwise fun a b => Disjoint (Z a) (Z b) := fun a b hab =>
      Finset.disjoint_left.2 fun g ha hb =>
        hab (((mem_filter.1 (h.sub a ha)).2).symm.trans ((mem_filter.1 (h.sub b hb)).2))
    refine ⟨⟨Z, hdisj⟩, h.sub, ?_, ?_, fun B => ?_, fun _ => h.half⟩
    · -- EFX: every agent holds its own bundle by an edge.
      refine (PartialEFXAllocation.partialEFXPredicate _ _).property.2 fun i j g hg => ?_
      exact Subtype.mk_le_mk.2 ((h.edge i i (hself i)).1 j g hg)
    · -- Pareto optimality among the kept goods: a dominating partial allocation, with the
      -- removed goods given back, would dominate `X`.
      intro W hW hle i
      by_contra hlt
      push Not at hlt
      let owner : γ → ι := fun g => if hg : ∃ a, g ∈ W.val a then Classical.choose hg else X g
      have howner : ∀ a, ∀ g ∈ W.val a, owner g = a := fun a g hg => by
        have hex : ∃ a, g ∈ W.val a := ⟨a, hg⟩
        simp only [owner, hex, ↓reduceDIte]
        by_contra hne
        exact Finset.disjoint_left.1 (W.property hne) (Classical.choose_spec hex) hg
      have hrest : ∀ a, ∀ g ∈ bundle X a \ Z a, owner g = a := fun a g hg => by
        obtain ⟨hgX, hgZ⟩ := mem_sdiff.1 hg
        have hnot : ¬ ∃ b, g ∈ W.val b := by
          rintro ⟨b, hb⟩
          obtain ⟨c, -, hc⟩ := mem_biUnion.1 (hW (mem_biUnion.2 ⟨b, mem_univ b, hb⟩))
          have hXc : X g = c := (mem_filter.1 (h.sub c hc)).2
          have hXa : X g = a := (mem_filter.1 hgX).2
          exact hgZ (hXa ▸ hXc ▸ hc)
        simp only [owner, hnot, ↓reduceDIte]
        exact (mem_filter.1 hgX).2
      have hsub : ∀ a, W.val a ∪ (bundle X a \ Z a) ⊆ bundle owner a := fun a g hg => by
        simp only [bundle, mem_filter, mem_univ, true_and]
        rcases mem_union.1 hg with hg | hg
        · exact howner a g hg
        · exact hrest a g hg
      have hdisjWa : ∀ a, Disjoint (W.val a) (bundle X a \ Z a) := fun a =>
        Finset.disjoint_left.2 fun g hgW hg => by
          have := hrest a g hg
          obtain ⟨c, -, hc⟩ := mem_biUnion.1 (hW (mem_biUnion.2 ⟨a, mem_univ a, hgW⟩))
          obtain ⟨hgX, hgZ⟩ := mem_sdiff.1 hg
          have hXc : X g = c := (mem_filter.1 (h.sub c hc)).2
          have hXa : X g = a := (mem_filter.1 hgX).2
          exact hgZ (hXa ▸ hXc ▸ hc)
      have hvalue : ∀ a, bundleValue v a (W.val a) + (value v X a - bundleValue v a (Z a)) ≤
          value v owner a := fun a => by
        calc bundleValue v a (W.val a) + (value v X a - bundleValue v a (Z a))
            = bundleValue v a (W.val a ∪ (bundle X a \ Z a)) := by
              rw [bundleValue_union a (hdisjWa a), bundleValue_sdiff a (h.sub a)]
              rfl
          _ ≤ value v owner a := monotone_bundleValue a (hv a) (hsub a)
      apply isParetoOptimal_of_isMaxNashWelfare v hv hX
      refine ⟨owner, fun a => ?_, i, ?_⟩
      · linarith [hvalue a, hle a]
      · linarith [hvalue i]
    · -- The Nash welfare bound.
      obtain ⟨u, hu⟩ := h.untouched
      have hXY : nashWelfare v X ≤ 2 ^ (Fintype.card ι - 1) * ∏ i, bundleValue v i (Z i) := by
        rw [nashWelfare, ← mul_prod_erase univ _ (mem_univ u),
          ← mul_prod_erase univ (fun i => bundleValue v i (Z i)) (mem_univ u)]
        have hu' : value v X u = bundleValue v u (Z u) := by rw [hu]; rfl
        have hrest : ∏ a ∈ univ.erase u, value v X a ≤
            2 ^ (Fintype.card ι - 1) * ∏ a ∈ univ.erase u, bundleValue v a (Z a) := by
          calc ∏ a ∈ univ.erase u, value v X a
              ≤ ∏ a ∈ univ.erase u, (2 * bundleValue v a (Z a)) :=
                prod_le_prod₀ (fun a _ => (hpos a).le) fun a _ => h.half a
            _ = 2 ^ (Fintype.card ι - 1) * ∏ a ∈ univ.erase u, bundleValue v a (Z a) := by
                rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ u), card_univ]
        rw [hu']
        have h1 := bundleValue_nonneg hv u (Z u)
        calc bundleValue v u (Z u) * ∏ a ∈ univ.erase u, value v X a
            ≤ bundleValue v u (Z u) *
                (2 ^ (Fintype.card ι - 1) * ∏ a ∈ univ.erase u, bundleValue v a (Z a)) :=
              mul_le_mul_of_nonneg_left hrest h1
          _ = _ := by ring
      exact rpow_le_of_le_two_pow hn (prod_nonneg fun a _ => bundleValue_nonneg hv a _)
        (prod_nonneg fun a _ => bundleValue_nonneg hv a _)
        ((nashWelfare_le hv hX hpos B).trans hXY)
  · -- Some agent has value `0` at `X`: the maximum Nash welfare is `0`, and nothing kept works.
    refine ⟨⟨fun _ => ∅, fun _ _ _ => disjoint_empty_left _⟩, fun i => empty_subset _, ?_, ?_,
      fun B => ?_, fun hpos' => absurd hpos' hpos⟩
    · exact (PartialEFXAllocation.partialEFXPredicate _ _).property.2 fun i j g hg => by simp at hg
    · intro W hW _ i
      have hWi : W.val i = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro g hg
        have := hW (mem_biUnion.2 ⟨i, mem_univ i, hg⟩)
        simp at this
      simp [hWi]
    · rw [nashWelfare_eq_zero hv hX hpos B, Real.zero_rpow (inv_ne_zero (by exact_mod_cast hn.ne'))]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (prod_nonneg fun a _ =>
        bundleValue_nonneg hv a _) _)

/-! ### The lower bound -/

section LowerBound

-- The instance of the source's Theorem 1, with the goods numbered from `0`: every agent values
-- each of the `n - 1` large goods `g < n - 1` at `1`, agent `i` values the good `2n - 2 - i` at
-- `1 - ε`, and every other good at `ε / (2n)`.
private noncomputable def lb (n : ℕ) (ε : ℝ) (i : Fin n) (g : Fin (2 * n - 1)) : ℝ :=
  if (g : ℕ) < n - 1 then 1 else if (g : ℕ) = 2 * n - 2 - i then 1 - ε else ε / (2 * n)

private theorem lb_nonneg {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (i : Fin n)
    (g : Fin (2 * n - 1)) : 0 ≤ lb n ε i g := by
  unfold lb
  split_ifs
  · norm_num
  · linarith
  · positivity

-- The allocation of the source's proof: agent `i < n - 1` gets the goods `i` and `2n - 2 - i`, and
-- agent `n - 1` gets the good `n - 1`.
private def lbAlloc (n : ℕ) : Fin (2 * n - 1) → Fin n := fun g =>
  if h : (g : ℕ) < n - 1 then ⟨g, by omega⟩ else ⟨2 * n - 2 - g, by omega⟩

-- The value of the goods that are not large, for any agent, is less than `1`.
private theorem lb_small {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (a : Fin n)
    {T : Finset (Fin (2 * n - 1))} (hT : ∀ g ∈ T, ¬ (g : ℕ) < n - 1) :
    bundleValue (lb n ε) a T < 1 := by
  classical
  set S0 : Finset (Fin (2 * n - 1)) := univ.filter fun g => ¬ (g : ℕ) < n - 1
  have hTS : T ⊆ S0 := fun g hg => mem_filter.2 ⟨mem_univ _, hT g hg⟩
  have hcard : S0.card = n := by
    have h1 := Fin.card_filter_val_lt (n := 2 * n - 1) (m := n - 1)
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * n - 1))))
      (fun g : Fin (2 * n - 1) => (g : ℕ) < n - 1)
    rw [card_univ, Fintype.card_fin] at h2
    change ({i : Fin (2 * n - 1) | (i : ℕ) < n - 1} : Finset _).card + S0.card = 2 * n - 1 at h2
    rw [h1] at h2
    have : min (2 * n - 1) (n - 1) = n - 1 := by omega
    omega
  set sp : Fin (2 * n - 1) := ⟨2 * n - 2 - a, by omega⟩
  have hsp : sp ∈ S0 := mem_filter.2 ⟨mem_univ _, by simp only [sp]; omega⟩
  have hterm : ∀ g ∈ S0, lb n ε a g = ε / (2 * n) + if sp = g then 1 - ε - ε / (2 * n) else 0 := by
    intro g hg
    have hg' := (mem_filter.1 hg).2
    simp only [lb, hg', ↓reduceIte]
    by_cases hgs : sp = g
    · subst hgs
      simp only [sp, ↓reduceIte]
      ring
    · have : (g : ℕ) ≠ 2 * n - 2 - a := fun h => hgs (Fin.ext (by simp [sp, h]))
      simp only [this, hgs, ↓reduceIte, add_zero]
  have hsum : bundleValue (lb n ε) a S0 = 1 - ε / 2 - ε / (2 * n) := by
    rw [bundleValue, sum_congr rfl hterm, sum_add_distrib, sum_const, hcard, nsmul_eq_mul]
    simp only [sum_ite_eq, hsp, ↓reduceIte]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  have hpos : 0 < ε / (2 * n) := by positivity
  calc bundleValue (lb n ε) a T ≤ bundleValue (lb n ε) a S0 :=
        monotone_bundleValue a (fun g => lb_nonneg hε hε1 a g) hTS
    _ = 1 - ε / 2 - ε / (2 * n) := hsum
    _ < 1 := by linarith

-- In the instance, every agent has value at most `1` in every EFX partial allocation.
private theorem lb_le_one {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (Z : PartialEFXAllocation.PartialAllocation (Fin n) (Fin (2 * n - 1)))
    (hZ : (PartialEFXAllocation.partialEFXPredicate
      (additiveProfile (lb n ε) (lb_nonneg hε hε1)) Z).val) (i : Fin n) :
    bundleValue (lb n ε) i (Z.val i) ≤ 1 := by
  classical
  have hefx : ∀ a b, ∀ g ∈ Z.val b,
      bundleValue (lb n ε) a ((Z.val b).erase g) ≤ bundleValue (lb n ε) a (Z.val a) :=
    fun a b g hg => Subtype.mk_le_mk.1
      ((PartialEFXAllocation.partialEFXPredicate _ _).property.1 hZ a b g hg)
  -- Some agent gets no large good.
  obtain ⟨j, hj⟩ : ∃ j, ∀ g ∈ Z.val j, ¬ (g : ℕ) < n - 1 := by
    by_contra h
    push Not at h
    choose c hc using h
    let c' : Fin n → Fin (n - 1) := fun j => ⟨c j, (hc j).2⟩
    have hinj : Function.Injective c' := fun j j' h => by
      have hcc : c j = c j' := Fin.ext (by simpa [c'] using congrArg Fin.val h)
      by_contra hne
      exact Finset.disjoint_left.1 (Z.property hne) (hc j).1 (hcc ▸ (hc j').1)
    have := Fintype.card_le_of_injective c' hinj
    simp only [Fintype.card_fin] at this
    omega
  have hjval := lb_small hn hε hε1 j hj
  by_cases hlarge : ∃ g ∈ Z.val i, (g : ℕ) < n - 1
  · obtain ⟨g, hg, hgl⟩ := hlarge
    -- An agent with a large good holds nothing else.
    have hsingle : Z.val i = {g} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hg, fun g' hg' => ?_⟩
      by_contra hne
      have h1 := hefx j i g' hg'
      have h2 : lb n ε j g ≤ bundleValue (lb n ε) j ((Z.val i).erase g') :=
        single_le_sum (fun x _ => lb_nonneg hε hε1 j x)
          (mem_erase.2 ⟨fun h => hne h.symm, hg⟩)
      have h3 : lb n ε j g = 1 := by simp [lb, hgl]
      linarith
    rw [hsingle, bundleValue, sum_singleton]
    simp [lb, hgl]
  · push Not at hlarge
    exact (lb_small hn hε hε1 i fun g hg => not_lt.2 (hlarge g hg)).le

-- In the instance, the allocation of the source's proof has value at least `2 (1 - ε)` for every
-- agent but `n - 1`, and `1 - ε` for agent `n - 1`.
private theorem lb_value {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (i : Fin n) :
    (if (i : ℕ) < n - 1 then (2 : ℝ) else 1) * (1 - ε) ≤ value (lb n ε) (lbAlloc n) i := by
  classical
  have hv := lb_nonneg hε hε1 i
  rw [value]
  by_cases hi : (i : ℕ) < n - 1
  · set a : Fin (2 * n - 1) := ⟨i, by omega⟩
    set b : Fin (2 * n - 1) := ⟨2 * n - 2 - i, by omega⟩
    have hab : a ≠ b := fun h => by
      have := congrArg Fin.val h
      simp only [a, b] at this
      omega
    have ha : a ∈ bundle (lbAlloc n) i := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have : ((a : Fin (2 * n - 1)) : ℕ) < n - 1 := hi
      simp only [lbAlloc, this, ↓reduceDIte]
      rfl
    have hb : b ∈ bundle (lbAlloc n) i := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have : ¬ ((b : Fin (2 * n - 1)) : ℕ) < n - 1 := by simp only [b]; omega
      simp only [lbAlloc, this, ↓reduceDIte]
      exact Fin.ext (by simp only [b]; omega)
    have hsub : {a, b} ⊆ bundle (lbAlloc n) i := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha
      · rw [mem_singleton.1 hx]
        exact hb
    have hle := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hv x
    rw [sum_pair hab] at hle
    have hva : lb n ε i a = 1 := by simp [lb, a, hi]
    have hvb : lb n ε i b = 1 - ε := by
      have h1 : ¬ (2 * n - 2 - (i : ℕ)) < n - 1 := by omega
      simp [lb, b, h1]
    simp only [hi, ↓reduceIte]
    change _ ≤ bundleValue (lb n ε) i (bundle (lbAlloc n) i)
    rw [bundleValue]
    linarith
  · set c : Fin (2 * n - 1) := ⟨n - 1, by omega⟩
    have hin : i.val = n - 1 := by omega
    have hc : c ∈ bundle (lbAlloc n) i := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have : ¬ ((c : Fin (2 * n - 1)) : ℕ) < n - 1 := by simp only [c]; omega
      simp only [lbAlloc, this, ↓reduceDIte]
      exact Fin.ext (by simp only [c]; omega)
    have hle := single_le_sum (fun x _ => hv x) hc
    have hvc : lb n ε i c = 1 - ε := by
      have h2 : n - 1 = 2 * n - 2 - (i : ℕ) := by omega
      simp [lb, c, h2]
    simp only [hi, ↓reduceIte, one_mul]
    change _ ≤ bundleValue (lb n ε) i (bundle (lbAlloc n) i)
    rw [bundleValue]
    linarith

/-- **The factor `2 ^ (1 - 1/n)` cannot be improved.** For every number $n \ge 1$ of agents and
every $\varepsilon > 0$ there are additive valuations $v_i(S) = \sum_{g \in S} v_i(g)$ of $2n - 1$
goods with $v_i(g) \ge 0$ and an allocation $B$ of all the goods such that every partial EFX
allocation $Z$, one of some of the goods, satisfies
$(2^{1 - 1/n} - 2\varepsilon) \cdot \mathrm{NW}(Z) \le \mathrm{NW}(B)$, where
$\mathrm{NW}(Z) = \bigl(\prod_i v_i(Z_i)\bigr)^{1/n}$. In particular
$(2^{1 - 1/n} - 2\varepsilon) \cdot \mathrm{NW}(Z) \le \mathrm{opt}(M)$, the maximum Nash welfare.

Here EFX is `partialEFXPredicate` for the valuation profile of the additive valuations.

Source's version: Caragiannis, Gravin and Huang state this for positive valuations, with the
instance and the allocation used here. Two parts are derived here: the case $\varepsilon \ge 1$,
in which the source's instance would have nonpositive values, and the bound
$\mathrm{NW}(B) \ge 2^{1 - 1/n}(1 - \varepsilon)$, where the source's step uses a reversed
Bernoulli inequality.

Source: I. Caragiannis, N. Gravin and X. Huang, *Envy-freeness up to any item with high Nash
welfare: the virtue of donating items*, Proceedings of the 2019 ACM Conference on Economics and
Computation (EC 2019); numbering of arXiv:1902.04319v1 (the version read),
<https://arxiv.org/abs/1902.04319>: §3, Theorem 1 (p. 6). -/
theorem exists_isEFX_nashWelfare_le (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ (v : Fin n → Fin (2 * n - 1) → ℝ) (hv : ∀ i g, 0 ≤ v i g) (B : Fin (2 * n - 1) → Fin n),
      ∀ Z : PartialEFXAllocation.PartialAllocation (Fin n) (Fin (2 * n - 1)),
        (PartialEFXAllocation.partialEFXPredicate (additiveProfile v hv) Z).val →
        (2 ^ (1 - (n : ℝ)⁻¹) - 2 * ε) * (∏ i, bundleValue v i (Z.val i)) ^ ((n : ℝ)⁻¹) ≤
          nashWelfare v B ^ ((n : ℝ)⁻¹) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 hn'.le
  have htwo : (2 : ℝ) ^ (1 - (n : ℝ)⁻¹) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - (n : ℝ)⁻¹) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  by_cases hε1 : ε < 1
  · refine ⟨lb n ε, lb_nonneg hε hε1, lbAlloc n, fun Z hZ => ?_⟩
    have hprod : ∏ i, bundleValue (lb n ε) i (Z.val i) ≤ 1 :=
      prod_le_one₀ (fun i _ => sum_nonneg fun g _ => lb_nonneg hε hε1 i g)
        fun i _ => lb_le_one hn hε hε1 Z hZ i
    have hprod0 : 0 ≤ ∏ i, bundleValue (lb n ε) i (Z.val i) :=
      prod_nonneg fun i _ => sum_nonneg fun g _ => lb_nonneg hε hε1 i g
    have hNWZ : (∏ i, bundleValue (lb n ε) i (Z.val i)) ^ ((n : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one hprod0 hprod hinv
    have hNWZ0 : 0 ≤ (∏ i, bundleValue (lb n ε) i (Z.val i)) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_nonneg hprod0 _
    -- The allocation `B` has Nash welfare at least `2 ^ (1 - 1/n) (1 - ε)`.
    have hB : (2 : ℝ) ^ (n - 1) * (1 - ε) ^ n ≤ nashWelfare (lb n ε) (lbAlloc n) := by
      have h1 : ∏ i : Fin n, (if (i : ℕ) < n - 1 then (2 : ℝ) else 1) * (1 - ε) =
          (2 : ℝ) ^ (n - 1) * (1 - ε) ^ n := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite, prod_const,
          prod_const_one, mul_one]
        congr 2
        rw [Fin.card_filter_val_lt]
        omega
      rw [← h1, nashWelfare]
      exact prod_le_prod₀ (fun i _ => by split_ifs <;> nlinarith) fun i _ => lb_value hε hε1 i
    have hB' : (2 : ℝ) ^ (1 - (n : ℝ)⁻¹) * (1 - ε) ≤
        nashWelfare (lb n ε) (lbAlloc n) ^ ((n : ℝ)⁻¹) := by
      have h0 : 0 ≤ (2 : ℝ) ^ (n - 1) * (1 - ε) ^ n := by
        have : 0 ≤ 1 - ε := by linarith
        positivity
      calc (2 : ℝ) ^ (1 - (n : ℝ)⁻¹) * (1 - ε)
          = ((2 : ℝ) ^ (n - 1) * (1 - ε) ^ n) ^ ((n : ℝ)⁻¹) := by
            rw [Real.mul_rpow (by positivity) (pow_nonneg (by linarith) n),
              Real.pow_rpow_inv_natCast (by linarith) (by omega), ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), Nat.cast_sub (by omega), Nat.cast_one]
            congr 2
            field_simp
        _ ≤ nashWelfare (lb n ε) (lbAlloc n) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow h0 hB hinv
    by_cases hcoef : 0 ≤ 2 ^ (1 - (n : ℝ)⁻¹) - 2 * ε
    · calc (2 ^ (1 - (n : ℝ)⁻¹) - 2 * ε) * (∏ i, bundleValue (lb n ε) i (Z.val i)) ^ ((n : ℝ)⁻¹)
          ≤ (2 ^ (1 - (n : ℝ)⁻¹) - 2 * ε) * 1 := mul_le_mul_of_nonneg_left hNWZ hcoef
        _ ≤ (2 : ℝ) ^ (1 - (n : ℝ)⁻¹) * (1 - ε) := by nlinarith
        _ ≤ _ := hB'
    · push Not at hcoef
      have : 0 ≤ nashWelfare (lb n ε) (lbAlloc n) ^ ((n : ℝ)⁻¹) :=
        (mul_nonneg (by positivity) (by linarith)).trans hB'
      nlinarith
  · -- For `ε ≥ 1` the factor is not positive, and any instance works.
    push Not at hε1
    refine ⟨lb n (1 / 2), lb_nonneg (by norm_num) (by norm_num), lbAlloc n, fun Z _ => ?_⟩
    have hv : ∀ i g, 0 ≤ lb n (1 / 2) i g := lb_nonneg (by norm_num) (by norm_num)
    have h0 : 0 ≤ (∏ i, bundleValue (lb n (1 / 2)) i (Z.val i)) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_nonneg (prod_nonneg fun i _ => sum_nonneg fun g _ => hv i g) _
    have hval0 : ∀ i, 0 ≤ value (lb n (1 / 2)) (lbAlloc n) i := fun i => by
      unfold value bundleValue
      exact sum_nonneg fun g _ => hv i g
    have h1 : 0 ≤ nashWelfare (lb n (1 / 2)) (lbAlloc n) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_nonneg (prod_nonneg fun i _ => hval0 i) _
    nlinarith

end LowerBound

end MathlibExt.GameTheory.FairDivision.EFXDonatingNashWelfare
