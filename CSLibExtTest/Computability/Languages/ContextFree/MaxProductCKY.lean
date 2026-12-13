/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.MaxProductCKY
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the max-product CKY chart

Three spans: one with two parse trees of equal weight, where the score is that weight while the
inside value counts both trees; one whose only parse tree has weight `0`; and one with no parse
tree.
-/

open Cslib.Language Cslib.MaxProductCKYWanted

namespace CSLibExtTest.Computability.Languages.ContextFree.MaxProductCKY

/-- Finiteness of the nonterminals of the Chi-Geman grammar. -/
instance instFintypeAmbGNT : Fintype ambG.NT := inferInstanceAs (Fintype Unit)

/-- The Chi-Geman grammar has no empty production. -/
theorem ambG_noempty : ∀ r ∈ ambG.rules, r.output ≠ [] := by
  intro r hr
  have hrules : ambG.rules =
      {⟨(), [Symbol.nonterminal (), Symbol.nonterminal ()]⟩, ⟨(), [Symbol.terminal ()]⟩} := rfl
  rw [hrules, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> simp

/-- The max-product chart of the Chi-Geman grammar on `a a a`. -/
noncomputable def ambChart : ℕ → ℕ → ambG.NT → ℝ :=
  (max_product_cky_score Unit ambG ambG_cnf ambG_noempty cgWeightFun cgWeightFun_normalized 3
    (by norm_num) fun _ => ()).1

/-- The trees of `a a a` rooted at the start symbol are the two trees `ambT₁` and `ambT₂`. -/
theorem amb_trees (t : PDerivTree ambG.NT Unit) :
    (IsValidTree Unit ambG t ∧ t.rootOf = () ∧
      t.yieldOf = (List.ofFn fun _ : Fin 3 => ()).extract (1 - 1) 3) ↔ t = ambT₁ ∨ t = ambT₂ := by
  have hw : (List.ofFn fun _ : Fin 3 => ()).extract (1 - 1) 3 = [(), (), ()] := rfl
  have hSet : treesUpTo Unit ambG 3 ambG.initial [(), (), ()] = {ambT₁, ambT₂} := by
    decide
  rw [hw]
  constructor
  · rintro ⟨hV, hroot, hy⟩
    have hd : t.depthOf ≤ 3 := by
      have := t.depthOf_le_length
      rw [hy] at this
      exact this
    have hmem : t ∈ treesUpTo Unit ambG 3 ambG.initial [(), (), ()] :=
      (mem_treesUpTo_iff Unit ambG 3 ambG.initial [(), (), ()] t).mpr ⟨hV, hd, hy, hroot⟩
    rw [hSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  · rintro (rfl | rfl)
    · obtain ⟨hV, -, hy, hroot⟩ :=
        (mem_treesUpTo_iff Unit ambG 3 ambG.initial [(), (), ()] ambT₁).mp (ambT_mem 3 le_rfl).1
      exact ⟨hV, hroot, hy⟩
    · obtain ⟨hV, -, hy, hroot⟩ :=
        (mem_treesUpTo_iff Unit ambG 3 ambG.initial [(), (), ()] ambT₂).mp (ambT_mem 3 le_rfl).2
      exact ⟨hV, hroot, hy⟩

/-- Both trees of `a a a` have weight `(2 / 3) ^ 2 * (1 / 3) ^ 3`. -/
theorem amb_weights : ambT₁.weightOf cgWeightFun = (2 / 3) ^ 2 * (1 / 3) ^ 3 ∧
    ambT₂.weightOf cgWeightFun = (2 / 3) ^ 2 * (1 / 3) ^ 3 := by
  constructor <;>
    · simp only [ambT₁, ambT₂, PDerivTree.weightOf, cgWeightFun]
      norm_num

/-- The score of `a a a` is the common weight `(2 / 3) ^ 2 * (1 / 3) ^ 3` of its two trees,
half the inside value `2 * ((2 / 3) ^ 2 * (1 / 3) ^ 3)`, which sums over both. -/
theorem ambChart_one_three : ambChart 1 3 () = (2 / 3) ^ 2 * (1 / 3) ^ 3 := by
  have h := (max_product_cky_score_isGreatest Unit ambG ambG_cnf ambG_noempty cgWeightFun
    cgWeightFun_normalized 3 (by norm_num) (fun _ => ()) 1 3 le_rfl (by norm_num) le_rfl ()).1
    ⟨ambT₁, (amb_trees ambT₁).mpr (Or.inl rfl)⟩
  obtain ⟨t, ht, hw⟩ := h.1
  rw [← show t.weightOf cgWeightFun = ambChart 1 3 () from hw]
  rcases (amb_trees t).mp ht with rfl | rfl
  · exact amb_weights.1
  · exact amb_weights.2

/-- One nonterminal over the terminals `true` and `false`, with the lexical rules
`S → true` and `S → false`. -/
def lexG : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := {⟨(), [Symbol.terminal true]⟩, ⟨(), [Symbol.terminal false]⟩}

/-- Decidable equality on the nonterminals of `lexG`. -/
instance instDecidableEqLexGNT : DecidableEq lexG.NT := inferInstanceAs (DecidableEq Unit)

/-- Finiteness of the nonterminals of `lexG`. -/
instance instFintypeLexGNT : Fintype lexG.NT := inferInstanceAs (Fintype Unit)

/-- The rules of `lexG`. -/
theorem lexG_rules : lexG.rules =
    {⟨(), [Symbol.terminal true]⟩, ⟨(), [Symbol.terminal false]⟩} := rfl

/-- `lexG` is in Chomsky normal form. -/
theorem lexG_cnf : IsChomskyNormalForm lexG := by
  refine ⟨fun r hr => ?_, Or.inr fun r hr => ?_⟩ <;>
    · rw [lexG_rules, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp

/-- `lexG` has no empty production. -/
theorem lexG_noempty : ∀ r ∈ lexG.rules, r.output ≠ [] := by
  intro r hr
  rw [lexG_rules, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> simp

/-- The weights `1` for `S → true` and `0` for `S → false`. -/
noncomputable def lexWeight : ContextFreeRule Bool lexG.NT → ℝ
  | ⟨_, [Symbol.terminal true]⟩ => 1
  | _ => 0

/-- The weights of `lexG` are normalized. -/
theorem lexWeight_normalized : IsNormalized Bool lexG lexWeight := by
  refine ⟨fun r _ => ?_, fun A => ?_⟩
  · unfold lexWeight
    split <;> norm_num
  · have hfilter : lexG.rules.filter (fun r => r.input = A) = lexG.rules :=
      Finset.filter_true_of_mem fun r _ => rfl
    rw [hfilter, lexG_rules,
      Finset.sum_pair fun h => by simpa using congrArg ContextFreeRule.output h]
    simp [lexWeight]

/-- The max-product chart of `lexG` on the sentence `false`. -/
noncomputable def falseChart : ℕ → ℕ → lexG.NT → ℝ :=
  (max_product_cky_score Bool lexG lexG_cnf lexG_noempty lexWeight lexWeight_normalized 1
    (by norm_num) fun _ => false).1

/-- The one-word span `false` has a parse tree, the leaf for `S → false`, yet scores `0`: its
only tree has weight `0`. -/
theorem falseChart_one_one : (∃ t : PDerivTree lexG.NT Bool, IsValidTree Bool lexG t ∧
    t.rootOf = () ∧ t.yieldOf = (List.ofFn fun _ : Fin 1 => false).extract (1 - 1) 1) ∧
    falseChart 1 1 () = 0 := by
  have hR : (⟨(), [Symbol.terminal false]⟩ : ContextFreeRule Bool lexG.NT) ∈ lexG.rules := by
    rw [lexG_rules]
    simp
  refine ⟨⟨.leaf () false, hR, rfl, rfl⟩, ?_⟩
  have h := (max_product_cky_score Bool lexG lexG_cnf lexG_noempty lexWeight
    lexWeight_normalized 1 (by norm_num) fun _ => false).2.1 1 le_rfl le_rfl ()
  simp only [leafWeight] at h
  rw [ite_eq_left hR] at h
  exact h

/-- The max-product chart of `lexG` on the sentence `true false`. -/
noncomputable def pairChart : ℕ → ℕ → lexG.NT → ℝ :=
  (max_product_cky_score Bool lexG lexG_cnf lexG_noempty lexWeight lexWeight_normalized 2
    (by norm_num) ![true, false]).1

/-- The two-word span `true false` has no parse tree, since `lexG` has no binary rule, and it
scores `0`. -/
theorem pairChart_one_two : pairChart 1 2 () = 0 := by
  refine (max_product_cky_score_isGreatest Bool lexG lexG_cnf lexG_noempty lexWeight
    lexWeight_normalized 2 (by norm_num) ![true, false] 1 2 le_rfl (by norm_num) le_rfl ()).2 ?_
  refine Set.eq_empty_iff_forall_notMem.mpr fun t ⟨hV, _, hy⟩ => ?_
  cases t with
  | leaf A a =>
      have hlen := congrArg List.length hy
      simp [PDerivTree.yieldOf] at hlen
  | node A B C l r =>
      have hR := hV.1
      rw [lexG_rules, Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with h | h <;> simpa using congrArg ContextFreeRule.output h

end CSLibExtTest.Computability.Languages.ContextFree.MaxProductCKY
