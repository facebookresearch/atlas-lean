/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.GlobalMarkov
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Canonical junctions: chain, fork and collider

The three ways two edges can meet at a middle node of a causal Bayesian network
(Pearl, Glymour and Jewell 2016, §2.2–2.4). In a chain `0 → 1 → 2` and in a fork `1 ← 0 → 2`,
conditioning on the middle node makes the end nodes independent, for every choice of tables;
this is the global Markov property (`BayesNet.condIndep_of_dSeparated`) applied to the
d-separation of the end nodes by the middle node. In a collider `0 → 2 ← 1` with independent
parents, conditioning on the collider can create dependence (Berkson's paradox, explaining
away): an explicit finite law shows this. Faithfulness is not assumed: the collider statement
is about one explicit law, not about every law on the graph.

## Main definitions

* `Junctions.chainPa`, `Junctions.forkPa`, `Junctions.colliderPa`: the three graphs on three nodes.
* `Junctions.berksonNet`: independent fair coins `X₀`, `X₁` and `X₂ = X₀ ∨ X₁`.

## Main results

* `Junctions.condIndep_chain`, `Junctions.condIndep_fork`: `X₀ ⫫ X₂ | X₁` on the chain and
  `X₁ ⫫ X₂ | X₀` on the fork, for all tables.
* `Junctions.berksonNet_marginal_collider`: `P(X₂ = true) = 3/4`.
* `Junctions.berksonNet_condIndep_parents`: `X₀ ⫫ X₁` in the collider law.
* `Junctions.berksonNet_not_condIndep_given_collider`: `¬ X₀ ⫫ X₁ | X₂`.

## References

* J. Pearl, M. Glymour and N. P. Jewell, *Causal Inference in Statistics: A Primer*, Wiley
  (2016), §2.2–2.4.
* J. Berkson, *Limitations of the application of fourfold table analysis to hospital data*,
  Biometrics Bulletin 2(3) (1946), 47–53.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

namespace Junctions

open Finset Convexity MetaMathlibExt.FiniteWeight

/-- The chain `0 → 1 → 2`: node `1` has parent `0`, node `2` has parent `1`. -/
def chainPa : (k : Fin 3) → Finset (Fin k)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => {0}
  | ⟨2, _⟩ => {1}
  | ⟨_ + 3, h⟩ => absurd h (by omega)

/-- The fork `1 ← 0 → 2`: nodes `1` and `2` both have the single parent `0`. -/
def forkPa : (k : Fin 3) → Finset (Fin k)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => {0}
  | ⟨2, _⟩ => {0}
  | ⟨_ + 3, h⟩ => absurd h (by omega)

/-- The collider `0 → 2 ← 1`: node `2` has parents `0` and `1`; nodes `0`, `1` have none. -/
def colliderPa : (k : Fin 3) → Finset (Fin k)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => ∅
  | ⟨2, _⟩ => {0, 1}
  | ⟨_ + 3, h⟩ => absurd h (by omega)

theorem chain_edge {α : Type*}
    (cpt : (k : Fin 3) → (chainPa k → α) → StdSimplex ℝ α) {i j : Fin 3} :
    (BayesNet.mk chainPa cpt).Edge i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
  change (∃ h : (i : ℕ) < j, (⟨i, h⟩ : Fin j) ∈ chainPa j) ↔ _
  fin_cases i <;> fin_cases j <;> decide

/-- On three nodes, a path `p` (without repeated nodes) from `x` to a node `y ≠ x` is either
`[x, y]` with `x`, `y` adjacent, or `[x, m, y]` through a node `m` different from `x` and `y`
and adjacent to both. -/
private theorem isPath_three {α : Type*} {b : BayesNet α 3} {x y : Fin 3} {p : List (Fin 3)}
    (hxy : x ≠ y) (hp : b.IsPath x y p) :
    (p = [x, y] ∧ b.Adj x y) ∨
      ∃ m, m ≠ x ∧ m ≠ y ∧ p = [x, m, y] ∧ b.Adj x m ∧ b.Adj m y := by
  obtain ⟨hnd, hch, hh, hlast⟩ := hp
  have hlen : p.length ≤ 3 := by simpa using hnd.length_le_card
  rcases p with _ | ⟨a, _ | ⟨m, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp at hh
  · simp at hh hlast
    subst hh hlast
    exact absurd rfl hxy
  · simp at hh hlast
    subst hh hlast
    exact Or.inl ⟨rfl, (List.isChain_cons_cons.1 hch).1⟩
  · simp at hh hlast hnd
    subst hh hlast
    simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true] at hch
    exact Or.inr ⟨m, Ne.symm hnd.1.1, hnd.2, rfl, hch⟩
  · simp at hlen

theorem chain_dsep {α : Type*} [Nonempty α]
    (cpt : (k : Fin 3) → (chainPa k → α) → StdSimplex ℝ α) :
    (BayesNet.mk chainPa cpt).DSeparated {0} {2} {1} := by
  intro x hx y hy p hp
  simp only [Set.mem_singleton_iff] at hx hy
  subst hx hy
  rcases isPath_three (by decide) hp with ⟨-, hadj⟩ | ⟨m, hm0, hm2, rfl, -⟩
  · simp [BayesNet.Adj, chain_edge] at hadj
  · obtain rfl : m = 1 := by fin_cases m <;> simp_all
    exact ⟨0, by decide, Or.inr ⟨by simp only [chain_edge]; decide, by simp⟩⟩

theorem fork_edge {α : Type*}
    (cpt : (k : Fin 3) → (forkPa k → α) → StdSimplex ℝ α) {i j : Fin 3} :
    (BayesNet.mk forkPa cpt).Edge i j ↔ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) := by
  change (∃ h : (i : ℕ) < j, (⟨i, h⟩ : Fin j) ∈ forkPa j) ↔ _
  fin_cases i <;> fin_cases j <;> decide

theorem fork_dsep {α : Type*} [Nonempty α]
    (cpt : (k : Fin 3) → (forkPa k → α) → StdSimplex ℝ α) :
    (BayesNet.mk forkPa cpt).DSeparated {1} {2} {0} := by
  intro x hx y hy p hp
  simp only [Set.mem_singleton_iff] at hx hy
  subst hx hy
  rcases isPath_three (by decide) hp with ⟨-, hadj⟩ | ⟨m, hm1, hm2, rfl, -⟩
  · simp [BayesNet.Adj, fork_edge] at hadj
  · obtain rfl : m = 0 := by fin_cases m <;> simp_all
    exact ⟨0, by decide, Or.inr ⟨by simp only [fork_edge]; decide, by simp⟩⟩

/-- **Chain junction.** For every finite nonempty value set and every choice of conditional
probability tables on the chain $0 \to 1 \to 2$, the end nodes are conditionally independent given
the middle node: $X_0 \perp X_2 \mid X_1$. -/
theorem condIndep_chain {α : Type*} [Fintype α] [Nonempty α]
    (cpt : (k : Fin 3) → (chainPa k → α) → StdSimplex ℝ α) :
    CondIndep (BayesNet.mk chainPa cpt).joint {0} {2} {1} := by
  exact (BayesNet.mk chainPa cpt).condIndep_of_dSeparated (chain_dsep cpt)

/-- **Fork junction.** For every finite nonempty value set and every choice of conditional
probability tables on the fork $1 \leftarrow 0 \to 2$, the two children are conditionally
independent given the common parent: $X_1 \perp X_2 \mid X_0$. -/
theorem condIndep_fork {α : Type*} [Fintype α] [Nonempty α]
    (cpt : (k : Fin 3) → (forkPa k → α) → StdSimplex ℝ α) :
    CondIndep (BayesNet.mk forkPa cpt).joint {1} {2} {0} := by
  exact (BayesNet.mk forkPa cpt).condIndep_of_dSeparated (fork_dsep cpt)

/-- The fair coin on `Bool`. -/
noncomputable def fairCoin : StdSimplex ℝ Bool :=
  StdSimplex.duple (s := (1 / 2 : ℝ)) (t := 1 / 2) true false (by norm_num) (by norm_num)
    (by norm_num)

theorem fairCoin_weights (a : Bool) : fairCoin.weights a = 1 / 2 := by
  cases a <;> norm_num [fairCoin, StdSimplex.duple]

theorem single_weights_same (b : Bool) : (StdSimplex.single b).weights b = 1 := by
  simp [StdSimplex.single]

theorem single_weights_ne {a d : Bool} (h : a ≠ d) :
    (StdSimplex.single d).weights a = 0 := by
  simp [StdSimplex.single, h, Ne.symm h]

/-- The explicit collider law (Berkson's paradox, explaining away): `X₀` and `X₁` are
independent fair coins and `X₂ = X₀ ∨ X₁` (deterministic: node `2` is `true` exactly when
one of its parents `0`, `1` is). -/
noncomputable def berksonNet : BayesNet Bool 3 where
  pa := colliderPa
  cpt k u := if (k : ℕ) = 2 then StdSimplex.single (decide (∃ i, u i = true)) else fairCoin

theorem berkson_cpt_0 (u : berksonNet.pa 0 → Bool) (a : Bool) :
    (berksonNet.cpt 0 u).weights a = 1 / 2 := by
  have h : berksonNet.cpt 0 u = fairCoin := rfl
  rw [h]
  exact fairCoin_weights a

theorem berkson_cpt_1 (u : berksonNet.pa 1 → Bool) (a : Bool) :
    (berksonNet.cpt 1 u).weights a = 1 / 2 := by
  have h : berksonNet.cpt 1 u = fairCoin := rfl
  rw [h]
  exact fairCoin_weights a

theorem berkson_cpt_2 (u : berksonNet.pa 2 → Bool) (a : Bool) :
    (berksonNet.cpt 2 u).weights a =
      if decide (∃ i, u i = true) = a then 1 else 0 := by
  have h : berksonNet.cpt 2 u = StdSimplex.single (decide (∃ i, u i = true)) := rfl
  rw [h]
  by_cases hda : decide (∃ i, u i = true) = a
  · rw [ite_eq_left hda, ← hda, StdSimplex.weights_single, Finsupp.single_eq_same]
  · rw [ite_eq_right hda, StdSimplex.weights_single]
    exact Finsupp.single_eq_of_ne (Ne.symm hda)

theorem berkson_exists_iff (x : Fin 3 → Bool) (h : ((2 : Fin 3) : ℕ) ≤ 3) :
    (∃ i : berksonNet.pa 2, x (Fin.castLE h i) = true) ↔
      (x 0 = true ∨ x 1 = true) := by
  have hfin : ∀ j : Fin ((2 : Fin 3) : ℕ),
      j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by
    decide
  constructor
  · rintro ⟨i, hi⟩
    rcases hfin i with h2 | h2
    · left
      have e : Fin.castLE h i = 0 := by rw [h2]; rfl
      rw [e] at hi
      exact hi
    · right
      have e : Fin.castLE h i = 1 := by rw [h2]; rfl
      rw [e] at hi
      exact hi
  · rintro (h0 | h1)
    · refine ⟨⟨⟨0, by decide⟩, by decide⟩, ?_⟩
      show x (Fin.castLE h (⟨0, by decide⟩ : Fin ((2 : Fin 3) : ℕ))) = true
      have e : Fin.castLE h (⟨0, by decide⟩ : Fin ((2 : Fin 3) : ℕ)) = 0 := rfl
      rw [e]
      exact h0
    · refine ⟨⟨⟨1, by decide⟩, by decide⟩, ?_⟩
      show x (Fin.castLE h (⟨1, by decide⟩ : Fin ((2 : Fin 3) : ℕ))) = true
      have e : Fin.castLE h (⟨1, by decide⟩ : Fin ((2 : Fin 3) : ℕ)) = 1 := rfl
      rw [e]
      exact h1

theorem berksonNet_joint (x : Fin 3 → Bool) :
    berksonNet.joint x =
      if decide (x 0 = true ∨ x 1 = true) = x 2 then 1 / 4 else 0 := by
  rw [BayesNet.joint_eq_prod, Fin.prod_univ_three, berkson_cpt_0, berkson_cpt_1,
    berkson_cpt_2]
  have hiff : (∃ i : berksonNet.pa 2, (fun j => x (Fin.castLE (2 : Fin 3).2.le j)) i = true) ↔
      (x 0 = true ∨ x 1 = true) :=
    berkson_exists_iff x _
  have dcongr : decide (∃ i : berksonNet.pa 2,
      (fun j => x (Fin.castLE (2 : Fin 3).2.le j)) i = true) =
      decide (x 0 = true ∨ x 1 = true) := by
    by_cases hP : (∃ i : berksonNet.pa 2, (fun j => x (Fin.castLE (2 : Fin 3).2.le j)) i = true)
    · have hQ : (x 0 = true ∨ x 1 = true) := hiff.mp hP
      rw [decide_eq_true hP, decide_eq_true hQ]
    · have hQ : ¬ (x 0 = true ∨ x 1 = true) := fun hQ => hP (hiff.mpr hQ)
      rw [decide_eq_false hP, decide_eq_false hQ]
  rw [dcongr]
  by_cases h2 : decide (x 0 = true ∨ x 1 = true) = x 2
  · rw [ite_eq_left h2, ite_eq_left h2]
    norm_num
  · rw [ite_eq_right h2, ite_eq_right h2]
    norm_num

theorem berkson_joint_TTT : berksonNet.joint ![true, true, true] = 1 / 4 := by
  rw [berksonNet_joint,
    ite_eq_left (show decide (![true, true, true] 0 = true ∨
      ![true, true, true] 1 = true) = ![true, true, true] 2 from by decide)]

theorem berkson_joint_TFT : berksonNet.joint ![true, false, true] = 1 / 4 := by
  rw [berksonNet_joint,
    ite_eq_left (show decide (![true, false, true] 0 = true ∨
      ![true, false, true] 1 = true) = ![true, false, true] 2 from by decide)]

theorem berkson_joint_FTT : berksonNet.joint ![false, true, true] = 1 / 4 := by
  rw [berksonNet_joint,
    ite_eq_left (show decide (![false, true, true] 0 = true ∨
      ![false, true, true] 1 = true) = ![false, true, true] 2 from by decide)]

theorem berkson_joint_FFT : berksonNet.joint ![false, false, true] = 0 := by
  rw [berksonNet_joint,
    ite_eq_right (show ¬ decide (![false, false, true] 0 = true ∨
      ![false, false, true] 1 = true) = ![false, false, true] 2 from by decide)]

/-- The sum of a real-valued function over the eight points of `Fin 3 → Bool`, written out
term by term. -/
private theorem sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ v, f v = f ![true, true, true] + f ![true, true, false] + f ![true, false, true] +
      f ![true, false, false] + f ![false, true, true] + f ![false, true, false] +
      f ![false, false, true] + f ![false, false, false] := by
  rw [show (univ : Finset (Fin 3 → Bool)) = {![true, true, true], ![true, true, false],
    ![true, false, true], ![true, false, false], ![false, true, true], ![false, true, false],
    ![false, false, true], ![false, false, false]} from by decide]
  simp [add_assoc]

theorem berkson_marginal_2 :
    marginal berksonNet.joint {2} ![true, true, true] = 3 / 4 := by
  rw [marginal, Finset.sum_filter, sum_fin3_bool]
  simp [berksonNet_joint]
  norm_num

theorem berkson_marginal_02 :
    marginal berksonNet.joint ({0} ∪ {2}) ![true, true, true] = 1 / 2 := by
  rw [marginal, Finset.sum_filter, sum_fin3_bool]
  simp [berksonNet_joint]
  norm_num

theorem berkson_marginal_12 :
    marginal berksonNet.joint ({1} ∪ {2}) ![true, true, true] = 1 / 2 := by
  rw [marginal, Finset.sum_filter, sum_fin3_bool]
  simp [berksonNet_joint]
  norm_num

theorem berkson_marginal_012 :
    marginal berksonNet.joint ({0} ∪ {1} ∪ {2}) ![true, true, true] = 1 / 4 := by
  rw [marginal, Finset.sum_filter, sum_fin3_bool]
  simp [berksonNet_joint]

theorem berkson_edge {i j : Fin 3} :
    berksonNet.Edge i j ↔ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
  change (∃ h : (i : ℕ) < j, (⟨i, h⟩ : Fin j) ∈ colliderPa j) ↔ _
  fin_cases i <;> fin_cases j <;> decide

theorem berkson_dsep_empty : berksonNet.DSeparated {0} {1} ∅ := by
  intro x hx y hy p hp
  simp only [Set.mem_singleton_iff] at hx hy
  subst hx hy
  rcases isPath_three (by decide) hp with ⟨-, hadj⟩ | ⟨m, hm0, hm1, rfl, -⟩
  · simp [BayesNet.Adj, berkson_edge] at hadj
  · obtain rfl : m = 2 := by fin_cases m <;> simp_all
    exact ⟨0, by decide, Or.inl ⟨by simp only [berkson_edge]; decide,
      by simp only [berkson_edge]; decide, by simp⟩⟩

/-- **The collider event has probability three quarters.** For independent fair bits $X_0$ and $X_1$
and their OR child $X_2$, $P(X_2 = \text{true}) = 3/4$. -/
theorem berksonNet_marginal_collider :
    marginal berksonNet.joint {2} ![true, true, true] = 3 / 4 := by
  exact berkson_marginal_2

/-- In the collider law the parents are independent, `X₀ ⫫ X₁` (conditioning on nothing). -/
theorem berksonNet_condIndep_parents : CondIndep berksonNet.joint {0} {1} ∅ := by
  exact berksonNet.condIndep_of_dSeparated berkson_dsep_empty

/-- **Collider junction (Berkson's paradox).** Let $X_0$ and $X_1$ be independent fair coins and
$X_2 = X_0 \lor X_1$. Then $X_0$ and $X_1$ are not conditionally independent given $X_2$. -/
theorem berksonNet_not_condIndep_given_collider :
    ¬ CondIndep berksonNet.joint {0} {1} {2} := by
  intro h
  have hTTT := h ![true, true, true]
  rw [berkson_marginal_012, berkson_marginal_2, berkson_marginal_02,
    berkson_marginal_12] at hTTT
  norm_num at hTTT

end Junctions

end Cslib.MachineLearning.GraphicalModels
