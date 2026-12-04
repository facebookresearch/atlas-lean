/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.ReadabilityBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Readability of trees, `C₄`-free graphs and almost all graphs

Statements of Chikhi, Medvedev, Milanič and Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), about the readability of bipartite graphs and digraphs.

* For a tree `T` (the graph `bipGraph R` on `S ⊕ P` is a tree, `S` and `P` finite),
  `bipReadability R ≤ p4Number R` (the inequality `r(T) ≤ t` of Theorem 3.1; the other
  inequality is `p4Number_le_bipReadability`).
* For a `C₄`-free `R` on finite `S` and `P`, `bipReadability R ≤ strictP4Number R` (the
  inequality `r(G) ≤ t` of Theorem 3.2).
* Almost all balanced bipartite graphs with parts `Fin n`, and almost all digraphs on `Fin n`,
  have readability at least `c n / log n` for some `c > 0`; over a fixed finite alphabet, the
  graphs with an overlap labeling of length less than `c n` are a vanishing fraction for some
  `c > 0` (Theorem 4.1). A graph is a relation `Fin n → Fin n → Prop`, so there are
  `2 ^ (n ^ 2)` of them.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability

open Filter Topology

universe u

/-- **Readability of trees: the upper bound.**
Let `S` and `P` be finite and let `R : S → P → Prop` be such that `bipGraph R` is a tree.
Then `bipReadability R ≤ p4Number R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.1 and Lemma 3.3. -/
public theorem_wanted bipReadability_le_p4Number_of_isTree {S P : Type u} [Finite S]
    [Finite P] (R : S → P → Prop) (hT : (bipGraph R).IsTree) :
    bipReadability R ≤ p4Number R

/-- **Readability of `C₄`-free graphs: the upper bound.**
Let `S` and `P` be finite and let `R : S → P → Prop` be `C₄`-free. Then
`bipReadability R ≤ strictP4Number R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.2 and Lemma 3.3. -/
public theorem_wanted bipReadability_le_strictP4Number_of_isC4Free {S P : Type u} [Finite S]
    [Finite P] (R : S → P → Prop) (hC : IsC4Free R) :
    bipReadability R ≤ strictP4Number R

/-- **Almost all bipartite graphs have large readability.**
There is `c > 0` such that the fraction of relations `G : Fin n → Fin n → Prop` with
`bipReadability G < c n / log n` tends to `0` as `n → ∞`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (proof in Section 4.1 and Appendix A.4). -/
public theorem_wanted tendsto_card_bipReadability_lt_div_log :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop // (bipReadability G : ℝ) < c * n / Real.log n} : ℝ) /
        2 ^ (n ^ 2)) atTop (𝓝 0)

/-- **Almost all digraphs have large readability.**
There is `c > 0` such that the fraction of relations `G : Fin n → Fin n → Prop` whose digraph
`⟨G⟩` has `readability ⟨G⟩ < c n / log n` tends to `0` as `n → ∞`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (proof in Section 4.1 and Appendix A.4). -/
public theorem_wanted tendsto_card_readability_lt_div_log :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop //
        (readability (⟨G⟩ : Digraph (Fin n)) : ℝ) < c * n / Real.log n} : ℝ) /
        2 ^ (n ^ 2)) atTop (𝓝 0)

/-- **Short labelings over a fixed alphabet are rare (bipartite graphs).**
For every finite alphabet `α` there is `c > 0` such that the fraction of relations
`G : Fin n → Fin n → Prop` having an overlap labeling over `α` of some length `r < c n` tends
to `0` as `n → ∞`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (constant-size alphabet; proof in
Section 4.1). -/
public theorem_wanted tendsto_card_bipOverlapLabeling_lt_of_finite (α : Type) [Finite α] :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop // ∃ (ℓs ℓp : Fin n → List α) (r : ℕ),
        (r : ℝ) < c * n ∧ IsBipOverlapLabeling G ℓs ℓp r} : ℝ) / 2 ^ (n ^ 2)) atTop (𝓝 0)

/-- **Short labelings over a fixed alphabet are rare (digraphs).**
For every finite alphabet `α` there is `c > 0` such that the fraction of relations
`G : Fin n → Fin n → Prop` whose digraph `⟨G⟩` has an injective overlap labeling over `α` of
some length `r < c n` tends to `0` as `n → ∞`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (constant-size alphabet; proof in
Section 4.1). -/
public theorem_wanted tendsto_card_overlapLabeling_lt_of_finite (α : Type) [Finite α] :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop // ∃ (ℓ : Fin n → List α) (r : ℕ),
        (r : ℝ) < c * n ∧ Function.Injective ℓ ∧
          IsOverlapLabeling (⟨G⟩ : Digraph (Fin n)) ℓ r} : ℝ) / 2 ^ (n ^ 2)) atTop (𝓝 0)

end MathlibExt.Combinatorics.Digraph.OverlapReadability
