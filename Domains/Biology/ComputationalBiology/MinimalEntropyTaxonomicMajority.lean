/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.TaxonomicEvaluation
public import MathlibExt.Combinatorics.Tree.SubtreeCollapse
public import MathlibExt.InformationTheory.EmpiricalEntropyCounts

/-!
# Minimal-entropy reduction to an α-majority on a taxonomy tree

A taxonomy tree is a partial order `X` in which `a' ≤ a` means that the taxon `a'` is an ancestor
of `a` or equal to it, the ancestors of every taxon form a chain
(`∀ a, IsChain (· ≤ ·) (Set.Iic a)`), and the root is the least element `⊥`; the subtree rooted
at `x` is `Set.Ici x`. A contig carries an annotation tuple `A : Fin N → X`, and `count A z` is the
number `r_A(z)` of entries equal to `z`.

* `HasAlphaMajority α A`: some taxon accounts for at least `α N` entries. For `1/2 < α` and
  `N > 0` that taxon is unique (`eq_of_le_count`), an `α`-majority is an `α'`-majority for
  `α' ≤ α` (`HasAlphaMajority.mono`), and collapsing every entry to the root gives a
  `1`-majority (`hasAlphaMajority_one_bot`).
* `IsReduction A' A`: every entry of `A'` is an ancestor of, or equal to, the entry of `A` at the
  same position. `IsConsistent A`: no entry is a strict ancestor of another.
  `IsConsistentReduction A' A`: a reduction whose result is consistent.
* `entropy A`: the Shannon entropy, in nats, of the empirical distribution `p_A(z) = r_A(z) / N`,
  which is CSLibExt's `empiricalEntropy` over the positions. Its closed form is
  `H(A) = log N - (1 / N) ∑_z r_A(z) log r_A(z)` (`entropy_eq`), so the change
  `|H(A) - H(A')|` is `|∑_z r_{A'}(z) log r_{A'}(z) - ∑_z r_A(z) log r_A(z)| / N`
  (`abs_entropy_sub_entropy`), and a consistent reduction does not increase the entropy
  (`entropy_le_of_isConsistentReduction`).
* `IsMinimalEntropyReduction α A A'`: `A'` is a reduction of `A` with an `α`-majority whose
  entropy change is least among all reductions of `A` with an `α`-majority.
* `deltaH x A' = -∑_{z ∈ X_x} r_{A'}(z) log r_{A'}(z)` on a finite taxonomy satisfies the tree
  recursion `δH(x; A') = -r_{A'}(x) log r_{A'}(x) + ∑_{y ∈ Y_x} δH(y; A')` over the children of
  `x` (`deltaH_eq`).

The main result, `exists_collapse_minimal_entropy`, concerns a consistent tuple `A` and a
threshold `1/2 < α ≤ 1`: some taxon `x̂` has a consistent reduction `A''` of `A` with an
`α`-majority, in which `x̂` accounts for at least `α N` entries, whose entropy change is least
among all consistent reductions of `A` with an `α`-majority, and which differs from `A` only in
entries that become `x̂`; in fact `A''` collapses exactly the entries of the subtree of `x̂` onto
`x̂`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1
(Definitions 1–3, the expansion of `H(A)`, Equation (1) and Proposition 1).
<https://doi.org/10.1093/bioinformatics/btw400>
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.MinimalEntropyTaxonomicMajority

open Finset Real
open MathlibExt.Combinatorics.SubtreeCollapse
open InformationTheory (countLogCount countLogCount_le_of_ker_le)

variable {X : Type*} [PartialOrder X] [DecidableEq X] {N : ℕ}

/-- **Annotation count of a taxon.** For an annotation tuple `A : Fin N → X` and a taxon `z`,
`count A z = r_A(z)` is the number of positions `k` with `A k = z`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1,
Definition 2 (`r^A(z)`). -/
def count (A : Fin N → X) (z : X) : ℕ :=
  #{k | A k = z}

/-- **α-majority of an annotation tuple.** An annotation tuple `A : Fin N → X` has an
`α`-majority when some taxon `z` accounts for at least `α N` entries: `α * N ≤ count A z`. The
definition takes any real `α`; the source uses it for `α > 1/2`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1,
Definition 1. -/
def HasAlphaMajority (α : ℝ) (A : Fin N → X) : Prop :=
  ∃ z : X, α * N ≤ count A z

/-- **Reduction of an annotation tuple.** `A'` is a reduction of `A`, written `A' ⪯_r A` in the
source, when every entry of `A'` is an ancestor of, or equal to, the entry of `A` at the same
position: `A' k ≤ A k` for every `k`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
partial order `≼_r` on `n`-tuples). -/
def IsReduction (A' A : Fin N → X) : Prop :=
  ∀ k, A' k ≤ A k

/-- **Consistent annotation tuple.** An annotation tuple `A` is consistent when no entry is a
strict ancestor of another: `¬ A k < A l` for all positions `k` and `l`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
definition of a consistent annotation `n`-tuple). -/
def IsConsistent (A : Fin N → X) : Prop :=
  ∀ k l, ¬ A k < A l

/-- **Consistent reduction.** `A'` is a consistent reduction of `A` when it is a reduction of `A`
(`IsReduction A' A`) and is consistent (`IsConsistent A'`).

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
definition of a consistent reduction). -/
def IsConsistentReduction (A' A : Fin N → X) : Prop :=
  IsReduction A' A ∧ IsConsistent A'

/-- **Entropy of an annotation tuple.** For `A : Fin N → X`, `entropy A` is the Shannon entropy
in nats of the empirical distribution `p_A(z) = r_A(z) / N` of its entries,
`H(A) = -∑_z p_A(z) log p_A(z)`, the sum running over the taxa that occur. It is CSLibExt's
`empiricalEntropy` of the positions grouped by `A`; for `N = 0` it is `0`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1,
Definition 2. -/
noncomputable def entropy (A : Fin N → X) : ℝ :=
  CSLibExt.Bioinformatics.TaxonomicEvaluation.empiricalEntropy univ A

/-- **Minimal-entropy reduction.** For a threshold `α` and annotation tuples `A` and `A'`,
`A'` is a minimal-entropy reduction of `A` to an `α`-majority when `A'` is a reduction of `A`
with an `α`-majority and `|H(A) - H(A')| ≤ |H(A) - H(B)|` for every reduction `B` of `A` with an
`α`-majority.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1,
Definition 3. -/
def IsMinimalEntropyReduction (α : ℝ) (A A' : Fin N → X) : Prop :=
  IsReduction A' A ∧ HasAlphaMajority α A' ∧
    ∀ B : Fin N → X, IsReduction B A → HasAlphaMajority α B →
      |entropy A - entropy A'| ≤ |entropy A - entropy B|

/-- **Subtree entropy term.** On a finite taxonomy, for a taxon `x` and an annotation tuple
`A'`, `deltaH x A' = δH(x; A') = -∑_{z ∈ X_x} r_{A'}(z) log r_{A'}(z)`, the sum over the subtree
`X_x` of the taxa `z` with `x ≤ z`; a taxon that does not occur contributes `0`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1
(`δH(x; A, A')` before Equation (1)). -/
noncomputable def deltaH [Fintype X] [DecidableLE X] (x : X) (A' : Fin N → X) : ℝ :=
  -∑ z ∈ univ.filter (fun z => x ≤ z), (count A' z : ℝ) * log (count A' z)

omit [PartialOrder X] in
/-- **Closed form of the entropy of an annotation tuple.** For every annotation tuple
`A : Fin N → X`, `H(A) = log N - (1 / N) ∑_z r_A(z) log r_A(z)`, the sum running over the taxa
that occur in `A`. For `N = 0` both sides are `0`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
displayed expansion of `H(A)` before Equation (1)). -/
theorem entropy_eq (A : Fin N → X) :
    entropy A = log N - 1 / N * ∑ z ∈ univ.image A, (count A z : ℝ) * log (count A z) := by
  have h := InformationTheory.neg_sum_div_mul_log_div_eq A
  rw [Fintype.card_fin] at h
  simp only [entropy, CSLibExt.Bioinformatics.TaxonomicEvaluation.empiricalEntropy,
    CSLibExt.Bioinformatics.TaxonomicEvaluation.groupFrequency, card_univ, Fintype.card_fin]
  rw [h, one_div_mul_eq_div]
  rfl

omit [PartialOrder X] in
/-- **The entropy through the count-log-count sum.** For every annotation tuple `A : Fin N → X`,
`H(A) = log N - countLogCount A / N`, where `countLogCount A = ∑_z r_A(z) log r_A(z)`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
displayed expansion of `H(A)` before Equation (1)). -/
theorem entropy_eq_log_sub_countLogCount (A : Fin N → X) :
    entropy A = log N - countLogCount A / N := by
  rw [entropy_eq, one_div_mul_eq_div]
  rfl

omit [PartialOrder X] in
/-- **The entropy as an average over the entries.** For every annotation tuple
`A : Fin N → X`, `H(A) = log N - (1 / N) ∑_k log r_A(A k)`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
displayed expansion of `H(A)` before Equation (1)). -/
theorem entropy_eq_log_sub_sum_log (A : Fin N → X) :
    entropy A = log N - 1 / N * ∑ k, log (count A (A k)) := by
  rw [entropy_eq_log_sub_countLogCount, InformationTheory.countLogCount_eq_sum_log,
    one_div_mul_eq_div]
  rfl

omit [PartialOrder X] in
/-- **The entropy change through the count-log-count sums.** For annotation tuples `A` and `A'`
of length `N`, `|H(A) - H(A')| = |countLogCount A' - countLogCount A| / N`, where
`countLogCount A = ∑_z r_A(z) log r_A(z)`: as `log N` and `H(A)` are fixed, minimizing the
entropy change over the tuples `A'` amounts to optimizing `∑_z r_{A'}(z) log r_{A'}(z)`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
expression of `ΔH(A, A')` before Equation (1)). -/
theorem abs_entropy_sub_entropy (A A' : Fin N → X) :
    |entropy A - entropy A'| = |countLogCount A' - countLogCount A| / N := by
  rw [entropy_eq_log_sub_countLogCount, entropy_eq_log_sub_countLogCount,
    show log N - countLogCount A / N - (log N - countLogCount A' / N) =
      (countLogCount A' - countLogCount A) / N by ring,
    abs_div, Nat.abs_cast]

/-- **A consistent reduction does not decrease the count-log-count sum.** Let `X` be a taxonomy
tree (the ancestors of every taxon form a chain) and `A'` a consistent reduction of `A`. Then
`countLogCount A ≤ countLogCount A'`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
observation that a reduction `A'` of `A` conveys no new information about `A`). -/
theorem countLogCount_le_of_isConsistentReduction
    (hT : ∀ a : X, IsChain (· ≤ ·) (Set.Iic a)) {A A' : Fin N → X}
    (h : IsConsistentReduction A' A) : countLogCount A ≤ countLogCount A' :=
  countLogCount_le_of_ker_le (ker_le_ker_of_le hT h.1 h.2)

/-- **A consistent reduction does not increase the entropy.** Let `X` be a taxonomy tree (the
ancestors of every taxon form a chain) and `A'` a consistent reduction of `A`. Then
`H(A') ≤ H(A)`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
observation that a reduction `A'` of `A` conveys no new information about `A`). -/
theorem entropy_le_of_isConsistentReduction
    (hT : ∀ a : X, IsChain (· ≤ ·) (Set.Iic a)) {A A' : Fin N → X}
    (h : IsConsistentReduction A' A) : entropy A' ≤ entropy A := by
  rw [entropy_eq_log_sub_countLogCount, entropy_eq_log_sub_countLogCount]
  have := countLogCount_le_of_isConsistentReduction hT h
  gcongr

omit [PartialOrder X] in
/-- **An α-majority taxon is unique.** Let `1/2 < α`, `0 < N`, and let `A : Fin N → X` be an
annotation tuple in which each of the taxa `z` and `z'` accounts for at least `α N` entries.
Then `z = z'`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1,
Definition 1. -/
theorem eq_of_le_count {α : ℝ} (hα : 1 / 2 < α) (hN : 0 < N) {A : Fin N → X} {z z' : X}
    (hz : α * N ≤ count A z) (hz' : α * N ≤ count A z') : z = z' := by
  by_contra hne
  have hdisj : Disjoint (univ.filter fun k => A k = z) (univ.filter fun k => A k = z') :=
    disjoint_filter.mpr fun k _ h h' => hne (h.symm.trans h')
  have hle : count A z + count A z' ≤ N := by
    rw [count, count, ← card_union_of_disjoint hdisj]
    exact (card_le_univ _).trans (Fintype.card_fin N).le
  have hle' : (count A z : ℝ) + count A z' ≤ N := by exact_mod_cast hle
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  nlinarith

omit [PartialOrder X] in
/-- **An α-majority is an α'-majority for every smaller threshold.** If `α' ≤ α` and the
annotation tuple `A` has an `α`-majority, then `A` has an `α'`-majority.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
remark after Definition 1). -/
theorem HasAlphaMajority.mono {α α' : ℝ} (h : α' ≤ α) {A : Fin N → X}
    (hA : HasAlphaMajority α A) : HasAlphaMajority α' A := by
  obtain ⟨z, hz⟩ := hA
  exact ⟨z, (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)).trans hz⟩

omit [DecidableEq X] in
/-- **Collapsing to the root is a consistent reduction.** On a taxonomy with root `⊥`, the tuple
with every entry equal to `⊥` is a consistent reduction of every annotation tuple `A`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
reduction of every taxon to the root `x^*`). -/
theorem isConsistentReduction_bot [OrderBot X] (A : Fin N → X) :
    IsConsistentReduction (fun _ => (⊥ : X)) A :=
  ⟨fun _ => bot_le, fun _ _ => lt_irrefl _⟩

/-- **Collapsing to the root yields a 1-majority.** On a taxonomy with root `⊥`, the tuple of
length `N` with every entry equal to `⊥` has a `1`-majority.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
tuple `A^*` of roots as a possible solution). -/
theorem hasAlphaMajority_one_bot [OrderBot X] :
    HasAlphaMajority 1 (fun _ : Fin N => (⊥ : X)) :=
  ⟨⊥, by simp [count]⟩

/-- **Tree recursion of the subtree entropy term.** Let `X` be a finite taxonomy tree (the
ancestors of every taxon form a chain), `x` a taxon and `A'` an annotation tuple. Then
`δH(x; A') = -r_{A'}(x) log r_{A'}(x) + ∑_{y ∈ Y_x} δH(y; A')`, where `Y_x` is the set of
children of `x`, the taxa `y` covering `x` (`x ⋖ y`).

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1,
Equation (1). -/
theorem deltaH_eq [Fintype X] [DecidableLE X] [DecidableRel (CovBy : X → X → Prop)]
    (hT : ∀ a : X, IsChain (· ≤ ·) (Set.Iic a)) (x : X) (A' : Fin N → X) :
    deltaH x A' = -((count A' x : ℝ) * log (count A' x)) +
      ∑ y ∈ univ.filter (fun y => x ⋖ y), deltaH y A' := by
  simp only [deltaH]
  rw [sum_filter_le_eq_add_sum_covBy hT (fun z => (count A' z : ℝ) * log (count A' z)) x,
    neg_add, sum_neg_distrib]

/-- **An optimal consistent reduction collapses one subtree.** Let `X` be a taxonomy tree with
root `⊥` (the ancestors of every taxon form a chain), let `A : Fin N → X` be a consistent
annotation tuple (no entry is a strict ancestor of another) and let `1/2 < α ≤ 1`. Then there
are a taxon `x̂` and a consistent reduction `A''` of `A` such that (i) `A''` has an
`α`-majority; (ii) `|H(A) - H(A'')| ≤ |H(A) - H(B)|` for every consistent reduction `B` of `A`
with an `α`-majority; and (iii) `A''` differs from `A` only in entries that become `x̂`. Moreover
`A''` collapses exactly the entries of the subtree of `x̂` onto `x̂`,
`A'' k = if x̂ ≤ A k then x̂ else A k`, and `x̂` accounts for at least `α N` entries of `A''`.

Source: after N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for
taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542,
Section 2.1, Proposition 1 and its proof, stated there for any n-tuple of annotations. -/
theorem exists_collapse_minimal_entropy [OrderBot X] [DecidableLE X]
    (hT : ∀ a : X, IsChain (· ≤ ·) (Set.Iic a)) {A : Fin N → X} (hA : IsConsistent A)
    {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) :
    ∃ (x : X) (A'' : Fin N → X), IsConsistentReduction A'' A ∧ HasAlphaMajority α A'' ∧
      (∀ B : Fin N → X, IsConsistentReduction B A → HasAlphaMajority α B →
        |entropy A - entropy A''| ≤ |entropy A - entropy B|) ∧
      (∀ k, A'' k ≠ A k → A'' k = x) ∧
      (∀ k, A'' k = if x ≤ A k then x else A k) ∧
      α * N ≤ count A'' x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsub : ∀ B : Fin 0 → X, B = A := fun B => funext fun k => k.elim0
    refine ⟨⊥, A, ⟨fun _ => le_rfl, hA⟩, ⟨⊥, by simp⟩, fun B _ _ => by rw [hsub B],
      fun k => k.elim0, fun k => k.elim0, by simp⟩
  · have ht : 0 < α * N := mul_pos (by linarith) (by exact_mod_cast hN)
    have htN : α * N ≤ Fintype.card (Fin N) := by
      rw [Fintype.card_fin]
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    obtain ⟨x, hle, hcons, hcnt, hopt⟩ :=
      exists_collapse_le_of_le hT hA ht htN countLogCount
        (fun _ _ h => countLogCount_le_of_ker_le h)
    have hred : IsConsistentReduction (fun k => collapse x (A k)) A := ⟨hle, hcons⟩
    refine ⟨x, fun k => collapse x (A k), hred, ⟨x, hcnt⟩, ?_, ?_, fun _ => rfl, hcnt⟩
    · rintro B ⟨hBA, hB⟩ ⟨z, hz⟩
      rw [abs_entropy_sub_entropy, abs_entropy_sub_entropy,
        abs_of_nonneg (sub_nonneg.mpr (countLogCount_le_of_isConsistentReduction hT hred)),
        abs_of_nonneg (sub_nonneg.mpr (countLogCount_le_of_isConsistentReduction hT ⟨hBA, hB⟩))]
      have := hopt B hBA hB z hz
      gcongr
    · intro k hk
      rcases collapse_eq_self_or_eq x (A k) with h | h
      exacts [absurd h hk, h]

end Domains.Biology.ComputationalBiology.MinimalEntropyTaxonomicMajority
