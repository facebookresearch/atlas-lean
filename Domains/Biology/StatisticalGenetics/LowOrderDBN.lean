/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteWeightSemigraphoid
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Low-order conditional dependence DAGs for dynamic gene networks

Lèbre models gene-expression time series by a dynamic Bayesian network whose edges point from the
previous time slice to the current one, and compares the full-order DAG `G_min`
(`X^j_{t−1} → X^i_t` iff `X^i_t` and `X^j_{t−1}` are dependent given all other previous genes) with
the `q`-th order DAG `G^{(q)}` (dependence given every `q` other previous genes).

This module formalizes, for a finite law with nonnegative weights (`MetaMathlibExt.FiniteWeight`),
the semigraphoid core of the comparison. Fix a target vertex `i`, the previous slice `Prev` with
`i ∉ Prev`, and a parent set `Pa ⊆ Prev` for which `i` is locally Markov:
`X^i ⊥ X^{Prev \ Pa} | X^{Pa}`.

* `nonParent_fullOrder`: every previous gene `j ∉ Pa` is a non-edge of `G_min`.
* `nonParent_lowOrder`: if `|Pa| ≤ q < |Prev|`, every `j ∉ Pa` is separated from `i` by some
  conditioning set `Q ⊇ Pa` of exactly `q` other previous genes, so it is a non-edge of `G^{(q)}`.
* `edgeQ_subset_edgeMin`: when `Pa` is the parent set of `G_min` (the source's Proposition 3), every
  edge of `G^{(q)}` is an edge of `G_min` once `q` is at least the number of parents (its
  Proposition 4 and Corollary 1).

The derivation uses only decomposition and weak union, which hold for nonnegative finite weights.
It also records why the source's pairwise reading of its Assumption 2 is weaker than the product
form its proof uses: `xorLaw` is pairwise independent but not product-form on three binary genes.

Vertices are indexed by gene and time, so the current target lies outside the previous slice even
for a self-lag, and the statements use only the joint law of the target and the previous slice.
`FiniteWeight` is a finite-state analogue, not a formalization of the source's density model; local
Markovness for the parent set is an explicit hypothesis. The DBN representation itself (the
source's Proposition 3, which needs the product form of the conditional density), the Gaussian
first-order case (Proposition 5) and the faithfulness inclusion (Proposition 6 and Corollary 2) are
not formalized here and are not stated as theorems.

## References

* S. Lèbre, "Inferring dynamic genetic networks with low order independencies",
  arXiv:0704.2551v1 (2007): Assumptions 1–2; §2.3, Proposition 3 (the minimal DBN DAG `G_min`);
  §3, Definition 4 (the `q`-th order DAG), Proposition 4 and Corollary 1 (`G^{(q)} ⊆ G_min`),
  Proposition 5 (Gaussian, `q = 1`), Proposition 6 and Corollary 2 (faithfulness).
-/

open Finset MetaMathlibExt.FiniteWeight

namespace Domains.Biology.StatisticalGenetics.LowOrderDBN

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]

/-- **A non-parent is a full-order non-edge.** If `i` is locally Markov for the parent set `Pa`
within the previous slice `Prev`, every `j ∈ Prev \ Pa` is conditionally independent of `i` given
all other previous genes.

Derived here, by weak union.

Source: S. Lèbre, "Inferring dynamic genetic networks with low order independencies",
arXiv:0704.2551v1 (2007), §2.3, Proposition 3 (the full-order DAG `G_min` and its parents). -/
theorem nonParent_fullOrder {p : (V → α) → ℝ} (hp : ∀ x, 0 ≤ p x) {i j : V} {Prev Pa : Finset V}
    (hi : i ∉ Prev) (hPa : Pa ⊆ Prev)
    (hloc : CondIndep p {i} (↑(Prev \ Pa)) ↑Pa) (hj : j ∈ Prev) (hjPa : j ∉ Pa) :
    CondIndep p {i} {j} ↑(Prev.erase j) := by
  have hsplit : (↑(Prev \ Pa) : Set V) = {j} ∪ ↑((Prev \ Pa).erase j) := by
    ext v; simp only [coe_sdiff, coe_erase, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff,
      mem_coe]; by_cases h : v = j <;> simp_all
  have h1 : CondIndep p ({j} ∪ ↑((Prev \ Pa).erase j)) {i} ↑Pa := by
    rw [← hsplit]; exact hloc.symm
  have hdisj : Disjoint ({j} ∪ (↑((Prev \ Pa).erase j) : Set V)) {i} := by
    rw [← hsplit, Set.disjoint_singleton_right]
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe]; tauto
  have h2 := condIndep_weak_union hp h1 hdisj
  have hset : (↑Pa ∪ ↑((Prev \ Pa).erase j) : Set V) = ↑(Prev.erase j) := by
    ext v; simp only [coe_erase, coe_sdiff, Set.mem_union, Set.mem_sdiff, mem_coe,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨⟨h1, _⟩, h3⟩)
      · exact ⟨hPa h, fun hv => hjPa (hv ▸ h)⟩
      · exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; by_cases h : v ∈ Pa
      · exact Or.inl h
      · exact Or.inr ⟨⟨h1, h⟩, h2⟩
  rw [hset] at h2
  exact h2.symm

/-- **A non-parent is a low-order non-edge.** If `i` is locally Markov for a parent set `Pa` of at
most `q` previous genes and the previous slice has more than `q` genes, every `j ∈ Prev \ Pa` is
conditionally independent of `i` given some set `Q ⊇ Pa` of exactly `q` other previous genes.

Derived here, by decomposition and weak union.

Source: S. Lèbre, "Inferring dynamic genetic networks with low order independencies",
arXiv:0704.2551v1 (2007), §3, Proposition 4 (with at most `q` parents per gene, a non-edge of
`G_min` is a non-edge of `G^{(q)}`). -/
theorem nonParent_lowOrder {p : (V → α) → ℝ} (hp : ∀ x, 0 ≤ p x) {i j : V} {Prev Pa : Finset V}
    (hi : i ∉ Prev) (hPa : Pa ⊆ Prev)
    (hloc : CondIndep p {i} (↑(Prev \ Pa)) ↑Pa) {q : ℕ} (hq1 : Pa.card ≤ q)
    (hq2 : q + 1 ≤ Prev.card) (hj : j ∈ Prev) (hjPa : j ∉ Pa) :
    ∃ Q : Finset V, Q ⊆ Prev.erase j ∧ Q.card = q ∧ Pa ⊆ Q ∧ CondIndep p {i} {j} ↑Q := by
  have hPaE : Pa ⊆ Prev.erase j := fun x hx =>
    mem_erase.mpr ⟨fun h => hjPa (h ▸ hx), hPa hx⟩
  obtain ⟨Q, hPaQ, hQ, hcard⟩ := exists_subsuperset_card_eq hPaE hq1
    (by rw [card_erase_of_mem hj]; omega)
  refine ⟨Q, hQ, hcard, hPaQ, ?_⟩
  have hQP : ∀ v ∈ Q, v ∈ Prev ∧ v ≠ j := fun v hv => by
    have := hQ hv; rw [mem_erase] at this; exact ⟨this.2, this.1⟩
  have hsplit : (↑(Prev \ Pa) : Set V) =
      ↑(Prev \ insert j Q) ∪ ({j} ∪ ↑(Q \ Pa)) := by
    ext v
    simp only [coe_sdiff, coe_insert, Set.mem_union, Set.mem_sdiff, mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_cases hvj : v = j
    · subst hvj; simp [hj, hjPa]
    · by_cases hvQ : v ∈ Q
      · have := hQP v hvQ; simp [hvj, hvQ, this.1]
      · have hvPa : v ∉ Pa := fun h => hvQ (hPaQ h)
        simp [hvj, hvQ, hvPa]
  have h0 : CondIndep p {i} (↑(Prev \ insert j Q) ∪ ({j} ∪ ↑(Q \ Pa))) ↑Pa := by
    rw [← hsplit]; exact hloc
  have hd0 : Disjoint ({i} : Set V) ↑(Prev \ insert j Q) := by
    rw [Set.disjoint_singleton_left]; simp [hi]
  have h1 := condIndep_decomp h0 hd0
  have hd1 : Disjoint ({j} ∪ (↑(Q \ Pa) : Set V)) {i} := by
    rw [Set.disjoint_singleton_right]
    simp only [Set.mem_union, Set.mem_singleton_iff, coe_sdiff, Set.mem_sdiff, mem_coe, not_or]
    refine ⟨fun h => hi (h ▸ hj), fun h => hi (hQP i h.1).1⟩
  have h2 := condIndep_weak_union hp h1.symm hd1
  have hset : (↑Pa ∪ ↑(Q \ Pa) : Set V) = ↑Q := by
    ext v; simp only [Set.mem_union, coe_sdiff, Set.mem_sdiff, mem_coe]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact hPaQ h
      · exact h
    · intro h; by_cases h' : v ∈ Pa
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
  rw [hset] at h2
  exact h2.symm

/-- An edge `X^j_{t−1} → X^i_t` of the `q`-th order DAG: dependence given every set of exactly `q`
other previous genes. This is a predicate on previous→current candidate pairs (`i ∉ Prev`,
`j ∈ Prev`); it models the definition for `q < Prev.card`, and outside that range its universal
condition is vacuous.

Source: S. Lèbre, "Inferring dynamic genetic networks with low order independencies",
arXiv:0704.2551v1 (2007), §3, Definition 4 (the `q`-th order conditional dependence DAG). -/
def EdgeQ (p : (V → α) → ℝ) (i j : V) (Prev : Finset V) (q : ℕ) : Prop :=
  ∀ Q : Finset V, Q ⊆ Prev.erase j → Q.card = q → ¬ CondIndep p {i} {j} ↑Q

/-- An edge `X^j_{t−1} → X^i_t` of the full-order DAG `G_min`, as a predicate on previous→current
candidate pairs (`i ∉ Prev`, `j ∈ Prev`).

Source: S. Lèbre, "Inferring dynamic genetic networks with low order independencies",
arXiv:0704.2551v1 (2007), §2.3, Proposition 3 (the minimal DBN DAG `G_min`). -/
def EdgeMin (p : (V → α) → ℝ) (i j : V) (Prev : Finset V) : Prop :=
  ¬ CondIndep p {i} {j} ↑(Prev.erase j)

/-- **Low order suffices for sparse networks.** If `Pa` is the parent set of `G_min` (the
previous genes that are `G_min`-edges) and `i` is locally Markov for it, then for `|Pa| ≤ q` and
`q < |Prev|` every edge of `G^{(q)}` is an edge of `G_min`.

Derived here, from `nonParent_lowOrder`.

Source: S. Lèbre, "Inferring dynamic genetic networks with low order independencies",
arXiv:0704.2551v1 (2007), §3, Proposition 4 and Corollary 1 (`G^{(q)} ⊆ G_min` for `q` at least
the maximal parent number). -/
theorem edgeQ_subset_edgeMin {p : (V → α) → ℝ} (hp : ∀ x, 0 ≤ p x) {i j : V}
    {Prev Pa : Finset V} (hi : i ∉ Prev) (hPa : Pa ⊆ Prev)
    (hPaMin : ∀ k ∈ Prev, k ∈ Pa ↔ EdgeMin p i k Prev)
    (hloc : CondIndep p {i} (↑(Prev \ Pa)) ↑Pa) {q : ℕ} (hq1 : Pa.card ≤ q)
    (hq2 : q + 1 ≤ Prev.card) (hj : j ∈ Prev) (hE : EdgeQ p i j Prev q) : EdgeMin p i j Prev := by
  by_contra hmin
  have hjPa : j ∉ Pa := fun h => hmin ((hPaMin j hj).mp h)
  obtain ⟨Q, hQ, hcard, _, hci⟩ := nonParent_lowOrder hp hi hPa hloc hq1 hq2 hj hjPa
  exact hE Q hQ hcard hci

/-! ### Pairwise versus product form -/

/-- Three binary genes with `Z = X xor Y` and `X`, `Y` fair and independent: the weight `1/4` on
each of the four consistent patterns.

Source: S. Lèbre, "Inferring dynamic genetic networks with low order independencies",
arXiv:0704.2551v1 (2007), Assumption 2 (the pairwise form
`X^i_t ⊥ X^j_t | X_{1:t−1}` printed there, against the product form used in the proof of
Lemma 1). -/
def xorLaw (a b c : Fin 2) : ℚ := if c = a + b then 1 / 4 else 0

/-- `xorLaw` is pairwise independent: every two-gene marginal is the product of the one-gene
marginals, all equal to `1/2`.

Derived here. -/
theorem xorLaw_pairwise :
    (∀ a b : Fin 2, ∑ c, xorLaw a b c = 1 / 4) ∧ (∀ a c : Fin 2, ∑ b, xorLaw a b c = 1 / 4) ∧
      (∀ b c : Fin 2, ∑ a, xorLaw a b c = 1 / 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro a b <;> fin_cases a <;> fin_cases b <;>
    simp (config := { decide := true }) [xorLaw, Fin.sum_univ_two]

/-- `xorLaw` is not product-form: its mass at `(0, 0, 0)` is `1/4`, not `(1/2)³ = 1/8`.

Derived here. -/
theorem xorLaw_not_product : xorLaw 0 0 0 ≠ (1 / 2) * (1 / 2) * (1 / 2) := by
  simp [xorLaw]; norm_num

end Domains.Biology.StatisticalGenetics.LowOrderDBN
