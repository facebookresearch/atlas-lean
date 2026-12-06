/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Phylogenetic stochastic context-free grammars and EvoFold's fold potential score

A **phylogenetic SCFG** (phylo-SCFG; Knudsen and Hein 1999) scores a multiple alignment `x` of
`L` columns, related by a rooted phylogenetic tree `T` with branch lengths, together with a
secondary structure `σ` on its columns. Its derivations generate `σ`; each unpaired column is
emitted with the likelihood `P(x i | T, Q₁)` of its leaf states under a single-nucleotide
substitution model `Q₁`, and each base-paired pair of columns `(i, j) ∈ σ` jointly with the
likelihood `P(x i, x j | T, Q₂)` of the column of di-nucleotides under a di-nucleotide model
`Q₂`. So
`P(x, σ | φ) = P(σ | φ) ∏_{i unpaired} P(x i | T, Q₁) ∏_{(i, j) ∈ σ} P(x i, x j | T, Q₂)` and
`P(x | φ) = ∑_σ P(x, σ | φ)`.

**EvoFold** (Pedersen et al. 2006) compares two phylo-SCFGs: an fRNA model, made of a structural
component (folds: segments whose first and last bases pair) and a non-structural one (unpaired
columns), and a background model, the non-structural component alone. It predicts the most
probable structure under the fRNA model, which may be empty, and scores the alignment by the
**fold potential score** `fps(x) = log (P(x | φ_fRNA) / P(x | φ_bg))`, normalized by length to
rank candidates.

## Modelling

* The column likelihoods are `BranchLengthTree.columnLik`: Felsenstein's likelihood of the leaf
  states under the continuous-time Markov model with a rate matrix and a root distribution on
  the tree `T` with branch lengths. EvoFold's single-nucleotide branch lengths are `2.4` times
  its di-nucleotide ones (Protocol S1, "Phylogenetic tree"); on the shared tree `T` that factor
  goes into the single-nucleotide rate matrix, since scaling the branch lengths of a model
  scales its rate matrix (`ProbabilityTheory.ctmcTransition_smul`).
* Positions are `0, …, L - 1` (the page's `1, …, L`). The alignment is `x : ℕ → Lf → B`, its
  column at position `i < L` being the nucleotides `x i l` at the leaves `l`; positions from `L`
  on are never read (`foldPotentialScore_congr`).
* The structures summed over are the secondary structures on the `L` positions in which any two
  positions may pair: the sets `σ` of pairs `(i, j)`, `i < j < L`, with every position in at most
  one pair and no two pairs crossing (`IsStructure (fun _ _ : Unit => True) 0
  (List.replicate L ())`, as in `PartitionFunction.card_structures_eq_watermanNumber`).
* A grammar enters the likelihood only through its structure prior `P(σ | φ)`, the probability
  that its derivations generate `L` columns with the structure `σ`. It vanishes on the
  structures the grammar cannot generate. EvoFold, for instance, enforces a minimum hairpin loop
  of three bases through the emission distribution of its stem-pair state (Protocol S1); since
  the column likelihoods here do not depend on loop sizes, this is a zero of the prior on the
  structures with a shorter hairpin loop. The definitions take the prior as any real function
  `prior` on structures. Every secondary structure is a sequence of folds (its outermost pairs
  with the positions they enclose) and unpaired positions between them, so the fRNA model's two
  components are covered by a prior on all structures; the structural component's unpaired
  columns (loops and bulges) and the non-structural component's columns are all emitted from the
  single-nucleotide model, as in EvoFold. The background model generates only the empty
  structure, and the real `w` stands for the probability that it generates `L` columns.
* The two models share the tree `T` and the single-nucleotide model `(Q₁, π₁)`; only the fRNA
  model emits paired columns, from the di-nucleotide model `(Q₂, π₂)`. EvoFold gives the
  single-nucleotide model, and so the background model, the nucleotide composition of the
  di-nucleotide model by deriving `(Q₁, π₁)` from `(Q₂, π₂)`: on the shared tree `T` its choice
  is `π₁ = averagedMarginalRoot π₂` and `Q₁ = 2.4 • averagedMarginalRate Q₂ π₂`: the averaged
  marginals of Protocol S1 ("Single-nucleotide model"), the rate matrix scaled by the ratio
  `2.4` of its single- to di-nucleotide branch lengths. `foldPotentialScore` takes `(Q₁, π₁)`
  as given and does not impose this.
* The definitions are total in their real parameters. They are the probabilities above for a
  grammar's structure probabilities, rate matrices, nonnegative branch lengths and probability
  vectors `π₁`, `π₂`.

## Main definitions

* `jointProb`, `marginalProb`: the phylo-SCFG quantities `P(x, σ | φ)` and `P(x | φ)`.
* `IsPredictedStructure`: EvoFold's predicted structures, the maximizers of `P(x, σ | φ_fRNA)`.
* `averagedMarginalRoot`, `averagedMarginalRate`: the averaged marginals of a di-nucleotide
  model, from which EvoFold derives its single-nucleotide model (`π₁ = averagedMarginalRoot π₂`
  and, on the shared tree, `Q₁ = 2.4 • averagedMarginalRate Q₂ π₂`).
* `foldPotentialScore`, `normalizedFoldPotentialScore`: the fold potential score and its value
  per column.

## Main results

* `marginalProb_eq_sum_structures`: the marginal is a finite sum over
  `PartitionFunction.structures`.
* `marginalProb_background`: the background quantity is `w ∏_{i < L} P(x i | T, Q₁)`.
* `exists_isPredictedStructure`: a predicted structure exists; `isStructure_empty`: the empty
  structure is a candidate.
* `marginalProb_pos`: with a nonnegative prior that is positive on the empty structure,
  positive single-nucleotide and nonnegative di-nucleotide column likelihoods
  (`BranchLengthTree.columnLik_pos`), `marginalProb` is positive; so are both quantities of the
  score for such an fRNA prior and `w > 0`.
* `foldPotentialScore_eq_log_sub_log`: the score is the log-likelihood ratio when both
  quantities are nonzero.
* `foldPotentialScore_eq_log_sum_pairRatio`: when every column has a nonzero single-nucleotide
  likelihood, the single-nucleotide likelihoods cancel, and the score is
  `log ((∑_σ prior σ ∏_{(i, j) ∈ σ} r i j) / w)`, which depends on the alignment only through
  the ratios `r i j = P(x i, x j | T, Q₂) / (P(x i | T, Q₁) P(x j | T, Q₁))` of the candidate
  pairs.
* `sum_averagedMarginalRoot`, `isRateMatrix_averagedMarginalRate`: the averaged marginal of `π₂`
  has the total mass of `π₂`, and the averaged marginal rate matrix of a rate matrix `Q₂` is a
  rate matrix for a nonnegative `π₂`.

## Scope

SCFGs, their derivations and EvoFold's particular grammar (Protocol S1 of Pedersen et al.) are
not formalized: a grammar is represented by its structure prior. The inside algorithm, which
sums `P(x, σ | φ)` over the structures in `O(L³)` time for a grammar, the CYK algorithm and the
estimation of the parameters are not formalized either.

## References

* J. S. Pedersen, G. Bejerano, A. Siepel, K. Rosenbloom, K. Lindblad-Toh, E. S. Lander,
  J. Kent, W. Miller and D. Haussler, *Identification and classification of conserved RNA
  secondary structures in the human genome*, PLoS Comput. Biol. 2 (2006), e33, Materials and
  Methods ("EvoFold algorithm", "The phylo-SCFGs", "Structure and score predictions"),
  <https://doi.org/10.1371/journal.pcbi.0020033>, and its Protocol S1 ("Phylo-SCFGs",
  "Phylogenetic tree", "Single-nucleotide model", "Score calculation"),
  <https://doi.org/10.1371/journal.pcbi.0020033.sd001>.
* B. Knudsen and J. Hein, *RNA secondary structure prediction using stochastic context-free
  grammars and evolutionary history*, Bioinformatics 15 (1999), 446–454,
  <https://doi.org/10.1093/bioinformatics/15.6.446>.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.PhyloSCFG

open Finset ProbabilityTheory Cslib.Bioinformatics.Phylogenetics BranchLengthTree
open Cslib.Bioinformatics.RNA.Nussinov

variable {Lf B : Type*} [Fintype B] [DecidableEq B] (T : BranchLengthTree Lf)
  (Q₁ : Matrix B B ℝ) (π₁ : B → ℝ) (Q₂ : Matrix (B × B) (B × B) ℝ) (π₂ : B × B → ℝ)

/-! ### The phylo-SCFG likelihood -/

/-- **The phylo-SCFG joint probability** `P(x, σ | φ)` (Knudsen and Hein 1999; Pedersen et al.
2006) of the alignment `x` of `L` columns (the column at position `i` is `x i : Lf → B`, the
nucleotides at the leaves of `T`) and the set of base pairs `σ` on the positions `0, …, L - 1`:
`prior σ`, a real function on structures standing for the grammar's `P(σ | φ)` (the probability
that its derivations generate `L` columns with the structure `σ`), times the single-nucleotide
likelihoods `columnLik T Q₁ π₁ (x i)` of the positions `i < L` in no pair of `σ`, times the
di-nucleotide likelihoods `columnLik T Q₂ π₂ (fun l => (x i l, x j l))` of the pairs
`(i, j) ∈ σ`. For a grammar's structure probabilities, rate matrices `Q₁`, `Q₂`, nonnegative
branch lengths and probability vectors `π₁`, `π₂`, this is `P(x, σ | φ)`. -/
noncomputable def jointProb (prior : Finset (ℕ × ℕ) → ℝ) (L : ℕ) (x : ℕ → Lf → B)
    (σ : Finset (ℕ × ℕ)) : ℝ :=
  prior σ * (∏ i ∈ range L with ∀ p ∈ σ, p.1 ≠ i ∧ p.2 ≠ i, columnLik T Q₁ π₁ (x i)) *
    ∏ p ∈ σ, columnLik T Q₂ π₂ (fun l => (x p.1 l, x p.2 l))

open Classical in
/-- **The phylo-SCFG likelihood** `P(x | φ) = ∑_σ P(x, σ | φ)` of the alignment `x` of `L`
columns: the sum of `jointProb` over the secondary structures `σ` on the positions
`0, …, L - 1`, the sets of pairs of positions below `L` with
`IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ`, i.e. pairs `(i, j)` with
`i < j`, every position in at most one pair and no two pairs crossing, any two positions being
allowed to pair. For a grammar's structure probabilities `prior`, rate matrices `Q₁`, `Q₂`,
nonnegative branch lengths and probability vectors `π₁`, `π₂`, this is the likelihood
`P(x | φ)`. -/
noncomputable def marginalProb (prior : Finset (ℕ × ℕ) → ℝ) (L : ℕ) (x : ℕ → Lf → B) : ℝ :=
  ∑ σ ∈ (range L ×ˢ range L).powerset with
      IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ,
    jointProb T Q₁ π₁ Q₂ π₂ prior L x σ

/-- **EvoFold's predicted structures** `σ̂ = argmax_σ P(x, σ | φ_fRNA)`: the secondary structures
`σ` on the positions `0, …, L - 1` (`IsStructure (fun _ _ : Unit => True) 0
(List.replicate L ())`) whose value of `jointProb` under the fRNA model, with structure prior
`prior`, is at least that of every secondary structure on these positions. Several structures
may tie, and one always exists (`exists_isPredictedStructure`). The empty structure, which
predicts no base pair, is among the candidates (`isStructure_empty`) and is predicted when no
structure has a larger value. -/
def IsPredictedStructure (prior : Finset (ℕ × ℕ) → ℝ) (L : ℕ) (x : ℕ → Lf → B)
    (σ : Finset (ℕ × ℕ)) : Prop :=
  IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ ∧
    ∀ τ, IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) τ →
      jointProb T Q₁ π₁ Q₂ π₂ prior L x τ ≤ jointProb T Q₁ π₁ Q₂ π₂ prior L x σ

/-! ### EvoFold's single-nucleotide model -/

omit [DecidableEq B] in
/-- The averaged marginal of a distribution `π₂` on di-nucleotides:
`(π_left a + π_right a) / 2`, where `π_left a = ∑ b, π₂ (a, b)` is the marginal of the left
nucleotide and `π_right a = ∑ b, π₂ (b, a)` that of the right one. EvoFold takes it as the
equilibrium distribution `π₁` of its single-nucleotide model (Pedersen et al. 2006, Protocol S1,
"Single-nucleotide model"). -/
noncomputable def averagedMarginalRoot (π₂ : B × B → ℝ) (a : B) : ℝ :=
  ((∑ b, π₂ (a, b)) + ∑ b, π₂ (b, a)) / 2

omit [DecidableEq B] in
/-- The averaged marginal rate matrix `(Q_left + Q_right) / 2` of a di-nucleotide model
`(Q₂, π₂)`: `Q_left a b = ∑ c, ∑ d, π₂ (a, c) / π_left a * Q₂ (a, c) (b, d)` is the rate from
`a` to `b` of the left nucleotide, averaged over the right one with weights `π₂`, and
`Q_right a b = ∑ c, ∑ d, π₂ (c, a) / π_right a * Q₂ (c, a) (d, b)` that of the right
nucleotide, with the marginals `π_left a = ∑ c, π₂ (a, c)` and `π_right a = ∑ c, π₂ (c, a)`
(by Lean's `x / 0 = 0`, the row `a` of `Q_left` is `0` when `π_left a = 0`, and likewise for
`Q_right`). EvoFold takes it as the rate matrix of its single-nucleotide model (Pedersen et
al. 2006, Protocol S1, "Single-nucleotide model"), whose branch lengths are `2.4` times those of
its di-nucleotide model ("Phylogenetic tree"); on a tree shared by the two models, as in
`foldPotentialScore`, the single-nucleotide rate matrix is then
`2.4 • averagedMarginalRate Q₂ π₂`, since scaling the branch lengths scales the rate matrix
(`ProbabilityTheory.ctmcTransition_smul`). -/
noncomputable def averagedMarginalRate (Q₂ : Matrix (B × B) (B × B) ℝ) (π₂ : B × B → ℝ) :
    Matrix B B ℝ :=
  fun a b => ((∑ c, ∑ d, π₂ (a, c) / (∑ e, π₂ (a, e)) * Q₂ (a, c) (b, d)) +
    ∑ c, ∑ d, π₂ (c, a) / (∑ e, π₂ (e, a)) * Q₂ (c, a) (d, b)) / 2

omit [DecidableEq B] in
/-- The averaged marginal has the total mass of `π₂`: it sums to `1` when `π₂` does. -/
theorem sum_averagedMarginalRoot (π₂ : B × B → ℝ) :
    ∑ a, averagedMarginalRoot π₂ a = ∑ c, π₂ c := by
  have h₁ : ∑ a, ∑ b, π₂ (a, b) = ∑ c, π₂ c := (Fintype.sum_prod_type π₂).symm
  have h₂ : ∑ a, ∑ b, π₂ (b, a) = ∑ c, π₂ c := by
    rw [sum_comm]
    exact h₁
  simp only [averagedMarginalRoot, ← sum_div, sum_add_distrib, h₁, h₂]
  ring

omit [DecidableEq B] in
/-- The averaged marginal rate matrix of a rate matrix is a rate matrix, for a nonnegative
`π₂`. -/
theorem isRateMatrix_averagedMarginalRate {Q₂ : Matrix (B × B) (B × B) ℝ} {π₂ : B × B → ℝ}
    (hQ : IsRateMatrix Q₂) (hπ : ∀ c, 0 ≤ π₂ c) :
    IsRateMatrix (averagedMarginalRate Q₂ π₂) := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have hl : ∀ c d, 0 ≤ π₂ (a, c) / (∑ e, π₂ (a, e)) * Q₂ (a, c) (b, d) := fun c d =>
      mul_nonneg (div_nonneg (hπ _) (sum_nonneg fun e _ => hπ _))
        (hQ.nonneg_of_ne (by simp [hab]))
    have hr : ∀ c d, 0 ≤ π₂ (c, a) / (∑ e, π₂ (e, a)) * Q₂ (c, a) (d, b) := fun c d =>
      mul_nonneg (div_nonneg (hπ _) (sum_nonneg fun e _ => hπ _))
        (hQ.nonneg_of_ne (by simp [hab]))
    exact div_nonneg (add_nonneg (sum_nonneg fun c _ => sum_nonneg fun d _ => hl c d)
      (sum_nonneg fun c _ => sum_nonneg fun d _ => hr c d)) zero_le_two
  · have hl : ∑ b, ∑ c, ∑ d, π₂ (a, c) / (∑ e, π₂ (a, e)) * Q₂ (a, c) (b, d) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun c _ => ?_
      simp_rw [← mul_sum]
      rw [← Fintype.sum_prod_type (Q₂ (a, c)), hQ.sum_row (a, c), mul_zero]
    have hr : ∑ b, ∑ c, ∑ d, π₂ (c, a) / (∑ e, π₂ (e, a)) * Q₂ (c, a) (d, b) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun c _ => ?_
      simp_rw [← mul_sum]
      rw [sum_comm, ← Fintype.sum_prod_type (Q₂ (c, a)), hQ.sum_row (c, a), mul_zero]
    simp only [averagedMarginalRate, ← sum_div, sum_add_distrib]
    rw [hl, hr]
    simp

/-! ### The fold potential score -/

/-- **The fold potential score** of EvoFold (Pedersen et al. 2006, Materials and Methods; the
"folding potential score" of its Results), `fps(x) = log (P(x | φ_fRNA) / P(x | φ_bg))`, of the
alignment `x` of `L` columns (the column at position `i < L` is `x i : Lf → B`, the nucleotides
at the leaves of the tree `T` with branch lengths; positions `0, …, L - 1`). Both quantities are
`marginalProb`,
`∑_σ P(σ | φ) ∏_{i unpaired} P(x i | T, Q₁) ∏_{(i, j) ∈ σ} P(x i, x j | T, Q₂)` over the
secondary structures `σ` on the positions (`IsStructure (fun _ _ : Unit => True) 0
(List.replicate L ())`), where `P(c | T, Q)` is `columnLik`, Felsenstein's likelihood of the leaf
states on `T` under the continuous-time Markov model with rate matrix `Q₁` and root distribution
`π₁` on the nucleotides `B` (four states for RNA) for a column, and with rate matrix `Q₂` and
root distribution `π₂` on the di-nucleotides `B × B` (then sixteen states) for the pair of
columns `(x i l, x j l)`. The two models share `T` and `(Q₁, π₁)` and differ in their structure
priors, real functions on structures standing for `P(σ | φ)`: the fRNA model, made of a
structural component (folds, whose first and last bases pair) and a non-structural one, has the
prior `prior` on all secondary structures, and the background model, the non-structural
component alone, generates only the empty structure, with prior `w`, standing for its
probability of the `L` columns. So only the fRNA model uses `(Q₂, π₂)`, and the background
quantity is `w ∏_{i < L} P(x i | T, Q₁)` (`marginalProb_background`). EvoFold gives the
single-nucleotide model, and so the background model, the nucleotide composition of the
di-nucleotide model by taking `π₁ = averagedMarginalRoot π₂` and, as its single-nucleotide
branch lengths are `2.4` times its di-nucleotide ones, `Q₁ = 2.4 • averagedMarginalRate Q₂ π₂`
on the shared tree `T`; this definition does not impose it. For structure
probabilities `prior` and `w`, rate matrices `Q₁`, `Q₂`, nonnegative branch lengths and
probability vectors `π₁`, `π₂`, the two quantities are the likelihoods `P(x | φ_fRNA)` and
`P(x | φ_bg)`. Division and `Real.log` follow Lean's conventions (`a / 0 = 0`,
`Real.log 0 = 0`, `Real.log a = Real.log |a|`): when both quantities are nonzero the score is
`log P(x | φ_fRNA) - log P(x | φ_bg)` (`foldPotentialScore_eq_log_sub_log`), and it is `0` when
either is `0`. -/
noncomputable def foldPotentialScore (prior : Finset (ℕ × ℕ) → ℝ) (w : ℝ) (L : ℕ)
    (x : ℕ → Lf → B) : ℝ :=
  Real.log (marginalProb T Q₁ π₁ Q₂ π₂ prior L x /
    marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x)

/-- The fold potential score per column, `foldPotentialScore / L` (`0` for `L = 0`): the score
normalized by the length `L` of the alignment scored, to rank candidates of different lengths.
EvoFold calculates the score for each predicted fold, so that `x` is the segment of the alignment
the fold spans and `L` its length, and then normalizes it by length (Pedersen et al. 2006,
Protocol S1, "Score calculation"). -/
noncomputable def normalizedFoldPotentialScore (prior : Finset (ℕ × ℕ) → ℝ) (w : ℝ) (L : ℕ)
    (x : ℕ → Lf → B) : ℝ :=
  foldPotentialScore T Q₁ π₁ Q₂ π₂ prior w L x / L

/-! ### Basic facts -/

/-- The empty structure, which pairs no positions, is a secondary structure on `L` positions. -/
theorem isStructure_empty (L : ℕ) :
    IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) ∅ := by
  constructor <;> simp

private theorem empty_mem_structures (L : ℕ) :
    ∅ ∈ PartitionFunction.structures (fun _ _ : Unit => True) 0 (List.replicate L ()) :=
  (PartitionFunction.mem_structures _ _ _ _).2 (isStructure_empty L)

/-- The pairs of a secondary structure on `L` positions lie below `L`. -/
private theorem lt_of_isStructure {L : ℕ} {σ : Finset (ℕ × ℕ)}
    (hσ : IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ) {p : ℕ × ℕ}
    (hp : p ∈ σ) : p.1 < L ∧ p.2 < L := by
  obtain ⟨a, b, ha, hb, -⟩ := hσ.compl p hp
  have h₁ := (List.getElem?_eq_some_iff.mp ha).choose
  have h₂ := (List.getElem?_eq_some_iff.mp hb).choose
  simp only [List.length_replicate] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- `marginalProb` is the sum of `jointProb` over `PartitionFunction.structures`, the secondary
structures on the `L` positions. -/
theorem marginalProb_eq_sum_structures (prior : Finset (ℕ × ℕ) → ℝ) (L : ℕ) (x : ℕ → Lf → B) :
    marginalProb T Q₁ π₁ Q₂ π₂ prior L x =
      ∑ σ ∈ PartitionFunction.structures (fun _ _ : Unit => True) 0 (List.replicate L ()),
        jointProb T Q₁ π₁ Q₂ π₂ prior L x σ := by
  rw [marginalProb]
  congr 1
  ext σ
  simp only [mem_filter, mem_powerset, PartitionFunction.mem_structures,
    and_iff_right_iff_imp]
  intro hσ p hp
  have h := lt_of_isStructure hσ hp
  simp only [mem_product, mem_range]
  exact h

/-- **The background model**: with the prior `w` on the empty structure only, `marginalProb` is
`w ∏_{i < L} columnLik T Q₁ π₁ (x i)`, with single-nucleotide emissions only. -/
theorem marginalProb_background (w : ℝ) (L : ℕ) (x : ℕ → Lf → B) :
    marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x =
      w * ∏ i ∈ range L, columnLik T Q₁ π₁ (x i) := by
  rw [marginalProb_eq_sum_structures, sum_eq_single ∅]
  · simp [jointProb]
  · intro σ _ hσ
    simp [jointProb, hσ]
  · intro h
    exact absurd (empty_mem_structures L) h

/-- The fold potential score with the background quantity written out:
`fps(x) = log (marginalProb … prior L x / (w ∏_{i < L} columnLik T Q₁ π₁ (x i)))`. -/
theorem foldPotentialScore_eq_log_div (prior : Finset (ℕ × ℕ) → ℝ) (w : ℝ) (L : ℕ)
    (x : ℕ → Lf → B) :
    foldPotentialScore T Q₁ π₁ Q₂ π₂ prior w L x =
      Real.log (marginalProb T Q₁ π₁ Q₂ π₂ prior L x /
        (w * ∏ i ∈ range L, columnLik T Q₁ π₁ (x i))) := by
  rw [foldPotentialScore, marginalProb_background]

/-- **A predicted structure exists**: the secondary structures on `L` positions form a finite
nonempty set, so some structure maximizes `jointProb`. -/
theorem exists_isPredictedStructure (prior : Finset (ℕ × ℕ) → ℝ) (L : ℕ) (x : ℕ → Lf → B) :
    ∃ σ, IsPredictedStructure T Q₁ π₁ Q₂ π₂ prior L x σ := by
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image
    (PartitionFunction.structures (fun _ _ : Unit => True) 0 (List.replicate L ()))
    (jointProb T Q₁ π₁ Q₂ π₂ prior L x) ⟨∅, empty_mem_structures L⟩
  exact ⟨σ, (PartitionFunction.mem_structures _ _ _ _).1 hσ,
    fun τ hτ => hmax τ ((PartitionFunction.mem_structures _ _ _ _).2 hτ)⟩

/-! ### Positivity and the log-likelihood ratio -/

variable {T Q₁ π₁ Q₂ π₂} in
/-- **`marginalProb` is positive** when the structure prior is nonnegative and positive on the
empty structure, the single-nucleotide column likelihoods are positive and the di-nucleotide
ones nonnegative (as `BranchLengthTree.columnLik_pos` gives). -/
theorem marginalProb_pos {prior : Finset (ℕ × ℕ) → ℝ} {L : ℕ} {x : ℕ → Lf → B}
    (hprior : ∀ σ, 0 ≤ prior σ) (hempty : 0 < prior ∅) (h₁ : ∀ c, 0 < columnLik T Q₁ π₁ c)
    (h₂ : ∀ c, 0 ≤ columnLik T Q₂ π₂ c) : 0 < marginalProb T Q₁ π₁ Q₂ π₂ prior L x := by
  rw [marginalProb_eq_sum_structures]
  refine sum_pos' (fun σ _ => ?_) ⟨∅, empty_mem_structures L, ?_⟩
  · exact mul_nonneg (mul_nonneg (hprior σ) (prod_nonneg fun i _ => (h₁ _).le))
      (prod_nonneg fun p _ => h₂ _)
  · rw [jointProb, prod_empty, mul_one]
    exact mul_pos hempty (prod_pos fun i _ => h₁ _)

variable {T Q₁ π₁ Q₂ π₂} in
/-- **The fold potential score is the log-likelihood ratio**
`log P(x | φ_fRNA) - log P(x | φ_bg)` when both quantities are nonzero (`marginalProb_pos` and
`BranchLengthTree.columnLik_pos` give conditions for them to be positive). -/
theorem foldPotentialScore_eq_log_sub_log {prior : Finset (ℕ × ℕ) → ℝ} {w : ℝ} {L : ℕ}
    {x : ℕ → Lf → B} (hfRNA : marginalProb T Q₁ π₁ Q₂ π₂ prior L x ≠ 0)
    (hbg : marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x ≠ 0) :
    foldPotentialScore T Q₁ π₁ Q₂ π₂ prior w L x =
      Real.log (marginalProb T Q₁ π₁ Q₂ π₂ prior L x) -
        Real.log (marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x) := by
  rw [foldPotentialScore, Real.log_div hfRNA hbg]

/-! ### Cancellation of the single-nucleotide likelihoods -/

variable {T Q₁ π₁ Q₂ π₂} in
/-- For a secondary structure `σ` on `L` positions whose columns have nonzero single-nucleotide
likelihoods, `jointProb` is `prior σ ∏_{i < L} P(x i | T, Q₁)` times the product over the pairs
`(i, j) ∈ σ` of the ratios `P(x i, x j | T, Q₂) / (P(x i | T, Q₁) P(x j | T, Q₁))`. -/
theorem jointProb_eq_mul_prod_div {prior : Finset (ℕ × ℕ) → ℝ} {L : ℕ} {x : ℕ → Lf → B}
    {σ : Finset (ℕ × ℕ)} (hσ : IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ)
    (hx : ∀ i < L, columnLik T Q₁ π₁ (x i) ≠ 0) :
    jointProb T Q₁ π₁ Q₂ π₂ prior L x σ =
      prior σ * (∏ i ∈ range L, columnLik T Q₁ π₁ (x i)) *
        ∏ p ∈ σ, columnLik T Q₂ π₂ (fun l => (x p.1 l, x p.2 l)) /
          (columnLik T Q₁ π₁ (x p.1) * columnLik T Q₁ π₁ (x p.2)) := by
  set e : ℕ → ℝ := fun i => columnLik T Q₁ π₁ (x i)
  set f : ℕ × ℕ → ℝ := fun p => columnLik T Q₂ π₂ (fun l => (x p.1 l, x p.2 l))
  change prior σ * (∏ i ∈ range L with ∀ p ∈ σ, p.1 ≠ i ∧ p.2 ≠ i, e i) * ∏ p ∈ σ, f p =
    prior σ * (∏ i ∈ range L, e i) * ∏ p ∈ σ, f p / (e p.1 * e p.2)
  -- The paired positions are the union of the pairs, which are disjoint.
  have hpaired : (range L).filter (fun i => ¬ ∀ p ∈ σ, p.1 ≠ i ∧ p.2 ≠ i) =
      σ.biUnion fun p => {p.1, p.2} := by
    ext i
    simp only [mem_filter, mem_range, mem_biUnion, mem_insert, mem_singleton, not_forall,
      not_and_or, not_not, exists_prop]
    constructor
    · rintro ⟨-, p, hp, h⟩
      exact ⟨p, hp, h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
    · rintro ⟨p, hp, h⟩
      have hb := lt_of_isStructure hσ hp
      refine ⟨?_, p, hp, h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
      rcases h with rfl | rfl
      · exact hb.1
      · exact hb.2
  have hdisj : Set.PairwiseDisjoint (↑σ) fun p : ℕ × ℕ => ({p.1, p.2} : Finset ℕ) := by
    intro p hp q hq hpq
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hσ.disjoint p hp q hq hpq
    rw [Function.onFun, disjoint_left]
    intro i hi hi'
    simp only [mem_insert, mem_singleton] at hi hi'
    omega
  have hpairs : ∏ i ∈ range L with ¬ ∀ p ∈ σ, p.1 ≠ i ∧ p.2 ≠ i, e i =
      ∏ p ∈ σ, e p.1 * e p.2 := by
    rw [hpaired, prod_biUnion hdisj]
    refine prod_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := by
      have := hσ.loop p hp
      omega
    rw [prod_pair hne]
  have hratio : (∏ p ∈ σ, e p.1 * e p.2) * ∏ p ∈ σ, f p / (e p.1 * e p.2) = ∏ p ∈ σ, f p := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hb := lt_of_isStructure hσ hp
    have h₁ : e p.1 ≠ 0 := hx p.1 hb.1
    have h₂ : e p.2 ≠ 0 := hx p.2 hb.2
    field_simp
  rw [← prod_filter_mul_prod_filter_not (range L) (fun i => ∀ p ∈ σ, p.1 ≠ i ∧ p.2 ≠ i), hpairs,
    ← hratio]
  ring

variable {T Q₁ π₁ Q₂ π₂} in
/-- **Only the pair ratios matter**: when every column has a nonzero single-nucleotide
likelihood, the single-nucleotide likelihoods cancel between the two models, and
`fps(x) = log ((∑_σ prior σ ∏_{(i, j) ∈ σ} r i j) / w)` over the secondary structures `σ` on
the `L` positions, with `r i j = P(x i, x j | T, Q₂) / (P(x i | T, Q₁) P(x j | T, Q₁))`. -/
theorem foldPotentialScore_eq_log_sum_pairRatio {prior : Finset (ℕ × ℕ) → ℝ} {w : ℝ} {L : ℕ}
    {x : ℕ → Lf → B} (hx : ∀ i < L, columnLik T Q₁ π₁ (x i) ≠ 0) :
    foldPotentialScore T Q₁ π₁ Q₂ π₂ prior w L x =
      Real.log ((∑ σ ∈ PartitionFunction.structures (fun _ _ : Unit => True) 0
          (List.replicate L ()),
        prior σ * ∏ p ∈ σ, columnLik T Q₂ π₂ (fun l => (x p.1 l, x p.2 l)) /
          (columnLik T Q₁ π₁ (x p.1) * columnLik T Q₁ π₁ (x p.2))) / w) := by
  have hE : ∏ i ∈ range L, columnLik T Q₁ π₁ (x i) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => hx i (mem_range.1 hi)
  rw [foldPotentialScore_eq_log_div, marginalProb_eq_sum_structures]
  congr 1
  rw [sum_congr rfl fun σ hσ =>
      jointProb_eq_mul_prod_div ((PartitionFunction.mem_structures _ _ _ _).1 hσ) hx]
  simp_rw [mul_right_comm _ (∏ i ∈ range L, columnLik T Q₁ π₁ (x i)), ← sum_mul]
  rw [mul_div_mul_right _ _ hE]

/-- The score reads the alignment only at the positions `0, …, L - 1`. -/
theorem foldPotentialScore_congr (prior : Finset (ℕ × ℕ) → ℝ) (w : ℝ) {L : ℕ}
    {x y : ℕ → Lf → B} (h : ∀ i < L, x i = y i) :
    foldPotentialScore T Q₁ π₁ Q₂ π₂ prior w L x =
      foldPotentialScore T Q₁ π₁ Q₂ π₂ prior w L y := by
  have hj : ∀ prior' : Finset (ℕ × ℕ) → ℝ,
      marginalProb T Q₁ π₁ Q₂ π₂ prior' L x = marginalProb T Q₁ π₁ Q₂ π₂ prior' L y := by
    intro prior'
    rw [marginalProb_eq_sum_structures, marginalProb_eq_sum_structures]
    refine sum_congr rfl fun σ hσ => ?_
    have hσ' := (PartitionFunction.mem_structures _ _ _ _).1 hσ
    have hu : ∏ i ∈ range L with ∀ p ∈ σ, p.1 ≠ i ∧ p.2 ≠ i, columnLik T Q₁ π₁ (x i) =
        ∏ i ∈ range L with ∀ p ∈ σ, p.1 ≠ i ∧ p.2 ≠ i, columnLik T Q₁ π₁ (y i) :=
      prod_congr rfl fun i hi => by rw [h i (mem_range.1 (mem_filter.1 hi).1)]
    have hp : ∏ p ∈ σ, columnLik T Q₂ π₂ (fun l => (x p.1 l, x p.2 l)) =
        ∏ p ∈ σ, columnLik T Q₂ π₂ (fun l => (y p.1 l, y p.2 l)) :=
      prod_congr rfl fun p hp => by
        have hb := lt_of_isStructure hσ' hp
        rw [h p.1 hb.1, h p.2 hb.2]
    rw [jointProb, jointProb, hu, hp]
  rw [foldPotentialScore, foldPotentialScore, hj, hj]

end Cslib.Bioinformatics.RNA.PhyloSCFG
