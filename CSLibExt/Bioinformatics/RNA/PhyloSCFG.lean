/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.FelsensteinPruning
public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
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

**EvoFold** (Pedersen et al. 2006) compares two phylo-SCFGs with the same substitution models:
an fRNA model, made of a structural component (folds: segments whose first and last bases pair)
and a non-structural one (unpaired columns), and a background model, the non-structural
component alone. It predicts the most probable structure under the fRNA model, which may be
empty, and scores the alignment by the **fold potential score**
`fps(x) = log (P(x | φ_fRNA) / P(x | φ_bg))`, normalized by length to rank candidates.

## Modelling

* The tree is a `BranchLengthTree`, a rooted binary tree with branch lengths. A model with rate
  matrix `Q` puts the transition matrix `ctmcTransition Q t = exp (t • Q)` on a branch of length
  `t` (`BranchLengthTree.toTree`), and the probability of a column is Felsenstein's site
  likelihood (`FelsensteinPruning.likelihood`) of its leaf states (`columnLik`). A multifurcation
  can be resolved into binary nodes joined by branches of length `0`, which carry the identity
  matrix (`ProbabilityTheory.ctmcTransition_zero`). EvoFold scales the branch lengths of its two
  models differently; scaling the branch lengths of a model scales its rate matrix
  (`ProbabilityTheory.ctmcTransition_smul`).
* Positions are `0, …, L - 1` (the page's `1, …, L`). The alignment is `x : ℕ → Lf → B`, its
  column at position `i < L` being the nucleotides `x i l` at the leaves `l`; positions from `L`
  on are never read (`foldPotentialScore_congr`).
* The structures summed over are the secondary structures on the `L` positions in which any two
  positions may pair: the sets `σ` of pairs `(i, j)`, `i < j < L`, with every position in at most
  one pair and no two pairs crossing (`IsStructure (fun _ _ : Unit => True) 0
  (List.replicate L ())`, as in `PartitionFunction.card_structures_eq_watermanNumber`).
* A grammar enters the likelihood only through its **structure prior** `prior σ = P(σ | φ)`, the
  probability that its derivations generate `L` columns with the structure `σ`; it vanishes on
  the structures the grammar cannot generate. Every secondary structure is a sequence of folds
  (its outermost pairs with the positions they enclose) and unpaired positions between them, so
  the fRNA model's two components are covered by its prior on all structures: the structural
  component's unpaired columns (loops and bulges) and the non-structural component's columns are
  all emitted from `Q₁`, as in EvoFold. The background model generates only the empty structure,
  with prior `w`, the probability that the non-structural component generates `L` columns.

## Main definitions

* `BranchLengthTree`, `BranchLengthTree.toTree`, `columnLik`: column likelihoods on a tree with
  branch lengths.
* `jointProb`, `marginalProb`: the phylo-SCFG probabilities `P(x, σ | φ)` and `P(x | φ)`.
* `IsPredictedStructure`: EvoFold's predicted structures, the maximizers of `P(x, σ | φ_fRNA)`.
* `foldPotentialScore`, `normalizedFoldPotentialScore`: the fold potential score and its value
  per column.

## Main results

* `marginalProb_eq_sum_structures`: the marginal is a finite sum over
  `PartitionFunction.structures`.
* `marginalProb_background`: the background likelihood is `w ∏_{i < L} P(x i | T, Q₁)`.
* `exists_isPredictedStructure`: a predicted structure exists; `isStructure_empty`: the empty
  structure is a candidate.
* `columnLik_pos`, `marginalProb_pos`, `foldPotentialScore_eq_log_sub_log`: with positive
  off-diagonal rates, branch lengths and root distributions, a nonnegative fRNA prior that is
  positive on the empty structure and `w > 0`, both likelihoods are positive and the score is the
  log-likelihood ratio.
* `foldPotentialScore_eq_log_sum_pairRatio`: the single-nucleotide likelihoods cancel, and the
  score depends on the alignment only through the ratios
  `P(x i, x j | T, Q₂) / (P(x i | T, Q₁) P(x j | T, Q₁))` of the candidate pairs.

## Scope

SCFGs, their derivations and EvoFold's particular grammar (Protocol S1 of Pedersen et al.) are
not formalized: a grammar is represented by its structure prior. The inside algorithm, which
sums `P(x, σ | φ)` over the structures in `O(L³)` time for a grammar, the CYK algorithm and the
estimation of the parameters are not formalized either.

## References

* J. S. Pedersen, G. Bejerano, A. Siepel, K. Rosenbloom, K. Lindblad-Toh, E. S. Lander,
  J. Kent, W. Miller and D. Haussler, *Identification and classification of conserved RNA
  secondary structures in the human genome*, PLoS Comput. Biol. 2 (2006), e33, Materials and
  Methods ("EvoFold algorithm", "The phylo-SCFGs", "Structure and score predictions") and
  Protocol S1. <https://doi.org/10.1371/journal.pcbi.0020033>
* B. Knudsen and J. Hein, *RNA secondary structure prediction using stochastic context-free
  grammars and evolutionary history*, Bioinformatics 15 (1999), 446–454.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.PhyloSCFG

open Finset ProbabilityTheory Cslib.Bioinformatics.Phylogenetics
open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning

/-! ### Column likelihoods on a tree with branch lengths -/

/-- A rooted binary phylogenetic tree with leaf labels `Lf` and branch lengths: `node a l b r`
has the subtree `l` on a branch of length `a` and the subtree `r` on a branch of length `b`. -/
inductive BranchLengthTree (Lf : Type*) where
  /-- A leaf with label `l`. -/
  | leaf : Lf → BranchLengthTree Lf
  /-- An internal node with its two subtrees and the lengths of the branches to them. -/
  | node : ℝ → BranchLengthTree Lf → ℝ → BranchLengthTree Lf → BranchLengthTree Lf

namespace BranchLengthTree

variable {Lf S : Type*} [Fintype S] [DecidableEq S]

/-- The pruning tree (`FelsensteinPruning.Tree`) of the continuous-time Markov model with rate
matrix `Q` on `T`: a branch of length `t` carries the transition matrix
`ctmcTransition Q t = exp (t • Q)`. -/
noncomputable def toTree (Q : Matrix S S ℝ) :
    BranchLengthTree Lf → FelsensteinPruning.Tree Lf S ℝ
  | leaf l => .leaf l
  | node a l b r => .node (ctmcTransition Q a) (toTree Q l) (ctmcTransition Q b) (toTree Q r)

/-- Every branch of the tree has positive length. -/
def LengthsPos : BranchLengthTree Lf → Prop
  | leaf _ => True
  | node a l b r => 0 < a ∧ LengthsPos l ∧ 0 < b ∧ LengthsPos r

end BranchLengthTree

open BranchLengthTree

variable {Lf : Type*}

/-- **The likelihood of an alignment column** `P(c | T, Q)`: for the states `c l ∈ S` at the
leaves `l` of the tree `T` with branch lengths, Felsenstein's site likelihood
(`FelsensteinPruning.likelihood`) of the indicator leaf data `Pi.single (c l) 1` on the pruning
tree `T.toTree Q` of the continuous-time Markov model with rate matrix `Q`, with root
distribution `π`. For a rate matrix `Q`, nonnegative branch lengths and a probability vector `π`,
it is the probability that every leaf `l` is in state `c l`. -/
noncomputable def columnLik {S : Type*} [Fintype S] [DecidableEq S] (T : BranchLengthTree Lf)
    (Q : Matrix S S ℝ) (π : S → ℝ) (c : Lf → S) : ℝ :=
  likelihood (fun l => Pi.single (c l) 1) (T.toTree Q) π

/-- Felsenstein's pruning computes the column likelihood. -/
theorem columnLik_eq_sum_prune {S : Type*} [Fintype S] [DecidableEq S] (T : BranchLengthTree Lf)
    (Q : Matrix S S ℝ) (π : S → ℝ) (c : Lf → S) :
    columnLik T Q π c = ∑ s, π s * prune (fun l => Pi.single (c l) 1) (T.toTree Q) s :=
  likelihood_eq_sum_prune _ _ π

/-- **Column likelihoods are positive** for a rate matrix `Q` with positive off-diagonal rates, a
tree whose branches all have positive length and a positive root distribution `π`. -/
theorem columnLik_pos {S : Type*} [Fintype S] [DecidableEq S] {T : BranchLengthTree Lf}
    {Q : Matrix S S ℝ} {π : S → ℝ} (hQ : IsRateMatrix Q) (hoff : ∀ i j, i ≠ j → 0 < Q i j)
    (hT : T.LengthsPos) (hπ : ∀ s, 0 < π s) (c : Lf → S) : 0 < columnLik T Q π c := by
  have key : ∀ T : BranchLengthTree Lf, T.LengthsPos →
      (∀ s, 0 ≤ prune (fun l => Pi.single (c l) (1 : ℝ)) (T.toTree Q) s) ∧
        ∃ s, 0 < prune (fun l => Pi.single (c l) (1 : ℝ)) (T.toTree Q) s := by
    intro T
    induction T with
    | leaf l =>
      intro _
      refine ⟨fun s => ?_, c l, ?_⟩
      · simp only [toTree, prune, Pi.single_apply]
        split_ifs <;> norm_num
      · simp [toTree, prune]
    | node a l b r ihl ihr =>
      rintro ⟨ha, hl, hb, hr⟩
      obtain ⟨hl0, sl, hsl⟩ := ihl hl
      obtain ⟨hr0, sr, hsr⟩ := ihr hr
      have hpos :
          ∀ s, 0 < prune (fun l => Pi.single (c l) (1 : ℝ)) ((node a l b r).toTree Q) s := by
        intro s
        simp only [toTree, prune]
        refine mul_pos ?_ ?_
        · exact sum_pos' (fun u _ => mul_nonneg (hQ.ctmcTransition_pos hoff ha s u).le (hl0 u))
            ⟨sl, mem_univ _, mul_pos (hQ.ctmcTransition_pos hoff ha s sl) hsl⟩
        · exact sum_pos' (fun u _ => mul_nonneg (hQ.ctmcTransition_pos hoff hb s u).le (hr0 u))
            ⟨sr, mem_univ _, mul_pos (hQ.ctmcTransition_pos hoff hb s sr) hsr⟩
      exact ⟨fun s => (hpos s).le, sl, hpos sl⟩
  obtain ⟨h0, s, hs⟩ := key T hT
  rw [columnLik_eq_sum_prune]
  exact sum_pos' (fun u _ => mul_nonneg (hπ u).le (h0 u)) ⟨s, mem_univ _, mul_pos (hπ s) hs⟩

/-! ### The phylo-SCFG likelihood -/

variable {B : Type*} [Fintype B] [DecidableEq B] (T : BranchLengthTree Lf) (Q₁ : Matrix B B ℝ)
  (π₁ : B → ℝ) (Q₂ : Matrix (B × B) (B × B) ℝ) (π₂ : B × B → ℝ)

/-- **The phylo-SCFG joint probability** `P(x, σ | φ)` (Knudsen and Hein 1999; Pedersen et al.
2006) of the alignment `x` of `L` columns (the column at position `i` is `x i : Lf → B`, the
nucleotides at the leaves of `T`) and the set of base pairs `σ` on the positions `0, …, L - 1`:
`prior σ = P(σ | φ)`, the probability that the grammar's derivations generate `L` columns with
the structure `σ`, times the single-nucleotide likelihoods `columnLik T Q₁ π₁ (x i)` of the
positions `i < L` in no pair of `σ`, times the di-nucleotide likelihoods
`columnLik T Q₂ π₂ (fun l => (x i l, x j l))` of the pairs `(i, j) ∈ σ`. -/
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
allowed to pair. -/
noncomputable def marginalProb (prior : Finset (ℕ × ℕ) → ℝ) (L : ℕ) (x : ℕ → Lf → B) : ℝ :=
  ∑ σ ∈ (range L ×ˢ range L).powerset with
      IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ,
    jointProb T Q₁ π₁ Q₂ π₂ prior L x σ

/-- **EvoFold's predicted structures** `σ̂ = argmax_σ P(x, σ | φ_fRNA)`: the secondary structures
`σ` on the positions `0, …, L - 1` (`IsStructure (fun _ _ : Unit => True) 0
(List.replicate L ())`) whose joint probability `jointProb` under the fRNA model, with structure
prior `prior`, is at least that of every secondary structure on these positions. Several
structures may tie, and one always exists (`exists_isPredictedStructure`). The empty structure,
which predicts no base pair, is among the candidates (`isStructure_empty`) and is predicted when
no structure is more probable. -/
def IsPredictedStructure (prior : Finset (ℕ × ℕ) → ℝ) (L : ℕ) (x : ℕ → Lf → B)
    (σ : Finset (ℕ × ℕ)) : Prop :=
  IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ ∧
    ∀ τ, IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) τ →
      jointProb T Q₁ π₁ Q₂ π₂ prior L x τ ≤ jointProb T Q₁ π₁ Q₂ π₂ prior L x σ

/-- **The fold potential score** of EvoFold (Pedersen et al. 2006, Materials and Methods),
`fps(x) = log (P(x | φ_fRNA) / P(x | φ_bg))`, of the alignment `x` of `L` columns (the column
at position `i < L` is `x i : Lf → B`, the nucleotides at the leaves of the tree `T` with branch
lengths; positions `0, …, L - 1`). Both likelihoods are phylo-SCFG likelihoods `marginalProb`,
`P(x | φ) = ∑_σ P(σ | φ) ∏_{i unpaired} P(x i | T, Q₁) ∏_{(i, j) ∈ σ} P(x i, x j | T, Q₂)` over
the secondary structures `σ` on the positions (`IsStructure (fun _ _ : Unit => True) 0
(List.replicate L ())`), with the same column likelihoods `columnLik`, hence the same nucleotide
composition: Felsenstein's likelihood of the leaf states on `T` under the continuous-time Markov
model with rate matrix `Q₁` and root distribution `π₁` on the nucleotides `B` (four states for
RNA) for a column, and with rate matrix `Q₂` and root distribution `π₂` on the di-nucleotides
`B × B` (then sixteen states) for the pair of columns `(x i l, x j l)`. The two models differ in
their structure priors `P(σ | φ)`: the fRNA model, made of a structural component (folds, whose
first and last bases pair) and a non-structural one, has the prior `prior` on all secondary
structures, and the background model, the non-structural component alone, generates only the
empty structure, with prior `w`, so that `P(x | φ_bg) = w ∏_{i < L} P(x i | T, Q₁)`
(`marginalProb_background`). Division and `Real.log` follow Lean's conventions (`a / 0 = 0`,
`Real.log 0 = 0`, `Real.log a = Real.log |a|`): when both likelihoods are positive, this is the
log-likelihood ratio (`foldPotentialScore_eq_log_sub_log`), and it is `0` when either is `0`. -/
noncomputable def foldPotentialScore (prior : Finset (ℕ × ℕ) → ℝ) (w : ℝ) (L : ℕ)
    (x : ℕ → Lf → B) : ℝ :=
  Real.log (marginalProb T Q₁ π₁ Q₂ π₂ prior L x /
    marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x)

/-- The fold potential score per column, `foldPotentialScore / L`: the score normalized by the
length `L` of the alignment, to rank candidates of different lengths (`0` for `L = 0`). -/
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

/-- The phylo-SCFG likelihood is the sum of the joint probabilities over
`PartitionFunction.structures`, the secondary structures on the `L` positions. -/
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

/-- **The background likelihood**: the background model generates only the empty structure, so
`P(x | φ_bg) = w ∏_{i < L} P(x i | T, Q₁)`, with single-nucleotide emissions only. -/
theorem marginalProb_background (w : ℝ) (L : ℕ) (x : ℕ → Lf → B) :
    marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x =
      w * ∏ i ∈ range L, columnLik T Q₁ π₁ (x i) := by
  rw [marginalProb_eq_sum_structures, sum_eq_single ∅]
  · simp [jointProb]
  · intro σ _ hσ
    simp [jointProb, hσ]
  · intro h
    exact absurd (empty_mem_structures L) h

/-- The fold potential score with the background likelihood written out:
`fps(x) = log (P(x | φ_fRNA) / (w ∏_{i < L} P(x i | T, Q₁)))`. -/
theorem foldPotentialScore_eq_log_div (prior : Finset (ℕ × ℕ) → ℝ) (w : ℝ) (L : ℕ)
    (x : ℕ → Lf → B) :
    foldPotentialScore T Q₁ π₁ Q₂ π₂ prior w L x =
      Real.log (marginalProb T Q₁ π₁ Q₂ π₂ prior L x /
        (w * ∏ i ∈ range L, columnLik T Q₁ π₁ (x i))) := by
  rw [foldPotentialScore, marginalProb_background]

/-- **A predicted structure exists**: the secondary structures on `L` positions form a finite
nonempty set, so some structure maximizes `P(x, σ | φ_fRNA)`. -/
theorem exists_isPredictedStructure (prior : Finset (ℕ × ℕ) → ℝ) (L : ℕ) (x : ℕ → Lf → B) :
    ∃ σ, IsPredictedStructure T Q₁ π₁ Q₂ π₂ prior L x σ := by
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image
    (PartitionFunction.structures (fun _ _ : Unit => True) 0 (List.replicate L ()))
    (jointProb T Q₁ π₁ Q₂ π₂ prior L x) ⟨∅, empty_mem_structures L⟩
  exact ⟨σ, (PartitionFunction.mem_structures _ _ _ _).1 hσ,
    fun τ hτ => hmax τ ((PartitionFunction.mem_structures _ _ _ _).2 hτ)⟩

/-! ### Positivity and the log-likelihood ratio -/

/-- **The phylo-SCFG likelihood is positive** when the structure prior is nonnegative and
positive on the empty structure, the single-nucleotide column likelihoods are positive and the
di-nucleotide ones nonnegative (as `columnLik_pos` gives). -/
theorem marginalProb_pos {prior : Finset (ℕ × ℕ) → ℝ} {L : ℕ} {x : ℕ → Lf → B}
    (hprior : ∀ σ, 0 ≤ prior σ) (hempty : 0 < prior ∅) (h₁ : ∀ c, 0 < columnLik T Q₁ π₁ c)
    (h₂ : ∀ c, 0 ≤ columnLik T Q₂ π₂ c) : 0 < marginalProb T Q₁ π₁ Q₂ π₂ prior L x := by
  rw [marginalProb_eq_sum_structures]
  refine sum_pos' (fun σ _ => ?_) ⟨∅, empty_mem_structures L, ?_⟩
  · exact mul_nonneg (mul_nonneg (hprior σ) (prod_nonneg fun i _ => (h₁ _).le))
      (prod_nonneg fun p _ => h₂ _)
  · rw [jointProb, prod_empty, mul_one]
    exact mul_pos hempty (prod_pos fun i _ => h₁ _)

/-- **The fold potential score is the log-likelihood ratio**
`log P(x | φ_fRNA) - log P(x | φ_bg)` when both likelihoods are positive (`marginalProb_pos`
and `columnLik_pos` give sufficient conditions). -/
theorem foldPotentialScore_eq_log_sub_log {prior : Finset (ℕ × ℕ) → ℝ} {w : ℝ} {L : ℕ}
    {x : ℕ → Lf → B} (hfRNA : 0 < marginalProb T Q₁ π₁ Q₂ π₂ prior L x)
    (hbg : 0 < marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x) :
    foldPotentialScore T Q₁ π₁ Q₂ π₂ prior w L x =
      Real.log (marginalProb T Q₁ π₁ Q₂ π₂ prior L x) -
        Real.log (marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x) := by
  rw [foldPotentialScore, Real.log_div hfRNA.ne' hbg.ne']

/-! ### Cancellation of the single-nucleotide likelihoods -/

/-- For a secondary structure `σ` on `L` positions whose columns have nonzero single-nucleotide
likelihoods, `P(x, σ | φ)` is `P(σ | φ) ∏_{i < L} P(x i | T, Q₁)` times the product over the
pairs `(i, j) ∈ σ` of the ratios `P(x i, x j | T, Q₂) / (P(x i | T, Q₁) P(x j | T, Q₁))`. -/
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

/-- **Only the pair ratios matter**: when every column has a nonzero single-nucleotide
likelihood, the single-nucleotide likelihoods cancel between the two models, and
`fps(x) = log ((∑_σ P(σ | φ_fRNA) ∏_{(i, j) ∈ σ} r i j) / w)` over the secondary structures `σ` on
the `L` positions, with `r i j = P(x i, x j | T, Q₂) / (P(x i | T, Q₁) P(x j | T, Q₁))`. -/
theorem foldPotentialScore_eq_log_sum_pairRatio (prior : Finset (ℕ × ℕ) → ℝ) (w : ℝ) {L : ℕ}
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
      jointProb_eq_mul_prod_div T Q₁ π₁ Q₂ π₂ ((PartitionFunction.mem_structures _ _ _ _).1 hσ) hx]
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
