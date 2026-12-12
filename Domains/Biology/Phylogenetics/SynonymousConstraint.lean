/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.CodonOmega
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import MathlibExt.Probability.Statistics.NestedMixtureLRT

/-!
# Likelihood ratio test for excess synonymous constraint

Sealfon, Lin, Jungreis, Wolf, Kellis and Sabeti (2015) look for windows of a protein-coding
alignment whose synonymous substitution rate is lower than the alignment-wide rate (FRESCo,
"finding regions of excess synonymous constraint"). The data are a codon alignment, `n` codon
sites with the codon `X h l` of each leaf `l` of a rooted binary tree at each site `h`.

* **The codon model** (their Additional file 8). A Muse–Gaut (MG94) chain on the codon states,
  with rate `q_ij` from codon `i` to a codon `j` that differs from it at one position `p`,
  where `j` has base `x`: `κ π_{x,p}` for a synonymous transition, `π_{x,p}` for a synonymous
  transversion, `R κ π_{x,p}` and `R π_{x,p}` for nonsynonymous ones, and `0` for codons that
  differ at more than one position. Here `π_{x,p}` is the frequency of base `x` at codon
  position `p`, `κ` the transition/transversion ratio and `R` the nonsynonymous/synonymous
  ratio, and the equilibrium codon frequencies are those of the F3x4 estimator. `mg94Rate`
  takes a synonymous rate `s` and a nonsynonymous rate `r`, the global model being `s = 1`,
  `r = R`.
* **The global fit.** The branch lengths and `R` are fitted by maximum likelihood on the whole
  alignment (`MG94Data.IsGlobalFit`), `κ` and the base frequencies being given.
* **The window test.** For a window `W` of codons the null model multiplies the nonsynonymous
  rates inside `W` by a window-specific `β`, and the alternative model also multiplies the
  synonymous rates inside `W` by a window-specific `α`: rates `q_ij` and `β q_ij` for the null
  model and `α q_ij` and `β q_ij` for the alternative, for synonymous and nonsynonymous changes
  (`MG94Data.windowLogLik`). With `ℓ₀` and `ℓ₁` the maximized log-likelihoods
  (`MG94Data.nullMaxLogLik`, `MG94Data.altMaxLogLik`), the statistic is
  `Λ_W = 2 (ℓ₁ - ℓ₀)` (`MG94Data.windowStatistic`), and the window is a synonymous constraint
  element when the estimated `α` is below `1` and the `χ²₁` upper-tail probability of `Λ_W` is
  below a threshold corrected for the number of windows tested
  (`MG94Data.IsSynonymousConstraintElement`).

## Main definitions

* `mg94Rate`, `f3x4Freq`: the Muse–Gaut rate matrix and the F3x4 codon frequencies.
* `MG94Data`, `MG94Data.IsAdmissible`, `MG94Data.siteLik`, `MG94Data.logLik`,
  `MG94Data.IsGlobalFit`: the model shared by the windows, its site likelihood and its global
  fit.
* `MG94Data.windowLogLik`, `MG94Data.nullMaxLogLik`, `MG94Data.altMaxLogLik`,
  `MG94Data.windowStatistic`, `MG94Data.IsAltMLE`, `MG94Data.IsSynonymousConstraintElement`:
  the window test.

## Main results

* `isRateMatrix_mg94Rate`, `isDetailedBalance_mg94Rate`, `sum_f3x4Freq`: the Muse–Gaut matrix
  is a rate matrix, in detailed balance with the F3x4 frequencies, which sum to `1`.
* `MG94Data.siteLik_mem_Icc`: site likelihoods of admissible models are probabilities.
* `MG94Data.windowStatistic_nonneg`: as the null model is the alternative with `α = 1`,
  `Λ_W ≥ 0`.
* `MG94Data.chiSquareLRTRejects_of_survival_lt`: a window whose `χ²₁` upper-tail probability is
  below a level `τ ∈ (0, 1)` is one that the `χ²₁` likelihood ratio test at level `τ` rejects.

## Implementation notes

* **Not formalized: the chi-square approximation.** The source approximates the law of `Λ_W`
  under the null model by `χ²₁`, as the models are nested and the alternative has one more
  parameter; it checks the approximation on simulated alignments. No theorem states it: the
  p-value of the decision rule is the `χ²₁` upper-tail probability as a definition.
* **Given parameters.** The source learns `κ` from an HKY fit of the nucleotide alignment and
  estimates the base frequencies empirically before the codon fit; `MG94Data.IsGlobalFit` takes
  both as given and fits the branch lengths and `R`.
* **Windows.** The source slides windows of consecutive codons along the alignment; the
  definitions take any set `W` of sites. The threshold is the Bonferroni threshold `λ / m` for a
  level `λ` and `m` windows tested; the source reports windows below `P = 10⁻⁵`, which it calls a
  conservative Bonferroni correction for the windows of a typical viral genome.
* **Positive likelihoods.** A parameter enters a maximized log-likelihood only when every site
  has positive likelihood under it: a site of likelihood `0` has log-likelihood `-∞`, whereas
  the real logarithm used here reads `log 0` as `0`.
* **Parameter ranges.** The window-specific synonymous rate is positive, as on the page, and the
  nonsynonymous rate nonnegative.

## References

* R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, *FRESCo: finding
  regions of excess synonymous constraint in diverse viruses*, Genome Biology 16 (2015), 38,
  doi:10.1186/s13059-015-0603-7, PMC4376164: Results, "Finding Regions of Excess Synonymous
  Constraint (FRESCo)"; Materials and methods; Additional file 8 (description of the codon
  model).
* S. V. Muse and B. S. Gaut, *A likelihood approach for comparing synonymous and nonsynonymous
  nucleotide substitution rates, with application to the chloroplast genome*, Mol. Biol. Evol.
  11 (1994), 715–724 (cited by Sealfon et al. for the codon model).
-/

@[expose] public section

noncomputable section

open Finset Matrix ProbabilityTheory
open MathlibExt.Biology.Phylogenetics.CodonModel (Codon diffPositions IsSingleChange
  IsTransitionChange isSingleChange_comm isTransitionChange_comm)
open Cslib.Bioinformatics.Phylogenetics
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning (prune likelihood_eq_sum_prune)
open MathlibExt.Probability.Statistics.NestedMixtureLRT (lrtStatistic ChiSquareLRTRejects
  lrtStatistic_nonneg_of_nested)

namespace Domains.Biology.Phylogenetics.SynonymousConstraint

variable {Lf ι α : Type*}

/-! ### The Muse–Gaut codon model -/

-- The rate of the Muse–Gaut chain from codon `i` to codon `j ≠ i`: for words that differ at one
-- position `p`, `(κ or 1) * (s or r) * π p (nuc j p)`, the last factor written as a sum over the
-- one position where the words differ; `0` otherwise.
def mg94Jump [DecidableEq α] (π : Fin 3 → Fin 4 → ℝ) (nuc : ι → Codon) (aa : ι → α)
    (κ s r : ℝ) (i j : ι) : ℝ :=
  if IsSingleChange (nuc i) (nuc j) then
    (if IsTransitionChange (nuc i) (nuc j) then κ else 1) * (if aa i = aa j then s else r) *
      ∑ p ∈ diffPositions (nuc i) (nuc j), π p (nuc j p)
  else 0

/-- **Muse–Gaut codon rate matrix.** Let the codon states $i$ have codon words `nuc i` of three
bases, numbered $0, 1, 2, 3$ for $A, C, G, T$, and amino acids `aa i`; let $\pi_{x,p}$ be the
frequency of base $x$ at codon position $p$, $\kappa$ the transition/transversion ratio, and $s$
and $r$ the synonymous and nonsynonymous rates. For codon states $i \ne j$ whose words differ at
exactly one position $p$, where $j$ has base $x$, the rate from $i$ to $j$ is

$$q_{ij} = \begin{cases} s\kappa\pi_{x,p} & \text{for a synonymous transition,} \\
  s\pi_{x,p} & \text{for a synonymous transversion,} \\
  r\kappa\pi_{x,p} & \text{for a nonsynonymous transition,} \\
  r\pi_{x,p} & \text{for a nonsynonymous transversion,} \end{cases}$$

a change being synonymous when $i$ and $j$ have the same amino acid and a transition when it is
$A \leftrightarrow G$ or $C \leftrightarrow T$. For codon states $i \ne j$ whose words do not
differ at exactly one position, $q_{ij} = 0$, and $q_{ii} = -\sum_{k \ne i} q_{ik}$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8, which gives these rates with $s = 1$ and $r = R$, the
nonsynonymous/synonymous ratio, and, in its window models, with $s = \alpha$ and $r = \beta R$. -/
def mg94Rate [Fintype ι] [DecidableEq ι] [DecidableEq α] (π : Fin 3 → Fin 4 → ℝ)
    (nuc : ι → Codon) (aa : ι → α) (κ s r : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    if i = j then -∑ k ∈ univ.erase i, mg94Jump π nuc aa κ s r i k
    else mg94Jump π nuc aa κ s r i j

/-- **F3x4 codon frequencies.** For the frequencies $\pi_{x,p}$ of base $x$ at the codon
positions $p = 1, 2, 3$, the frequency of the codon state $i$ with word $(x_1, x_2, x_3)$ is

$$\pi_i = \frac{\pi_{x_1,1}\pi_{x_2,2}\pi_{x_3,3}}{\sum_j \pi_{y_1,1}\pi_{y_2,2}\pi_{y_3,3}},$$

the sum running over the codon states $j$, with words $(y_1, y_2, y_3)$, and with $a/0$ read as
$0$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8, which determines the equilibrium codon frequencies with an F3X4
estimator. -/
def f3x4Freq [Fintype ι] (π : Fin 3 → Fin 4 → ℝ) (nuc : ι → Codon) (i : ι) : ℝ :=
  (∏ p, π p (nuc i p)) / ∑ j, ∏ p, π p (nuc j p)

private theorem mg94Jump_nonneg [DecidableEq α] {π : Fin 3 → Fin 4 → ℝ} (hπ : ∀ p x, 0 ≤ π p x)
    (nuc : ι → Codon) (aa : ι → α) {κ s r : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (i j : ι) : 0 ≤ mg94Jump π nuc aa κ s r i j := by
  unfold mg94Jump
  have hsum : 0 ≤ ∑ p ∈ diffPositions (nuc i) (nuc j), π p (nuc j p) :=
    sum_nonneg fun p _ => hπ p _
  split_ifs <;> positivity

section Model

variable [Fintype ι] [DecidableEq ι] [DecidableEq α]

theorem mg94Rate_of_ne (π : Fin 3 → Fin 4 → ℝ) (nuc : ι → Codon) (aa : ι → α) (κ s r : ℝ)
    {i j : ι} (h : i ≠ j) : mg94Rate π nuc aa κ s r i j = mg94Jump π nuc aa κ s r i j := by
  simp [mg94Rate, h]

/-- **The Muse–Gaut matrix is a rate matrix.** For nonnegative base frequencies
$\pi_{x,p} \ge 0$ and $\kappa, s, r \ge 0$, the off-diagonal entries of the Muse–Gaut matrix are
nonnegative and each of its rows sums to $0$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8, for the rate matrix; the proof is derived here. -/
theorem isRateMatrix_mg94Rate {π : Fin 3 → Fin 4 → ℝ} (hπ : ∀ p x, 0 ≤ π p x)
    (nuc : ι → Codon) (aa : ι → α) {κ s r : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    IsRateMatrix (mg94Rate π nuc aa κ s r) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [mg94Rate_of_ne π nuc aa κ s r hij]
    exact mg94Jump_nonneg hπ nuc aa hκ hs hr i j
  · have h : ∑ j ∈ univ.erase i, mg94Rate π nuc aa κ s r i j =
        ∑ k ∈ univ.erase i, mg94Jump π nuc aa κ s r i k :=
      sum_congr rfl fun j hj => mg94Rate_of_ne π nuc aa κ s r (ne_of_mem_erase hj).symm
    rw [← add_sum_erase _ _ (mem_univ i), h]
    simp [mg94Rate]

private theorem diffPositions_comm (c c' : Codon) : diffPositions c c' = diffPositions c' c := by
  unfold diffPositions
  simp_rw [ne_comm]

-- Off the one position where two words differ, their base frequencies agree.
private theorem prod_erase_eq {π : Fin 3 → Fin 4 → ℝ} {c c' : Codon} {q : Fin 3}
    (hq : diffPositions c c' = {q}) :
    ∏ p ∈ univ.erase q, π p (c p) = ∏ p ∈ univ.erase q, π p (c' p) := by
  refine prod_congr rfl fun p hp => ?_
  have hpq : p ≠ q := ne_of_mem_erase hp
  have : p ∉ diffPositions c c' := by
    rw [hq, mem_singleton]
    exact hpq
  simp only [diffPositions, mem_filter, mem_univ, true_and, not_not] at this
  rw [this]

/-- **The F3x4 frequencies are in detailed balance with the Muse–Gaut matrix.** For all base
frequencies $\pi_{x,p}$ and all $\kappa$, $s$ and $r$, the F3x4 codon frequencies $\pi_i$ and the
Muse–Gaut rates $q_{ij}$ satisfy $\pi_i q_{ij} = \pi_j q_{ji}$ for all codon states $i$ and $j$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8, which takes the F3X4 frequencies as the equilibrium codon frequencies of
the model; the detailed balance and its proof are derived here. -/
theorem isDetailedBalance_mg94Rate (π : Fin 3 → Fin 4 → ℝ) (nuc : ι → Codon) (aa : ι → α)
    (κ s r : ℝ) : IsDetailedBalance (f3x4Freq π nuc) (mg94Rate π nuc aa κ s r) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rfl
  rw [mg94Rate_of_ne π nuc aa κ s r hij, mg94Rate_of_ne π nuc aa κ s r (Ne.symm hij)]
  unfold mg94Jump f3x4Freq
  simp only [isSingleChange_comm (nuc j) (nuc i), isTransitionChange_comm (nuc j) (nuc i),
    eq_comm (a := aa j) (b := aa i), diffPositions_comm (nuc j) (nuc i)]
  by_cases hsingle : IsSingleChange (nuc i) (nuc j)
  · simp only [hsingle, ↓reduceIte]
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hsingle
    have hprod := prod_erase_eq (π := π) hq
    rw [hq, sum_singleton, sum_singleton, ← mul_prod_erase univ (fun p => π p (nuc i p))
      (mem_univ q), ← mul_prod_erase univ (fun p => π p (nuc j p)) (mem_univ q), hprod]
    ring
  · simp only [hsingle, ↓reduceIte, mul_zero]

omit [DecidableEq ι] in
/-- **The F3x4 frequencies sum to 1.** If the normalizing sum
$\sum_j \pi_{y_1,1}\,\pi_{y_2,2}\,\pi_{y_3,3}$ over the codon states is nonzero, the F3x4 codon
frequencies sum to $1$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8 (equilibrium codon frequencies by an F3X4 estimator); derived here. -/
theorem sum_f3x4Freq {π : Fin 3 → Fin 4 → ℝ} {nuc : ι → Codon}
    (h : ∑ j, ∏ p, π p (nuc j p) ≠ 0) : ∑ i, f3x4Freq π nuc i = 1 := by
  simp only [f3x4Freq]
  rw [← sum_div, div_self h]

end Model

/-! ### The model shared by the windows -/

/-- **Codon model of the window tests.** The data that the window tests share: a rooted binary
tree `tree` with leaf labels in $L$ and branch lengths, the frequency `baseFreq p x` of base $x$
at codon position $p$, the codon word `nuc i` and the amino acid `aa i` of each codon state $i$,
the transition/transversion ratio $\kappa$ and the nonsynonymous/synonymous ratio $R$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8. -/
structure MG94Data (Lf ι α : Type*) where
  /-- The rooted binary tree with branch lengths. -/
  tree : BranchLengthTree Lf
  /-- The frequency of each base at each codon position. -/
  baseFreq : Fin 3 → Fin 4 → ℝ
  /-- The codon word of each state. -/
  nuc : ι → Codon
  /-- The amino acid of each state. -/
  aa : ι → α
  /-- The transition/transversion ratio. -/
  κ : ℝ
  /-- The nonsynonymous/synonymous ratio. -/
  R : ℝ

-- The leaf-labelled topology of a tree with branch lengths, with the lengths erased.
def shape : BranchLengthTree Lf → BranchLengthTree Lf
  | .leaf l => .leaf l
  | .node _ l _ r => .node 0 (shape l) 0 (shape r)

namespace MG94Data

variable [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- **Admissible codon model data.** Every branch of the tree has positive length, the base
frequencies are nonnegative, the normalizing sum $\sum_j \pi_{y_1,1}\,\pi_{y_2,2}\,\pi_{y_3,3}$
of the F3x4 frequencies over the codon states is positive, $\kappa \ge 0$ and $R \ge 0$.

Source: introduced here, for the codon model of R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf,
M. Kellis and P. C. Sabeti, "FRESCo: finding regions of excess synonymous constraint in diverse
viruses", Genome Biology 16 (2015), 38, Additional file 8. -/
def IsAdmissible (D : MG94Data Lf ι α) : Prop :=
  D.tree.LengthsPos ∧ (∀ p x, 0 ≤ D.baseFreq p x) ∧ 0 < ∑ j, ∏ p, D.baseFreq p (D.nuc j p) ∧
    0 ≤ D.κ ∧ 0 ≤ D.R

/-- **Site likelihood under the Muse–Gaut model.** For a synonymous rate $s$, a nonsynonymous
rate $r$ and the codons $x_l$ at the leaves $l$ of one alignment site, $f(x \mid s, r)$ is
Felsenstein's likelihood of $x$ on the tree with its branch lengths (`BranchLengthTree.columnLik`)
under the Muse–Gaut matrix with the base frequencies, codon words, amino acids and $\kappa$ of
the data and the rates $s$ and $r$, with root distribution the F3x4 codon frequencies.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Materials and methods (maximum-likelihood fits of the codon model on the tree) and
Additional file 8. -/
def siteLik (D : MG94Data Lf ι α) (s r : ℝ) (x : Lf → ι) : ℝ :=
  D.tree.columnLik (mg94Rate D.baseFreq D.nuc D.aa D.κ s r) (f3x4Freq D.baseFreq D.nuc) x

private theorem sum_ctmc_mul_mem_Icc {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : IsRateMatrix Q) {t : ℝ} (ht : 0 ≤ t) (s : S) {g : S → ℝ}
    (hg : ∀ u, g u ∈ Set.Icc (0 : ℝ) 1) :
    ∑ u, ctmcTransition Q t s u * g u ∈ Set.Icc (0 : ℝ) 1 := by
  have hP := fun u => hQ.ctmcTransition_nonneg ht s u
  refine ⟨sum_nonneg fun u _ => mul_nonneg (hP u) (hg u).1, ?_⟩
  calc ∑ u, ctmcTransition Q t s u * g u ≤ ∑ u, ctmcTransition Q t s u :=
        sum_le_sum fun u _ => mul_le_of_le_one_right (hP u) (hg u).2
    _ = 1 := hQ.sum_ctmcTransition t s

private theorem prune_mem_Icc {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : IsRateMatrix Q) (c : Lf → S) (T : BranchLengthTree Lf) (hT : T.LengthsPos) (s : S) :
    prune (fun l => Pi.single (c l) (1 : ℝ)) (T.toTree Q) s ∈ Set.Icc (0 : ℝ) 1 := by
  induction T generalizing s with
  | leaf l =>
    simp only [BranchLengthTree.toTree, prune, Pi.single_apply]
    split_ifs <;> norm_num
  | node a l b r ihl ihr =>
    obtain ⟨ha, hl, hb, hr⟩ := hT
    simp only [BranchLengthTree.toTree, prune]
    obtain ⟨h1, h2⟩ := sum_ctmc_mul_mem_Icc hQ ha.le s (fun u => ihl hl u)
    obtain ⟨h3, h4⟩ := sum_ctmc_mul_mem_Icc hQ hb.le s (fun u => ihr hr u)
    exact ⟨mul_nonneg h1 h3, by nlinarith⟩

/-- **Site likelihoods of admissible models are probabilities.** For admissible codon model
data, rates $s, r \ge 0$ and the leaf codons $x$ of one site, $0 \le f(x \mid s, r) \le 1$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8, for the model; derived here. -/
theorem siteLik_mem_Icc {D : MG94Data Lf ι α} (hD : D.IsAdmissible) {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (x : Lf → ι) : D.siteLik s r x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hT, hπ, hZ, hκ, -⟩ := hD
  have hQ := isRateMatrix_mg94Rate hπ D.nuc D.aa hκ hs hr
  have hp := prune_mem_Icc hQ x D.tree hT
  have hf : ∀ i, 0 ≤ f3x4Freq D.baseFreq D.nuc i := fun i =>
    div_nonneg (prod_nonneg fun p _ => hπ p _) hZ.le
  rw [siteLik, BranchLengthTree.columnLik, likelihood_eq_sum_prune]
  refine ⟨sum_nonneg fun u _ => mul_nonneg (hf u) (hp u).1, ?_⟩
  calc _ ≤ ∑ u, f3x4Freq D.baseFreq D.nuc u :=
        sum_le_sum fun u _ => mul_le_of_le_one_right (hf u) (hp u).2
    _ = 1 := sum_f3x4Freq hZ.ne'

/-- **Log-likelihood of the global model.** For an alignment of $n$ codon sites with leaf codons
$x_h$ at site $h$, $\ell = \sum_h \log f(x_h \mid 1, R)$, the synonymous rate being $1$ and the
nonsynonymous rate the ratio $R$ of the data, with $\log 0$ read as $0$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8 (the codon model fitted to the full alignment). -/
def logLik (D : MG94Data Lf ι α) {n : ℕ} (X : Fin n → Lf → ι) : ℝ :=
  ∑ h, Real.log (D.siteLik 1 D.R (X h))

/-- **Global maximum-likelihood fit.** The branch lengths and the ratio $R$ of the codon model
data $D$ maximize the log-likelihood of the alignment under the global model: $D$ is admissible,
every site has positive likelihood under it, and $\ell(D') \le \ell(D)$ for every admissible
$D'$ with the same tree topology, base frequencies, codon words, amino acids and $\kappa$ under
which every site has positive likelihood.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Materials and methods ("we then estimate branch lengths and codon model parameters using a
Muse-Gaut 94 type model") and Additional file 8, which learns $\kappa$ from an HKY fit of the
nucleotide alignment and estimates the base frequencies empirically. -/
def IsGlobalFit (D : MG94Data Lf ι α) {n : ℕ} (X : Fin n → Lf → ι) : Prop :=
  D.IsAdmissible ∧ (∀ h, 0 < D.siteLik 1 D.R (X h)) ∧
    ∀ D' : MG94Data Lf ι α, D'.IsAdmissible → shape D'.tree = shape D.tree →
      D'.baseFreq = D.baseFreq → D'.nuc = D.nuc → D'.aa = D.aa → D'.κ = D.κ →
      (∀ h, 0 < D'.siteLik 1 D'.R (X h)) → D'.logLik X ≤ D.logLik X

/-! ### The window test -/

-- The likelihood of site `h` under the window model with rates `a` and `b`: the window rates
-- `a` and `b * R` inside `W`, the global rates `1` and `R` outside.
def windowSiteLik (D : MG94Data Lf ι α) {n : ℕ} (X : Fin n → Lf → ι) (W : Finset (Fin n))
    (a b : ℝ) (h : Fin n) : ℝ :=
  if h ∈ W then D.siteLik a (b * D.R) (X h) else D.siteLik 1 D.R (X h)

/-- **Log-likelihood of a window model.** For a set $W$ of codon sites and window rates $a$ and
$b$, the sites in $W$ evolve under the Muse–Gaut matrix with synonymous rate $a$ and
nonsynonymous rate $bR$, the rates $q_{ij}$ of the global model multiplied by $a$ for
synonymous and by $b$ for nonsynonymous changes, and the other sites under the global model:
$$\ell_W(a, b) = \sum_{h \in W} \log f(x_h \mid a, bR) + \sum_{h \notin W} \log f(x_h \mid 1, R),$$
with $\log 0$ read as $0$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8: the window models with rates $q_{ij}$ (null) or $\alpha q_{ij}$
(alternative) for synonymous and $\beta q_{ij}$ for nonsynonymous changes, the source's windows
being windows of consecutive codons. -/
def windowLogLik (D : MG94Data Lf ι α) {n : ℕ} (X : Fin n → Lf → ι) (W : Finset (Fin n))
    (a b : ℝ) : ℝ :=
  ∑ h, Real.log (D.windowSiteLik X W a b h)

/-- **Maximized log-likelihood of the null window model.** For a set $W$ of codon sites, the
supremum $\ell_0$ of $\ell_W(1, b)$ over the nonsynonymous rates $b \ge 0$ under which every site
has positive likelihood, with the supremum of an empty or unbounded set read as $0$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8 (the null model, with a window-specific nonsynonymous rate and the
synonymous rate constrained to the genome-wide average) and Materials and methods (window
parameters estimated by maximum likelihood). -/
def nullMaxLogLik (D : MG94Data Lf ι α) {n : ℕ} (X : Fin n → Lf → ι) (W : Finset (Fin n)) : ℝ :=
  sSup ((fun b => D.windowLogLik X W 1 b) '' {b | 0 ≤ b ∧ ∀ h, 0 < D.windowSiteLik X W 1 b h})

/-- **Maximized log-likelihood of the alternative window model.** For a set $W$ of codon sites,
the supremum $\ell_1$ of $\ell_W(a, b)$ over the synonymous rates $a > 0$ and nonsynonymous rates
$b \ge 0$ under which every site has positive likelihood, with the supremum of an empty or
unbounded set read as $0$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Additional file 8 (the alternative model, with window-specific synonymous and nonsynonymous
rates) and Materials and methods (window parameters estimated by maximum likelihood). -/
def altMaxLogLik (D : MG94Data Lf ι α) {n : ℕ} (X : Fin n → Lf → ι) (W : Finset (Fin n)) : ℝ :=
  sSup ((fun p : ℝ × ℝ => D.windowLogLik X W p.1 p.2) ''
    {p | 0 < p.1 ∧ 0 ≤ p.2 ∧ ∀ h, 0 < D.windowSiteLik X W p.1 p.2 h})

/-- **Likelihood ratio statistic of a window.** For a set $W$ of codon sites,
$\Lambda_W = 2(\ell_1 - \ell_0)$, with $\ell_0$ and $\ell_1$ the maximized log-likelihoods of the
null and alternative window models.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Results, "Finding Regions of Excess Synonymous Constraint (FRESCo)", and Materials and
methods (the likelihood ratio test of the null and alternative models). -/
def windowStatistic (D : MG94Data Lf ι α) {n : ℕ} (X : Fin n → Lf → ι) (W : Finset (Fin n)) :
    ℝ :=
  lrtStatistic (D.nullMaxLogLik X W) (D.altMaxLogLik X W)

/-- **Maximum-likelihood estimate of the alternative window model.** For a set $W$ of codon
sites, the rates $a > 0$ and $b \ge 0$ are a maximum-likelihood estimate of the alternative
window model when every site has positive likelihood under them and
$\ell_W(a, b) = \ell_1$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Materials and methods (window-specific synonymous and nonsynonymous rates estimated in the
alternative model). -/
def IsAltMLE (D : MG94Data Lf ι α) {n : ℕ} (X : Fin n → Lf → ι) (W : Finset (Fin n))
    (a b : ℝ) : Prop :=
  0 < a ∧ 0 ≤ b ∧ (∀ h, 0 < D.windowSiteLik X W a b h) ∧
    D.windowLogLik X W a b = D.altMaxLogLik X W

/-- **Synonymous constraint element.** For codon model data $D$, a set $W$ of codon sites, rates
$a$ and $b$, a level $\lambda$ and a number $m$ of windows tested, $W$ is a synonymous constraint
element when $D$ is a global maximum-likelihood fit of the alignment, $(a, b)$ is a
maximum-likelihood estimate of the alternative window model, the estimated synonymous rate is
below the alignment-wide rate, $a < 1$, and the upper-tail probability $P(\chi^2_1 > \Lambda_W)$
of the window's likelihood ratio statistic under the chi-square law with one degree of freedom is
below the Bonferroni threshold $\lambda / m$, with $\lambda / 0$ read as $0$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Materials and methods, which approximates the probability of excess synonymous constraint by
the chi-square distribution with one degree of freedom and reports the windows below
$P = 10^{-5}$, "a conservative Bonferroni correction for testing windows over the length of a
typical viral genome", and Results, which test for windows with "a significantly reduced level of
synonymous variability" at Bonferroni-corrected cutoffs. -/
def IsSynonymousConstraintElement (D : MG94Data Lf ι α) {n : ℕ} (X : Fin n → Lf → ι)
    (W : Finset (Fin n)) (a b : ℝ) (level : ℝ) (m : ℕ) : Prop :=
  D.IsGlobalFit X ∧ D.IsAltMLE X W a b ∧ a < 1 ∧
    (chiSquareSurvival 1 (D.windowStatistic X W)).toReal < level / m

/-- **The likelihood ratio statistic of a window is nonnegative.** For admissible codon model
data, a set $W$ of codon sites and an alignment for which some nonsynonymous rate $b \ge 0$ gives
every site positive likelihood under the null window model, $\Lambda_W \ge 0$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Materials and methods ("these models are nested"); derived here, the null model being the
alternative model with synonymous rate $1$. -/
theorem windowStatistic_nonneg {D : MG94Data Lf ι α} (hD : D.IsAdmissible) {n : ℕ}
    {X : Fin n → Lf → ι} {W : Finset (Fin n)}
    (hne : ∃ b, 0 ≤ b ∧ ∀ h, 0 < D.windowSiteLik X W 1 b h) :
    0 ≤ D.windowStatistic X W := by
  refine lrtStatistic_nonneg_of_nested hne ⟨0, ?_⟩ ?_
  · rintro _ ⟨p, ⟨hp1, hp2, -⟩, rfl⟩
    refine sum_nonpos fun h _ => ?_
    have hsite : D.windowSiteLik X W p.1 p.2 h ∈ Set.Icc (0 : ℝ) 1 := by
      unfold windowSiteLik
      split_ifs
      · exact siteLik_mem_Icc hD hp1.le (mul_nonneg hp2 hD.2.2.2.2) _
      · exact siteLik_mem_Icc hD zero_le_one hD.2.2.2.2 _
    exact Real.log_nonpos hsite.1 hsite.2
  · rintro b ⟨hb, hpos⟩
    exact ⟨(1, b), ⟨one_pos, hb, hpos⟩, rfl⟩

/-- **A threshold met by the upper-tail probability is a rejection by the chi-square test.** For
a set $W$ of codon sites and a level $0 < \tau < 1$, if $P(\chi^2_1 > \Lambda_W) < \tau$, then the
chi-square likelihood ratio test with one degree of freedom at level $\tau$ rejects the null
window model: $\Lambda_W$ exceeds the upper critical value of $\chi^2_1$ at $\tau$.

Source: R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo:
finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015),
38, Materials and methods (the chi-square distribution with one degree of freedom); derived
here. -/
theorem chiSquareLRTRejects_of_survival_lt (D : MG94Data Lf ι α) {n : ℕ} (X : Fin n → Lf → ι)
    (W : Finset (Fin n)) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (h : (chiSquareSurvival 1 (D.windowStatistic X W)).toReal < τ) :
    ChiSquareLRTRejects 1 τ (D.nullMaxLogLik X W) (D.altMaxLogLik X W) := by
  have := isProbabilityMeasure_chiSquareMeasure (p := 1) one_pos
  by_contra hle
  rw [ChiSquareLRTRejects, not_lt] at hle
  have hmono : chiSquareSurvival 1 (chiSquareCriticalValue 1 τ) ≤
      chiSquareSurvival 1 (D.windowStatistic X W) :=
    MeasureTheory.measure_mono (Set.Ioi_subset_Ioi hle)
  rw [chiSquareSurvival_chiSquareCriticalValue one_pos hτ] at hmono
  have hfin : chiSquareSurvival 1 (D.windowStatistic X W) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hmono
  linarith

end MG94Data

end Domains.Biology.Phylogenetics.SynonymousConstraint
