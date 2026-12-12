/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SiteModelLRT

/-! # Branch-site model A test of positive selection on foreground lineages

The branches of the tree are partitioned, before the data are seen, into foreground branches,
tested for positive selection, and background branches (`MarkedTree`). Branch-site model A
(`modelA`) has four classes of codon sites with proportions `p₀`, `p₁`,
`p₂ₐ = (1 - p₀ - p₁) p₀ / (p₀ + p₁)` and `p₂_b = (1 - p₀ - p₁) p₁ / (p₀ + p₁)`: class `0` has
`0 < ω₀ < 1` on every branch, class `1` has `ω₁ = 1` on every branch, and classes `2a` and `2b`
keep `ω₀` and `ω₁ = 1` on the background branches while taking `ω₂ ≥ 1` on the foreground ones.
The null model (`modelANull`) fixes `ω₂ = 1`, so it has one free parameter less. The source
compares the two with a likelihood ratio test (`LRTRejects`) whose null distribution is the
50:50 mixture of a point mass at `0` and `χ²₁` (`halfMixtureNull`), with critical value `2.71`
at the `5%` level, while the `χ²₁` critical value `3.84` gives a conservative test.

The codon site likelihood under one `ω` ratio per branch, the Goldman–Yang rate matrix and the
mixture over site classes are those of `Domains.Biology.Phylogenetics.SiteModelLRT`; a
branch-site model differs from a site model in that each class carries a background ratio and a
foreground ratio instead of one ratio.

## References

* S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
  Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041,
  doi:10.1093/molbev/msad041, section "Detection of Adaptive Molecular Evolution Under Models of
  Codon Substitution", and Protocol, "Branch-site Model With Heterogeneous ω Across Branches and
  Sites", Tables 6 and 7 with their notes.
* Z. Yang and R. Nielsen, *Codon-substitution models for detecting molecular adaptation at
  individual sites along specific lineages*, Mol. Biol. Evol. 19 (2002), 908–917.
* J. Zhang, R. Nielsen and Z. Yang, *Evaluation of an improved branch-site likelihood method for
  detecting positive selection at the molecular level*, Mol. Biol. Evol. 22 (2005), 2472–2479.
-/

@[expose] public section

namespace WantedExt.Biology.BranchSiteModelAWanted

open Finset MeasureTheory ProbabilityTheory Set
open Cslib.Bioinformatics.Phylogenetics
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning (likelihood)
open Domains.Biology.Phylogenetics.SiteModelLRT (CodonModelData)
open MathlibExt.Biology.Phylogenetics.CodonModel (Codon gyRate)
open MathlibExt.Probability.Statistics.NestedMixtureLRT
open scoped ENNReal

noncomputable section

/-- **A tree whose branches are foreground or background.** A rooted binary tree with leaf
labels `Lf` in which every branch carries a length and a mark: `node a fa l b fb r` joins the
subtree `l` by a branch of length `a`, foreground when `fa` is `true`, and the subtree `r` by a
branch of length `b`, foreground when `fb` is `true`. The foreground branches are the branches
tested for positive selection, chosen before the data are seen.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", branch-site
models (branches under test are the foreground branches, all others the background ones). -/
inductive MarkedTree (Lf : Type*) where
  /-- A leaf with label `l`. -/
  | leaf : Lf → MarkedTree Lf
  /-- An internal node with its two subtrees, the lengths of the branches to them and the mark
  of each branch, `true` for foreground. -/
  | node : ℝ → Bool → MarkedTree Lf → ℝ → Bool → MarkedTree Lf → MarkedTree Lf

namespace MarkedTree

variable {Lf S : Type*} [Fintype S] [DecidableEq S]

/-- **The tree with its marks forgotten.** The rooted binary tree with the same shape, leaf
labels and branch lengths, as a `Cslib.Bioinformatics.Phylogenetics.BranchLengthTree`.

Source: introduced here, to compare a branch-site model with the site models of S.
Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, on the same tree. -/
def unmark : MarkedTree Lf → BranchLengthTree Lf
  | leaf l => .leaf l
  | node a _ l b _ r => .node a (unmark l) b (unmark r)

/-- **The tree with its branch lengths erased.** The same leaf labels and foreground marks,
with every branch length `0`: what two fits of the same analysis share, since they estimate
the branch lengths but not the topology or the choice of foreground branches.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites" (the tree topology and the
foreground tags are given in the tree file, while the branch lengths are estimated). -/
def shape : MarkedTree Lf → MarkedTree Lf
  | leaf l => .leaf l
  | node _ fa l _ fb r => .node 0 fa (shape l) 0 fb (shape r)

/-- **The pruning tree of a branch-site model.** A branch of length `t` carries the transition
matrix `exp (t • Q)` of its own rate matrix: the foreground rate matrix `Qfg` on a foreground
branch and the background rate matrix `Qbg` on a background branch.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution" (branch-site
models let `ω`, and so the rate matrix, differ between foreground and background branches). -/
noncomputable def toTree (Qbg Qfg : Matrix S S ℝ) :
    MarkedTree Lf → FelsensteinPruning.Tree Lf S ℝ
  | leaf l => .leaf l
  | node a fa l b fb r =>
      .node (ctmcTransition (if fa then Qfg else Qbg) a) (toTree Qbg Qfg l)
        (ctmcTransition (if fb then Qfg else Qbg) b) (toTree Qbg Qfg r)

/-- **The likelihood of an alignment column under a branch-site model.** For the states `c l`
at the leaves, Felsenstein's site likelihood of the indicator leaf data on the pruning tree
`T.toTree Qbg Qfg`, with root distribution `π`.

Source: J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*,
J. Mol. Evol. 17 (1981), 368–376; S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide
on the Use of PAML to Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023)
msad041, section "Detection of Adaptive Molecular Evolution Under Models of Codon
Substitution". -/
noncomputable def columnLik (T : MarkedTree Lf) (Qbg Qfg : Matrix S S ℝ) (π : S → ℝ)
    (c : Lf → S) : ℝ :=
  likelihood (fun l => Pi.single (c l) 1) (T.toTree Qbg Qfg) π

end MarkedTree

/-- **Codon alignment data of a branch-site model.** The reference data of one analysis: a
rooted binary tree with branch lengths whose branches are marked foreground or background,
codon frequencies `freq` on the codon states `ι`, the codon word `nuc i` and the amino acid
`aa i` of each state, and the transition/transversion rate ratio `κ`. A fit varies the branch
lengths, `κ` and, when they are estimated, the frequencies, keeping the tree's shape, its
foreground marks and the genetic code (`nuisanceSpace`).

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites" (the foreground branches are
tagged in the tree file; branch lengths, codon frequencies and `κ` are the parameters every
model shares). -/
structure BranchSiteData (Lf ι A : Type*) where
  /-- The rooted binary tree with branch lengths and foreground marks. -/
  tree : MarkedTree Lf
  /-- The codon frequencies. -/
  freq : ι → ℝ
  /-- The codon word of each state. -/
  nuc : ι → Codon
  /-- The amino acid of each state. -/
  aa : ι → A
  /-- The transition/transversion rate ratio. -/
  κ : ℝ

namespace BranchSiteData

variable {Lf ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]

/-- **The codon model data with the foreground marks forgotten.** The same tree, frequencies,
genetic code and `κ`, with the branch marks erased, as the data of a site model.

Source: introduced here, to compare a branch-site model with the site models of S.
Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, on the same tree. -/
def toCodonModelData (D : BranchSiteData Lf ι A) : CodonModelData Lf ι A where
  tree := D.tree.unmark
  freq := D.freq
  nuc := D.nuc
  aa := D.aa
  κ := D.κ

/-- **Codon site likelihood under a background and a foreground ratio.** For the leaf codons
`x` of one site and a pair `ω = (ω_bg, ω_fg)`, the column likelihood on `D.tree` of the
Goldman–Yang rate matrix with ratio `ω_bg` on the background branches and `ω_fg` on the
foreground branches, with root distribution `D.freq`.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution" and Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites", Table 6 (each site class
has a background and a foreground `ω`). -/
noncomputable def siteLik (D : BranchSiteData Lf ι A) (ω : ℝ × ℝ) (x : Lf → ι) : ℝ :=
  D.tree.columnLik (gyRate D.freq D.nuc D.aa D.κ ω.1) (gyRate D.freq D.nuc D.aa D.κ ω.2)
    D.freq x

/-- **Admissible branch-site data.** Every branch has positive length, the codon frequencies are
nonnegative with sum `1`, and `κ ≥ 0`, that is, the erased data are admissible codon model
data.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", first paragraph
(Goldman–Yang codon models). -/
def IsAdmissible (D : BranchSiteData Lf ι A) : Prop :=
  D.toCodonModelData.IsAdmissible

end BranchSiteData

/-- **Branch-site model of ω heterogeneity.** A branch-site model has `dim` free parameters of
the `ω` distribution and `K` site classes; for each parameter vector `θ`, class `k` has
proportion `prop θ k`, ratio `omegaBg θ k` on the background branches and ratio `omegaFg θ k` on
the foreground branches.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites", Table 6 (site classes with
their proportions and their background and foreground `ω` values). -/
structure BranchSiteModel where
  /-- The number of free parameters of the `ω` distribution. -/
  dim : ℕ
  /-- The number of site classes. -/
  K : ℕ
  /-- The parameter set. -/
  space : Set (Fin dim → ℝ)
  /-- The class proportions. -/
  prop : (Fin dim → ℝ) → Fin K → ℝ
  /-- The class ratios `ω` on the background branches. -/
  omegaBg : (Fin dim → ℝ) → Fin K → ℝ
  /-- The class ratios `ω` on the foreground branches. -/
  omegaFg : (Fin dim → ℝ) → Fin K → ℝ

namespace BranchSiteModel

variable {Lf ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]

/-- **Site likelihood of a branch-site model.** For parameters `θ` and leaf codons `x`, the
mixture `f(x) = ∑ k, p_k f(x | ω_bg,k, ω_fg,k)` of the codon site likelihoods over the classes.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution" (the site
likelihood is the mixture over the site classes). -/
noncomputable def siteLik (M : BranchSiteModel) (D : BranchSiteData Lf ι A)
    (θ : Fin M.dim → ℝ) (x : Lf → ι) : ℝ :=
  mixtureLik (M.prop θ) D.siteLik (fun k => (M.omegaBg θ k, M.omegaFg θ k)) x

/-- **Log-likelihood of a branch-site model.** For parameters `θ` and an alignment of `n` sites
with leaf codons `x_h`, `ℓ(θ) = ∑ h, log f(x_h)` (Lean's `Real.log`, with `log 0 = 0`).

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites", Table 7 (the log-likelihood
values `ℓ`). -/
noncomputable def logLik (M : BranchSiteModel) (D : BranchSiteData Lf ι A)
    (θ : Fin M.dim → ℝ) {n : ℕ} (X : Fin n → Lf → ι) : ℝ :=
  mixtureLogLik (M.prop θ) D.siteLik (fun k => (M.omegaBg θ k, M.omegaFg θ k)) X

/-- **Admissible branch-site model.** For every parameter vector in the parameter set, the class
proportions are nonnegative with sum `1` and the background and foreground ratios are
nonnegative.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites", Table 6. -/
def IsAdmissible (M : BranchSiteModel) : Prop :=
  ∀ θ ∈ M.space, (∀ k, 0 ≤ M.prop θ k) ∧ ∑ k, M.prop θ k = 1 ∧
    (∀ k, 0 ≤ M.omegaBg θ k) ∧ ∀ k, 0 ≤ M.omegaFg θ k

/-- **Class of sites positively selected on the foreground branches.** The parameter vector `θ`
has a class `k` with positive proportion and foreground ratio `ω > 1`.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution" (positive
selection on the foreground branches is the presence of sites with `ω₂ > 1` there). -/
def HasForegroundSelection (M : BranchSiteModel) (θ : Fin M.dim → ℝ) : Prop :=
  ∃ k, 0 < M.prop θ k ∧ 1 < M.omegaFg θ k

end BranchSiteModel

variable {Lf ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]

/-- **Admissible nuisance parameters of a branch-site analysis.** The admissible data with the
tree's shape and foreground marks, the codon words and the amino acids of the reference data
`D`, and its codon frequencies when they are not estimated: the branch lengths and `κ` are free,
and so are the frequencies when `estimateFreq` is `true`.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites", Table 7 (the `28` and `29`
free parameters of the null model and of model A include the branch lengths and `κ`). -/
def nuisanceSpace (D : BranchSiteData Lf ι A) (estimateFreq : Bool) :
    Set (BranchSiteData Lf ι A) :=
  {D' | D'.IsAdmissible ∧ D'.tree.shape = D.tree.shape ∧ D'.nuc = D.nuc ∧ D'.aa = D.aa ∧
    (estimateFreq = false → D'.freq = D.freq)}

/-- **Joint fits of a branch-site model.** A parameter vector of the model together with
nuisance parameters, giving every observed site positive probability, so that the real
logarithm of its site likelihood is the statistical log-likelihood.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites" (each model is fitted by
maximum likelihood over its own parameters and the shared ones). -/
def jointSpace (M : BranchSiteModel) (D : BranchSiteData Lf ι A) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) : Set ((Fin M.dim → ℝ) × BranchSiteData Lf ι A) :=
  {p | p.1 ∈ M.space ∧ p.2 ∈ nuisanceSpace D estimateFreq ∧ ∀ h, 0 < M.siteLik p.2 p.1 (X h)}

/-- **Maximized log-likelihood of a branch-site model.** The supremum of `ℓ` over the joint
fits, Mathlib's real `sSup`, which is `0` for an empty or unbounded set of values: the
`ω`-distribution parameters, the branch lengths and `κ` are maximized over together, and the
codon frequencies too when they are estimated.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites", Table 7 (`ℓ₀` and `ℓ₁` of
the null and the alternative model, with their free parameters). -/
noncomputable def jointMaxLogLik (M : BranchSiteModel) (D : BranchSiteData Lf ι A)
    (estimateFreq : Bool) {n : ℕ} (X : Fin n → Lf → ι) : ℝ :=
  sSup ((fun p => M.logLik p.2 p.1 X) '' jointSpace M D estimateFreq X)

/-- **Branch-site model A.** Free parameters `(p₀, p₁, ω₀, ω₂)` with `p₀, p₁ ≥ 0`,
`0 < p₀ + p₁ ≤ 1`, `0 < ω₀ < 1` and `ω₂ ≥ 1`; four site classes `0`, `1`, `2a`, `2b` with
proportions `p₀`, `p₁`, `(1 - p₀ - p₁) p₀ / (p₀ + p₁)` and `(1 - p₀ - p₁) p₁ / (p₀ + p₁)`,
background ratios `ω₀`, `1`, `ω₀`, `1` and foreground ratios `ω₀`, `1`, `ω₂`, `ω₂`. The
proportions of the classes `2a` and `2b` divide by `p₀ + p₁`, which is why the parameter set
asks for `p₀ + p₁ > 0`.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites", Table 6 and its note (the
four site classes of the modified model A with `0 < ω₀ < 1`, `ω₁ = 1` and `ω₂ ≥ 1`). -/
abbrev modelA : BranchSiteModel where
  dim := 4
  K := 4
  space := {θ | 0 ≤ θ 0 ∧ 0 ≤ θ 1 ∧ 0 < θ 0 + θ 1 ∧ θ 0 + θ 1 ≤ 1 ∧ 0 < θ 2 ∧ θ 2 < 1 ∧ 1 ≤ θ 3}
  prop := fun θ =>
    ![θ 0, θ 1, (1 - θ 0 - θ 1) * θ 0 / (θ 0 + θ 1), (1 - θ 0 - θ 1) * θ 1 / (θ 0 + θ 1)]
  omegaBg := fun θ => ![θ 2, 1, θ 2, 1]
  omegaFg := fun θ => ![θ 2, 1, θ 3, θ 3]

/-- **The null model of the branch-site test.** Branch-site model A with the foreground ratio
of the classes `2a` and `2b` fixed at `ω₂ = 1`: free parameters `(p₀, p₁, ω₀)`, one less than
`modelA`, with the same four classes and proportions.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites" (the null model fixes
`ω₂ = 1`) and Table 7 (one free parameter less than model A). -/
abbrev modelANull : BranchSiteModel where
  dim := 3
  K := 4
  space := {θ | 0 ≤ θ 0 ∧ 0 ≤ θ 1 ∧ 0 < θ 0 + θ 1 ∧ θ 0 + θ 1 ≤ 1 ∧ 0 < θ 2 ∧ θ 2 < 1}
  prop := fun θ =>
    ![θ 0, θ 1, (1 - θ 0 - θ 1) * θ 0 / (θ 0 + θ 1), (1 - θ 0 - θ 1) * θ 1 / (θ 0 + θ 1)]
  omegaBg := fun θ => ![θ 2, 1, θ 2, 1]
  omegaFg := fun θ => ![θ 2, 1, 1, 1]

/-- **The null law of the branch-site test.** The 50:50 mixture of a point mass at `0` and the
chi-square law with one degree of freedom.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution" (a 50:50 mixture
of `0` and `χ²₁` is used as the null distribution of the branch-site test). -/
noncomputable def halfMixtureNull : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • chiSquareMeasure 1

/-- **The branch-site test of positive selection.** At level `a` the test rejects the null model
when `2Δℓ = 2(ℓ₁ - ℓ₀)`, with `ℓ₀` and `ℓ₁` the maximized log-likelihoods of `modelANull` and
`modelA` over their joint fits, exceeds the upper `a` critical value of `halfMixtureNull`,
which is the upper `2a` critical value of `χ²₁`.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution" (the test
compares model A with the null model `ω₂ = 1` against a 50:50 mixture of `0` and `χ²₁`) and
Protocol, "Branch-site Model With Heterogeneous ω Across Branches and Sites", Table 7. -/
def LRTRejects (D : BranchSiteData Lf ι A) (estimateFreq : Bool) {n : ℕ} (X : Fin n → Lf → ι)
    (a : ℝ) : Prop :=
  ChiSquareLRTRejects 1 (2 * a) (jointMaxLogLik modelANull D estimateFreq X)
    (jointMaxLogLik modelA D estimateFreq X)

/-- **Branch-site model A test of positive selection on foreground lineages.** The tree, with
its foreground branches fixed before the data are seen, the genetic code and the alignment `X`
are given, the reference data `D` are admissible, and the null model has a joint fit. Then:

* branch-site model A has the four site classes `0`, `1`, `2a`, `2b` with proportions `p₀`,
  `p₁`, `p₂ₐ = (1 - p₀ - p₁) p₀ / (p₀ + p₁)` and `p₂_b = (1 - p₀ - p₁) p₁ / (p₀ + p₁)`,
  background ratios `ω₀`, `1`, `ω₀`, `1` and foreground ratios `ω₀`, `1`, `ω₂`, `ω₂`, and both
  `modelA` and its null model are admissible: their four proportions are nonnegative with sum
  `1` and their ratios are nonnegative;
* the site likelihood of a branch-site model is the mixture of the codon site likelihoods over
  its classes, and with the same ratio on the background and the foreground branches the codon
  site likelihood is the site-model one on the tree with its marks forgotten;
* the reference data are nuisance parameters of their own analysis, and each model is fitted
  over its `ω`-distribution parameters, the branch lengths and `κ` together, and the codon
  frequencies too when they are estimated, over the fits that give every site positive
  probability, whose log-likelihoods are bounded above;
* the null model is `modelA` with `ω₂ = 1`, with one free parameter less: every null parameter
  vector `(p₀, p₁, ω₀)` extends to the parameter vector `(p₀, p₁, ω₀, 1)` of `modelA` with the
  same site likelihoods, so model A has a joint fit as well and `ℓ₀ ≤ ℓ₁` for the maximized
  log-likelihoods, that is `2Δℓ ≥ 0`;
* no parameter vector of the null model has a class of sites with foreground ratio `ω > 1`,
  while one of `modelA` has one exactly when `p₀ + p₁ < 1` and `ω₂ > 1`;
* `halfMixtureNull`, the 50:50 mixture of a point mass at `0` and `χ²₁`, is a probability
  measure whose upper `a` critical value, for `0 < a < 1/2`, is the upper `2a` critical value of
  `χ²₁`, which the test uses; its `5%` critical value is `2.705…`, which rounds to `2.71`, and
  the `χ²₁` critical value at `5%` is `3.841…`, which rounds to `3.84` and is larger, so the
  test that rejects beyond it rejects less often, with probability `2.5%` under that law.

The source does not prove that `2Δℓ` has this law, even asymptotically: it uses the mixture as
the null distribution, and this statement records that law and its critical values.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041,
doi:10.1093/molbev/msad041, section "Detection of Adaptive Molecular Evolution Under Models of
Codon Substitution" (the four site classes of the modified branch-site model A, the null model
`ω₂ = 1` and the 50:50 mixture of `0` and `χ²₁` as the null distribution), and Protocol,
"Branch-site Model With Heterogeneous ω Across Branches and Sites", Tables 6 and 7 with their
notes. -/
public theorem_wanted branchSiteModelA_likelihoodRatioTest
    (D : BranchSiteData Lf ι A) (hD : D.IsAdmissible) (estimateFreq : Bool) {n : ℕ}
    (X : Fin n → Lf → ι) (hfit : (jointSpace modelANull D estimateFreq X).Nonempty) :
    (∀ θ : Fin 4 → ℝ,
      modelA.prop θ =
          ![θ 0, θ 1, (1 - θ 0 - θ 1) * θ 0 / (θ 0 + θ 1),
            (1 - θ 0 - θ 1) * θ 1 / (θ 0 + θ 1)] ∧
        modelA.omegaBg θ = ![θ 2, 1, θ 2, 1] ∧ modelA.omegaFg θ = ![θ 2, 1, θ 3, θ 3]) ∧
    (modelA.IsAdmissible ∧ modelANull.IsAdmissible) ∧
    (modelA.space.Nonempty ∧ modelANull.space.Nonempty) ∧
    (D ∈ nuisanceSpace D estimateFreq) ∧
    (∀ (M : BranchSiteModel) (D' : BranchSiteData Lf ι A) (θ : Fin M.dim → ℝ) (x : Lf → ι),
      M.siteLik D' θ x = ∑ k, M.prop θ k * D'.siteLik (M.omegaBg θ k, M.omegaFg θ k) x) ∧
    (∀ (M : BranchSiteModel) (D' : BranchSiteData Lf ι A) (θ : Fin M.dim → ℝ),
      M.logLik D' θ X = ∑ h, Real.log (M.siteLik D' θ (X h))) ∧
    (∀ (D' : BranchSiteData Lf ι A) (ω : ℝ) (x : Lf → ι),
      D'.siteLik (ω, ω) x = D'.toCodonModelData.siteLik ω x) ∧
    (modelA.dim - modelANull.dim = 1) ∧
    (∀ (D' : BranchSiteData Lf ι A) (θ : Fin 3 → ℝ), θ ∈ modelANull.space →
      ![θ 0, θ 1, θ 2, 1] ∈ modelA.space ∧
        ∀ x : Lf → ι, modelA.siteLik D' ![θ 0, θ 1, θ 2, 1] x = modelANull.siteLik D' θ x) ∧
    (jointSpace modelA D estimateFreq X).Nonempty ∧
    (BddAbove ((fun p => modelANull.logLik p.2 p.1 X) ''
        jointSpace modelANull D estimateFreq X) ∧
      BddAbove ((fun p => modelA.logLik p.2 p.1 X) '' jointSpace modelA D estimateFreq X)) ∧
    (jointMaxLogLik modelANull D estimateFreq X ≤ jointMaxLogLik modelA D estimateFreq X) ∧
    (∀ θ : Fin 3 → ℝ, θ ∈ modelANull.space → ¬ modelANull.HasForegroundSelection θ) ∧
    (∀ θ : Fin 4 → ℝ, θ ∈ modelA.space →
      (modelA.HasForegroundSelection θ ↔ θ 0 + θ 1 < 1 ∧ 1 < θ 3)) ∧
    IsProbabilityMeasure halfMixtureNull ∧
    (∀ a ∈ Ioo (0 : ℝ) (1 / 2),
      halfMixtureNull (Ioi (chiSquareCriticalValue 1 (2 * a))) = ENNReal.ofReal a ∧
        (LRTRejects D estimateFreq X a ↔
          chiSquareCriticalValue 1 (2 * a) <
            2 * (jointMaxLogLik modelA D estimateFreq X -
              jointMaxLogLik modelANull D estimateFreq X))) ∧
    (2.705 < chiSquareCriticalValue 1 (1 / 10) ∧ chiSquareCriticalValue 1 (1 / 10) < 2.706) ∧
    (3.841 < chiSquareCriticalValue 1 (5 / 100) ∧
      chiSquareCriticalValue 1 (5 / 100) < 3.842) ∧
    (chiSquareCriticalValue 1 (1 / 10) < chiSquareCriticalValue 1 (5 / 100) ∧
      halfMixtureNull (Ioi (chiSquareCriticalValue 1 (5 / 100))) = ENNReal.ofReal (25 / 1000))

end

end WantedExt.Biology.BranchSiteModelAWanted
