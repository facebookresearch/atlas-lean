/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.BirthDeathTumourSFS
public import Domains.Biology.CancerGenomics.BirthDeathTumourTree
public import Mathlib.Probability.Moments.Variance

/-!
# Expected site frequency spectrum and mutational burden of a birth–death tumour

Stein and Werner's identities for the cell tree of
`Domains.Biology.CancerGenomics.BirthDeathTumourTree`: a tumour with `N₀ ≥ 1` cells at time `0`,
whose cells divide at rate `b ≥ 0` and die at rate `d ≥ 0` (`b + d > 0`), each daughter cell
receiving an independent `Poisson(m)` number of new mutations. At a fixed time `t ≥ 0`:

* the population size `Z(t)` has the law `p(N₀ → ·, t)` and mean `N(t) = N₀ e^{(b-d)t}`
  (`popSize_law`, `integral_popSize`);
* the spectrum `S_k^{(new)}` and burden `B^{(new)}` of new mutations are compound Poisson sums
  over the branches of width `k` and the living nodes of the tree, with the means and variances
  of Eqs. (5)–(6) and (15)–(16) (`sfsNewCount_compoundPoisson`, `burdenNewCount_compoundPoisson`);
* conditioned on survival to time `t`, their expectations and those of the spectrum and burden of
  mutations present at time `0` are the right-hand sides `sfsNew`, `sfsPre`, `burdenNew` and
  `burdenPre` of Theorems 1 and 2 (`integral_sfsNewCount`, `integral_sfsPreCount`,
  `integral_burdenNewCount`, `integral_burdenPreCount`);
* hence the closed forms of Eq. (19) at detection from one cell and of Eq. (21) for balanced
  rates (`integral_burdenNewCount_one_of_ne`, `integral_burdenNewCount_balanced`), and, for the
  pure-birth process observed at size `N`, a Poisson burden of mean `2 m (N - 1)`
  (`burdenNewCount_pureBirth_hasLaw`).

The transition probabilities and the expected size given survival are those of
`MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition`, and the right-hand sides
those of `Domains.Biology.CancerGenomics.BirthDeathTumourSFS`, where Theorem 2 is shown to be the
sum of Theorem 1 over `k ≥ 1` and the integrals of Eqs. (19) and (21) are evaluated; the moments
of a compound Poisson sum are those of `MathlibExt.Probability.CompoundPoisson`.

## References

* A. Stein and B. Werner, *On the patterns of genetic intra-tumor heterogeneity before and after
  treatment*, Genetics 230 (2025), iyaf101, <https://doi.org/10.1093/genetics/iyaf101>,
  PMCID PMC12341898: Eqs. (1), (2), (4)–(8), (14)–(19), (21), Theorems 1 and 2, and "The total
  mutational burden at detection" (pure-birth process at fixed size). Theorems 1 and 2 are
  proved in its Supplementary Sections D and H.
* D. G. Kendall, *On the generalized "birth-and-death" process*, Ann. Math. Statist. 19 (1948),
  1–15.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.CancerGenomics.BirthDeathTumourSFSWanted

open MathlibExt.Probability.LinearBirthDeath
open Domains.Biology.CancerGenomics.BirthDeathTumourSFS
open Domains.Biology.CancerGenomics.BirthDeathTumourTree

/-- **The law of the population size (Eq. (1)).** For a tumour with `N₀` cells at time `0` whose
cells divide at rate `b ≥ 0` and die at rate `d ≥ 0` (`b + d > 0`), and for `t ≥ 0`, the number
`Z(t)` of cells alive at time `t` has the law `P(Z(t) = y) = p(N₀ → y, t)` (`transitionProb`, the
`N₀`-fold convolution of Kendall's law), and the tumour survives to time `t` with probability
`1 - p(N₀ → 0, t) = 1 - α(t)^{N₀}`. The mutation rate `m` plays no role.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theoretical framework
and Eq. (1); D. G. Kendall (1948). -/
public theorem_wanted popSize_law (m : ℝ≥0) {b d t : ℝ} (N₀ : ℕ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hbd : 0 < b + d) (ht : 0 ≤ t) :
    (∀ y : ℕ, (noiseLaw m).real {ω | popSize N₀ b d t ω = y} = transitionProb b d t N₀ y) ∧
      (noiseLaw m).real (Survives N₀ b d t) = 1 - transitionProb b d t N₀ 0

/-- **The expected population size.** Under the hypotheses of `popSize_law`, the population size
`Z(t)` is integrable with mean `E[Z(t)] = N(t) = N₀ e^{(b-d)t}` (`expectedSize`).

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, after Eq. (2)
(`N(t) = a e^{(b-d)t}`); D. G. Kendall (1948). -/
public theorem_wanted integral_popSize (m : ℝ≥0) {b d t : ℝ} (N₀ : ℕ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hbd : 0 < b + d) (ht : 0 ≤ t) :
    Integrable (fun ω ↦ (popSize N₀ b d t ω : ℝ)) (noiseLaw m) ∧
      ∫ ω, (popSize N₀ b d t ω : ℝ) ∂(noiseLaw m) = expectedSize N₀ b d t

/-- **The site frequency spectrum is a compound Poisson sum (Eqs. (4)–(6)).** For a tumour with
`N₀ ≥ 1` cells at time `0`, rates `b ≥ 0`, `d ≥ 0` with `b + d > 0`, `Poisson(m)` new mutations on
each daughter cell, `t ≥ 0` and `k ≥ 1`: conditioned on survival to time `t`, the number `W_k` of
branches of width `k` (`branchCount`) and the number `S_k^{(new)} = ∑_{j=1}^{W_k} μ_{k,j}` of new
mutations carried by exactly `k` cells (`sfsNewCount`) are square integrable, with
`E[S_k^{(new)}] = m E[W_k]` and `Var[S_k^{(new)}] = m E[W_k] + m² Var[W_k]`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eqs. (4)–(6). -/
public theorem_wanted sfsNewCount_compoundPoisson (m : ℝ≥0) {b d t : ℝ} {N₀ k : ℕ} (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hbd : 0 < b + d) (ht : 0 ≤ t) (hN₀ : 1 ≤ N₀) (hk : 1 ≤ k) :
    MemLp (fun ω ↦ (branchCount N₀ b d t k ω : ℝ)) 2 (survivalLaw m N₀ b d t) ∧
      MemLp (fun ω ↦ (sfsNewCount N₀ b d t k ω : ℝ)) 2 (survivalLaw m N₀ b d t) ∧
      ∫ ω, (sfsNewCount N₀ b d t k ω : ℝ) ∂(survivalLaw m N₀ b d t) =
        m * ∫ ω, (branchCount N₀ b d t k ω : ℝ) ∂(survivalLaw m N₀ b d t) ∧
      Var[fun ω ↦ (sfsNewCount N₀ b d t k ω : ℝ); survivalLaw m N₀ b d t] =
        m * ∫ ω, (branchCount N₀ b d t k ω : ℝ) ∂(survivalLaw m N₀ b d t) +
          (m : ℝ) ^ 2 * Var[fun ω ↦ (branchCount N₀ b d t k ω : ℝ); survivalLaw m N₀ b d t]

/-- **The total mutational burden is a compound Poisson sum (Eqs. (14)–(16)).** Under the
hypotheses of `sfsNewCount_compoundPoisson` (without `k`): conditioned on survival to time `t`,
the number `R` of nodes of the cell tree with a living descendant at time `t` (`nodeCount`) and
the burden `B^{(new)} = ∑_{i=1}^{R} μ_i` of new mutations still present at time `t`
(`burdenNewCount`) are square integrable, with `E[B^{(new)}] = m E[R]` and
`Var[B^{(new)}] = m E[R] + m² Var[R]`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eqs. (14)–(16). -/
public theorem_wanted burdenNewCount_compoundPoisson (m : ℝ≥0) {b d t : ℝ} {N₀ : ℕ} (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hbd : 0 < b + d) (ht : 0 ≤ t) (hN₀ : 1 ≤ N₀) :
    MemLp (fun ω ↦ (nodeCount N₀ b d t ω : ℝ)) 2 (survivalLaw m N₀ b d t) ∧
      MemLp (fun ω ↦ (burdenNewCount N₀ b d t ω : ℝ)) 2 (survivalLaw m N₀ b d t) ∧
      ∫ ω, (burdenNewCount N₀ b d t ω : ℝ) ∂(survivalLaw m N₀ b d t) =
        m * ∫ ω, (nodeCount N₀ b d t ω : ℝ) ∂(survivalLaw m N₀ b d t) ∧
      Var[fun ω ↦ (burdenNewCount N₀ b d t ω : ℝ); survivalLaw m N₀ b d t] =
        m * ∫ ω, (nodeCount N₀ b d t ω : ℝ) ∂(survivalLaw m N₀ b d t) +
          (m : ℝ) ^ 2 * Var[fun ω ↦ (nodeCount N₀ b d t ω : ℝ); survivalLaw m N₀ b d t]

/-- **Theorem 1 for newly arising mutations (Eq. (7)).** For a tumour with `N₀ ≥ 1` cells at time
`0`, rates `b ≥ 0`, `d ≥ 0` with `b + d > 0`, `Poisson(m)` new mutations on each daughter cell,
`t ≥ 0` and `k ≥ 1`: conditioned on survival to time `t`, the number `S_k^{(new)}` of mutations
arising during `[0, t]` that are carried by exactly `k` cells at time `t` is integrable, with
`E[S_k^{(new)}] = (1 - p(N₀ → 0, t))⁻¹ ∫_0^t 2 m b N(t') p(1 → k, t - t') dt'` (`sfsNew`),
`N(t') = N₀ e^{(b-d)t'}`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 1, Eq. (7). -/
public theorem_wanted integral_sfsNewCount (m : ℝ≥0) {b d t : ℝ} {N₀ k : ℕ} (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hbd : 0 < b + d) (ht : 0 ≤ t) (hN₀ : 1 ≤ N₀) (hk : 1 ≤ k) :
    Integrable (fun ω ↦ (sfsNewCount N₀ b d t k ω : ℝ)) (survivalLaw m N₀ b d t) ∧
      ∫ ω, (sfsNewCount N₀ b d t k ω : ℝ) ∂(survivalLaw m N₀ b d t) = sfsNew m b d N₀ t k

/-- **Theorem 1 for preexisting mutations (Eq. (8)).** Under the hypotheses of
`integral_sfsNewCount`, let a fixed finite family of mutations be present at time `0`, mutation
`j` being carried exactly by the founders `carriers j`, so that `S_{k'}^{(init)}` of them are
carried by exactly `k'` founders (`initialSFS`). Conditioned on survival to time `t`, the number
`S_k^{(pre)}` of these mutations carried by exactly `k` cells at time `t` has
`E[S_k^{(pre)}] = (1 - p(N₀ → 0, t))⁻¹ ∑_{k'=1}^{N₀} S_{k'}^{(init)} p(k' → k, t)` (`sfsPre`).

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 1, Eq. (8). -/
public theorem_wanted integral_sfsPreCount (m : ℝ≥0) {b d t : ℝ} {N₀ k : ℕ} (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hbd : 0 < b + d) (ht : 0 ≤ t) (hN₀ : 1 ≤ N₀) (hk : 1 ≤ k) {ι : Type*}
    [Fintype ι] (carriers : ι → Finset (Fin N₀)) :
    Integrable (fun ω ↦ (sfsPreCount b d t carriers k ω : ℝ)) (survivalLaw m N₀ b d t) ∧
      ∫ ω, (sfsPreCount b d t carriers k ω : ℝ) ∂(survivalLaw m N₀ b d t) =
        sfsPre b d N₀ t (fun k' ↦ initialSFS carriers k') k

/-- **Theorem 2 for newly arising mutations (Eq. (17)).** Under the hypotheses of
`integral_sfsNewCount` (without `k`): conditioned on survival to time `t`, the burden
`B^{(new)}` of mutations arising during `[0, t]` and still carried by some cell at time `t` is
integrable, with `E[B^{(new)}] = (1 - p(N₀ → 0, t))⁻¹ ∫_0^t 2 m b N(t') (1 - p(1 → 0, t - t')) dt'`
(`burdenNew`).

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 2, Eq. (17). -/
public theorem_wanted integral_burdenNewCount (m : ℝ≥0) {b d t : ℝ} {N₀ : ℕ} (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hbd : 0 < b + d) (ht : 0 ≤ t) (hN₀ : 1 ≤ N₀) :
    Integrable (fun ω ↦ (burdenNewCount N₀ b d t ω : ℝ)) (survivalLaw m N₀ b d t) ∧
      ∫ ω, (burdenNewCount N₀ b d t ω : ℝ) ∂(survivalLaw m N₀ b d t) = burdenNew m b d N₀ t

/-- **Theorem 2 for preexisting mutations (Eq. (18)).** Under the hypotheses of
`integral_sfsPreCount` (without `k`): conditioned on survival to time `t`, the number `B^{(pre)}`
of the mutations present at time `0` that are still carried by some cell at time `t` has
`E[B^{(pre)}] = (1 - p(N₀ → 0, t))⁻¹ ∑_{k'=1}^{N₀} S_{k'}^{(init)} (1 - p(k' → 0, t))`
(`burdenPre`).

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 2, Eq. (18). -/
public theorem_wanted integral_burdenPreCount (m : ℝ≥0) {b d t : ℝ} {N₀ : ℕ} (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hbd : 0 < b + d) (ht : 0 ≤ t) (hN₀ : 1 ≤ N₀) {ι : Type*} [Fintype ι]
    (carriers : ι → Finset (Fin N₀)) :
    Integrable (fun ω ↦ (burdenPreCount b d t carriers ω : ℝ)) (survivalLaw m N₀ b d t) ∧
      ∫ ω, (burdenPreCount b d t carriers ω : ℝ) ∂(survivalLaw m N₀ b d t) =
        burdenPre b d N₀ t fun k' ↦ initialSFS carriers k'

/-- **The burden of new mutations at detection (Eq. (19)).** For a tumour grown from one cell
with rates `0 ≤ b`, `0 < d`, `b ≠ d`, `Poisson(m)` new mutations on each daughter cell, and
`t ≥ 0`, let `N_d = Ñ(t) = e^{(b-d)t} / (1 - α(t))` be the expected size given survival
(`conditionedSize`) and `α(t) = p(1 → 0, t)` the extinction probability. Conditioned on survival
to time `t`, `E[B^{(new)}] = 2 m N_d (b / d) ln(b / (b - d) - N_d⁻¹ / (1 - α(t)) · d / (b - d))`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (19). -/
public theorem_wanted integral_burdenNewCount_one_of_ne (m : ℝ≥0) {b d t : ℝ} (hb : 0 ≤ b)
    (hd : 0 < d) (hbd : b ≠ d) (ht : 0 ≤ t) :
    ∫ ω, (burdenNewCount 1 b d t ω : ℝ) ∂(survivalLaw m 1 b d t) =
      2 * m * conditionedSize b d t 1 * (b / d) *
        Real.log (b / (b - d) - (conditionedSize b d t 1)⁻¹ /
          (1 - extinctionProb b d t) * (d / (b - d)))

/-- **The burden of new mutations under balanced rates (Eq. (21)).** For a tumour with `N₀ ≥ 1`
cells at time `0` whose cells divide and die at the same rate `b = d > 0` (a treated tumour of
constant unconditioned expected size `N₀`), `Poisson(m)` new mutations on each daughter cell, and
`t ≥ 0`: conditioned on survival to time `t`, `E[B^{(new)}] = 2 m N_f ln(1 + b t)`, where
`N_f = Ñ(t) = N₀ / (1 - (b t / (1 + b t))^{N₀})` is the expected size at time `t` given survival
(`conditionedSize`), as the source defines `N_f`. So for many initial cells conditioning on
survival is negligible, and `N_f` may be replaced by `N₀` (`tendsto_burdenNew_balanced_div`).

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Eq. (21), with
`N_f = Ñ(t_f)` as defined after Eq. (12). -/
public theorem_wanted integral_burdenNewCount_balanced (m : ℝ≥0) {b t : ℝ} {N₀ : ℕ} (hb : 0 < b)
    (ht : 0 ≤ t) (hN₀ : 1 ≤ N₀) :
    ∫ ω, (burdenNewCount N₀ b b t ω : ℝ) ∂(survivalLaw m N₀ b b t) =
      2 * m * conditionedSize b b t N₀ * Real.log (1 + b * t)

/-- **The burden of a pure-birth tumour observed at a fixed size.** For a tumour grown from one
cell by divisions at rate `b > 0` without death (`d = 0`), with `Poisson(m)` new mutations on each
daughter cell, `t ≥ 0` and `N ≥ 1` such that the size `Z(t) = N` has positive probability:
conditioned on `Z(t) = N`, the burden `B^{(new)}` has the Poisson law of mean `2 m (N - 1)`, as
the `N - 1` divisions that produced the `N` cells gave `2 (N - 1)` daughter cells, each carrying
an independent `Poisson(m)` number of mutations still present at time `t`.

Source: A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, "The total mutational
burden at detection". -/
public theorem_wanted burdenNewCount_pureBirth_hasLaw (m : ℝ≥0) {b t : ℝ} {N : ℕ} (hb : 0 < b)
    (ht : 0 ≤ t) (hN : 1 ≤ N) (hpos : noiseLaw m {ω | popSize 1 b 0 t ω = N} ≠ 0) :
    HasLaw (burdenNewCount 1 b 0 t) (poissonMeasure ((2 * (N - 1) : ℕ) * m))
      ((noiseLaw m)[|{ω | popSize 1 b 0 t ω = N}])

end WantedExt.Biology.CancerGenomics.BirthDeathTumourSFSWanted
