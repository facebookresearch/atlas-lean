/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import Domains.Biology.StatisticalGenetics.LanderGreenTransitionKroneckerStochastic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import MathlibExt.Analysis.SpecialFunctions.Integrals.ExpNegMulAbsSub
import MathlibExt.Probability.Moments.CovarianceIntegral

/-!
# Variance of genome-wide IBD sharing between full siblings

Two full siblings with non-inbred parents share, at each position of each autosome, `0`, `1` or
`2` alleles identical by descent (IBD). At a locus, the paternal (maternal) IBD indicator
`δ^(p)` (`δ^(m)`) is `1` if the sibs received the same paternal (maternal) allele, the
proportion of alleles shared IBD is `π = (δ^(p) + δ^(m)) / 2`, and the sibs are IBD2 there when
`δ^(p) * δ^(m) = 1`. Visscher et al. (2006) compute the variance of the proportion of the genome
that full sibs share IBD under Haldane's model of crossing over, in which loci at map distance
`d` Morgans recombine with probability `haldane d = (1 - exp (-2 * d)) / 2`.

## The model

`FullSibHaldaneModel μ l` is a jointly measurable process of inheritance vectors of the four
meioses (Lander and Green 1987) along autosomes `k` of map lengths `l k`, with the two-locus laws
of Haldane's model: at two positions `x`, `y` of one autosome the inheritance vector at `x` is
uniform and each meiosis independently changes its grandparental origin between the two loci
with probability `haldane |x - y|`; positions on different autosomes have independent uniform
inheritance vectors. Only these two-locus laws are assumed, and every covariance below is
derived from them: given that the sibs share their paternal allele at `x`, they share it at `y`
exactly when both paternal meioses recombine between the two loci or neither does, which has
probability `(1 - r) ^ 2 + r ^ 2` with `r = haldane |x - y|`. `haldaneSibModel`, in
`Domains.Biology.StatisticalGenetics.FullSibIBDHaldaneProcess`, builds such a process from
Poisson processes of crossovers, so these assumptions are satisfiable.

## Main definitions

* `FullSibHaldaneModel`: the inheritance process with Haldane's two-locus laws.
* `FullSibHaldaneModel.ibdPat`, `FullSibHaldaneModel.ibdMat`: the indicators `δ^(p)`, `δ^(m)`.
* `FullSibHaldaneModel.ibdProportion`, `FullSibHaldaneModel.ibd2`: `π` and the IBD2 indicator.
* `FullSibHaldaneModel.chromosomeIBD`, `FullSibHaldaneModel.chromosomeIBD2`: the averages
  `(∫ x in 0..l k, π x) / l k` and `(∫ x in 0..l k, δ^(p) x * δ^(m) x) / l k` along autosome
  `k` (`0` when `l k = 0`).
* `FullSibHaldaneModel.genomeIBD`, `FullSibHaldaneModel.genomeIBD2`: the length-weighted genome
  averages `(∑ k, l k * π_k) / L` with `L = ∑ k, l k` (`0` when `L = 0`).

## Main results

`FullSibHaldaneModel.variance_ibd_sharing` states the whole result. Under a probability measure,
for a finite nonempty family of autosomes with lengths `l k > 0`, total length `L = ∑ k, l k` and
`n` autosomes, and positions `x`, `y` in `[0, l k]` with `r = haldane |x - y|`:

* `E[π] = 1 / 2` and `Var[π] = 1 / 8` at one locus, so the standard deviation of `π` there is
  within `0.0005` of `0.354`;
* `Cov(δ^(p)_x, δ^(p)_y) = Cov(δ^(m)_x, δ^(m)_y) = 1 / 4 * (1 - 2 * r) ^ 2
  = 1 / 4 * exp (-(4 * |x - y|))`;
* the chromosome-wide IBD proportion of autosome `k` has variance
  `1 / (16 * l k) - (1 - exp (-(4 * l k))) / (64 * l k ^ 2)
  = 1 / (16 * l k) - haldane (2 * l k) / (32 * l k ^ 2)`;
* the genome-wide IBD proportion `π_g` has variance
  `(∑ k, l k ^ 2 * Var[π_k]) / L ^ 2
  = 1 / (16 * L) - n / (64 * L ^ 2) + (∑ k, exp (-(4 * l k))) / (64 * L ^ 2)`, which lies in
  `(1 / (16 * L) - n / (64 * L ^ 2), 1 / (16 * L)]`;
* the IBD2 indicator has mean `1 / 4` and variance `3 / 16`, IBD2 at `y` given IBD2 at `x` has
  conditional probability `((1 - r) ^ 2 + r ^ 2) ^ 2`, and the IBD2 indicators at `x` and `y`
  have covariance `1 / 16 * (2 * exp (-(4 * |x - y|)) + exp (-(8 * |x - y|)))`;
* the chromosome-wide IBD2 proportion of autosome `k` has variance
  `1 / (16 * l k ^ 2) * (5 / 4 * l k - 1 / 2 * haldane (2 * l k) - 1 / 16 * haldane (4 * l k))`,
  and the genome-wide one has variance
  `5 / (64 * L) - 9 * n / (512 * L ^ 2) +
  (∑ k, (8 * exp (-(4 * l k)) + exp (-(8 * l k)))) / (512 * L ^ 2)`;
* the genome-wide IBD and IBD2 proportions have covariance `Var[π_g]`, so their correlation is
  the ratio of their standard deviations;
* for `n = 22` and `L = 35`, bounds that give the genome-wide numerical values Visscher et al.
  report: the standard deviation `0.039`, a ratio of the IBD2 to the IBD variance between `1.27`
  and `1.28` (an IBD2 variance larger by about 27 %, which Visscher et al. report as about 30 %
  after rounding the coefficients of `1 / L ^ 2`), and the correlation `0.89`; the ratio
  `√((1 / 16) / (5 / 64))` of the first-order standard deviations `√(1 / (16 * L))` and
  `√(5 / (64 * L))`, the same for every `L`, is also within `0.005` of `0.89`.

Visscher et al. approximate the genome-wide variances in two steps: they replace each
`haldane (2 * l k)` and `haldane (4 * l k)` by its limit `1 / 2`, which for `n = 22` gives
`1 / (16 * L) - 22 / (64 * L ^ 2)` and `5 / (64 * L) - 99 / (256 * L ^ 2)`, and they round both
coefficients `22 / 64 = 11 / 32` and `99 / 256` of `1 / L ^ 2` to `1 / 3`, which gives
`1 / (16 * L) - 1 / (3 * L ^ 2)` and `5 / (64 * L) - 1 / (3 * L ^ 2)`. The theorem keeps the
exact remainders of the first step. Its genome-wide numerical clauses are about the expressions
of the first step for `n = 22` and `L = 35`, `V₁ = 1 / (16 * 35) - 22 / (64 * 35 ^ 2)` and
`V₂ = 5 / (64 * 35) - 99 / (256 * 35 ^ 2)`: `√V₁` is within `0.0005` of `0.039`, `V₂ / V₁` lies
between `1.27` and `1.28`, and `√(V₁ / V₂) = √(472 / 601)` is within `0.005` of `0.89`. Its other
two numerical clauses are about exact values: `√((1 / 16) / (5 / 64))`, the ratio of the
first-order standard deviations that Visscher et al. use for the correlation, is also within
`0.005` of `0.89`, and the standard deviation `√(1 / 8)` of `π` at one locus is within `0.0005`
of `0.354`.

## References

* P. M. Visscher, S. E. Medland, M. A. R. Ferreira, K. I. Morley, G. Zhu, B. K. Cornes,
  G. W. Montgomery, N. G. Martin, *Assumption-free estimation of heritability from genome-wide
  identity-by-descent sharing between full siblings*, PLoS Genet. 2 (2006), e41,
  doi:10.1371/journal.pgen.0020041, Materials and Methods, "Variance of genome-wide IBD
  sharing".
* J. B. S. Haldane, *The combination of linkage values, and the calculation of distances
  between the loci of linked factors*, J. Genet. 8 (1919), 299–309.
* E. S. Lander and P. Green, *Construction of multilocus genetic linkage maps in humans*,
  Proc. Natl. Acad. Sci. USA 84 (1987), 2363–2367.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open MathlibExt.Biology.PopulationGenetics.Linkage (haldane)
open WantedExt.Biology.StatisticalGenetics.LanderGreenWanted (InheritanceVector transition
  uniformPrior transition_kronecker_stochastic)

namespace Domains.Biology.StatisticalGenetics.FullSibIBD

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Full-sib inheritance under Haldane's model** (Haldane 1919; Lander and Green 1987). Two
full siblings have non-inbred parents, and `l k` is the map length, in Morgans, of autosome `k`.
`vec k x ω` is the inheritance vector of the four meioses at position `x` of autosome `k`: its
entries `0` and `1` record which grandparental allele the father transmits to the first and to
the second sib, its entries `2` and `3` the same for the mother. The fields ask for joint
measurability in `(x, ω)` and for the two-locus laws of Haldane's model of crossing over at
positions `x ∈ [0, l k]` (no condition is imposed elsewhere, nor when `l k < 0`):

* at positions `x`, `y` of one autosome, the pair of inheritance vectors has the Lander–Green
  law `uniformPrior 4 * transition (haldane |x - y|) v w`: the vector at `x` is uniform, and
  each meiosis independently changes its grandparental origin between the two loci with
  probability `haldane |x - y| = (1 - exp (-2 * |x - y|)) / 2` (no interference);
* at positions of two different autosomes, the inheritance vectors are independent and uniform:
  `uniformPrior 4 * uniformPrior 4`.

These are the two-locus laws of the model in which crossovers form independent Poisson processes
of rate `1` per Morgan along each autosome in each meiosis; `haldaneSibModel` builds a process
with these laws from such Poisson processes. -/
structure FullSibHaldaneModel (μ : Measure Ω) (l : ι → ℝ) where
  /-- The inheritance vector of the four meioses at position `x` of autosome `k`. -/
  vec : ι → ℝ → Ω → InheritanceVector 4
  /-- The inheritance process is jointly measurable in the position and the outcome. -/
  measurable_vec : ∀ k, Measurable fun p : ℝ × Ω => vec k p.1 p.2
  /-- Two loci of one autosome: the Lander–Green law with Haldane's recombination fraction. -/
  measureReal_vec_eq_vec_eq : ∀ k, ∀ x ∈ Icc 0 (l k), ∀ y ∈ Icc 0 (l k), ∀ v w,
    μ.real {ω | vec k x ω = v ∧ vec k y ω = w} =
      uniformPrior 4 * transition (haldane |x - y|) v w
  /-- Loci of two different autosomes: independent uniform inheritance vectors. -/
  measureReal_vec_eq_vec_eq_of_ne : ∀ k k', k ≠ k' → ∀ x ∈ Icc 0 (l k), ∀ y ∈ Icc 0 (l k'),
    ∀ v w, μ.real {ω | vec k x ω = v ∧ vec k' y ω = w} = uniformPrior 4 * uniformPrior 4

namespace FullSibHaldaneModel

variable {μ : Measure Ω} {l : ι → ℝ} (M : FullSibHaldaneModel μ l)

/-- **Paternal IBD indicator** `δ^(p)` at position `x` of autosome `k`: `1` if the two sibs
received the same paternal allele, that is if the two paternal meioses transmit the same
grandparental allele (`M.vec k x ω 0 = M.vec k x ω 1`), and `0` otherwise. As the father is
not inbred, this is identity by descent of the paternal alleles. -/
noncomputable def ibdPat (k : ι) (x : ℝ) (ω : Ω) : ℝ :=
  if M.vec k x ω 0 = M.vec k x ω 1 then 1 else 0

/-- **Maternal IBD indicator** `δ^(m)` at position `x` of autosome `k`: `1` if the two sibs
received the same maternal allele, that is if the two maternal meioses transmit the same
grandparental allele (`M.vec k x ω 2 = M.vec k x ω 3`), and `0` otherwise. -/
noncomputable def ibdMat (k : ι) (x : ℝ) (ω : Ω) : ℝ :=
  if M.vec k x ω 2 = M.vec k x ω 3 then 1 else 0

/-- **Proportion of alleles shared IBD** `π = (δ^(p) + δ^(m)) / 2` at position `x` of
autosome `k`. -/
noncomputable def ibdProportion (k : ι) (x : ℝ) (ω : Ω) : ℝ :=
  (M.ibdPat k x ω + M.ibdMat k x ω) / 2

/-- **IBD2 indicator** `δ^(p) * δ^(m)` at position `x` of autosome `k`: `1` if the sibs share
both alleles identical by descent there, and `0` otherwise. -/
noncomputable def ibd2 (k : ι) (x : ℝ) (ω : Ω) : ℝ :=
  M.ibdPat k x ω * M.ibdMat k x ω

/-- **Chromosome-wide IBD proportion** of autosome `k`, the average
`(∫ x in 0..l k, π x) / l k` of the proportion of alleles shared IBD along the autosome. When
`l k = 0` it is `0`, by Lean's convention `a / 0 = 0`. -/
noncomputable def chromosomeIBD (k : ι) (ω : Ω) : ℝ :=
  (∫ x in (0 : ℝ)..l k, M.ibdProportion k x ω) / l k

/-- **Chromosome-wide IBD2 proportion** of autosome `k`, the average
`(∫ x in 0..l k, M.ibd2 k x) / l k` of the IBD2 indicator along the autosome. When `l k = 0`
it is `0`, by Lean's convention `a / 0 = 0`. -/
noncomputable def chromosomeIBD2 (k : ι) (ω : Ω) : ℝ :=
  (∫ x in (0 : ℝ)..l k, M.ibd2 k x ω) / l k

/-- **Genome-wide IBD proportion** `π_g = (∑ k, l k * π_k) / L`, where `π_k` is the
chromosome-wide IBD proportion of autosome `k` and `L = ∑ k, l k` is the total map length. When
`L = 0` it is `0`, by Lean's convention `a / 0 = 0`. -/
noncomputable def genomeIBD [Fintype ι] (ω : Ω) : ℝ :=
  (∑ k, l k * M.chromosomeIBD k ω) / ∑ k, l k

/-- **Genome-wide IBD2 proportion** `(∑ k, l k * M.chromosomeIBD2 k) / L`, the length-weighted
average of the chromosome-wide IBD2 proportions, with `L = ∑ k, l k`. When `L = 0` it is `0`,
by Lean's convention `a / 0 = 0`. -/
noncomputable def genomeIBD2 [Fintype ι] (ω : Ω) : ℝ :=
  (∑ k, l k * M.chromosomeIBD2 k ω) / ∑ k, l k

/-! ### Functions of one inheritance vector -/

private noncomputable def patV (v : InheritanceVector 4) : ℝ := if v 0 = v 1 then 1 else 0

private noncomputable def matV (v : InheritanceVector 4) : ℝ := if v 2 = v 3 then 1 else 0

private noncomputable def piV (v : InheritanceVector 4) : ℝ := (patV v + matV v) / 2

private noncomputable def k2V (v : InheritanceVector 4) : ℝ := patV v * matV v

private lemma ibd2_eq (k : ι) (x : ℝ) (ω : Ω) : M.ibd2 k x ω = k2V (M.vec k x ω) := rfl

private lemma abs_le_sum_abs (f : InheritanceVector 4 → ℝ) (v : InheritanceVector 4) :
    |f v| ≤ ∑ w, |f w| :=
  Finset.single_le_sum (fun w _ => abs_nonneg (f w)) (Finset.mem_univ v)

/-! ### The two-locus law as a finite sum -/

-- The expectation of `g (V x) (V y)` under the Lander–Green two-locus law with recombination
-- fraction `θ`.
private noncomputable def pairExp (θ : ℝ)
    (g : InheritanceVector 4 → InheritanceVector 4 → ℝ) : ℝ :=
  ∑ v, ∑ w, uniformPrior 4 * transition θ v w * g v w

private def iv4Equiv : Bool × Bool × Bool × Bool ≃ InheritanceVector 4 where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun v := (v 0, v 1, v 2, v 3)
  left_inv _ := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

private lemma sum_iv4 (f : InheritanceVector 4 → ℝ) :
    ∑ v, f v = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, f ![a, b, c, d] := by
  rw [← iv4Equiv.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

private lemma pairExp_eq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2)
    (g : InheritanceVector 4 → InheritanceVector 4 → ℝ) :
    pairExp θ g =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ a' : Bool, ∑ b' : Bool, ∑ c' : Bool,
        ∑ d' : Bool, 1 / 16 * ((if a = a' then 1 - θ else θ) * (if b = b' then 1 - θ else θ) *
          (if c = c' then 1 - θ else θ) * (if d = d' then 1 - θ else θ)) *
          g ![a, b, c, d] ![a', b', c', d'] := by
  have hk := (transition_kronecker_stochastic 4 θ h0 h1).1
  have hu : uniformPrior 4 = 1 / 16 := by norm_num [uniformPrior]
  rw [pairExp, sum_iv4]
  refine Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b =>
    Fintype.sum_congr _ _ fun c => Fintype.sum_congr _ _ fun d => ?_
  rw [sum_iv4]
  refine Fintype.sum_congr _ _ fun a' => Fintype.sum_congr _ _ fun b' =>
    Fintype.sum_congr _ _ fun c' => Fintype.sum_congr _ _ fun d' => ?_
  rw [hk, Fin.prod_univ_four, hu]
  rfl

private lemma transition_half (v w : InheritanceVector 4) :
    transition (1 / 2) v w = uniformPrior 4 := by
  rw [(transition_kronecker_stochastic 4 (1 / 2) (by norm_num) le_rfl).1, Fin.prod_univ_four]
  norm_num [uniformPrior]

section BruteForce

variable {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2)
include h0 h1

private lemma pairExp_piV : pairExp θ (fun v _ => piV v) = 1 / 2 := by
  rw [pairExp_eq h0 h1]
  simp [piV, patV, matV]
  ring

private lemma pairExp_patV : pairExp θ (fun v _ => patV v) = 1 / 2 := by
  rw [pairExp_eq h0 h1]
  simp [patV]
  ring

private lemma pairExp_matV : pairExp θ (fun v _ => matV v) = 1 / 2 := by
  rw [pairExp_eq h0 h1]
  simp [matV]
  ring

private lemma pairExp_k2V : pairExp θ (fun v _ => k2V v) = 1 / 4 := by
  rw [pairExp_eq h0 h1]
  simp [k2V, patV, matV]
  ring

private lemma pairExp_patV_patV :
    pairExp θ (fun v w => patV v * patV w) = 1 / 4 * (1 + (1 - 2 * θ) ^ 2) := by
  rw [pairExp_eq h0 h1]
  simp [patV]
  ring

private lemma pairExp_matV_matV :
    pairExp θ (fun v w => matV v * matV w) = 1 / 4 * (1 + (1 - 2 * θ) ^ 2) := by
  rw [pairExp_eq h0 h1]
  simp [matV]
  ring

private lemma pairExp_piV_piV :
    pairExp θ (fun v w => piV v * piV w) = 1 / 4 + (1 - 2 * θ) ^ 2 / 8 := by
  rw [pairExp_eq h0 h1]
  simp [piV, patV, matV]
  ring

private lemma pairExp_k2V_k2V :
    pairExp θ (fun v w => k2V v * k2V w) = (1 / 4 * (1 + (1 - 2 * θ) ^ 2)) ^ 2 := by
  rw [pairExp_eq h0 h1]
  simp [k2V, patV, matV]
  ring

private lemma pairExp_piV_k2V :
    pairExp θ (fun v w => piV v * k2V w) = (1 + (1 - 2 * θ) ^ 2) / 8 := by
  rw [pairExp_eq h0 h1]
  simp [piV, k2V, patV, matV]
  ring

end BruteForce

/-! ### Expectations under the two-locus laws -/

private lemma measurable_vec_apply (k : ι) (x : ℝ) : Measurable (M.vec k x) :=
  (M.measurable_vec k).comp (measurable_const.prodMk measurable_id)

private lemma measurable_uncurry_comp_vec (k : ι) (f : InheritanceVector 4 → ℝ) :
    Measurable (Function.uncurry fun (x : ℝ) (ω : Ω) => f (M.vec k x ω)) :=
  Measurable.of_discrete.comp (M.measurable_vec k)

private lemma memLp_comp_vec [IsFiniteMeasure μ] (k : ι) (x : ℝ) (f : InheritanceVector 4 → ℝ) :
    MemLp (fun ω => f (M.vec k x ω)) 2 μ :=
  MemLp.of_bound (Measurable.of_discrete.comp (M.measurable_vec_apply k x)).aestronglyMeasurable
    (∑ w, |f w|) (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using abs_le_sum_abs f (M.vec k x ω))

private lemma integral_vec_vec [IsFiniteMeasure μ] (k k' : ι) (x y : ℝ)
    (g : InheritanceVector 4 → InheritanceVector 4 → ℝ) :
    ∫ ω, g (M.vec k x ω) (M.vec k' y ω) ∂μ =
      ∑ v, ∑ w, μ.real {ω | M.vec k x ω = v ∧ M.vec k' y ω = w} * g v w := by
  set Z : Ω → InheritanceVector 4 × InheritanceVector 4 := fun ω => (M.vec k x ω, M.vec k' y ω)
  have hZ : Measurable Z := (M.measurable_vec_apply k x).prodMk (M.measurable_vec_apply k' y)
  have h1 : ∫ ω, g (M.vec k x ω) (M.vec k' y ω) ∂μ = ∫ p, Function.uncurry g p ∂(μ.map Z) := by
    rw [integral_map hZ.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    rfl
  rw [h1, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [smul_eq_mul, map_measureReal_apply hZ (measurableSet_singleton _)]
  congr 2
  ext ω
  simp [Z, Prod.ext_iff]

private lemma integral_vec_vec_same [IsFiniteMeasure μ] (k : ι) {x y : ℝ}
    (hx : x ∈ Icc 0 (l k)) (hy : y ∈ Icc 0 (l k))
    (g : InheritanceVector 4 → InheritanceVector 4 → ℝ) :
    ∫ ω, g (M.vec k x ω) (M.vec k y ω) ∂μ = pairExp (haldane |x - y|) g := by
  rw [M.integral_vec_vec, pairExp]
  simp_rw [M.measureReal_vec_eq_vec_eq k x hx y hy]

private lemma integral_vec_vec_ne [IsFiniteMeasure μ] {k k' : ι} (hkk : k ≠ k') {x y : ℝ}
    (hx : x ∈ Icc 0 (l k)) (hy : y ∈ Icc 0 (l k'))
    (g : InheritanceVector 4 → InheritanceVector 4 → ℝ) :
    ∫ ω, g (M.vec k x ω) (M.vec k' y ω) ∂μ = pairExp (1 / 2) g := by
  rw [M.integral_vec_vec, pairExp]
  simp_rw [M.measureReal_vec_eq_vec_eq_of_ne k k' hkk x hx y hy, transition_half]

private lemma integral_vec [IsFiniteMeasure μ] (k : ι) {x : ℝ} (hx : x ∈ Icc 0 (l k))
    (f : InheritanceVector 4 → ℝ) :
    ∫ ω, f (M.vec k x ω) ∂μ = pairExp 0 (fun v _ => f v) := by
  have h := M.integral_vec_vec_same k hx hx (fun v _ => f v)
  simpa [MathlibExt.Biology.PopulationGenetics.Linkage.haldane] using h

private lemma haldane_abs_nonneg (x y : ℝ) : 0 ≤ haldane |x - y| :=
  MathlibExt.Biology.PopulationGenetics.Linkage.haldane_nonneg (abs_nonneg _)

private lemma haldane_abs_le (x y : ℝ) : haldane |x - y| ≤ 1 / 2 :=
  (MathlibExt.Biology.PopulationGenetics.Linkage.haldane_lt_half _).le

private lemma cov_vec_vec [IsProbabilityMeasure μ] (k k' : ι) (x y : ℝ)
    (f g : InheritanceVector 4 → ℝ) :
    cov[fun ω => f (M.vec k x ω), fun ω => g (M.vec k' y ω); μ] =
      (∫ ω, f (M.vec k x ω) * g (M.vec k' y ω) ∂μ) -
        (∫ ω, f (M.vec k x ω) ∂μ) * ∫ ω, g (M.vec k' y ω) ∂μ :=
  covariance_eq_sub (M.memLp_comp_vec k x f) (M.memLp_comp_vec k' y g)

-- The covariance of `f (V x)` and `g (V y)` on one autosome.
private lemma cov_vec_vec_same [IsProbabilityMeasure μ] (k : ι) {x y : ℝ}
    (hx : x ∈ Icc 0 (l k)) (hy : y ∈ Icc 0 (l k)) (f g : InheritanceVector 4 → ℝ) :
    cov[fun ω => f (M.vec k x ω), fun ω => g (M.vec k y ω); μ] =
      pairExp (haldane |x - y|) (fun v w => f v * g w) -
        pairExp 0 (fun v _ => f v) * pairExp 0 (fun v _ => g v) := by
  rw [M.cov_vec_vec, M.integral_vec_vec_same k hx hy (fun v w => f v * g w), M.integral_vec k hx,
    M.integral_vec k hy]

-- The covariance of `f (V x)` and `g (V y)` on two different autosomes.
private lemma cov_vec_vec_ne [IsProbabilityMeasure μ] {k k' : ι} (hkk : k ≠ k') {x y : ℝ}
    (hx : x ∈ Icc 0 (l k)) (hy : y ∈ Icc 0 (l k')) (f g : InheritanceVector 4 → ℝ) :
    cov[fun ω => f (M.vec k x ω), fun ω => g (M.vec k' y ω); μ] =
      pairExp (1 / 2) (fun v w => f v * g w) -
        pairExp 0 (fun v _ => f v) * pairExp 0 (fun v _ => g v) := by
  rw [M.cov_vec_vec, M.integral_vec_vec_ne hkk hx hy (fun v w => f v * g w), M.integral_vec k hx,
    M.integral_vec k' hy]

/-! ### Means, variances and covariances of the IBD indicators -/

private lemma k2V_eq_zero_or_one (v : InheritanceVector 4) : k2V v = 0 ∨ k2V v = 1 := by
  unfold k2V patV matV
  split_ifs <;> simp

private lemma indicator_ibd2 (k : ι) (x : ℝ) :
    {ω | M.ibd2 k x ω = 1}.indicator (1 : Ω → ℝ) = M.ibd2 k x := by
  funext ω
  rcases k2V_eq_zero_or_one (M.vec k x ω) with h | h <;>
    simp [Set.indicator, M.ibd2_eq, h]

private lemma measurableSet_ibd2 (k : ι) (x : ℝ) : MeasurableSet {ω | M.ibd2 k x ω = 1} :=
  ((Measurable.of_discrete (f := k2V)).comp (M.measurable_vec_apply k x))
    (measurableSet_singleton 1)

section Loci

variable [IsProbabilityMeasure μ]

private lemma haldane_zero : haldane 0 = 0 := by
  simp [MathlibExt.Biology.PopulationGenetics.Linkage.haldane]

private lemma integral_ibdProportion (k : ι) {x : ℝ} (hx : x ∈ Icc 0 (l k)) :
    μ[M.ibdProportion k x] = 1 / 2 := by
  change ∫ ω, piV (M.vec k x ω) ∂μ = 1 / 2
  rw [M.integral_vec k hx, pairExp_piV le_rfl (by norm_num)]

private lemma integral_ibd2 (k : ι) {x : ℝ} (hx : x ∈ Icc 0 (l k)) :
    μ[M.ibd2 k x] = 1 / 4 := by
  change ∫ ω, k2V (M.vec k x ω) ∂μ = 1 / 4
  rw [M.integral_vec k hx, pairExp_k2V le_rfl (by norm_num)]

private lemma cov_piV_same (k : ι) {x y : ℝ} (hx : x ∈ Icc 0 (l k)) (hy : y ∈ Icc 0 (l k)) :
    cov[fun ω => piV (M.vec k x ω), fun ω => piV (M.vec k y ω); μ] =
      (1 - 2 * haldane |x - y|) ^ 2 / 8 := by
  rw [M.cov_vec_vec_same k hx hy, pairExp_piV_piV (haldane_abs_nonneg x y) (haldane_abs_le x y),
    pairExp_piV le_rfl (by norm_num)]
  ring

private lemma cov_k2V_same (k : ι) {x y : ℝ} (hx : x ∈ Icc 0 (l k)) (hy : y ∈ Icc 0 (l k)) :
    cov[fun ω => k2V (M.vec k x ω), fun ω => k2V (M.vec k y ω); μ] =
      (1 / 4 * (1 + (1 - 2 * haldane |x - y|) ^ 2)) ^ 2 - 1 / 16 := by
  rw [M.cov_vec_vec_same k hx hy, pairExp_k2V_k2V (haldane_abs_nonneg x y) (haldane_abs_le x y),
    pairExp_k2V le_rfl (by norm_num)]
  ring

private lemma cov_piV_k2V_same (k : ι) {x y : ℝ} (hx : x ∈ Icc 0 (l k))
    (hy : y ∈ Icc 0 (l k)) :
    cov[fun ω => piV (M.vec k x ω), fun ω => k2V (M.vec k y ω); μ] =
      (1 - 2 * haldane |x - y|) ^ 2 / 8 := by
  rw [M.cov_vec_vec_same k hx hy, pairExp_piV_k2V (haldane_abs_nonneg x y) (haldane_abs_le x y),
    pairExp_piV le_rfl (by norm_num), pairExp_k2V le_rfl (by norm_num)]
  ring

private lemma variance_ibdProportion (k : ι) {x : ℝ} (hx : x ∈ Icc 0 (l k)) :
    Var[M.ibdProportion k x; μ] = 1 / 8 := by
  rw [← covariance_self (X := M.ibdProportion k x) (M.memLp_comp_vec k x piV).aemeasurable]
  change cov[fun ω => piV (M.vec k x ω), fun ω => piV (M.vec k x ω); μ] = 1 / 8
  rw [M.cov_piV_same k hx hx, sub_self, abs_zero, haldane_zero]
  norm_num

private lemma variance_ibd2 (k : ι) {x : ℝ} (hx : x ∈ Icc 0 (l k)) :
    Var[M.ibd2 k x; μ] = 3 / 16 := by
  rw [← covariance_self (X := M.ibd2 k x) (M.memLp_comp_vec k x k2V).aemeasurable]
  change cov[fun ω => k2V (M.vec k x ω), fun ω => k2V (M.vec k x ω); μ] = 3 / 16
  rw [M.cov_k2V_same k hx hx, sub_self, abs_zero, haldane_zero]
  norm_num

private lemma cov_ibdPat (k : ι) {x y : ℝ} (hx : x ∈ Icc 0 (l k)) (hy : y ∈ Icc 0 (l k)) :
    cov[M.ibdPat k x, M.ibdPat k y; μ] = 1 / 4 * (1 - 2 * haldane |x - y|) ^ 2 := by
  change cov[fun ω => patV (M.vec k x ω), fun ω => patV (M.vec k y ω); μ] = _
  rw [M.cov_vec_vec_same k hx hy, pairExp_patV_patV (haldane_abs_nonneg x y)
    (haldane_abs_le x y), pairExp_patV le_rfl (by norm_num)]
  ring

private lemma cov_ibdMat (k : ι) {x y : ℝ} (hx : x ∈ Icc 0 (l k)) (hy : y ∈ Icc 0 (l k)) :
    cov[M.ibdMat k x, M.ibdMat k y; μ] = 1 / 4 * (1 - 2 * haldane |x - y|) ^ 2 := by
  change cov[fun ω => matV (M.vec k x ω), fun ω => matV (M.vec k y ω); μ] = _
  rw [M.cov_vec_vec_same k hx hy, pairExp_matV_matV (haldane_abs_nonneg x y)
    (haldane_abs_le x y), pairExp_matV le_rfl (by norm_num)]
  ring

private lemma cov_ibd2 (k : ι) {x y : ℝ} (hx : x ∈ Icc 0 (l k)) (hy : y ∈ Icc 0 (l k)) :
    cov[M.ibd2 k x, M.ibd2 k y; μ] =
      1 / 4 * ((1 - haldane |x - y|) ^ 2 + haldane |x - y| ^ 2) ^ 2 - 1 / 16 := by
  change cov[fun ω => k2V (M.vec k x ω), fun ω => k2V (M.vec k y ω); μ] = _
  rw [M.cov_k2V_same k hx hy]
  ring

private lemma cond_ibd2 (k : ι) {x y : ℝ} (hx : x ∈ Icc 0 (l k)) (hy : y ∈ Icc 0 (l k)) :
    (μ[|{ω | M.ibd2 k x ω = 1}]).real {ω | M.ibd2 k y ω = 1} =
      ((1 - haldane |x - y|) ^ 2 + haldane |x - y| ^ 2) ^ 2 := by
  have hA : μ.real {ω | M.ibd2 k x ω = 1} = 1 / 4 := by
    rw [← integral_indicator_one (M.measurableSet_ibd2 k x), M.indicator_ibd2,
      M.integral_ibd2 k hx]
  have hAB : μ.real ({ω | M.ibd2 k x ω = 1} ∩ {ω | M.ibd2 k y ω = 1}) =
      (1 / 4 * (1 + (1 - 2 * haldane |x - y|) ^ 2)) ^ 2 := by
    rw [← integral_indicator_one ((M.measurableSet_ibd2 k x).inter (M.measurableSet_ibd2 k y)),
      Set.inter_indicator_one, M.indicator_ibd2, M.indicator_ibd2]
    change ∫ ω, k2V (M.vec k x ω) * k2V (M.vec k y ω) ∂μ = _
    rw [M.integral_vec_vec_same k hx hy (fun v w => k2V v * k2V w),
      pairExp_k2V_k2V (haldane_abs_nonneg x y) (haldane_abs_le x y)]
  rw [measureReal_def, cond_apply (M.measurableSet_ibd2 k x), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hA, hAB]
  ring

end Loci

/-! ### Chromosome-wide averages -/

private lemma one_sub_two_mul_haldane_sq (d : ℝ) :
    (1 - 2 * haldane d) ^ 2 = exp (-(4 * d)) := by
  rw [MathlibExt.Biology.PopulationGenetics.Linkage.haldane]
  have : 1 - 2 * ((1 - exp (-2 * d)) / 2) = exp (-2 * d) := by ring
  rw [this, ← exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma exp_neg_four_mul_sq (d : ℝ) : exp (-(4 * d)) ^ 2 = exp (-(8 * d)) := by
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

-- The double integral of a combination of the kernels `exp (-(4 * |x - y|))` and
-- `exp (-(8 * |x - y|))` over `(0, L] × (0, L]`.
private lemma integral_Ioc_Ioc_kernel {L : ℝ} (hL : 0 ≤ L) (a b : ℝ) :
    ∫ x in Ioc 0 L, ∫ y in Ioc 0 L,
        (a * exp (-(4 * |x - y|)) + b * exp (-(8 * |x - y|))) =
      a * (2 * L / 4 - 2 * (1 - exp (-(4 * L))) / 4 ^ 2) +
        b * (2 * L / 8 - 2 * (1 - exp (-(8 * L))) / 8 ^ 2) := by
  have hc4 : Continuous (Function.uncurry fun x y : ℝ => exp (-(4 * |x - y|))) := by
    fun_prop
  have hc8 : Continuous (Function.uncurry fun x y : ℝ => exp (-(8 * |x - y|))) := by
    fun_prop
  have hin : ∀ x : ℝ, ∫ y in Ioc 0 L, (a * exp (-(4 * |x - y|)) + b * exp (-(8 * |x - y|))) =
      a * (∫ y in (0 : ℝ)..L, exp (-(4 * |x - y|))) +
        b * ∫ y in (0 : ℝ)..L, exp (-(8 * |x - y|)) := by
    intro x
    rw [← intervalIntegral.integral_of_le hL, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hin]
  rw [← intervalIntegral.integral_of_le hL, intervalIntegral.integral_add
    (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc4 0 L).const_mul
      a).intervalIntegrable _ _)
    (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc8 0 L).const_mul
      b).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_integral_exp_neg_mul_abs_sub (by norm_num) hL,
    integral_integral_exp_neg_mul_abs_sub (by norm_num) hL]

private lemma chromAvg_eq (k : ι) (hk : 0 ≤ l k) (f : InheritanceVector 4 → ℝ) :
    (fun ω => (∫ x in (0 : ℝ)..l k, f (M.vec k x ω)) / l k) =
      fun ω => (∫ x, f (M.vec k x ω) ∂(volume.restrict (Ioc 0 (l k)))) / l k := by
  funext ω
  rw [intervalIntegral.integral_of_le hk]

private lemma memLp_chromAvg [IsFiniteMeasure μ] (k : ι) (f : InheritanceVector 4 → ℝ) :
    MemLp (fun ω => (∫ x in (0 : ℝ)..l k, f (M.vec k x ω)) / l k) 2 μ := by
  have hsw : Measurable (fun p : Ω × ℝ => f (M.vec k p.2 p.1)) :=
    (M.measurable_uncurry_comp_vec k f).comp (measurable_snd.prodMk measurable_fst)
  have hm : AEStronglyMeasurable (fun ω => (∫ x in (0 : ℝ)..l k, f (M.vec k x ω)) / l k) μ := by
    have h1 : StronglyMeasurable (fun ω => ∫ x in (0 : ℝ)..l k, f (M.vec k x ω)) := by
      simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
      exact (hsw.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (uIoc 0 (l k)))).const_smul (if (0 : ℝ) ≤ l k then 1 else -1 : ℝ)
    exact (h1.measurable.div_const _).aestronglyMeasurable
  refine MemLp.of_bound hm (∑ w, |f w|) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_div]
  rcases eq_or_ne (l k) 0 with h | h
  · simp only [h, abs_zero, div_zero]
    exact Finset.sum_nonneg fun w _ => abs_nonneg _
  · rw [div_le_iff₀ (abs_pos.2 h)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := l k)
      (f := fun x => f (M.vec k x ω)) (C := ∑ w, |f w|) (fun x _ => by
        simpa [Real.norm_eq_abs] using abs_le_sum_abs f (M.vec k x ω))
    simpa [Real.norm_eq_abs] using this

-- The covariance of two chromosome-wide averages is the double integral of the pointwise
-- covariance.
private lemma cov_chromAvg [IsProbabilityMeasure μ] (k k' : ι) (hk : 0 ≤ l k) (hk' : 0 ≤ l k')
    (f g : InheritanceVector 4 → ℝ) :
    cov[fun ω => (∫ x in (0 : ℝ)..l k, f (M.vec k x ω)) / l k,
      fun ω => (∫ y in (0 : ℝ)..l k', g (M.vec k' y ω)) / l k'; μ] =
      (∫ x in Ioc 0 (l k), ∫ y in Ioc 0 (l k'),
        cov[fun ω => f (M.vec k x ω), fun ω => g (M.vec k' y ω); μ]) / (l k * l k') := by
  rw [M.chromAvg_eq k hk f, M.chromAvg_eq k' hk' g, covariance_fun_div_left,
    covariance_fun_div_right, covariance_integral_integral (M.measurable_uncurry_comp_vec k f)
      (M.measurable_uncurry_comp_vec k' g) (fun x ω => abs_le_sum_abs f _)
      (fun y ω => abs_le_sum_abs g _), div_div, mul_comm (l k') (l k)]

-- On one autosome of positive length, a pointwise covariance of the form
-- `a * exp (-(4 * |x - y|)) + b * exp (-(8 * |x - y|))` integrates to the covariance of the
-- chromosome-wide averages.
private lemma cov_chromAvg_same [IsProbabilityMeasure μ] (k : ι) (hk : 0 < l k)
    (f g : InheritanceVector 4 → ℝ) (a b : ℝ)
    (hfg : ∀ x ∈ Icc 0 (l k), ∀ y ∈ Icc 0 (l k),
      cov[fun ω => f (M.vec k x ω), fun ω => g (M.vec k y ω); μ] =
        a * exp (-(4 * |x - y|)) + b * exp (-(8 * |x - y|))) :
    cov[fun ω => (∫ x in (0 : ℝ)..l k, f (M.vec k x ω)) / l k,
      fun ω => (∫ y in (0 : ℝ)..l k, g (M.vec k y ω)) / l k; μ] =
      (a * (2 * l k / 4 - 2 * (1 - exp (-(4 * l k))) / 4 ^ 2) +
        b * (2 * l k / 8 - 2 * (1 - exp (-(8 * l k))) / 8 ^ 2)) / (l k * l k) := by
  rw [M.cov_chromAvg k k hk.le hk.le, ← integral_Ioc_Ioc_kernel hk.le a b]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  exact hfg x (Ioc_subset_Icc_self hx) y (Ioc_subset_Icc_self hy)

-- On two different autosomes, uncorrelated loci give uncorrelated chromosome-wide averages.
private lemma cov_chromAvg_ne [IsProbabilityMeasure μ] {k k' : ι} (hk : 0 ≤ l k)
    (hk' : 0 ≤ l k') (f g : InheritanceVector 4 → ℝ)
    (hfg : ∀ x ∈ Icc 0 (l k), ∀ y ∈ Icc 0 (l k'),
      cov[fun ω => f (M.vec k x ω), fun ω => g (M.vec k' y ω); μ] = 0) :
    cov[fun ω => (∫ x in (0 : ℝ)..l k, f (M.vec k x ω)) / l k,
      fun ω => (∫ y in (0 : ℝ)..l k', g (M.vec k' y ω)) / l k'; μ] = 0 := by
  rw [M.cov_chromAvg k k' hk hk']
  have hin : ∀ x ∈ Ioc 0 (l k), ∫ y in Ioc 0 (l k'),
      cov[fun ω => f (M.vec k x ω), fun ω => g (M.vec k' y ω); μ] = 0 := fun x hx => by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ))
      (fun y hy => hfg x (Ioc_subset_Icc_self hx) y (Ioc_subset_Icc_self hy)), integral_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) hin, integral_zero,
    zero_div]

/-! ### Genome-wide averages -/

-- The covariance of two length-weighted genome-wide averages, when chromosome-wide averages of
-- different autosomes are uncorrelated.
private lemma cov_genomeAvg [IsProbabilityMeasure μ] [Fintype ι]
    (f g : InheritanceVector 4 → ℝ) (c : ι → ℝ)
    (hsame : ∀ k, cov[fun ω => (∫ x in (0 : ℝ)..l k, f (M.vec k x ω)) / l k,
      fun ω => (∫ y in (0 : ℝ)..l k, g (M.vec k y ω)) / l k; μ] = c k)
    (hne : ∀ k k', k ≠ k' → cov[fun ω => (∫ x in (0 : ℝ)..l k, f (M.vec k x ω)) / l k,
      fun ω => (∫ y in (0 : ℝ)..l k', g (M.vec k' y ω)) / l k'; μ] = 0) :
    cov[fun ω => (∑ k, l k * ((∫ x in (0 : ℝ)..l k, f (M.vec k x ω)) / l k)) / ∑ k, l k,
      fun ω => (∑ k, l k * ((∫ y in (0 : ℝ)..l k, g (M.vec k y ω)) / l k)) / ∑ k, l k; μ] =
      (∑ k, l k ^ 2 * c k) / (∑ k, l k) ^ 2 := by
  rw [covariance_fun_div_left, covariance_fun_div_right,
    covariance_fun_sum_fun_sum (fun k => (M.memLp_chromAvg k f).const_mul (l k))
      (fun k => (M.memLp_chromAvg k g).const_mul (l k))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  rw [div_div, ← sq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [hne k k' (Ne.symm hk'), mul_zero,
    mul_zero]) (fun h => absurd (Finset.mem_univ k) h), hsame k]
  ring

/-! ### Chromosome-wide and genome-wide variances -/

section Averages

variable [IsProbabilityMeasure μ]

private lemma haldane_mul (c d : ℝ) :
    haldane (c * d) = (1 - exp (-(2 * c * d))) / 2 := by
  rw [MathlibExt.Biology.PopulationGenetics.Linkage.haldane]
  congr 3
  ring

private lemma cov_piV_kernel (k : ι) {x y : ℝ} (hx : x ∈ Icc 0 (l k))
    (hy : y ∈ Icc 0 (l k)) :
    cov[fun ω => piV (M.vec k x ω), fun ω => piV (M.vec k y ω); μ] =
      1 / 8 * exp (-(4 * |x - y|)) + 0 * exp (-(8 * |x - y|)) := by
  rw [M.cov_piV_same k hx hy, one_sub_two_mul_haldane_sq]
  ring

private lemma cov_k2V_kernel (k : ι) {x y : ℝ} (hx : x ∈ Icc 0 (l k))
    (hy : y ∈ Icc 0 (l k)) :
    cov[fun ω => k2V (M.vec k x ω), fun ω => k2V (M.vec k y ω); μ] =
      1 / 8 * exp (-(4 * |x - y|)) + 1 / 16 * exp (-(8 * |x - y|)) := by
  rw [M.cov_k2V_same k hx hy, one_sub_two_mul_haldane_sq, ← exp_neg_four_mul_sq]
  ring

private lemma cov_piV_k2V_kernel (k : ι) {x y : ℝ} (hx : x ∈ Icc 0 (l k))
    (hy : y ∈ Icc 0 (l k)) :
    cov[fun ω => piV (M.vec k x ω), fun ω => k2V (M.vec k y ω); μ] =
      1 / 8 * exp (-(4 * |x - y|)) + 0 * exp (-(8 * |x - y|)) := by
  rw [M.cov_piV_k2V_same k hx hy, one_sub_two_mul_haldane_sq]
  ring

private lemma cov_ne_eq_zero {k k' : ι} (hkk : k ≠ k') {x y : ℝ} (hx : x ∈ Icc 0 (l k))
    (hy : y ∈ Icc 0 (l k')) (f g : InheritanceVector 4 → ℝ)
    (h : pairExp (1 / 2) (fun v w => f v * g w) =
      pairExp 0 (fun v _ => f v) * pairExp 0 (fun v _ => g v)) :
    cov[fun ω => f (M.vec k x ω), fun ω => g (M.vec k' y ω); μ] = 0 := by
  rw [M.cov_vec_vec_ne hkk hx hy, h, sub_self]

private lemma variance_chromosomeIBD (k : ι) (hk : 0 < l k) :
    Var[M.chromosomeIBD k; μ] = 1 / (16 * l k) - (1 - exp (-(4 * l k))) / (64 * l k ^ 2) := by
  rw [← covariance_self (X := M.chromosomeIBD k) (M.memLp_chromAvg k piV).aemeasurable]
  change cov[fun ω => (∫ x in (0 : ℝ)..l k, piV (M.vec k x ω)) / l k,
    fun ω => (∫ y in (0 : ℝ)..l k, piV (M.vec k y ω)) / l k; μ] = _
  rw [M.cov_chromAvg_same k hk piV piV (1 / 8) 0 fun x hx y hy => M.cov_piV_kernel k hx hy]
  field_simp
  ring

private lemma variance_chromosomeIBD2 (k : ι) (hk : 0 < l k) :
    Var[M.chromosomeIBD2 k; μ] = 1 / (16 * l k ^ 2) *
      (5 / 4 * l k - 1 / 2 * haldane (2 * l k) - 1 / 16 * haldane (4 * l k)) := by
  rw [← covariance_self (X := M.chromosomeIBD2 k) (M.memLp_chromAvg k k2V).aemeasurable]
  change cov[fun ω => (∫ x in (0 : ℝ)..l k, k2V (M.vec k x ω)) / l k,
    fun ω => (∫ y in (0 : ℝ)..l k, k2V (M.vec k y ω)) / l k; μ] = _
  rw [M.cov_chromAvg_same k hk k2V k2V (1 / 8) (1 / 16) fun x hx y hy => M.cov_k2V_kernel k hx hy,
    haldane_mul, haldane_mul]
  have h4 : -(2 * 2 * l k) = -(4 * l k) := by ring
  have h8 : -(2 * 4 * l k) = -(8 * l k) := by ring
  rw [h4, h8]
  field_simp
  ring

private lemma cov_chromosomeIBD_chromosomeIBD2 (k : ι) (hk : 0 < l k) :
    cov[M.chromosomeIBD k, M.chromosomeIBD2 k; μ] = Var[M.chromosomeIBD k; μ] := by
  rw [M.variance_chromosomeIBD k hk]
  change cov[fun ω => (∫ x in (0 : ℝ)..l k, piV (M.vec k x ω)) / l k,
    fun ω => (∫ y in (0 : ℝ)..l k, k2V (M.vec k y ω)) / l k; μ] = _
  rw [M.cov_chromAvg_same k hk piV k2V (1 / 8) 0 fun x hx y hy => M.cov_piV_k2V_kernel k hx hy]
  field_simp
  ring

variable [Fintype ι]

private lemma variance_genomeIBD (hl : ∀ k, 0 < l k) :
    Var[M.genomeIBD; μ] = (∑ k, l k ^ 2 * Var[M.chromosomeIBD k; μ]) / (∑ k, l k) ^ 2 := by
  have hm : AEMeasurable M.genomeIBD μ :=
    (Finset.aemeasurable_fun_sum Finset.univ fun k _ =>
      (M.memLp_chromAvg k piV).aemeasurable.const_mul (l k)).div_const _
  rw [← covariance_self hm]
  change cov[fun ω => (∑ k, l k * ((∫ x in (0 : ℝ)..l k, piV (M.vec k x ω)) / l k)) / ∑ k, l k,
    fun ω => (∑ k, l k * ((∫ y in (0 : ℝ)..l k, piV (M.vec k y ω)) / l k)) / ∑ k, l k; μ] = _
  refine M.cov_genomeAvg piV piV _ (fun k => ?_) (fun k k' hkk => ?_)
  · rw [← covariance_self (X := M.chromosomeIBD k) (M.memLp_chromAvg k piV).aemeasurable]
    rfl
  · exact M.cov_chromAvg_ne (hl k).le (hl k').le piV piV fun x hx y hy =>
      M.cov_ne_eq_zero hkk hx hy piV piV (by
        rw [pairExp_piV_piV (by norm_num) le_rfl, pairExp_piV le_rfl (by norm_num)]
        norm_num)

private lemma variance_genomeIBD2 (hl : ∀ k, 0 < l k) :
    Var[M.genomeIBD2; μ] = (∑ k, l k ^ 2 * Var[M.chromosomeIBD2 k; μ]) / (∑ k, l k) ^ 2 := by
  have hm : AEMeasurable M.genomeIBD2 μ :=
    (Finset.aemeasurable_fun_sum Finset.univ fun k _ =>
      (M.memLp_chromAvg k k2V).aemeasurable.const_mul (l k)).div_const _
  rw [← covariance_self hm]
  change cov[fun ω => (∑ k, l k * ((∫ x in (0 : ℝ)..l k, k2V (M.vec k x ω)) / l k)) / ∑ k, l k,
    fun ω => (∑ k, l k * ((∫ y in (0 : ℝ)..l k, k2V (M.vec k y ω)) / l k)) / ∑ k, l k; μ] = _
  refine M.cov_genomeAvg k2V k2V _ (fun k => ?_) (fun k k' hkk => ?_)
  · rw [← covariance_self (X := M.chromosomeIBD2 k) (M.memLp_chromAvg k k2V).aemeasurable]
    rfl
  · exact M.cov_chromAvg_ne (hl k).le (hl k').le k2V k2V fun x hx y hy =>
      M.cov_ne_eq_zero hkk hx hy k2V k2V (by
        rw [pairExp_k2V_k2V (by norm_num) le_rfl, pairExp_k2V le_rfl (by norm_num)]
        norm_num)

private lemma cov_genomeIBD_genomeIBD2 (hl : ∀ k, 0 < l k) :
    cov[M.genomeIBD, M.genomeIBD2; μ] = Var[M.genomeIBD; μ] := by
  rw [M.variance_genomeIBD hl]
  change cov[fun ω => (∑ k, l k * ((∫ x in (0 : ℝ)..l k, piV (M.vec k x ω)) / l k)) / ∑ k, l k,
    fun ω => (∑ k, l k * ((∫ y in (0 : ℝ)..l k, k2V (M.vec k y ω)) / l k)) / ∑ k, l k; μ] = _
  refine M.cov_genomeAvg piV k2V _ (fun k => ?_) (fun k k' hkk => ?_)
  · exact M.cov_chromosomeIBD_chromosomeIBD2 k (hl k)
  · exact M.cov_chromAvg_ne (hl k).le (hl k').le piV k2V fun x hx y hy =>
      M.cov_ne_eq_zero hkk hx hy piV k2V (by
        rw [pairExp_piV_k2V (by norm_num) le_rfl, pairExp_piV le_rfl (by norm_num),
          pairExp_k2V le_rfl (by norm_num)]
        norm_num)

end Averages

/-! ### Numerical values -/

private lemma abs_sqrt_sub_lt {q c ε : ℝ} (hε : 0 < ε) (hcε : 0 ≤ c - ε)
    (h1 : (c - ε) ^ 2 < q) (h2 : q < (c + ε) ^ 2) : |√q - c| < ε := by
  rw [abs_sub_lt_iff]
  constructor
  · have := (Real.sqrt_lt' (by linarith)).2 h2
    linarith
  · have := (Real.lt_sqrt hcε).2 h1
    linarith

/-! ### The variance of genome-wide IBD sharing -/

/-- **Variance of genome-wide IBD sharing between full siblings** (after Visscher et al. 2006,
Materials and Methods, "Variance of genome-wide IBD sharing"). Let `M` be a full-sib inheritance
model under Haldane's model (`FullSibHaldaneModel`) for a probability measure `μ` and a finite
nonempty family of autosomes `k` of map lengths `l k > 0`. Write `L = ∑ k, l k` for the total
map length, `n` for the number of autosomes, and `r = haldane |x - y|` for the recombination
fraction between positions `x` and `y` of one autosome `k`, with `x` and `y` in `[0, l k]`.
Then:

* at one locus, the proportion `π` of alleles shared IBD has mean `1 / 2` and variance `1 / 8`,
  and its standard deviation is within `0.0005` of `0.354`;
* for each parent, the IBD indicators at `x` and `y` have covariance
  `1 / 4 * (1 - 2 * r) ^ 2`, and `1 / 4 * (1 - 2 * r) ^ 2 = 1 / 4 * exp (-(4 * |x - y|))`;
* the chromosome-wide IBD proportion `π_k` of autosome `k` has variance
  `1 / (16 * l k) - (1 - exp (-(4 * l k))) / (64 * l k ^ 2)`, which is also
  `1 / (16 * l k) - haldane (2 * l k) / (32 * l k ^ 2)`;
* the genome-wide IBD proportion `π_g` has variance `(∑ k, l k ^ 2 * Var[π_k]) / L ^ 2`, equal
  to `1 / (16 * L) - n / (64 * L ^ 2) + (∑ k, exp (-(4 * l k))) / (64 * L ^ 2)`, where
  `(∑ k, exp (-(4 * l k))) / (64 * L ^ 2)` is what replacing each `haldane (2 * l k)` by `1 / 2`
  drops; and `1 / (16 * L) - n / (64 * L ^ 2) < Var[π_g] ≤ 1 / (16 * L)`, so `Var[π_g]` differs
  from `1 / (16 * L)`, which depends only on `L`, by at most `n / (64 * L ^ 2)`;
* the square root of `1 / (16 * 35) - 22 / (64 * 35 ^ 2)`, the value of
  `1 / (16 * L) - n / (64 * L ^ 2)` for `n = 22` and `L = 35`, is within `0.0005` of `0.039`;
* at one locus, the IBD2 indicator has mean `1 / 4` and variance `3 / 16`; the conditional
  probability of IBD2 at `y` given IBD2 at `x` is `((1 - r) ^ 2 + r ^ 2) ^ 2`; and the IBD2
  indicators at `x` and `y` have covariance `1 / 4 * ((1 - r) ^ 2 + r ^ 2) ^ 2 - 1 / 16`, which
  is also `1 / 16 * (2 * exp (-(4 * |x - y|)) + exp (-(8 * |x - y|)))`;
* the chromosome-wide IBD2 proportion of autosome `k` has variance
  `1 / (16 * l k ^ 2) * (5 / 4 * l k - 1 / 2 * haldane (2 * l k) - 1 / 16 * haldane (4 * l k))`;
* the genome-wide IBD2 proportion has variance
  `1 / (16 * L ^ 2) * (5 / 4 * L - 1 / 2 * ∑ k, haldane (2 * l k) -
  1 / 16 * ∑ k, haldane (4 * l k))`, equal to `5 / (64 * L) - 9 * n / (512 * L ^ 2) +
  (∑ k, (8 * exp (-(4 * l k)) + exp (-(8 * l k)))) / (512 * L ^ 2)`, and this variance is
  greater than `5 / (64 * L) - 9 * n / (512 * L ^ 2)` and at most `5 / (64 * L)`;
* the values of the lower bounds `5 / (64 * L) - 9 * n / (512 * L ^ 2)` and
  `1 / (16 * L) - n / (64 * L ^ 2)` for `n = 22` and `L = 35`, which are the expressions that
  replacing each `haldane (2 * l k)` and `haldane (4 * l k)` by `1 / 2` gives,
  `5 / (64 * 35) - 99 / (256 * 35 ^ 2)` for the IBD2 proportion and
  `1 / (16 * 35) - 22 / (64 * 35 ^ 2)` for the IBD proportion, have ratio between `1.27` and
  `1.28`; Visscher et al. further round the coefficients `22 / 64` and `99 / 256` to `1 / 3`,
  which gives the ratio `461 / 356 ≈ 1.295` (a value this theorem does not state), and report
  the IBD2 variance as larger by about 30 %;
* the genome-wide IBD and IBD2 proportions have covariance `Var[π_g]`, so their correlation,
  the covariance divided by the product of the standard deviations, equals the ratio of the
  standard deviation of `π_g` to that of the genome-wide IBD2 proportion; the square root of the
  IBD value above divided by the IBD2 value above, which is `√(472 / 601)`, is within `0.005` of
  `0.89`, and so is `√((1 / 16) / (5 / 64))`, the ratio of the first-order standard deviations
  `√(1 / (16 * L))` and `√(5 / (64 * L))` that Visscher et al. use.

Visscher et al. state the genome-wide variances with `≈`, after replacing each
`haldane (2 * l k)` and `haldane (4 * l k)` by `1 / 2` and then the coefficients `22 / 64` and
`99 / 256` by `1 / 3`; here the remainders of the first replacement are exact. The genome-wide
numerical clauses are about the expressions that the first replacement gives for `n = 22` and
`L = 35`: `0.039` is compared with the square root of `1 / (16 * 35) - 22 / (64 * 35 ^ 2)`,
`1.27` and `1.28` with the ratio of `5 / (64 * 35) - 99 / (256 * 35 ^ 2)` to it, and the first
`0.89` with the square root of the inverse ratio, `√(472 / 601)`. The other two numerical clauses
are about exact values: `0.354` is compared with `√(1 / 8)`, the standard deviation of `π` at
one locus, and the second `0.89` with `√((1 / 16) / (5 / 64))`. -/
theorem variance_ibd_sharing [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι]
    (hl : ∀ k, 0 < l k) :
    (∀ k, ∀ x ∈ Icc 0 (l k),
      μ[M.ibdProportion k x] = 1 / 2 ∧ Var[M.ibdProportion k x; μ] = 1 / 8 ∧
        |√Var[M.ibdProportion k x; μ] - 0.354| < 0.0005) ∧
    (∀ k, ∀ x ∈ Icc 0 (l k), ∀ y ∈ Icc 0 (l k),
      cov[M.ibdPat k x, M.ibdPat k y; μ] = 1 / 4 * (1 - 2 * haldane |x - y|) ^ 2 ∧
        cov[M.ibdMat k x, M.ibdMat k y; μ] = 1 / 4 * (1 - 2 * haldane |x - y|) ^ 2 ∧
        1 / 4 * (1 - 2 * haldane |x - y|) ^ 2 = 1 / 4 * exp (-(4 * |x - y|))) ∧
    (∀ k, Var[M.chromosomeIBD k; μ] =
        1 / (16 * l k) - (1 - exp (-(4 * l k))) / (64 * l k ^ 2) ∧
      Var[M.chromosomeIBD k; μ] = 1 / (16 * l k) - haldane (2 * l k) / (32 * l k ^ 2)) ∧
    (Var[M.genomeIBD; μ] = (∑ k, l k ^ 2 * Var[M.chromosomeIBD k; μ]) / (∑ k, l k) ^ 2 ∧
      Var[M.genomeIBD; μ] = 1 / (16 * ∑ k, l k) - (Fintype.card ι : ℝ) / (64 * (∑ k, l k) ^ 2) +
        (∑ k, exp (-(4 * l k))) / (64 * (∑ k, l k) ^ 2) ∧
      1 / (16 * ∑ k, l k) - (Fintype.card ι : ℝ) / (64 * (∑ k, l k) ^ 2) <
        Var[M.genomeIBD; μ] ∧
      Var[M.genomeIBD; μ] ≤ 1 / (16 * ∑ k, l k)) ∧
    |√(1 / (16 * 35) - 22 / (64 * 35 ^ 2) : ℝ) - 0.039| < 0.0005 ∧
    (∀ k, ∀ x ∈ Icc 0 (l k), μ[M.ibd2 k x] = 1 / 4 ∧ Var[M.ibd2 k x; μ] = 3 / 16) ∧
    (∀ k, ∀ x ∈ Icc 0 (l k), ∀ y ∈ Icc 0 (l k),
      (μ[|{ω | M.ibd2 k x ω = 1}]).real {ω | M.ibd2 k y ω = 1} =
          ((1 - haldane |x - y|) ^ 2 + haldane |x - y| ^ 2) ^ 2 ∧
        cov[M.ibd2 k x, M.ibd2 k y; μ] =
          1 / 4 * ((1 - haldane |x - y|) ^ 2 + haldane |x - y| ^ 2) ^ 2 - 1 / 16 ∧
        cov[M.ibd2 k x, M.ibd2 k y; μ] =
          1 / 16 * (2 * exp (-(4 * |x - y|)) + exp (-(8 * |x - y|)))) ∧
    (∀ k, Var[M.chromosomeIBD2 k; μ] = 1 / (16 * l k ^ 2) *
      (5 / 4 * l k - 1 / 2 * haldane (2 * l k) - 1 / 16 * haldane (4 * l k))) ∧
    (Var[M.genomeIBD2; μ] = 1 / (16 * (∑ k, l k) ^ 2) * (5 / 4 * ∑ k, l k -
        1 / 2 * ∑ k, haldane (2 * l k) - 1 / 16 * ∑ k, haldane (4 * l k)) ∧
      Var[M.genomeIBD2; μ] = 5 / (64 * ∑ k, l k) -
        9 * (Fintype.card ι : ℝ) / (512 * (∑ k, l k) ^ 2) +
        (∑ k, (8 * exp (-(4 * l k)) + exp (-(8 * l k)))) / (512 * (∑ k, l k) ^ 2) ∧
      5 / (64 * ∑ k, l k) - 9 * (Fintype.card ι : ℝ) / (512 * (∑ k, l k) ^ 2) <
        Var[M.genomeIBD2; μ] ∧
      Var[M.genomeIBD2; μ] ≤ 5 / (64 * ∑ k, l k)) ∧
    (1.27 < (5 / (64 * 35) - 99 / (256 * 35 ^ 2) : ℝ) / (1 / (16 * 35) - 22 / (64 * 35 ^ 2)) ∧
      (5 / (64 * 35) - 99 / (256 * 35 ^ 2) : ℝ) / (1 / (16 * 35) - 22 / (64 * 35 ^ 2)) <
        1.28) ∧
    (cov[M.genomeIBD, M.genomeIBD2; μ] = Var[M.genomeIBD; μ] ∧
      cov[M.genomeIBD, M.genomeIBD2; μ] / (√Var[M.genomeIBD; μ] * √Var[M.genomeIBD2; μ]) =
        √Var[M.genomeIBD; μ] / √Var[M.genomeIBD2; μ] ∧
      |√((1 / (16 * 35) - 22 / (64 * 35 ^ 2)) / (5 / (64 * 35) - 99 / (256 * 35 ^ 2)) : ℝ) -
        0.89| < 0.005 ∧
      |√((1 / 16) / (5 / 64) : ℝ) - 0.89| < 0.005) := by
  have hL : 0 < ∑ k, l k := Finset.sum_pos (fun k _ => hl k) Finset.univ_nonempty
  have hn : (Fintype.card ι : ℝ) = ∑ _k : ι, (1 : ℝ) := by simp
  -- the genome-wide variance of the IBD proportion
  have hsum1 : ∑ k, l k ^ 2 * Var[M.chromosomeIBD k; μ] =
      (∑ k, l k) / 16 - (Fintype.card ι : ℝ) / 64 + (∑ k, exp (-(4 * l k))) / 64 := by
    have h : ∀ k, l k ^ 2 * Var[M.chromosomeIBD k; μ] =
        l k / 16 - 1 / 64 + exp (-(4 * l k)) / 64 := by
      intro k
      rw [M.variance_chromosomeIBD k (hl k)]
      have := (hl k).ne'
      field_simp
      ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hn]
  have hV1 : Var[M.genomeIBD; μ] = 1 / (16 * ∑ k, l k) -
      (Fintype.card ι : ℝ) / (64 * (∑ k, l k) ^ 2) +
        (∑ k, exp (-(4 * l k))) / (64 * (∑ k, l k) ^ 2) := by
    rw [M.variance_genomeIBD hl, hsum1]
    field_simp
  have hE4pos : 0 < ∑ k, exp (-(4 * l k)) :=
    Finset.sum_pos (fun k _ => exp_pos _) Finset.univ_nonempty
  have hE4le : ∑ k, exp (-(4 * l k)) ≤ Fintype.card ι := by
    rw [hn]
    exact Finset.sum_le_sum fun k _ => exp_le_one_iff.2 (by linarith [hl k])
  have hE8pos : 0 < ∑ k, (8 * exp (-(4 * l k)) + exp (-(8 * l k))) :=
    Finset.sum_pos (fun k _ => by positivity) Finset.univ_nonempty
  have hE8le : ∑ k, (8 * exp (-(4 * l k)) + exp (-(8 * l k))) ≤ 9 * Fintype.card ι := by
    rw [hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h4 := exp_le_one_iff.2 (show -(4 * l k) ≤ 0 by linarith [hl k])
    have h8 := exp_le_one_iff.2 (show -(8 * l k) ≤ 0 by linarith [hl k])
    linarith
  -- the genome-wide variance of the IBD2 proportion
  have hsum2 : ∑ k, l k ^ 2 * Var[M.chromosomeIBD2 k; μ] =
      1 / 16 * (5 / 4 * ∑ k, l k - 1 / 2 * ∑ k, haldane (2 * l k) -
        1 / 16 * ∑ k, haldane (4 * l k)) := by
    have h : ∀ k, l k ^ 2 * Var[M.chromosomeIBD2 k; μ] =
        1 / 16 * (5 / 4 * l k - 1 / 2 * haldane (2 * l k) - 1 / 16 * haldane (4 * l k)) := by
      intro k
      rw [M.variance_chromosomeIBD2 k (hl k)]
      have := (hl k).ne'
      field_simp
    simp_rw [h, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hV2a : Var[M.genomeIBD2; μ] = 1 / (16 * (∑ k, l k) ^ 2) * (5 / 4 * ∑ k, l k -
      1 / 2 * ∑ k, haldane (2 * l k) - 1 / 16 * ∑ k, haldane (4 * l k)) := by
    rw [M.variance_genomeIBD2 hl, hsum2]
    field_simp
  have hV2b : Var[M.genomeIBD2; μ] = 5 / (64 * ∑ k, l k) -
      9 * (Fintype.card ι : ℝ) / (512 * (∑ k, l k) ^ 2) +
      (∑ k, (8 * exp (-(4 * l k)) + exp (-(8 * l k)))) / (512 * (∑ k, l k) ^ 2) := by
    have h2 : ∑ k, haldane (2 * l k) = ∑ k, (1 - exp (-(4 * l k))) / 2 :=
      Finset.sum_congr rfl fun k _ => by rw [haldane_mul]; ring_nf
    have h4 : ∑ k, haldane (4 * l k) = ∑ k, (1 - exp (-(8 * l k))) / 2 :=
      Finset.sum_congr rfl fun k _ => by rw [haldane_mul]; ring_nf
    rw [hV2a, h2, h4, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hn]
    field_simp
    ring
  refine ⟨fun k x hx => ⟨M.integral_ibdProportion k hx, M.variance_ibdProportion k hx, ?_⟩,
    fun k x hx y hy => ⟨M.cov_ibdPat k hx hy, M.cov_ibdMat k hx hy, ?_⟩,
    fun k => ⟨M.variance_chromosomeIBD k (hl k), ?_⟩,
    ⟨M.variance_genomeIBD hl, hV1, ?_, ?_⟩, ?_,
    fun k x hx => ⟨M.integral_ibd2 k hx, M.variance_ibd2 k hx⟩,
    fun k x hx y hy => ⟨M.cond_ibd2 k hx hy, M.cov_ibd2 k hx hy, ?_⟩,
    fun k => M.variance_chromosomeIBD2 k (hl k), ⟨hV2a, hV2b, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨M.cov_genomeIBD_genomeIBD2 hl, ?_, ?_, ?_⟩⟩
  · rw [M.variance_ibdProportion k hx]
    exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [one_sub_two_mul_haldane_sq]
  · rw [M.variance_chromosomeIBD k (hl k), haldane_mul]
    have := (hl k).ne'
    have h4 : -(2 * 2 * l k) = -(4 * l k) := by ring
    rw [h4]
    field_simp
    ring
  · rw [hV1]
    have : 0 < (∑ k, exp (-(4 * l k))) / (64 * (∑ k, l k) ^ 2) := by positivity
    linarith
  · rw [hV1]
    have : (∑ k, exp (-(4 * l k))) / (64 * (∑ k, l k) ^ 2) ≤
        (Fintype.card ι : ℝ) / (64 * (∑ k, l k) ^ 2) :=
      div_le_div_of_nonneg_right hE4le (by positivity)
    linarith
  · exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [M.cov_ibd2 k hx hy]
    have h := one_sub_two_mul_haldane_sq |x - y|
    have h8 := exp_neg_four_mul_sq |x - y|
    rw [← h8, ← h]
    ring
  · rw [hV2b]
    have : 0 < (∑ k, (8 * exp (-(4 * l k)) + exp (-(8 * l k)))) / (512 * (∑ k, l k) ^ 2) := by
      positivity
    linarith
  · rw [hV2b]
    have : (∑ k, (8 * exp (-(4 * l k)) + exp (-(8 * l k)))) / (512 * (∑ k, l k) ^ 2) ≤
        9 * (Fintype.card ι : ℝ) / (512 * (∑ k, l k) ^ 2) :=
      div_le_div_of_nonneg_right hE8le (by positivity)
    linarith
  · norm_num
  · norm_num
  · rw [M.cov_genomeIBD_genomeIBD2 hl]
    have hnn : 0 ≤ Var[M.genomeIBD; μ] := variance_nonneg _ _
    set Va := Var[M.genomeIBD; μ]
    rcases hnn.eq_or_lt with h | h
    · rw [← h]
      simp
    · have hs : √Va ≠ 0 := (Real.sqrt_pos.2 h).ne'
      have hVa : Va = √Va * √Va := (Real.mul_self_sqrt h.le).symm
      calc Va / (√Va * √Var[M.genomeIBD2; μ])
          = (√Va * √Va) / (√Va * √Var[M.genomeIBD2; μ]) := by rw [← hVa]
        _ = √Va / √Var[M.genomeIBD2; μ] := mul_div_mul_left _ _ hs
  · exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end FullSibHaldaneModel

end Domains.Biology.StatisticalGenetics.FullSibIBD
