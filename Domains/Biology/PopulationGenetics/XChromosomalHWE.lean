/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hardy–Weinberg equilibrium at an X-chromosomal SNP: the distance and the test statistic

At a diallelic X-chromosomal locus with alleles `A` and `a`, females carry the genotypes `AA`,
`Aa` and `aa` with probabilities `π 0`, `π 1` and `π 2` (`π : Fin 3 → ℝ`), and males carry `A`
with probability `pY`. Hardy–Weinberg equilibrium on the X chromosome (`IsXHWE`) asks both for
Hardy–Weinberg proportions in females, `π 1 ^ 2 = 4 π 0 π 2`, and for equal allele frequencies
in the sexes, `p₁ = pY` with `p₁ = π 0 + π 1 / 2` (`femaleAlleleFreq`). Wellek and Ziegler
measure the departure from it by two signed components, the log relative excess heterozygosity
in females (`femaleDiseq`) and the log odds ratio of `A` between the sexes (`sexDiseq`), and by
their Euclidean norm `Δ` (`diseqDist`). The goodness-of-fit problem is the equivalence problem
`Δ ≥ ε` against `Δ < ε` (`EquivNull`, `EquivAlt`), with the margin `ε = √2 log 1.4`
(`margin`).

The asymptotic variances of the plug-in estimators of the two components and of `Δ`, for a
proportion `lam` of females among the sampled individuals, are `femaleVar`, `sexVar` and
`distVar`. The plug-in estimators from `x` female genotype counts out of `n₁` and `y` male `A`
alleles out of `n₂` are `freqHat`, `freqYHat` and `distHat`, the plug-in estimator of the
variance of `Δ` is `distVarHat`, and the test rejects the null hypothesis when the upper
confidence bound `Δ̂ + z τ̂ / √(n₁ + n₂)` lies below the margin (`Rejects`). Their asymptotic
behaviour is in `Domains.Biology.PopulationGenetics.XChromosomalHWEAsymptotics`.

## Main definitions

* `femaleAlleleFreq`, `IsXHWE`: the allele frequency `p₁` of `A` in females, and
  Hardy–Weinberg equilibrium on the X chromosome.
* `femaleDiseq`, `sexDiseq`, `diseqDist`: the signed components `Δ_f^±` and `Δ_m^±` and the
  distance `Δ`.
* `EquivNull`, `EquivAlt`, `margin`: the hypotheses of the equivalence problem and the margin.
* `femaleGenotypeLaw`: the female genotype law as a law of ordered allele pairs.
* `femaleVar`, `sexVar`, `distVar`: the asymptotic variances `σ_f²`, `σ_m²` and `τ²`.
* `freqHat`, `freqYHat`, `distHat`, `distVarHat`, `Rejects`: the plug-in estimators and the
  test.

## Main results

* `hwDeviation_femaleGenotypeLaw`: for nonnegative `π` summing to `1`, the deviation of the
  female genotype law from Hardy–Weinberg proportions is `π 0 π 2 - π 1 ^ 2 / 4`.
* `femaleDiseq_eq_zero_iff`, `sexDiseq_eq_zero_iff`, `diseqDist_eq_zero_iff`: for positive `π`
  summing to `1` and `0 < pY < 1` (for the sex component, `0 < p₁ < 1` and `0 < pY < 1`), the
  female component vanishes exactly at Hardy–Weinberg proportions in females, the sex component
  exactly at equal allele frequencies in the sexes, and the distance exactly at Hardy–Weinberg
  equilibrium on the X chromosome.
* `abs_margin_sub_lt`: `ε = √2 log 1.4` lies within `0.005` of `0.48`.

## Implementation notes

The genotype probabilities are a vector `π : Fin 3 → ℝ`, indexed `0, 1, 2` for `AA`, `Aa`, `aa`;
the source indexes them `1, 2, 3` and calls the alleles `A` and `B`. The source states its
definitions for the genotype frequencies of females, the frequency `p_Y` of `A` among males, the
limit `λ ∈ (0, 1)` of the proportion of females among the sampled individuals, and the counts of
samples of `n₁` females and `n₂` males. The definitions here take arbitrary real numbers and
counts, with `log x` read as `log |x|` for `x < 0`, `log 0` read as `0` and a quotient by `0` read
as `0`; the results that need positive probabilities assume them. The logit of the source's `Δ_m`
is written out as `log p - log (1 - p)`, as the source does. The source displays Eq. (14) with the
factor `(1 + π₂/2)²` in the denominator of its last term; the delta method gives
`p₁² = (π₁ + π₂/2)²` there, and `sexVar` is that variance, which
`Domains.Biology.PopulationGenetics.XChromosomalHWEAsymptotics.tendstoInDistribution_diseqHat`
identifies as the limit variance.

## References

* S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
  SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, the version of record
  (CC BY 4.0) read on PubMed Central (PMC6383894): Materials and methods, "Mathematical notation
  and formulation of the testing problem", Eqs. (7)–(9), and "Interval estimation and testing
  procedure", Eqs. (10)–(19).
-/

@[expose] public section

open Finset
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (hwDeviation gamete gamete_apply)

namespace Domains.Biology.PopulationGenetics.XChromosomalHWE

/-! ### The distance from Hardy–Weinberg equilibrium -/

/-- **Female allele frequency at an X-chromosomal SNP.** For `π : Fin 3 → ℝ`,
`femaleAlleleFreq π = π 0 + π 1 / 2`.

Source: introduced here, for the parameter `p₁ = π₁ + π₂/2` of S. Wellek and A. Ziegler, *Testing
for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*, PLoS ONE
14(2) (2019) e0212344 (Materials and methods, before Eq. (8)), which is stated there for the
genotype frequencies `π₁, π₂, π₃` of `AA`, `AB` and `BB` among females. -/
noncomputable def femaleAlleleFreq (π : Fin 3 → ℝ) : ℝ :=
  π 0 + π 1 / 2

/-- **Hardy–Weinberg equilibrium on the X chromosome.** For `π : Fin 3 → ℝ` and `pY : ℝ`,
`IsXHWE π pY` holds when `π 1 ^ 2 = 4 π 0 π 2` and `femaleAlleleFreq π = pY`.

Source: introduced here, for Hardy–Weinberg equilibrium at an X-chromosomal SNP in S. Wellek and
A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal SNP to the
Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344 (Materials and methods, "Mathematical notation
and formulation of the testing problem": perfect HWE among females, and a frequency of `A` among
males equal to the one holding for females under perfect HWE), which is stated there for the
genotype frequencies `π₁, π₂, π₃` among females and the frequency `p_Y` of `A` among males. -/
def IsXHWE (π : Fin 3 → ℝ) (pY : ℝ) : Prop :=
  π 1 ^ 2 = 4 * π 0 * π 2 ∧ femaleAlleleFreq π = pY

/-- **The female component `Δ_f^±` of X-chromosomal disequilibrium.** For `π : Fin 3 → ℝ`,
`femaleDiseq π = log (π 1) - (log (π 0) + log (π 2)) / 2 - log 2`, with `log x` read as `log |x|`
for `x < 0` and `log 0` read as `0`.

Source: introduced here, for the signed version `Δ_f^±` of the distance `Δ_f` of S. Wellek and
A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal SNP to the
Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344 (Materials and methods, Eq. (7), and the
signed versions after Eq. (9)), which is stated there for the genotype frequencies `π₁, π₂, π₃`
among females. -/
noncomputable def femaleDiseq (π : Fin 3 → ℝ) : ℝ :=
  Real.log (π 1) - (Real.log (π 0) + Real.log (π 2)) / 2 - Real.log 2

/-- **The sex component `Δ_m^±` of X-chromosomal disequilibrium.** For `π : Fin 3 → ℝ` and `pY : ℝ`,
with `p₁ = femaleAlleleFreq π`, `sexDiseq π pY = log p₁ - log (1 - p₁) - log pY + log (1 - pY)`,
with `log x` read as `log |x|` for `x < 0` and `log 0` read as `0`.

Source: introduced here, for the signed version `Δ_m^±` of the distance `Δ_m` of S. Wellek and
A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal SNP to the
Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344 (Materials and methods, Eq. (8), and the
signed versions after Eq. (9)), which is stated there for the frequencies `p₁ = π₁ + π₂/2` and `p_Y`
of `A` among females and among males. -/
noncomputable def sexDiseq (π : Fin 3 → ℝ) (pY : ℝ) : ℝ :=
  Real.log (femaleAlleleFreq π) - Real.log (1 - femaleAlleleFreq π) - Real.log pY +
    Real.log (1 - pY)

/-- **The distance `Δ` from Hardy–Weinberg equilibrium on the X chromosome.** For `π : Fin 3 → ℝ`
and `pY : ℝ`, `diseqDist π pY = √(femaleDiseq π ^ 2 + sexDiseq π pY ^ 2)`.

Source: introduced here, for the aggregate distance `Δ` of S. Wellek and A. Ziegler, *Testing for
goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*, PLoS ONE
14(2) (2019) e0212344 (Materials and methods, the left-hand side of Eq. (9), and `Δ` after it),
which is stated there for the genotype frequencies `π₁, π₂, π₃` among females and the frequency
`p_Y` of `A` among males. -/
noncomputable def diseqDist (π : Fin 3 → ℝ) (pY : ℝ) : ℝ :=
  √(femaleDiseq π ^ 2 + sexDiseq π pY ^ 2)

/-- **The null hypothesis of the X-chromosomal equivalence problem.** For `ε : ℝ`,
`EquivNull ε π pY` holds when `ε ≤ diseqDist π pY`.

Source: introduced here, for the null hypothesis `H₀ : Δ ≥ ε` of S. Wellek and A. Ziegler, *Testing
for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*, PLoS ONE
14(2) (2019) e0212344 (Materials and methods, Eq. (17)), which is stated there for a margin `ε > 0`,
the genotype frequencies among females and the frequency `p_Y` of `A` among males. -/
def EquivNull (ε : ℝ) (π : Fin 3 → ℝ) (pY : ℝ) : Prop :=
  ε ≤ diseqDist π pY

/-- **The alternative hypothesis of the X-chromosomal equivalence problem.** For `ε : ℝ`,
`EquivAlt ε π pY` holds when `diseqDist π pY < ε`.

Source: introduced here, for the alternative hypothesis `H₁ : Δ < ε` of S. Wellek and A. Ziegler,
*Testing for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*,
PLoS ONE 14(2) (2019) e0212344 (Materials and methods, Eqs. (9) and (17)), which is stated there for
a margin `ε > 0`, the genotype frequencies among females and the frequency `p_Y` of `A` among males.
-/
def EquivAlt (ε : ℝ) (π : Fin 3 → ℝ) (pY : ℝ) : Prop :=
  diseqDist π pY < ε

/-- **The X-chromosomal equivalence margin.** `margin = √2 log 1.4`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods, the end of
"Mathematical notation and formulation of the testing problem": `ε = √2 log(1.4) ≈ 0.48`. -/
noncomputable def margin : ℝ :=
  √2 * Real.log 1.4

/-- **The X-chromosomal equivalence margin is about `0.48`.** `|√2 log 1.4 - 0.48| < 0.005`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods, the end of
"Mathematical notation and formulation of the testing problem": `ε = √2 log(1.4) ≈ 0.48`; the bound
and its proof are derived here. -/
theorem abs_margin_sub_lt : |margin - 0.48| < 0.005 := by
  have hlog_lo : (0.336 : ℝ) < Real.log 1.4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := Real.exp_bound (x := 0.336) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num [abs_of_pos] at h
    linarith [(abs_le.1 h).2]
  have hlog_hi : Real.log 1.4 < (0.34 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := 0.34) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hs_lo : (1.414 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs_hi : √2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlo : (0.475 : ℝ) < margin := by
    rw [margin]
    nlinarith
  have hhi : margin < (0.485 : ℝ) := by
    rw [margin]
    nlinarith [Real.sqrt_nonneg 2]
  rw [abs_lt]
  constructor <;> linarith

/-! ### The female genotype law and Hardy–Weinberg proportions -/

private theorem sum_bool_bool {M : Type*} [AddCommMonoid M] (f : Bool × Bool → M) :
    ∑ g, f g = f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  abel

/-- **The female genotype law at an X-chromosomal SNP.** For female genotype probabilities `π`
(nonnegative, summing to `1`), the law of the ordered pair of a female's two alleles (`true` for
`A`), with masses `π 0` at `(A, A)`, `π 2` at `(a, a)` and `π 1 / 2` at each of `(A, a)` and
`(a, A)`.

Source: introduced here, for the female genotype distribution of S. Wellek and A. Ziegler, *Testing
for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*, PLoS ONE
14(2) (2019) e0212344 (Materials and methods, the genotype proportions `π₁, π₂, π₃` of `AA`, `AB`
and `BB` among females), which is stated there for unordered genotypes. -/
noncomputable def femaleGenotypeLaw (π : Fin 3 → ℝ) (h0 : ∀ j, 0 ≤ π j)
    (h1 : ∑ j, π j = 1) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun g => ENNReal.ofReal
      (if g = (true, true) then π 0 else if g = (false, false) then π 2 else π 1 / 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => by
      split_ifs
      · exact h0 0
      · exact h0 2
      · linarith [h0 1]]
    rw [sum_bool_bool]
    simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_self, and_false,
      false_and, ite_true, ite_false]
    rw [Fin.sum_univ_three] at h1
    rw [← ENNReal.ofReal_one]
    congr 1
    linarith)

private theorem femaleGenotypeLaw_toReal {π : Fin 3 → ℝ} (h0 : ∀ j, 0 ≤ π j)
    (h1 : ∑ j, π j = 1) :
    (femaleGenotypeLaw π h0 h1 (true, true)).toReal = π 0 ∧
      (femaleGenotypeLaw π h0 h1 (true, false)).toReal = π 1 / 2 ∧
      (femaleGenotypeLaw π h0 h1 (false, true)).toReal = π 1 / 2 ∧
      (femaleGenotypeLaw π h0 h1 (false, false)).toReal = π 2 := by
  have h12 : 0 ≤ π 1 / 2 := by linarith [h0 1]
  simp only [femaleGenotypeLaw, PMF.ofFintype_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ENNReal.toReal_ofReal, h0, h12]

/-- **Female deviation from Hardy–Weinberg proportions at an X-chromosomal SNP.** For female
genotype probabilities `π` (nonnegative, summing to `1`), the deviation `D = P(AA) - p₁²` of the
female genotype law from Hardy–Weinberg proportions is `π 0 π 2 - π 1 ^ 2 / 4`, and the allele
frequency of `A` it uses is `femaleAlleleFreq π`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods,
"Mathematical notation and formulation of the testing problem": perfect HWE in females holds exactly
on the HWE curve; the identity and its proof are derived here. -/
theorem hwDeviation_femaleGenotypeLaw {π : Fin 3 → ℝ} (h0 : ∀ j, 0 ≤ π j)
    (h1 : ∑ j, π j = 1) :
    (gamete (femaleGenotypeLaw π h0 h1) true).toReal = femaleAlleleFreq π ∧
      hwDeviation (femaleGenotypeLaw π h0 h1) = π 0 * π 2 - π 1 ^ 2 / 4 := by
  have hg : (gamete (femaleGenotypeLaw π h0 h1) true).toReal = femaleAlleleFreq π := by
    rw [gamete_apply]
    rw [ENNReal.toReal_add (by simp [ENNReal.mul_eq_top, PMF.apply_ne_top])
      (by simp [ENNReal.mul_eq_top, PMF.apply_ne_top]), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _,
      ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
    obtain ⟨hTT, hTF, hFT, hFF⟩ := femaleGenotypeLaw_toReal h0 h1
    simp only [Fintype.sum_bool, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [hTT, hTF, hFT, femaleAlleleFreq]
    ring
  refine ⟨hg, ?_⟩
  rw [hwDeviation, hg, (femaleGenotypeLaw_toReal h0 h1).1, femaleAlleleFreq]
  rw [Fin.sum_univ_three] at h1
  have h2 : π 2 = 1 - π 0 - π 1 := by linarith
  rw [h2]
  ring

/-- **The X-chromosomal female component vanishes exactly at Hardy–Weinberg proportions.** For
positive female genotype probabilities `π` summing to `1`, the following are equivalent:
`Δ_f^± = 0`; the deviation of the female genotype law from Hardy–Weinberg proportions vanishes;
`π 1 ^ 2 = 4 π 0 π 2`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods, before
Eq. (7): the relative excess heterozygosity is `1` in a population in perfect HWE; the equivalences
and their proofs are derived here. -/
theorem femaleDiseq_eq_zero_iff {π : Fin 3 → ℝ} (hπ : ∀ j, 0 < π j) (h1 : ∑ j, π j = 1) :
    (femaleDiseq π = 0 ↔ hwDeviation (femaleGenotypeLaw π (fun j => (hπ j).le) h1) = 0) ∧
      (femaleDiseq π = 0 ↔ π 1 ^ 2 = 4 * π 0 * π 2) := by
  have hD := (hwDeviation_femaleGenotypeLaw (fun j => (hπ j).le) h1).2
  have key : femaleDiseq π = 0 ↔ π 1 ^ 2 = 4 * π 0 * π 2 := by
    have h0 := hπ 0
    have h1' := hπ 1
    have h2 := hπ 2
    have hlog : femaleDiseq π = (Real.log (π 1 ^ 2) - Real.log (4 * π 0 * π 2)) / 2 := by
      rw [femaleDiseq, Real.log_pow, Real.log_mul (by positivity) h2.ne',
        Real.log_mul (by norm_num) h0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [hlog, div_eq_zero_iff, sub_eq_zero]
    simp only [two_ne_zero, or_false]
    exact ⟨fun h => Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity))
      (Set.mem_Ioi.2 (by positivity)) h, fun h => by rw [h]⟩
  refine ⟨?_, key⟩
  rw [key, hD, sub_eq_zero]
  constructor <;> intro h <;> linarith

/-- **The X-chromosomal sex component vanishes exactly at equal allele frequencies.** If the allele
frequency `p₁ = femaleAlleleFreq π` of `A` in females and the probability `pY` of `A` in males both
lie in `(0, 1)`, then `Δ_m^± = 0` if and only if `p₁ = pY`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods, Eq. (8):
`Δ_m` measures the distance between two binomial distributions by their log odds ratio; the
equivalence and its proof are derived here. -/
theorem sexDiseq_eq_zero_iff {π : Fin 3 → ℝ} {pY : ℝ} (hp₀ : 0 < femaleAlleleFreq π)
    (hp₁ : femaleAlleleFreq π < 1) (hY₀ : 0 < pY) (hY₁ : pY < 1) :
    sexDiseq π pY = 0 ↔ femaleAlleleFreq π = pY := by
  set p := femaleAlleleFreq π with hp_def
  have hlogit : StrictMonoOn (fun q : ℝ => Real.log q - Real.log (1 - q)) (Set.Ioo 0 1) := by
    intro a ha b hb hab
    simp only
    have h1 : Real.log a < Real.log b := Real.log_lt_log ha.1 hab
    have h2 : Real.log (1 - b) < Real.log (1 - a) :=
      Real.log_lt_log (by linarith [hb.2]) (by linarith)
    linarith
  have hsx : sexDiseq π pY =
      (Real.log p - Real.log (1 - p)) - (Real.log pY - Real.log (1 - pY)) := by
    rw [sexDiseq]
    ring
  rw [hsx, sub_eq_zero]
  exact ⟨fun h => hlogit.injOn ⟨hp₀, hp₁⟩ ⟨hY₀, hY₁⟩ h, fun h => by rw [h]⟩

/-- **The X-chromosomal distance vanishes exactly at Hardy–Weinberg equilibrium.** For positive
female genotype probabilities `π` summing to `1` and `0 < pY < 1`, `Δ = 0` if and only if
`IsXHWE π pY`.

Source: S. Wellek and A. Ziegler, *Testing for goodness rather than lack of fit of an X-chromosomal
SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019) e0212344, Materials and methods, Eq. (9) and
the disc of radius `ε` centred at the origin after it; the equivalence and its proof are derived
here. -/
theorem diseqDist_eq_zero_iff {π : Fin 3 → ℝ} {pY : ℝ} (hπ : ∀ j, 0 < π j)
    (h1 : ∑ j, π j = 1) (hY₀ : 0 < pY) (hY₁ : pY < 1) :
    diseqDist π pY = 0 ↔ IsXHWE π pY := by
  have hp₀ : 0 < femaleAlleleFreq π := by
    rw [femaleAlleleFreq]
    linarith [hπ 0, hπ 1]
  have hp₁ : femaleAlleleFreq π < 1 := by
    rw [femaleAlleleFreq]
    rw [Fin.sum_univ_three] at h1
    linarith [hπ 1, hπ 2]
  rw [diseqDist, Real.sqrt_eq_zero (by positivity), IsXHWE,
    ← (femaleDiseq_eq_zero_iff hπ h1).2, ← sexDiseq_eq_zero_iff hp₀ hp₁ hY₀ hY₁]
  have hf2 := sq_nonneg (femaleDiseq π)
  have hm2 := sq_nonneg (sexDiseq π pY)
  constructor
  · intro h
    have hf : femaleDiseq π ^ 2 = 0 := by linarith
    have hm : sexDiseq π pY ^ 2 = 0 := by linarith
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 hf, pow_eq_zero_iff two_ne_zero |>.1 hm⟩
  · rintro ⟨hf, hm⟩
    rw [hf, hm]
    ring

/-! ### Asymptotic variances -/

/-- **The asymptotic variance `σ_f²` of the X-chromosomal female component.** For `π : Fin 3 → ℝ`
and `lam : ℝ`, `femaleVar π lam = ((1 - π 1) / (4 π 0 π 2) + 1 / π 1) / lam`, with a quotient by `0`
read as `0`.

Source: introduced here, for the variance `σ²_{f;λ}` of S. Wellek and A. Ziegler, *Testing for
goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*, PLoS ONE
14(2) (2019) e0212344 (Materials and methods, Proposition 1, Eq. (13)), which is stated there for
the genotype frequencies `π₁, π₂, π₃` among females and the limit `λ ∈ (0, 1)` of the proportion of
females among the sampled individuals. -/
noncomputable def femaleVar (π : Fin 3 → ℝ) (lam : ℝ) : ℝ :=
  ((1 - π 1) / (4 * π 0 * π 2) + 1 / π 1) / lam

/-- **The asymptotic variance `σ_m²` of the X-chromosomal sex component.** For `π : Fin 3 → ℝ` and
`pY lam : ℝ`, with `p₁ = femaleAlleleFreq π`,
`sexVar π pY lam = (π 0 + π 1 / 4 - p₁ ^ 2) / (lam p₁ ^ 2 (1 - p₁) ^ 2) +
1 / ((1 - lam) pY (1 - pY))`,
with a quotient by `0` read as `0`.

Source: introduced here, for the variance `σ²_{m;λ}` of S. Wellek and A. Ziegler, *Testing for
goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*, PLoS ONE
14(2) (2019) e0212344 (Materials and methods, Proposition 1, Eq. (14)), which is stated there for
the genotype frequencies `π₁, π₂, π₃` among females, the frequency `p_Y` of `A` among males and the
limit `λ ∈ (0, 1)` of the proportion of females among the sampled individuals. The source
prints Eq. (14) with the factor `(1 + π₂/2)²` in the denominator of its last term; `sexVar` has
`p₁² = (π₁ + π₂/2)²` there, the variance that the delta method gives. -/
noncomputable def sexVar (π : Fin 3 → ℝ) (pY lam : ℝ) : ℝ :=
  (π 0 + π 1 / 4 - femaleAlleleFreq π ^ 2) /
      (lam * femaleAlleleFreq π ^ 2 * (1 - femaleAlleleFreq π) ^ 2) +
    1 / ((1 - lam) * pY * (1 - pY))

/-- **The asymptotic variance `τ²` of the X-chromosomal distance.** For `π : Fin 3 → ℝ` and
`pY lam : ℝ`, `distVar π pY lam = (Δ_f^±² σ_f² + Δ_m^±² σ_m²) / (Δ_f^±² + Δ_m^±²)`, with
`Δ_f^± = femaleDiseq π`, `Δ_m^± = sexDiseq π pY`, `σ_f² = femaleVar π lam`,
`σ_m² = sexVar π pY lam`, and a quotient by `0` read as `0`.

Source: introduced here, for the variance `τ²_λ` of S. Wellek and A. Ziegler, *Testing for goodness
rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019)
e0212344 (Materials and methods, Proposition 2, Eq. (15)), which is stated there for the genotype
frequencies `π₁, π₂, π₃` among females, the frequency `p_Y` of `A` among males and the limit
`λ ∈ (0, 1)` of the proportion of females among the sampled individuals, when `Δ_f^±` or `Δ_m^±`
does not vanish. -/
noncomputable def distVar (π : Fin 3 → ℝ) (pY lam : ℝ) : ℝ :=
  (femaleDiseq π ^ 2 * femaleVar π lam + sexDiseq π pY ^ 2 * sexVar π pY lam) /
    (femaleDiseq π ^ 2 + sexDiseq π pY ^ 2)

/-! ### Plug-in estimators and the test -/

/-- **Female relative genotype frequencies at an X-chromosomal SNP.** For `n₁ : ℕ` and counts
`x : Fin 3 → ℕ`, `freqHat n₁ x j = x j / n₁`, with a quotient by `0` read as `0`.

Source: introduced here, for the relative frequencies `π̂_j = X_j / n₁` of S. Wellek and A. Ziegler,
*Testing for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*,
PLoS ONE 14(2) (2019) e0212344 (Materials and methods, Eq. (10)), which are stated there for the
genotype counts `(X₁, X₂, X₃)` of a sample of `n₁` females. -/
noncomputable def freqHat (n₁ : ℕ) (x : Fin 3 → ℕ) : Fin 3 → ℝ :=
  fun j => x j / n₁

/-- **Male relative allele frequency at an X-chromosomal SNP.** For `n₂ y : ℕ`,
`freqYHat n₂ y = y / n₂`, with a quotient by `0` read as `0`.

Source: introduced here, for the relative frequency `p̂_Y = Y / n₂` of S. Wellek and A. Ziegler,
*Testing for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*,
PLoS ONE 14(2) (2019) e0212344 (Materials and methods, Eq. (10)), which is stated there for the
number `Y` of `A` alleles in a sample of `n₂` males. -/
noncomputable def freqYHat (n₂ y : ℕ) : ℝ :=
  y / n₂

/-- **The plug-in estimator `Δ̂` of the X-chromosomal distance.** For `n₁ n₂ : ℕ`, `x : Fin 3 → ℕ`
and `y : ℕ`, `distHat n₁ n₂ x y = diseqDist (freqHat n₁ x) (freqYHat n₂ y)`.

Source: introduced here, for the plug-in estimator `Δ̂` of S. Wellek and A. Ziegler, *Testing for
goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*, PLoS ONE
14(2) (2019) e0212344 (Materials and methods, Eqs. (10)–(11)), which is stated there for the
genotype counts `(X₁, X₂, X₃)` of a sample of `n₁` females and the number `Y` of `A` alleles in a
sample of `n₂` males. -/
noncomputable def distHat (n₁ n₂ : ℕ) (x : Fin 3 → ℕ) (y : ℕ) : ℝ :=
  diseqDist (freqHat n₁ x) (freqYHat n₂ y)

/-- **The plug-in variance estimator `τ̂²` of the X-chromosomal distance.** For `n₁ n₂ : ℕ`,
`x : Fin 3 → ℕ` and `y : ℕ`,
`distVarHat n₁ n₂ x y = distVar (freqHat n₁ x) (freqYHat n₂ y) (n₁ / (n₁ + n₂))`.

Source: introduced here, for the estimator `τ̂²_{n₁,n₂}` of S. Wellek and A. Ziegler, *Testing for
goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*, PLoS ONE
14(2) (2019) e0212344 (Materials and methods, after Proposition 2: the relative frequencies in place
of the frequencies in Eq. (15) and `n₁ / (n₁ + n₂)` in place of `λ`), which is stated there for the
genotype counts of a sample of `n₁` females and the number of `A` alleles in a sample of `n₂` males.
-/
noncomputable def distVarHat (n₁ n₂ : ℕ) (x : Fin 3 → ℕ) (y : ℕ) : ℝ :=
  distVar (freqHat n₁ x) (freqYHat n₂ y) (n₁ / (n₁ + n₂))

/-- **The X-chromosomal test for goodness of fit to Hardy–Weinberg equilibrium.** For `ε z : ℝ`,
`n₁ n₂ : ℕ`, `x : Fin 3 → ℕ` and `y : ℕ`, `Rejects ε z n₁ n₂ x y` holds when
`distHat n₁ n₂ x y + z τ̂ / √(n₁ + n₂) < ε`, with `τ̂ = √(distVarHat n₁ n₂ x y)`.

Source: introduced here, for the critical region of S. Wellek and A. Ziegler, *Testing for goodness
rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model*, PLoS ONE 14(2) (2019)
e0212344 (Materials and methods, Eqs. (18)–(19)), which is stated there for `z = z_{1-α}`, a margin
`ε > 0` and data `(x₁, x₂, x₃, y)` with `x₁ + x₂ + x₃ = n₁` and `0 ≤ y ≤ n₂`. -/
def Rejects (ε z : ℝ) (n₁ n₂ : ℕ) (x : Fin 3 → ℕ) (y : ℕ) : Prop :=
  distHat n₁ n₂ x y + z * √(distVarHat n₁ n₂ x y) / √((n₁ : ℝ) + n₂) < ε

end Domains.Biology.PopulationGenetics.XChromosomalHWE
