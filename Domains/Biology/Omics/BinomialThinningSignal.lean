/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialThinning
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Signal addition to log-linear count models by binomial thinning

Gerard (2020) adds known signal to a real RNA-seq count matrix `Y = (y g n)` for genes `g` and
samples `n`, assumed to follow the log-linear model (Eq. (1))

`y g n ~ Poisson(2 ^ θ g n)`, `Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω`,

with unknown intercepts `μ`, coefficients `B₁` of observed covariates `X₁`, surrogate variables
`Z` with coefficients `A`, and unwanted variation `Ω`. Procedure 1 takes known designs `X₂`,
`X₃`, coefficients `B₂`, `B₃` and a permutation matrix `Π` of the samples, forms

`Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ`, `e g = max_n Λ g n`, `Q = Λ - e 1_Nᵀ`,

and draws `ỹ g n ∣ y g n ~ Binomial(y g n, 2 ^ q g n)`. Since `Q ≤ 0` entrywise, every
`2 ^ q g n` lies in `(0, 1]`, and by binomial thinning of a Poisson law
`ỹ g n ~ Poisson(2 ^ θ̃ g n)` with (Eqs. (12)–(15))

`Θ̃ = Θ + Q = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω`.

The thinned matrix follows the same model with the known effects `B₂`, `B₃` added and the
intercept shifted to `μ̃ = μ - e`, while `B₁`, `A`, `Z` and `Ω` are kept. The same holds for
negative binomial counts with gene-wise sizes, for mixtures of negative binomial counts (the
thinning acts on the mean of every component), and for the mean of any count law.

## Main definitions

* `logMean`: the log2 mean matrix `Θ` of Eq. (1).
* `signal`: the added signal `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ`.
* `rowMax`: the row-wise maxima `e`.
* `thinningExponent`: `Q = Λ - e 1_Nᵀ`.
* `powTwoProb`, `thinningProb`: the thinning probabilities `2 ^ q g n ∈ (0, 1]`.
* `thinnedLogMean`: the log2 mean matrix `Θ̃` of Eq. (14).

## Main results

* `thinningExponent_nonpos`, `exists_thinningExponent_eq_zero`, `rowMax_le_of_forall_le`: `Q ≤ 0`,
  each gene keeps all reads in some sample, and `e` is the least row shift with `Q ≤ 0`.
* `logMean_add_thinningExponent`, `thinnedLogMean_eq_logMean_add_signal`: Eqs. (12)–(15).
* `hasLaw_thinned_poisson`: signal addition to Poisson counts, `ỹ g n ~ Poisson(2 ^ θ̃ g n)`.
* `hasLaw_thinned_negBinomial`, `hasLaw_thinned_negBinomialMixture`: the same for negative
  binomial counts and their mixtures.
* `lintegral_thinned`: `log₂ E ỹ = θ̃` whenever `log₂ E y = θ`, for any count law.
* `thinnedLogMean_twoGroup`, `rowMax_twoGroup_of_indicator`, `hasLaw_thinned_poisson_twoGroup`:
  the two-group model, Eqs. (3)–(4).
* `thinnedLogMean_librarySize`: the library-size model, Eqs. (6)–(8).

## Implementation notes

Genes and samples are arbitrary types, samples finite; matrices are Mathlib matrices and the
permutation matrix of `σ` is `σ.permMatrix ℝ`, so `(Π X₃) n = X₃ (σ n)`. The statements hold for
every fixed permutation `σ`; Procedure 1 draws it uniformly and independently of the counts, so
they hold conditionally on the drawn permutation. `ỹ ∣ y ~ Binomial(y, b)` with `y ~ ν` is the
joint law `ν ⊗ₘ binomialKernel b` of the pair `(y, ỹ)`. Poisson rates are in `ℝ≥0` and written
`(2 : ℝ≥0) ^ θ`; negative binomial means are real, `(2 : ℝ) ^ θ`. With no samples (`N` empty) the
matrices have no entries and the maximum `e` is `0` by convention. `rowMax` is a supremum in `ℝ`
defined for any sample type; it is also `0` for infinitely many samples and a row that is not
bounded above, so the results on `Q ≤ 0` assume finitely many samples.

## References

* D. Gerard, *Data-based RNA-seq simulations by binomial thinning*, BMC Bioinformatics 21 (2020),
  206 (PMC7245910), Eqs. (1)–(15), Lemma 1, Procedure 1 and Note 1; after Lemma 1 the main text
  places its generalizations to negative binomial distributions and their mixtures in Additional
  file 1, Section S1.2.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Omics.BinomialThinningSignal

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {G N P₁ P₂ P₃ K : Type*}

/-! ### The model and the thinning design -/

/-- **Log-linear mean model of RNA-seq counts** (Gerard 2020, Eq. (1)). The `G × N` matrix of
log2 means `Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω`, with gene intercepts `μ`, a design `X₁` (`N × P₁`)
with coefficients `B₁` (`G × P₁`), surrogate variables `Z` (`N × K`) with coefficients `A`
(`G × K`), and unwanted variation `Ω` (`G × N`). In Eq. (1) the count of gene `g` in sample `n`
has mean `2 ^ Θ g n`. -/
def logMean [Fintype P₁] [Fintype K] (μ : G → ℝ) (B₁ : Matrix G P₁ ℝ) (X₁ : Matrix N P₁ ℝ)
    (A : Matrix G K ℝ) (Z : Matrix N K ℝ) (Ω : Matrix G N ℝ) : Matrix G N ℝ :=
  vecMulVec μ (fun _ => 1) + B₁ * X₁ᵀ + A * Zᵀ + Ω

/-- **Added signal** (Gerard 2020, Procedure 1, step 2). `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` for a fixed
design `X₂` (`N × P₂`) with coefficients `B₂`, a design `X₃` (`N × P₃`) whose rows are permuted,
its coefficients `B₃`, and the permutation matrix `Π = σ.permMatrix ℝ` of a permutation `σ` of
the samples. -/
def signal [Fintype N] [DecidableEq N] [Fintype P₂] [Fintype P₃] (B₂ : Matrix G P₂ ℝ)
    (X₂ : Matrix N P₂ ℝ) (B₃ : Matrix G P₃ ℝ) (X₃ : Matrix N P₃ ℝ)
    (σ : Equiv.Perm N) : Matrix G N ℝ :=
  B₂ * X₂ᵀ + B₃ * X₃ᵀ * (σ.permMatrix ℝ)ᵀ

/-- The added signal entrywise. For finitely many samples and finite design index types `P₂`,
`P₃`, `Λ g n = ∑ p, B₂ g p X₂ n p + ∑ p, B₃ g p X₃ (σ n) p`; the permuted design `Π X₃` has row
`X₃ (σ n)` in place `n`. -/
theorem signal_apply [Fintype N] [DecidableEq N] [Fintype P₂] [Fintype P₃] (B₂ : Matrix G P₂ ℝ)
    (X₂ : Matrix N P₂ ℝ) (B₃ : Matrix G P₃ ℝ) (X₃ : Matrix N P₃ ℝ) (σ : Equiv.Perm N) (g : G)
    (n : N) :
    signal B₂ X₂ B₃ X₃ σ g n = ∑ p, B₂ g p * X₂ n p + ∑ p, B₃ g p * X₃ (σ n) p := by
  rw [signal, Matrix.mul_assoc B₃, ← Matrix.transpose_mul, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul]
  simp [Matrix.mul_apply]

/-- **Row-wise maximum** (Gerard 2020, Procedure 1, step 3). `e g = ⨆ n, Λ g n`, the supremum in
`ℝ` of row `g` of `Λ`, written `max_n Λ g n` in the source. With finitely many samples, at least
one, it is the largest entry of the row (`le_rowMax`, `exists_eq_rowMax`). The conventions of
`sSup` on `ℝ` give `e g = 0` in two degenerate cases: with no samples (`N` empty), where the row
is empty, and with infinitely many samples and a row `g` that is not bounded above. -/
noncomputable def rowMax (Λ : Matrix G N ℝ) (g : G) : ℝ :=
  ⨆ n, Λ g n

/-- With finitely many samples (`N` finite), every entry `Λ g n` of row `g` is at most the row
maximum `e g`. Finiteness is needed: with infinitely many samples and a row that is not bounded
above, the supremum `e g` is `0` by the convention of `sSup` on `ℝ`, and some entry exceeds it. -/
theorem le_rowMax [Finite N] (Λ : Matrix G N ℝ) (g : G) (n : N) : Λ g n ≤ rowMax Λ g :=
  le_ciSup (Set.finite_range _).bddAbove n

/-- **The row maximum is attained.** With finitely many samples (`N` finite), at least one, some
sample `n` has `Λ g n = e g`. With infinitely many samples the supremum `e g` is `0` for a row
that is not bounded above (the convention of `sSup` on `ℝ`). -/
theorem exists_eq_rowMax [Nonempty N] [Finite N] (Λ : Matrix G N ℝ) (g : G) :
    ∃ n, Λ g n = rowMax Λ g :=
  exists_eq_ciSup_of_finite

/-- **The row maximum is the least upper bound.** With at least one sample, `e g ≤ c` for every
`c` with `Λ g n ≤ c` for all samples `n`. -/
theorem rowMax_le_of_forall_le [Nonempty N] {Λ : Matrix G N ℝ} {g : G} {c : ℝ}
    (h : ∀ n, Λ g n ≤ c) : rowMax Λ g ≤ c :=
  ciSup_le h

/-- Characterization of the row maximum by an attaining sample. With finitely many samples
(`N` finite), if `Λ g n₀ = c` and `Λ g n ≤ c` for every `n`, then `e g = c`. -/
theorem rowMax_eq_of_le [Finite N] {Λ : Matrix G N ℝ} {g : G} {c : ℝ} (n₀ : N) (h₀ : Λ g n₀ = c)
    (h : ∀ n, Λ g n ≤ c) : rowMax Λ g = c :=
  haveI : Nonempty N := ⟨n₀⟩
  le_antisymm (rowMax_le_of_forall_le h) (h₀ ▸ le_rowMax Λ g n₀)

/-- With no samples, the row maximum is `0` by convention. -/
theorem rowMax_of_isEmpty [IsEmpty N] (Λ : Matrix G N ℝ) (g : G) : rowMax Λ g = 0 :=
  Real.iSup_of_isEmpty _

/-- **Thinning exponents** (Gerard 2020, Procedure 1, step 4). `Q = Λ - e 1_Nᵀ` with the row
maxima `e = rowMax Λ`, so `Q g n = Λ g n - e g`: each row of `Λ` minus its row maximum, with the
conventions of `rowMax`. -/
noncomputable def thinningExponent (Λ : Matrix G N ℝ) : Matrix G N ℝ :=
  Λ - vecMulVec (rowMax Λ) (fun _ => 1)

@[simp]
theorem thinningExponent_apply (Λ : Matrix G N ℝ) (g : G) (n : N) :
    thinningExponent Λ g n = Λ g n - rowMax Λ g := by
  simp [thinningExponent, vecMulVec_apply]

/-- **The thinning exponents are nonpositive.** With finitely many samples (`N` finite),
`Q g n ≤ 0` for every gene and sample, so every thinning probability `2 ^ q g n` lies in `(0, 1]`.
Finiteness is needed: with infinitely many samples, a row that is not bounded above has row
maximum `e g = 0` (the convention of `sSup` on `ℝ`), and its positive entries have `Q g n > 0`. -/
theorem thinningExponent_nonpos [Finite N] (Λ : Matrix G N ℝ) (g : G) (n : N) :
    thinningExponent Λ g n ≤ 0 := by
  rw [thinningExponent_apply, sub_nonpos]
  exact le_rowMax Λ g n

/-- **Minimal thinning.** With finitely many samples (`N` finite), at least one, every gene has a
sample with `Q g n = 0`, where the thinning probability is `2 ^ 0 = 1` and every read is kept. -/
theorem exists_thinningExponent_eq_zero [Nonempty N] [Finite N] (Λ : Matrix G N ℝ) (g : G) :
    ∃ n, thinningExponent Λ g n = 0 := by
  obtain ⟨n, hn⟩ := exists_eq_rowMax Λ g
  exact ⟨n, by rw [thinningExponent_apply, hn, sub_self]⟩

/-- The binomial probability `2 ^ q` of a log2 thinning exponent `q ≤ 0`, as an element of the
unit interval `[0, 1]` (`q ≤ 0` gives `2 ^ q ≤ 1`). -/
noncomputable def powTwoProb (q : ℝ) (hq : q ≤ 0) : unitInterval :=
  ⟨(2 : ℝ) ^ q, by positivity, Real.rpow_le_one_of_one_le_of_nonpos one_le_two hq⟩

@[simp]
theorem coe_powTwoProb (q : ℝ) (hq : q ≤ 0) : (powTwoProb q hq : ℝ) = (2 : ℝ) ^ q :=
  rfl

/-- For every `q ≤ 0`, the probability `2 ^ q` is positive: no read is thinned with certainty. -/
theorem powTwoProb_pos (q : ℝ) (hq : q ≤ 0) : 0 < (powTwoProb q hq : ℝ) := by
  rw [coe_powTwoProb]
  positivity

/-- **Thinning probabilities** (Gerard 2020, Procedure 1, step 5). For finitely many samples
(`N` finite, which gives `Q ≤ 0` by `thinningExponent_nonpos`) and a `G × N` matrix `Λ` with row
maxima `e = rowMax Λ` and thinning exponents `Q = Λ - e 1_Nᵀ`, the probability
`2 ^ q g n = 2 ^ (Λ g n - e g)` in `[0, 1]` with which each read of gene `g` in sample `n` is
kept. -/
noncomputable def thinningProb [Finite N] (Λ : Matrix G N ℝ) (g : G) (n : N) : unitInterval :=
  powTwoProb (thinningExponent Λ g n) (thinningExponent_nonpos Λ g n)

@[simp]
theorem coe_thinningProb [Finite N] (Λ : Matrix G N ℝ) (g : G) (n : N) :
    (thinningProb Λ g n : ℝ) = (2 : ℝ) ^ (Λ g n - rowMax Λ g) := by
  rw [thinningProb, coe_powTwoProb, thinningExponent_apply]

/-- **Log-linear mean model of the thinned counts** (Gerard 2020, Eq. (14)). The `G × N` matrix
`Θ̃ = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω`, where `Π = σ.permMatrix ℝ` is the
permutation matrix of a permutation `σ` of the samples (row `n` of `Π X₃` is `X₃ (σ n)`, by
`signal_apply`) and `e = rowMax Λ` holds the row maxima, written `max_n Λ g n` in the source, of
the added signal `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ`. -/
noncomputable def thinnedLogMean [Fintype N] [DecidableEq N] [Fintype P₁] [Fintype P₂]
    [Fintype P₃] [Fintype K]
    (μ : G → ℝ) (B₁ : Matrix G P₁ ℝ) (X₁ : Matrix N P₁ ℝ)
    (A : Matrix G K ℝ) (Z : Matrix N K ℝ) (Ω : Matrix G N ℝ) (B₂ : Matrix G P₂ ℝ)
    (X₂ : Matrix N P₂ ℝ) (B₃ : Matrix G P₃ ℝ) (X₃ : Matrix N P₃ ℝ) (σ : Equiv.Perm N) :
    Matrix G N ℝ :=
  vecMulVec (μ - rowMax (signal B₂ X₂ B₃ X₃ σ)) (fun _ => 1) + B₁ * X₁ᵀ + B₂ * X₂ᵀ +
    B₃ * X₃ᵀ * (σ.permMatrix ℝ)ᵀ + A * Zᵀ + Ω

/-! ### Log-linear addition -/

/-- **Thinning adds the signal on the log scale** (Gerard 2020, Eqs. (12)–(14)). Let
`Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω` be the log2 mean matrix, `Π = σ.permMatrix ℝ` the permutation
matrix of a permutation `σ` of the samples (so `(Π X₃) n = X₃ (σ n)`),
`Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added signal, `e g = max_n Λ g n` its row maxima and
`Q = Λ - e 1_Nᵀ` the thinning exponents. Then
`Θ + Q = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω = Θ̃`.

Here the samples `N`, the design columns `P₁`, `P₂`, `P₃` and the surrogate variables `K` range
over finite types, and the genes `G` over any type.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Eqs. (12)–(14). -/
theorem logMean_add_thinningExponent [Fintype N] [DecidableEq N] [Fintype P₁] [Fintype P₂]
    [Fintype P₃] [Fintype K]
    (μ : G → ℝ) (B₁ : Matrix G P₁ ℝ) (X₁ : Matrix N P₁ ℝ)
    (A : Matrix G K ℝ) (Z : Matrix N K ℝ) (Ω : Matrix G N ℝ) (B₂ : Matrix G P₂ ℝ)
    (X₂ : Matrix N P₂ ℝ) (B₃ : Matrix G P₃ ℝ) (X₃ : Matrix N P₃ ℝ) (σ : Equiv.Perm N) :
    logMean μ B₁ X₁ A Z Ω + thinningExponent (signal B₂ X₂ B₃ X₃ σ) =
      thinnedLogMean μ B₁ X₁ A Z Ω B₂ X₂ B₃ X₃ σ := by
  ext g n
  simp only [logMean, thinnedLogMean, thinningExponent, signal, Matrix.add_apply, Matrix.sub_apply,
    vecMulVec_apply, Pi.sub_apply]
  ring

/-- **The thinned counts follow the same model** (Gerard 2020, Eq. (15)). Let
`Π = σ.permMatrix ℝ` be the permutation matrix of a permutation `σ` of the samples (so
`(Π X₃) n = X₃ (σ n)`), `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added signal and `e g = max_n Λ g n` its row
maxima. Then `Θ̃ = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω` equals
`μ̃ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω + Λ` with `μ̃ = μ - e`: the log-linear model
`μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω` with a new intercept, plus the known added signal; the unknown `B₁`,
`A`, `Z` and `Ω` are unchanged.

Here the samples `N`, the design columns `P₁`, `P₂`, `P₃` and the surrogate variables `K` range
over finite types, and the genes `G` over any type.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Eq. (15). -/
theorem thinnedLogMean_eq_logMean_add_signal [Fintype N] [DecidableEq N] [Fintype P₁] [Fintype P₂]
    [Fintype P₃] [Fintype K]
    (μ : G → ℝ) (B₁ : Matrix G P₁ ℝ)
    (X₁ : Matrix N P₁ ℝ) (A : Matrix G K ℝ) (Z : Matrix N K ℝ) (Ω : Matrix G N ℝ)
    (B₂ : Matrix G P₂ ℝ) (X₂ : Matrix N P₂ ℝ) (B₃ : Matrix G P₃ ℝ) (X₃ : Matrix N P₃ ℝ)
    (σ : Equiv.Perm N) :
    thinnedLogMean μ B₁ X₁ A Z Ω B₂ X₂ B₃ X₃ σ =
      logMean (μ - rowMax (signal B₂ X₂ B₃ X₃ σ)) B₁ X₁ A Z Ω + signal B₂ X₂ B₃ X₃ σ := by
  ext g n
  simp only [logMean, thinnedLogMean, signal, Matrix.add_apply]
  ring

/-! ### Thinning one entry -/

/-- **Poisson thinning on the log2 scale.** For every real `θ` and every `q ≤ 0`, thinning
`Poisson(2 ^ θ)` with probability `2 ^ q` gives `Poisson(2 ^ (θ + q))`. -/
theorem binomialThinning_poissonMeasure_two_rpow (θ q : ℝ) (hq : q ≤ 0) :
    binomialThinning (powTwoProb q hq) (poissonMeasure ((2 : ℝ≥0) ^ θ)) =
      poissonMeasure ((2 : ℝ≥0) ^ (θ + q)) := by
  rw [binomialThinning_poissonMeasure]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, unitInterval.coe_toNNReal, coe_powTwoProb, NNReal.coe_rpow,
    NNReal.coe_rpow, NNReal.coe_ofNat, Real.rpow_add two_pos, mul_comm]

/-- **Negative binomial thinning on the log2 scale.** For size `φ > 0`, every real `θ` and every
`q ≤ 0`, thinning the negative binomial law with size `φ` and mean `2 ^ θ` with probability
`2 ^ q` gives the negative binomial law with size `φ` and mean `2 ^ (θ + q)`. -/
theorem binomialThinning_negBinomialMeasure_two_rpow {φ : ℝ} (hφ : 0 < φ) (θ q : ℝ)
    (hq : q ≤ 0) :
    binomialThinning (powTwoProb q hq) (negBinomialMeasure φ ((2 : ℝ) ^ θ)) =
      negBinomialMeasure φ ((2 : ℝ) ^ (θ + q)) := by
  rw [binomialThinning_negBinomialMeasure hφ (by positivity), coe_powTwoProb,
    ← Real.rpow_add two_pos, add_comm q θ]

/-- **Negative binomial mixture thinning on the log2 scale.** For weights `w i ∈ [0, ∞]`, sizes
`φ i > 0`, log2 means `θ i` and `q ≤ 0`, thinning the mixture `∑ i, w i • NB(φ i, 2 ^ θ i)` with
probability `2 ^ q` gives `∑ i, w i • NB(φ i, 2 ^ (θ i + q))`. -/
theorem binomialThinning_negBinomialMixture_two_rpow {ι : Type*} (w : ι → ℝ≥0∞) {φ : ι → ℝ}
    (hφ : ∀ i, 0 < φ i) (θ : ι → ℝ) (q : ℝ) (hq : q ≤ 0) :
    binomialThinning (powTwoProb q hq)
        (Measure.sum fun i => w i • negBinomialMeasure (φ i) ((2 : ℝ) ^ θ i)) =
      Measure.sum fun i => w i • negBinomialMeasure (φ i) ((2 : ℝ) ^ (θ i + q)) := by
  rw [binomialThinning_sum_smul_negBinomialMeasure _ w hφ (fun i => by positivity)]
  congr 1
  funext i
  rw [coe_powTwoProb, ← Real.rpow_add two_pos, add_comm q (θ i)]

/-! ### Signal addition: laws and means of the thinned counts -/

/-- **Signal addition to Poisson log-linear counts by binomial thinning** (Gerard 2020, Lemma 1,
Procedure 1 and Eqs. (12)–(15)). Let the count `Y g n` of gene `g` in sample `n` be
`Poisson(2 ^ θ g n)` with `Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω`. Let `Π = σ.permMatrix ℝ` be the
permutation matrix of a permutation `σ` of the samples (so `(Π X₃) n = X₃ (σ n)`),
`Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added signal, `e g = max_n Λ g n` its row maxima and
`Q = Λ - e 1_Nᵀ` the thinning exponents, and let the thinned count `Y' g n` satisfy
`Y' g n ∣ Y g n ~ Binomial(Y g n, 2 ^ q g n)`; that is, `(Y g n, Y' g n)` has joint law
`Poisson(2 ^ θ g n) ⊗ₘ binomialKernel (2 ^ q g n)`. Then `Y' g n ~ Poisson(2 ^ θ̃ g n)` with
`Θ̃ = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω`. The permutation `σ` is fixed, so
the conclusion holds conditionally on a permutation drawn independently of the counts.

Here the samples `N`, the design columns `P₁`, `P₂`, `P₃` and the surrogate variables `K` range
over finite types, and the genes `G` over any type.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Eqs. (1), (2), (12)–(15), Lemma 1 and Procedure 1. -/
theorem hasLaw_thinned_poisson [Fintype N] [DecidableEq N] [Fintype P₁] [Fintype P₂]
    [Fintype P₃] [Fintype K]
    {S : Type*} {mS : MeasurableSpace S} {P : Measure S}
    (μ : G → ℝ) (B₁ : Matrix G P₁ ℝ) (X₁ : Matrix N P₁ ℝ) (A : Matrix G K ℝ)
    (Z : Matrix N K ℝ) (Ω : Matrix G N ℝ) (B₂ : Matrix G P₂ ℝ) (X₂ : Matrix N P₂ ℝ)
    (B₃ : Matrix G P₃ ℝ) (X₃ : Matrix N P₃ ℝ) (σ : Equiv.Perm N) {Y Y' : G → N → S → ℕ}
    (h : ∀ g n, HasLaw (fun ω => (Y g n ω, Y' g n ω))
      (poissonMeasure ((2 : ℝ≥0) ^ logMean μ B₁ X₁ A Z Ω g n) ⊗ₘ
        binomialKernel (thinningProb (signal B₂ X₂ B₃ X₃ σ) g n)) P) (g : G) (n : N) :
    HasLaw (Y' g n)
      (poissonMeasure ((2 : ℝ≥0) ^ thinnedLogMean μ B₁ X₁ A Z Ω B₂ X₂ B₃ X₃ σ g n)) P := by
  have h' := hasLaw_binomialThinning (h g n)
  rw [thinningProb, binomialThinning_poissonMeasure_two_rpow] at h'
  rwa [← logMean_add_thinningExponent, Matrix.add_apply]

/-- **Signal addition to negative binomial log-linear counts by binomial thinning** (Gerard 2020,
Procedure 1 with the negative binomial generalization of Lemma 1). Let `Y g n` be negative
binomial with size `φ g > 0` and mean `2 ^ θ g n`, where `Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω`. Let
`Π = σ.permMatrix ℝ` be the permutation matrix of a permutation `σ` of the samples (so
`(Π X₃) n = X₃ (σ n)`), `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added signal, `e g = max_n Λ g n` its row
maxima and `Q = Λ - e 1_Nᵀ` the thinning exponents, and let
`Y' g n ∣ Y g n ~ Binomial(Y g n, 2 ^ q g n)`. Then `Y' g n` is negative binomial with the same
size `φ g` and mean `2 ^ θ̃ g n`, where
`Θ̃ = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω`.

Here the samples `N`, the design columns `P₁`, `P₂`, `P₃` and the surrogate variables `K` range
over finite types, and the genes `G` over any type. The hypothesis on each pair `(Y g n, Y' g n)`
is its joint law under `P`, `negBinomialMeasure (φ g) (2 ^ θ g n) ⊗ₘ binomialKernel (2 ^ q g n)`,
for every gene and sample.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Note 1, Lemma 1 and Procedure 1; after Lemma 1 the main text places
its generalization to negative binomial distributions in Additional file 1, Section S1.2. -/
theorem hasLaw_thinned_negBinomial [Fintype N] [DecidableEq N] [Fintype P₁] [Fintype P₂]
    [Fintype P₃] [Fintype K]
    {S : Type*} {mS : MeasurableSpace S} {P : Measure S}
    {φ : G → ℝ} (hφ : ∀ g, 0 < φ g) (μ : G → ℝ) (B₁ : Matrix G P₁ ℝ) (X₁ : Matrix N P₁ ℝ)
    (A : Matrix G K ℝ) (Z : Matrix N K ℝ) (Ω : Matrix G N ℝ) (B₂ : Matrix G P₂ ℝ)
    (X₂ : Matrix N P₂ ℝ) (B₃ : Matrix G P₃ ℝ) (X₃ : Matrix N P₃ ℝ) (σ : Equiv.Perm N)
    {Y Y' : G → N → S → ℕ}
    (h : ∀ g n, HasLaw (fun ω => (Y g n ω, Y' g n ω))
      (negBinomialMeasure (φ g) ((2 : ℝ) ^ logMean μ B₁ X₁ A Z Ω g n) ⊗ₘ
        binomialKernel (thinningProb (signal B₂ X₂ B₃ X₃ σ) g n)) P) (g : G) (n : N) :
    HasLaw (Y' g n)
      (negBinomialMeasure (φ g) ((2 : ℝ) ^ thinnedLogMean μ B₁ X₁ A Z Ω B₂ X₂ B₃ X₃ σ g n)) P := by
  have h' := hasLaw_binomialThinning (h g n)
  rw [thinningProb, binomialThinning_negBinomialMeasure_two_rpow (hφ g)] at h'
  rwa [← logMean_add_thinningExponent, Matrix.add_apply]

/-- **Signal addition to negative binomial mixture counts by binomial thinning** (Gerard 2020,
Procedure 1 with the mixture generalization of Lemma 1). Let `Y g n` have the mixture law
`∑ i, w i • NB(φ i g, 2 ^ Θᵢ g n)` with weights `w i ∈ [0, ∞]`, sizes `φ i g > 0` and a log2 mean
matrix `Θᵢ` for each component. Let `Π = σ.permMatrix ℝ` be the permutation matrix of a
permutation `σ` of the samples (so `(Π X₃) n = X₃ (σ n)`), `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added
signal, `e g = max_n Λ g n` its row maxima and `Q = Λ - e 1_Nᵀ` the thinning exponents, and let
`Y' g n ∣ Y g n ~ Binomial(Y g n, 2 ^ q g n)`. Then `Y' g n` has the mixture law
`∑ i, w i • NB(φ i g, 2 ^ (Θᵢ + Q) g n)`: the weights and sizes are kept and every component's
log2 mean gains `Q`. For log-linear components `Θᵢ = μᵢ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω` this is
`logMean_add_thinningExponent` componentwise.

Here the samples `N` and the design columns `P₂`, `P₃` range over finite types, and the genes `G`
and the mixture index `ι` over any types. The hypothesis on each pair `(Y g n, Y' g n)` is its
joint law under `P`, `(∑ i, w i • NB(φ i g, 2 ^ Θᵢ g n)) ⊗ₘ binomialKernel (2 ^ q g n)`, for
every gene and sample.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Note 1, Lemma 1 and Procedure 1; after Lemma 1 the main text places
its generalization to mixtures of negative binomial distributions in Additional file 1,
Section S1.2. -/
theorem hasLaw_thinned_negBinomialMixture [Fintype N] [DecidableEq N] [Fintype P₂]
    [Fintype P₃] {S : Type*} {mS : MeasurableSpace S} {P : Measure S}
    {ι : Type*} (w : ι → ℝ≥0∞) {φ : ι → G → ℝ} (hφ : ∀ i g, 0 < φ i g)
    (Θ : ι → Matrix G N ℝ) (B₂ : Matrix G P₂ ℝ) (X₂ : Matrix N P₂ ℝ) (B₃ : Matrix G P₃ ℝ)
    (X₃ : Matrix N P₃ ℝ) (σ : Equiv.Perm N) {Y Y' : G → N → S → ℕ}
    (h : ∀ g n, HasLaw (fun ω => (Y g n ω, Y' g n ω))
      ((Measure.sum fun i => w i • negBinomialMeasure (φ i g) ((2 : ℝ) ^ Θ i g n)) ⊗ₘ
        binomialKernel (thinningProb (signal B₂ X₂ B₃ X₃ σ) g n)) P) (g : G) (n : N) :
    HasLaw (Y' g n)
      (Measure.sum fun i => w i • negBinomialMeasure (φ i g)
        ((2 : ℝ) ^ (Θ i + thinningExponent (signal B₂ X₂ B₃ X₃ σ)) g n)) P := by
  have h' := hasLaw_binomialThinning (h g n)
  rw [thinningProb, binomialThinning_negBinomialMixture_two_rpow w (fun i => hφ i g)] at h'
  simpa only [Matrix.add_apply] using h'

/-- **Thinning adds the signal to the log2 mean of any count law** (Gerard 2020, Note 1). Let
`Π = σ.permMatrix ℝ` be the permutation matrix of a permutation `σ` of the samples (so
`(Π X₃) n = X₃ (σ n)`), `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added signal, `e g = max_n Λ g n` its row
maxima and `Q = Λ - e 1_Nᵀ` the thinning exponents. Let `(Y g n, Y' g n)` have joint law
`ν g n ⊗ₘ binomialKernel (2 ^ q g n)` for s-finite laws `ν g n` on `ℕ` of any shape, and suppose
`log₂ E (Y g n) = θ g n`, that is `E (Y g n) = 2 ^ θ g n`, for
`Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω`. Then `E (Y' g n) = 2 ^ θ̃ g n` for
`Θ̃ = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω`. Expectations are in `ℝ≥0∞`.

Here the samples `N`, the design columns `P₁`, `P₂`, `P₃` and the surrogate variables `K` range
over finite types, and the genes `G` over any type.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Note 1 after Eq. (2). -/
theorem lintegral_thinned [Fintype N] [DecidableEq N] [Fintype P₁] [Fintype P₂]
    [Fintype P₃] [Fintype K]
    {S : Type*} {mS : MeasurableSpace S} {P : Measure S}
    (μ : G → ℝ) (B₁ : Matrix G P₁ ℝ) (X₁ : Matrix N P₁ ℝ) (A : Matrix G K ℝ)
    (Z : Matrix N K ℝ) (Ω : Matrix G N ℝ) (B₂ : Matrix G P₂ ℝ) (X₂ : Matrix N P₂ ℝ)
    (B₃ : Matrix G P₃ ℝ) (X₃ : Matrix N P₃ ℝ) (σ : Equiv.Perm N) {Y Y' : G → N → S → ℕ}
    {ν : G → N → Measure ℕ} [∀ g n, SFinite (ν g n)]
    (h : ∀ g n, HasLaw (fun ω => (Y g n ω, Y' g n ω))
      (ν g n ⊗ₘ binomialKernel (thinningProb (signal B₂ X₂ B₃ X₃ σ) g n)) P)
    (hmean : ∀ g n, ∫⁻ k, (k : ℝ≥0∞) ∂ν g n = ENNReal.ofReal (2 ^ logMean μ B₁ X₁ A Z Ω g n))
    (g : G) (n : N) :
    ∫⁻ ω, (Y' g n ω : ℝ≥0∞) ∂P =
      ENNReal.ofReal (2 ^ thinnedLogMean μ B₁ X₁ A Z Ω B₂ X₂ B₃ X₃ σ g n) := by
  rw [(hasLaw_binomialThinning (h g n)).lintegral_comp (measurable_of_countable _).aemeasurable,
    lintegral_binomialThinning, hmean, coe_thinningProb, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add two_pos, ← logMean_add_thinningExponent, Matrix.add_apply,
    thinningExponent_apply, add_comm]

/-! ### Special cases -/

/-- **Two-group model** (Gerard 2020, Eqs. (3)–(4)). With no covariates, surrogate variables or
fixed design (`P₁`, `K` and `P₂` empty), the log2 means are `Θ = μ 1_Nᵀ + Ω`. Take one permuted
column `X₃ = x` with coefficient `B₃ = b` and the permutation matrix `Π = σ.permMatrix ℝ` of a
permutation `σ` of the samples, so the added signal is `Λ = b xᵀ Πᵀ` with
`Λ g n = b g * x (σ n)`, and let `e g = max_n Λ g n`. Then the thinned log2 means are
`Θ̃ = (μ - e) 1_Nᵀ + b xᵀ Πᵀ + Ω`.

Here the samples `N` range over a finite type and the genes `G` over any type.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Eqs. (3)–(4). -/
theorem thinnedLogMean_twoGroup [Fintype N] [DecidableEq N] [Fintype P₁] [Fintype P₂] [Fintype K]
    [IsEmpty P₁] [IsEmpty K] [IsEmpty P₂] (μ : G → ℝ)
    (B₁ : Matrix G P₁ ℝ) (X₁ : Matrix N P₁ ℝ) (A : Matrix G K ℝ) (Z : Matrix N K ℝ)
    (Ω : Matrix G N ℝ) (B₂ : Matrix G P₂ ℝ) (X₂ : Matrix N P₂ ℝ) (b : G → ℝ) (x : N → ℝ)
    (σ : Equiv.Perm N) :
    logMean μ B₁ X₁ A Z Ω = vecMulVec μ (fun _ => 1) + Ω ∧
      signal B₂ X₂ (of fun g (_ : Unit) => b g) (of fun n (_ : Unit) => x n) σ =
        vecMulVec b (x ∘ σ) ∧
      thinnedLogMean μ B₁ X₁ A Z Ω B₂ X₂ (of fun g (_ : Unit) => b g)
          (of fun n (_ : Unit) => x n) σ =
        vecMulVec (μ - rowMax (vecMulVec b (x ∘ σ))) (fun _ => 1) + vecMulVec b (x ∘ σ) + Ω := by
  have hs : signal B₂ X₂ (of fun g (_ : Unit) => b g) (of fun n (_ : Unit) => x n) σ =
      vecMulVec b (x ∘ σ) := by
    ext g n
    simp [signal_apply, vecMulVec_apply]
  refine ⟨?_, hs, ?_⟩
  · ext g n
    simp [logMean, Matrix.mul_apply]
  · rw [thinnedLogMean_eq_logMean_add_signal, hs]
    ext g n
    simp only [logMean, Matrix.add_apply, Matrix.mul_apply, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    ring

/-- **Intercept shift in the two-group model.** For finitely many samples (`N` finite) and a
permutation `σ` of the samples, let `Λ g n = b g * x (σ n)` be the two-group signal `b xᵀ Πᵀ`. If
`x` is a group indicator (`x n ∈ {0, 1}` for every sample) with both groups nonempty, the row
maximum of `Λ` is `e g = max (b g) 0`, so the thinned intercept is `μ̃ g = μ g - max (b g) 0`. -/
theorem rowMax_twoGroup_of_indicator [Finite N] (b : G → ℝ) {x : N → ℝ} (σ : Equiv.Perm N)
    (hx : ∀ n, x n = 0 ∨ x n = 1) (h₀ : ∃ n, x n = 0) (h₁ : ∃ n, x n = 1) (g : G) :
    rowMax (vecMulVec b (x ∘ σ)) g = max (b g) 0 := by
  have hle : ∀ n, vecMulVec b (x ∘ σ) g n ≤ max (b g) 0 := by
    intro n
    rcases hx (σ n) with h | h <;> simp [vecMulVec_apply, h]
  rcases le_total (b g) 0 with hb | hb
  · obtain ⟨n₀, hn₀⟩ := h₀
    refine rowMax_eq_of_le (σ.symm n₀) ?_ hle
    simp [vecMulVec_apply, hn₀, hb]
  · obtain ⟨n₁, hn₁⟩ := h₁
    refine rowMax_eq_of_le (σ.symm n₁) ?_ hle
    simp [vecMulVec_apply, hn₁, hb]

/-- **Signal addition in the two-group model** (Gerard 2020, Eqs. (3)–(4)). For a permutation
`σ` of the samples, let `Λ g n = b g * x (σ n)` be the two-group signal of a group indicator `x`
(`x n ∈ {0, 1}`, both groups nonempty), `e g = max_n Λ g n` its row maxima and `Q = Λ - e 1_Nᵀ`
the thinning exponents. If `Y g n ~ Poisson(2 ^ (μ g + Ω g n))` and
`Y' g n ∣ Y g n ~ Binomial(Y g n, 2 ^ q g n)`, then
`Y' g n ~ Poisson(2 ^ (μ g - max (b g) 0 + b g * x (σ n) + Ω g n))`: the thinned counts follow the
two-group model with log2 fold change `b g` between the groups.

Here the samples `N` range over a finite type and the genes `G` over any type. The hypothesis on
each pair `(Y g n, Y' g n)` is its joint law under `P`,
`Poisson(2 ^ (μ g + Ω g n)) ⊗ₘ binomialKernel (2 ^ q g n)`, for every gene and sample.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Eqs. (3)–(4), Lemma 1 and Procedure 1. -/
theorem hasLaw_thinned_poisson_twoGroup [Finite N] {S : Type*} {mS : MeasurableSpace S}
    {P : Measure S}
    (μ : G → ℝ) (Ω : Matrix G N ℝ) (b : G → ℝ) {x : N → ℝ} (σ : Equiv.Perm N)
    (hx : ∀ n, x n = 0 ∨ x n = 1) (h₀ : ∃ n, x n = 0) (h₁ : ∃ n, x n = 1)
    {Y Y' : G → N → S → ℕ}
    (h : ∀ g n, HasLaw (fun ω => (Y g n ω, Y' g n ω))
      (poissonMeasure ((2 : ℝ≥0) ^ (μ g + Ω g n)) ⊗ₘ
        binomialKernel (thinningProb (vecMulVec b (x ∘ σ)) g n)) P) (g : G) (n : N) :
    HasLaw (Y' g n)
      (poissonMeasure ((2 : ℝ≥0) ^ (μ g - max (b g) 0 + b g * x (σ n) + Ω g n))) P := by
  have h' := hasLaw_binomialThinning (h g n)
  rw [thinningProb, binomialThinning_poissonMeasure_two_rpow, thinningExponent_apply,
    rowMax_twoGroup_of_indicator b σ hx h₀ h₁] at h'
  convert h' using 3
  simp only [vecMulVec_apply, Function.comp_apply]
  ring

/-- **Library-size model** (Gerard 2020, Eqs. (6)–(8)). Take the model
`Θ = μ 1_Nᵀ + B₁ X₁ᵀ + 1_G zᵀ + Ω` (one surrogate variable `z` with coefficients `1_G`), a
permutation `σ` of the samples with permutation matrix `Π = σ.permMatrix ℝ` (so
`(Π x₃) n = x₃ (σ n)`), and add signal with the fixed design `x₂` with coefficients `1_G` and the
permuted design `[X₃ x₃]` with coefficients `[B₃ 1_G]`: `Λ = 1_G x₂ᵀ + [B₃ 1_G] [X₃ x₃]ᵀ Πᵀ`, with
row maxima `e g = max_n Λ g n`. Then
`Θ̃ = μ̃ 1_Nᵀ + B₁ X₁ᵀ + B₃ X₃ᵀ Πᵀ + 1_G (z + x₂ + Π x₃)ᵀ + Ω` with `μ̃ = μ - e`: besides the signal
`B₃ X₃ᵀ Πᵀ` and the intercept shift, every log2 mean of sample `n` gains `x₂ n + x₃ (σ n)`, a
change of its library size.

Here the samples `N` and the design columns `P₁`, `P₃` range over finite types, and the genes `G`
over any type.

Source: D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21
(2020), 206 (PMC7245910), Eqs. (6)–(8). -/
theorem thinnedLogMean_librarySize [Fintype N] [DecidableEq N] [Fintype P₁] [Fintype P₃]
    (μ : G → ℝ) (B₁ : Matrix G P₁ ℝ) (X₁ : Matrix N P₁ ℝ)
    (z : N → ℝ) (Ω : Matrix G N ℝ) (x₂ : N → ℝ) (B₃ : Matrix G P₃ ℝ) (X₃ : Matrix N P₃ ℝ)
    (x₃ : N → ℝ) (σ : Equiv.Perm N) :
    thinnedLogMean μ B₁ X₁ (of fun _ (_ : Unit) => 1) (of fun n (_ : Unit) => z n) Ω
        (of fun _ (_ : Unit) => 1) (of fun n (_ : Unit) => x₂ n)
        (fromCols B₃ (of fun _ (_ : Unit) => 1)) (fromCols X₃ (of fun n (_ : Unit) => x₃ n)) σ =
      vecMulVec (μ - rowMax (signal (of fun (_ : G) (_ : Unit) => (1 : ℝ))
          (of fun n (_ : Unit) => x₂ n) (fromCols B₃ (of fun _ (_ : Unit) => 1))
          (fromCols X₃ (of fun n (_ : Unit) => x₃ n)) σ)) (fun _ => 1) +
        B₁ * X₁ᵀ + B₃ * X₃ᵀ * (σ.permMatrix ℝ)ᵀ + vecMulVec (fun _ => 1) (z + x₂ + x₃ ∘ σ) + Ω := by
  ext g n
  have h₃ : (B₃ * X₃ᵀ * (σ.permMatrix ℝ)ᵀ) g n = ∑ p, B₃ g p * X₃ (σ n) p := by
    simpa [signal] using signal_apply (0 : Matrix G Unit ℝ) (0 : Matrix N Unit ℝ) B₃ X₃ σ g n
  have h₃' : (fromCols B₃ (of fun _ (_ : Unit) => (1 : ℝ)) *
      (fromCols X₃ (of fun n (_ : Unit) => x₃ n))ᵀ * (σ.permMatrix ℝ)ᵀ) g n =
      ∑ p, B₃ g p * X₃ (σ n) p + x₃ (σ n) := by
    simpa [signal, Fintype.sum_sum_type] using signal_apply (0 : Matrix G Unit ℝ)
      (0 : Matrix N Unit ℝ) (fromCols B₃ (of fun _ (_ : Unit) => (1 : ℝ)))
      (fromCols X₃ (of fun n (_ : Unit) => x₃ n)) σ g n
  simp only [thinnedLogMean, Matrix.add_apply]
  rw [h₃, h₃']
  simp only [vecMulVec_apply, Pi.add_apply, Function.comp_apply, Matrix.mul_apply,
    transpose_apply, of_apply, Fintype.sum_unique]
  ring

end Domains.Biology.Omics.BinomialThinningSignal
