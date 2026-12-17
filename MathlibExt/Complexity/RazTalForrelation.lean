/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix

/-!
# The Raz–Tal rounded Gaussian forrelation distribution

The distribution `𝒟` on `{±1}^{2N}` of Raz and Tal: a centered Gaussian vector `(X, Y)` with
`Y = H_N X`, each coordinate clipped to `[-1, 1]`, and then each coordinate rounded to a random
sign whose mean is the clipped value.

## i. Overview

Let `N = 2ⁿ` and `ε = 1 / (24 ln N)`. The `N` points of `{0, 1}ⁿ` are indexed, as in
`MathlibExt.Complexity.forrelation`, by the subsets of `Fin n`. The normalized Walsh–Hadamard
matrix `H_N` has entries `(-1)^{|x ∩ y|} / √N` (`walshHadamard`) and satisfies `H_N² = I`
(`walshHadamard_mul_self`). The vector `X` has `N` independent `𝒩(0, ε)` coordinates, with `ε` the
variance, and `Y = H_N X`; the law of `(X, Y)` is `razTalGaussian`. The clipping function is
`trnc a = min 1 (max (-1) a)`. Given the clipped vector `Z = trnc (X, Y)`, the output coordinates
`z'_i ∈ {±1}` are independent with `E[z'_i] = Z_i`, so `z'_i = 1` has probability `(1 + Z_i) / 2`
(`bitProb`, `bitProb_mean`).

A sample of `{±1}^{2N}` is read as a pair of Boolean functions on `{0, 1}ⁿ`, the first `N`
coordinates (those of `X`) giving the first function and the last `N` (those of `Y`) the second,
and `true` standing for `+1` and `false` for `-1`, so that a sample is an input of
`MathlibExt.Complexity.forrelation`. The distribution is the probability measure
`razTalDistribution` on these pairs, given by its masses `razTalMass`, the expectation over
`(X, Y)` of the product of the bit probabilities (`razTalDistribution_isProbabilityMeasure`).

The source takes `n` sufficiently large. The definitions here are for every `n`: for `n ≥ 1` the
variance `ε` is the positive number of the source (`razTalVariance_pos`), and for `n = 0`, where
`ln N = 0` and `ε` is not defined, it is `0` (`razTalVariance_zero`), so that `(X, Y)` is the
zero vector.

## ii. Key results

- `MathlibExt.Complexity.walshHadamard` and `walshHadamard_mul_self`: `H_N` and `H_N² = I`.
- `MathlibExt.Complexity.razTalVariance` : `ε = 1 / (24 ln N)`.
- `MathlibExt.Complexity.razTalGaussian` : the law of `(X, Y)`.
- `MathlibExt.Complexity.trnc` and `bitProb` : the clipping and the bit probabilities.
- `MathlibExt.Complexity.razTalDistribution` : the distribution `𝒟`.
- `MathlibExt.Complexity.razTalDistribution_isProbabilityMeasure` : it is a probability measure.

## iii. Table of contents

- A. The Walsh–Hadamard matrix
- B. The Gaussian vector
- C. Clipping and rounding
- D. The distribution

## iv. References

* [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§2.1, §3.1 and §4.2)][raz2018oracle]. The
  report of 31 May 2018 is the version read, and its section and page numbers are meant.
-/

@[expose] public section

namespace MathlibExt.Complexity

open BooleanCube MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

/-! ## A. The Walsh–Hadamard matrix -/

/-- **The normalized Walsh–Hadamard matrix `H_N`.** For `N = 2ⁿ`, the matrix indexed by the
subsets of `Fin n`, the points of `{0, 1}ⁿ`, whose entry in row `x` and column `y` is
`(-1)^{|x ∩ y|} / √N`: the sign of the inner product of `x` and `y`, divided by `√N`. It is
symmetric and `H_N² = I` (`walshHadamard_transpose`, `walshHadamard_mul_self`).

Source: [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§3.1, p. 7)][raz2018oracle]. -/
noncomputable def walshHadamard (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  Matrix.of fun x y => fourierChar x y / Real.sqrt (2 ^ n)

-- The entry of `H_N` in row `x` and column `y` is `(-1)^{|x ∩ y|} / √N`, with `N = 2ⁿ`.
theorem walshHadamard_apply (n : ℕ) (x y : Finset (Fin n)) :
    walshHadamard n x y = (-1 : ℝ) ^ (x ∩ y).card / Real.sqrt (2 ^ n) := rfl

-- `H_N` is symmetric.
theorem walshHadamard_transpose (n : ℕ) : (walshHadamard n).transpose = walshHadamard n := by
  ext x y
  simp [walshHadamard, fourierChar, Finset.inter_comm]

/-- **`H_N² = I`.** The normalized Walsh–Hadamard matrix is an involution, by orthogonality of the
characters `(-1)^{|x ∩ ·|}` (`fourier_inversion` for the indicator of a point).

Source: [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§3.1, p. 7)][raz2018oracle] states
this as well known; the proof is derived here. -/
theorem walshHadamard_mul_self (n : ℕ) : walshHadamard n * walshHadamard n = 1 := by
  ext x y
  have hinv := fourier_inversion (Finset.univ : Finset (Fin n))
    (fun U => if U = y then (1 : ℝ) else 0) x (by simp)
  simp only [fourierCoeff, Finset.powerset_univ, Finset.card_univ, Fintype.card_fin,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hinv
  have hs : Real.sqrt (2 ^ n) * Real.sqrt (2 ^ n) = 2 ^ n := Real.mul_self_sqrt (by positivity)
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [walshHadamard, Matrix.of_apply]
  rw [hinv]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : fourierChar x j = fourierChar j x := by simp [fourierChar, Finset.inter_comm]
  rw [div_mul_div_comm, hs, hc]
  ring

/-! ## B. The Gaussian vector -/

/-- **The variance `ε = 1 / (24 ln N)` of the Raz–Tal Gaussian.** For `N = 2ⁿ`, the number
`1 / (24 ln N)`, as a nonnegative real. It is positive for `n ≥ 1` (`razTalVariance_pos`). For
`n = 0`, where `N = 1` and `ln N = 0`, the source's `ε` is not defined, and real division by zero
makes this `0` (`razTalVariance_zero`); the source assumes `n` sufficiently large.

Source: [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§2.1, p. 4 and §4.2,
p. 9)][raz2018oracle]. -/
noncomputable def razTalVariance (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (1 / (24 * Real.log (2 ^ n)))

-- For `n ≥ 1` the variance `ε = 1 / (24 ln N)` is positive.
theorem razTalVariance_pos {n : ℕ} (hn : 1 ≤ n) : 0 < razTalVariance n := by
  unfold razTalVariance
  rw [Real.toNNReal_pos, Real.log_pow]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

-- For `n = 0` the variance is `0`, by the convention of real division by zero.
theorem razTalVariance_zero : razTalVariance 0 = 0 := by
  simp [razTalVariance]

/-- **The law of the Gaussian vector `(X, Y)`.** For `N = 2ⁿ`, the law on pairs of vectors of
`ℝ^N`, indexed by the subsets of `Fin n`, of `(X, H_N X)`, where `X` has `N` independent
`𝒩(0, ε)` coordinates, with `ε = razTalVariance n` the variance, and `H_N = walshHadamard n`. This
is the centered Gaussian vector of covariance `ε · [[I, H_N], [H_N, I]]`.

Source: [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§2.1, p. 4 and §4.2,
p. 9)][raz2018oracle]. -/
noncomputable def razTalGaussian (n : ℕ) :
    Measure ((Finset (Fin n) → ℝ) × (Finset (Fin n) → ℝ)) :=
  (Measure.pi fun _ => gaussianReal 0 (razTalVariance n)).map fun x => (x, walshHadamard n *ᵥ x)

-- The law of `(X, Y)` is a probability measure.
instance razTalGaussian_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (razTalGaussian n) := by
  unfold razTalGaussian
  infer_instance

/-! ## C. Clipping and rounding -/

/-- **Clipping to `[-1, 1]`.** `trnc a = min 1 (max (-1) a)`: the number `a` if it lies in
`[-1, 1]`, and otherwise the nearer endpoint.

Source: [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§4.2, p. 9)][raz2018oracle]. -/
def trnc (a : ℝ) : ℝ := min 1 (max (-1) a)

-- The clipped value lies in `[-1, 1]`.
theorem trnc_mem_Icc (a : ℝ) : trnc a ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

-- A number of `[-1, 1]` is its own clipping.
theorem trnc_of_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) : trnc a = a := by
  unfold trnc
  rw [max_eq_right ha.1, min_eq_right ha.2]

-- Clipping is continuous.
theorem continuous_trnc : Continuous trnc := by
  unfold trnc
  fun_prop

/-- **The probability of a rounded bit.** For a mean `c`, a random sign `z' ∈ {±1}`, written as
a Boolean `β` with `true` for `+1` and `false` for `-1`, takes the value `β` with probability
`(1 + σ(β) c) / 2`, where `σ(true) = 1` and `σ(false) = -1`. For `c ∈ [-1, 1]` the two
probabilities add to `1` (`bitProb_add`) and the mean of the sign is `c` (`bitProb_mean`).

Source: [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§2.1, p. 4 and §4.2,
p. 9)][raz2018oracle]. -/
noncomputable def bitProb (c : ℝ) (β : Bool) : ℝ≥0∞ := ENNReal.ofReal ((1 + cubeVal β * c) / 2)

-- For `c ∈ [-1, 1]` the probabilities of the two signs add up to `1`.
theorem bitProb_add {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    bitProb c true + bitProb c false = 1 := by
  unfold bitProb
  simp only [cubeVal, one_mul, neg_mul]
  rw [← ENNReal.ofReal_add (by linarith [hc.1]) (by linarith [hc.2])]
  rw [show (1 + c) / 2 + (1 + -c) / 2 = 1 by ring, ENNReal.ofReal_one]

/-- **The rounded sign has mean `c`.** For `c ∈ [-1, 1]` the sign drawn with probabilities
`bitProb c` has mean `c`: its probability of `+1` minus its probability of `-1` is `c`.

Source: [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§4.2, p. 9)][raz2018oracle] observes
that the expected value of each output bit is the clipped value; the computation is derived here. -/
theorem bitProb_mean {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    (bitProb c true).toReal - (bitProb c false).toReal = c := by
  unfold bitProb
  simp only [cubeVal, one_mul, neg_mul]
  rw [ENNReal.toReal_ofReal (by linarith [hc.1]), ENNReal.toReal_ofReal (by linarith [hc.2])]
  ring

-- The probabilities of the bits of a word, for means in `[-1, 1]`, add up to `1`: the independent
-- bits form a probability distribution on words.
theorem sum_prod_bitProb {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ b : ι → Bool, ∏ i, bitProb (c i) (b i) = 1 := by
  have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun i β => bitProb (c i) β)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  exact bitProb_add (hc i)

/-! ## D. The distribution -/

/-- **A sample of `{±1}^{2N}`.** A pair of Boolean functions on the `N = 2ⁿ` points of `{0, 1}ⁿ`,
indexed by the subsets of `Fin n`: the first function holds the `N` coordinates of the sample that
come from `X`, the second the `N` that come from `Y`. Here `true` stands for `+1` and `false` for
`-1`. It is the type of the arguments of `MathlibExt.Complexity.forrelation`.

Source: [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§2.1, p. 4)][raz2018oracle]: samples
`z' ∈ {±1}^{2N}`, with the `x` coordinates first. Reading a sample as a pair of Boolean functions
with `true` = `+1`, as `forrelation` does, is the reading here. -/
abbrev RazTalWord (n : ℕ) : Type := (Finset (Fin n) → Bool) × (Finset (Fin n) → Bool)

/-- **The probability of a sample under the Raz–Tal distribution.** For a pair `w` of Boolean
functions, the expectation, over the Gaussian vector `z = (X, Y)`, of the probability that the
independent rounded bits equal `w`: the product, over all `2N` coordinates, of `bitProb (trnc z_i)`
of the corresponding bit of `w`, integrated against `razTalGaussian n`.

Source: derived here. This is the probability of a sample under the two-stage draw of
[R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§4.2, p. 9)][raz2018oracle], by conditioning
on `z ∼ 𝒢'`. -/
noncomputable def razTalMass (n : ℕ) (w : RazTalWord n) : ℝ≥0∞ :=
  ∫⁻ z, (∏ x, bitProb (trnc (z.1 x)) (w.1 x)) * ∏ y, bitProb (trnc (z.2 y)) (w.2 y)
    ∂razTalGaussian n

/-- **The Raz–Tal rounded Gaussian forrelation distribution `𝒟`.** For `N = 2ⁿ` and
`ε = razTalVariance n`, the distribution on `{±1}^{2N}`, read as pairs of Boolean functions
(`RazTalWord`), obtained by drawing `X` with `N` independent `𝒩(0, ε)` coordinates and putting
`Y = H_N X` (`razTalGaussian`), clipping each of the `2N` coordinates of `(X, Y)` to `[-1, 1]`
(`trnc`), and then drawing the `2N` output bits independently, the `i`-th being `+1` with
probability `(1 + Z_i) / 2` for the `i`-th clipped value `Z_i`, so that its mean is `Z_i`
(`bitProb`). Its mass at a sample is `razTalMass`.

Source: [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§2.1, p. 4 and §4.2,
p. 9)][raz2018oracle]. -/
noncomputable def razTalDistribution (n : ℕ) : Measure (RazTalWord n) :=
  Measure.sum fun w => razTalMass n w • Measure.dirac w

-- The probability that the distribution gives to a single sample is its mass `razTalMass`.
theorem razTalDistribution_singleton (n : ℕ) (w : RazTalWord n) :
    razTalDistribution n {w} = razTalMass n w := by
  rw [razTalDistribution, Measure.sum_apply_of_countable, tsum_eq_single w]
  · simp
  · intro w' hw'
    simp [Measure.dirac_apply' _ (measurableSet_singleton w), hw']

private theorem measurable_walshHadamard_mulVec (n : ℕ) :
    Measurable fun x : Finset (Fin n) → ℝ => walshHadamard n *ᵥ x :=
  (continuous_const.matrix_mulVec continuous_id).measurable

private theorem measurable_razTalIntegrand (n : ℕ) (w : RazTalWord n) :
    Measurable fun z : (Finset (Fin n) → ℝ) × (Finset (Fin n) → ℝ) =>
      (∏ x, bitProb (trnc (z.1 x)) (w.1 x)) * ∏ y, bitProb (trnc (z.2 y)) (w.2 y) := by
  have hb : ∀ β : Bool, Measurable fun c : ℝ => bitProb (trnc c) β := fun β =>
    (((continuous_const.add (continuous_const.mul continuous_trnc)).div_const 2).measurable
      ).ennreal_ofReal
  refine Measurable.mul (Finset.measurable_prod _ fun x _ => ?_)
    (Finset.measurable_prod _ fun y _ => ?_)
  · exact (hb _).comp ((measurable_pi_apply x).comp measurable_fst)
  · exact (hb _).comp ((measurable_pi_apply y).comp measurable_snd)

private theorem sum_razTalIntegrand (n : ℕ)
    (z : (Finset (Fin n) → ℝ) × (Finset (Fin n) → ℝ)) :
    ∑ w : RazTalWord n, (∏ x, bitProb (trnc (z.1 x)) (w.1 x)) *
      ∏ y, bitProb (trnc (z.2 y)) (w.2 y) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only []
  rw [← Fintype.sum_mul_sum, sum_prod_bitProb _ fun x => trnc_mem_Icc _,
    sum_prod_bitProb _ fun y => trnc_mem_Icc _, one_mul]

/-- **The Raz–Tal distribution is a probability measure.** The masses `razTalMass` add up to `1`:
whatever the clipped Gaussian vector, the independent bits form a probability distribution
(`sum_prod_bitProb`), and the Gaussian law is a probability measure.

Source: derived here; [R. Raz and A. Tal, *Oracle Separation of BQP and PH* (§4.2,
p. 9)][raz2018oracle] defines `𝒟` as a probability distribution. -/
instance razTalDistribution_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (razTalDistribution n) := by
  refine ⟨?_⟩
  rw [razTalDistribution, Measure.sum_apply_of_countable, tsum_fintype]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  simp only [razTalMass]
  rw [← lintegral_finsetSum _ fun w _ => measurable_razTalIntegrand n w]
  simp [sum_razTalIntegrand]

end MathlibExt.Complexity
