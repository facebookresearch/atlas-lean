/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import CSLibExt.Crypto.PublicKey.Lattice.CenteredBinomial
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# LWE with a prescribed secret distribution

The secret law is arbitrary; only the matrix, secret and error draws are independent.
The integer examples below are reduced modulo `q` after sampling and, for fixed weight,
after conditioning. Search and decision use the experiments of the existing LWE framework.
Specializing to a uniform secret gives its games underlying `DecisionLWE`.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open Cslib.Crypto.Framework
open Cslib.Crypto.PublicKey.Lattice (centeredBinomial)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset)
open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

/-- Independent integer coordinates with common law `χ`. -/
noncomputable def integerIID : (n : ℕ) → PMF ℤ → PMF (Fin n → ℤ)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, χ => χ.bind fun z => (integerIID n χ).map (Fin.cons z)

/-- Uniform binary integer vectors. -/
noncomputable def binarySecrets (n : ℕ) : PMF (Fin n → ℤ) :=
  integerIID n (uniformOfFinset {0, 1} (by simp))

/-- Uniform sign integer vectors. -/
noncomputable def signSecrets (n : ℕ) : PMF (Fin n → ℤ) :=
  integerIID n (uniformOfFinset {-1, 1} (by simp))

/-- Independent uniform ternary integer coordinates. -/
noncomputable def ternarySecrets (n : ℕ) : PMF (Fin n → ℤ) :=
  integerIID n (uniformOfFinset {-1, 0, 1} (by simp))

/-- Independent coordinates with the existing centered-binomial law. -/
noncomputable def centeredBinomialSecrets (n : ℕ) (η : ℕ+) : PMF (Fin n → ℤ) :=
  integerIID n (centeredBinomial η)

/-- A centered real Gaussian of standard deviation `σ`, rounded to the nearest integer.
Half-integer ties are rounded upward; for positive `σ` those ties have probability zero. -/
noncomputable def roundedGaussian (σ : ℝ≥0) : PMF ℤ := by
  let μ := (gaussianReal 0 (σ ^ 2)).map (fun x : ℝ => ⌊x + (1 / 2 : ℝ)⌋)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact μ.toPMF

/-- Independent rounded-Gaussian integer coordinates. -/
noncomputable def roundedGaussianSecrets (n : ℕ) (σ : ℝ≥0) : PMF (Fin n → ℤ) :=
  integerIID n (roundedGaussian σ)

/-- Coordinatewise reduction of an integer secret modulo `q`. -/
def reduceSecret {n : ℕ} (q : ℕ) (s : Fin n → ℤ) : Fin n → ZMod q :=
  fun i => (s i : ZMod q)

/-- The residue-secret law induced by an integer-vector law. -/
noncomputable def modularSecrets {n : ℕ} (q : ℕ) (χ : PMF (Fin n → ℤ)) :
    PMF (Fin n → ZMod q) :=
  χ.map (reduceSecret q)

/-- Weight at the integer sampling stage; for binary vectors this is Hamming weight. -/
def integerWeight {n : ℕ} (s : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i => s i ≠ 0).card

/-- Positive probability of the integer weight-`h` event. -/
def WeightSupported {n : ℕ} (χ : PMF (Fin n → ℤ)) (h : ℕ) : Prop :=
  ∃ s, integerWeight s = h ∧ s ∈ χ.support

/-- Condition on integer weight before reducing modulo the modulus. -/
noncomputable def fixedWeightSecrets {n : ℕ} (χ : PMF (Fin n → ℤ)) (h : ℕ)
    (hh : WeightSupported χ h) : PMF (Fin n → ℤ) :=
  χ.filter {s | integerWeight s = h} hh

/-- The public sample paired with its sampled residue secret. -/
noncomputable def secretJoint {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q)) :
    PMF ((Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)) × (Fin n → ZMod q)) :=
  (uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
    χs.bind fun s => (lweErrors χe m).map fun e => ((A, A *ᵥ s + e), s)

/-- The prescribed-secret LWE law on public samples `(A, A *ᵥ s + e)`. -/
noncomputable def secretLaw {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q)) :
    PMF (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)) :=
  (secretJoint (m := m) χs χe).map Prod.fst

/-- Search succeeds exactly when the solver returns the sampled residue secret. -/
noncomputable def secretSearchGame {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    {S : Type*} [Fintype S] [Nonempty S]
    (F : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Fin n → ZMod q) :
    PMF Bool := by
  classical
  exact (uniformOfFintype S).bind fun c =>
    (secretJoint χs χe).map fun ω => decide (F ω.1.1 ω.1.2 c = ω.2)

/-- Search success probability. -/
noncomputable def secretSearchAdvantage {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    {S : Type*} [Fintype S] [Nonempty S]
    (F : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Fin n → ZMod q) : ℝ :=
  winProb (secretSearchGame χs χe F)

/-- A distinguisher applied to a prescribed-secret LWE sample with independent uniform coins. -/
noncomputable def secretReal {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    {S : Type*} [Fintype S] [Nonempty S]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool) : PMF Bool :=
  (uniformOfFintype S).bind fun c => (secretLaw χs χe).map fun ω => D ω.1 ω.2 c

/-- Decision advantage against the existing uniform matrix/vector experiment. -/
noncomputable def secretAdvantage {n m q : ℕ} [NeZero q]
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q))
    {S : Type*} [Fintype S] [Nonempty S]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool) : ℝ :=
  advantage (secretReal χs χe D) (lweRand D)

/-- The sampled residue determines the integer secret throughout its support. -/
def RecoversIntegerSecret {n : ℕ} (q : ℕ) (χ : PMF (Fin n → ℤ)) : Prop :=
  ∃ lift : (Fin n → ZMod q) → (Fin n → ℤ),
    ∀ s ∈ χ.support, lift (reduceSecret q s) = s

/-- **LWE with a prescribed secret distribution.** For `n,m ≥ 1` and `q ≥ 2`, draw a uniform
matrix, a secret with arbitrary law `χs`, and independent errors with coordinate law `χe`,
independently. The public output is `(A, As + e)`. Its joint mass with the sampled secret,
its public marginal, and its search/decision experiments are specified below. Uniform secrets
recover the existing LWE experiments; no hardness assertion for arbitrary `χs` is made.

The integer-secret examples are binary, sign, ternary, centered binomial and rounded Gaussian,
with independent coordinates. Fixed weight conditions the integer vector before reduction,
and exists only for a supported event. Binary and ternary permit exactly `h ≤ n`; sign permits
only `h = n`. Conditioned ternary vectors have the uniform law `S_{n,h}`. For binary vectors
`integerWeight` is Hamming weight and `(h : ℝ) / n` is sparsity.

Injectivity of reduction on the integer support permits recovery. This includes support in
`(-q/2,q/2]^n`, binary secrets for `q ≥ 2`, sign and ternary for `q ≥ 3`, and centered binomial
for `q > 2η`. The full-support and nonrecovery clauses for rounded Gaussian require `σ > 0`;
at zero variance the Gaussian is a point mass. At `q = 2` sign vectors reduce to all ones.

Sources: E. Wenger et al., "Benchmarking Attacks on Learning with Errors", arXiv:2408.00882v2,
§2.1; D. Micciancio, "On the Hardness of Learning With Errors with Binary Secrets", Theory of
Computing 14(13), 2018, Definitions 2.10–2.11, https://doi.org/10.4086/toc.2018.v014a013;
A. Gupte, N. Vafa and V. Vaikuntanathan, "Continuous LWE is as Hard as LWE & Applications to
Learning Gaussian Mixtures", arXiv:2204.02550v3, §4, Definition 10. -/
theorem_wanted lweWithSecretDistribution {n m q : ℕ} [NeZero q]
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 2 ≤ q)
    (χs : PMF (Fin n → ZMod q)) (χe : PMF (ZMod q)) :
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q)
      (s : Fin n → ZMod q),
      secretJoint χs χe ((A, b), s) =
        (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ≥0∞)⁻¹ * χs s *
          ∏ i, χe (b i - (A *ᵥ s) i)) ∧
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q),
      secretLaw χs χe (A, b) =
        (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ s, χs s * ∏ i, χe (b i - (A *ᵥ s) i)) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S]
      (F : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Fin n → ZMod q),
      secretSearchGame (uniformOfFintype (Fin n → ZMod q)) χe F = lweSearchGame χe F) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S]
      (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool),
      secretReal (uniformOfFintype (Fin n → ZMod q)) χe D = lweReal χe D) ∧
    (∀ (χ : PMF ℤ) (s : Fin n → ℤ), integerIID n χ s = ∏ i, χ (s i)) ∧
    (∀ χ : PMF (Fin n → ℤ),
      Set.InjOn (reduceSecret q) χ.support → RecoversIntegerSecret q χ) ∧
    (∀ χ : PMF (Fin n → ℤ),
      (∀ s ∈ χ.support, ∀ i, -(q : ℤ) < 2 * s i ∧ 2 * s i ≤ (q : ℤ)) →
        RecoversIntegerSecret q χ) ∧
    RecoversIntegerSecret q (binarySecrets n) ∧
    (3 ≤ q → RecoversIntegerSecret q (signSecrets n) ∧
      RecoversIntegerSecret q (ternarySecrets n)) ∧
    (∀ η : ℕ+, 2 * (η : ℕ) < q → RecoversIntegerSecret q (centeredBinomialSecrets n η)) ∧
    (∀ σ : ℝ≥0, 0 < σ → (roundedGaussianSecrets n σ).support = Set.univ ∧
      ¬ RecoversIntegerSecret q (roundedGaussianSecrets n σ)) ∧
    (∀ h : ℕ, (WeightSupported (binarySecrets n) h ↔ h ≤ n) ∧
      (WeightSupported (ternarySecrets n) h ↔ h ≤ n) ∧
      (WeightSupported (signSecrets n) h ↔ h = n)) ∧
    (∀ (h : ℕ) (hh : WeightSupported (ternarySecrets n) h) (s : Fin n → ℤ),
      fixedWeightSecrets (ternarySecrets n) h hh s =
        if (∀ i, s i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ integerWeight s = h then
          (n.choose h * 2 ^ h : ℝ≥0∞)⁻¹ else 0) ∧
    (∀ (χ : PMF (Fin n → ℤ)) (h : ℕ) (hh : WeightSupported χ h),
      (modularSecrets q (fixedWeightSecrets χ h hh)).support =
        reduceSecret q '' ({s | integerWeight s = h} ∩ χ.support)) ∧
    (∀ s ∈ (signSecrets n).support, reduceSecret 2 s = fun _ => 1)

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
