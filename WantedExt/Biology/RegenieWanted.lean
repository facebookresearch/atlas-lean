/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Order.Filter.Extr

/-! # REGENIE: stacked block ridge regression and LOCO association testing -/

@[expose] public section

namespace WantedExt.Biology.RegenieWanted

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

/-- Squared Euclidean length, with finite coordinate indexing. -/
def sumSquares {n : Type} [Fintype n] (v : n → ℝ) : ℝ := ∑ i, v i ^ 2

/-- Empirical mean and variance use the population divisor `N`. -/
def empiricalMean {N : ℕ} (v : Fin N → ℝ) : ℝ := (∑ i, v i) / N

def empiricalVariance {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  sumSquares (fun i => v i - empiricalMean v) / N

/-- Rescaling preserves the projected vector; a zero-variance vector is sent to zero. -/
def rescale {N : ℕ} (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i => v i / Real.sqrt (empiricalVariance v)

/-- The ridge objective and the unnormalized working-model posterior density. -/
def ridgeLoss {n p : Type} [Fintype n] [Fintype p]
    (D : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) (γ : p → ℝ) : ℝ :=
  sumSquares (y - D *ᵥ γ) + lam * sumSquares γ

def ridgePosterior {n p : Type} [Fintype n] [Fintype p]
    (D : Matrix n p ℝ) (y : n → ℝ) (lam sigma2 : ℝ) (γ : p → ℝ) : ℝ :=
  (∏ i, gaussianPDFReal ((D *ᵥ γ) i) sigma2.toNNReal (y i)) *
    ∏ j, gaussianPDFReal 0 (1 / lam).toNNReal (γ j)

/-- Logistic negative log likelihood; only the stacked coefficients receive the ridge penalty. -/
def logisticLoss {n c p : Type} [Fintype n] [Fintype c] [Fintype p]
    (X : Matrix n c ℝ) (W : Matrix n p ℝ) (y : n → ℝ) (ω : ℝ)
    (θ : (c → ℝ) × (p → ℝ)) : ℝ :=
  let a := X *ᵥ θ.1 + W *ᵥ θ.2
  (∑ i, (Real.log (1 + Real.exp (a i)) - y i * a i)) +
    ω / 2 * sumSquares θ.2

def binaryPhenotype {N : ℕ} (y : Fin N → ℝ) : Prop :=
  ∀ i, y i = 0 ∨ y i = 1

def nullLogisticLoss {N C : ℕ} (X : Matrix (Fin N) (Fin C) ℝ)
    (y offset : Fin N → ℝ) (α : Fin C → ℝ) : ℝ :=
  ∑ i, (Real.log (1 + Real.exp ((X *ᵥ α + offset) i)) -
    y i * (X *ᵥ α + offset) i)

def logisticMean (a : ℝ) : ℝ := 1 / (1 + Real.exp (-a))

/-- Ordered SNP blocks and an individual-fold partition. The level-0 grid spans
`[0.01,0.99]` with at least two equally spaced values. `Q` indexes a nonempty level-1 grid
of heritabilities strictly between zero and one, ensuring positive stacking penalties.
Covariate columns are independent, and `N > C` gives positive residual degrees of freedom. -/
structure Input (N M C B R Q F H : ℕ) where
  y : Fin N → ℝ
  X : Matrix (Fin N) (Fin C) ℝ
  G : Matrix (Fin N) (Fin M) ℝ
  fullRank : Function.Injective (fun α : Fin C → ℝ => X *ᵥ α)
  degreesOfFreedom : C < N
  markers : 0 < M
  level0GridSize : 2 ≤ R
  level1GridNonempty : 0 < Q
  foldsAtLeastTwo : 2 ≤ F
  blockOf : Fin M → Fin B
  blocksNonempty : Function.Surjective blockOf
  blocksConsecutive : Monotone blockOf
  chromosome : Fin B → Fin H
  foldOf : Fin N → Fin F
  foldsNonempty : Function.Surjective foldOf
  h0 : Fin R → ℝ
  h0Range : ∀ r, 1 / 100 ≤ h0 r ∧ h0 r ≤ 99 / 100
  h0EvenlySpaced : ∀ r, h0 r = 1 / 100 + (98 / 100) * r.val / (R - 1 : ℕ)
  h1 : Fin Q → ℝ
  h1Range : ∀ q, 0 < h1 q ∧ h1 q < 1
  genotypesStandardized : ∀ j,
    empiricalMean (fun i => G i j) = 0 ∧ empiricalVariance (fun i => G i j) = 1

def projection {N M C B R Q F H : ℕ} (d : Input N M C B R Q F H) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - d.X * (d.Xᵀ * d.X)⁻¹ * d.Xᵀ

def adjustedTrait {N M C B R Q F H : ℕ} (d : Input N M C B R Q F H) : Fin N → ℝ :=
  rescale (projection d *ᵥ d.y)

def adjustedGenotypes {N M C B R Q F H : ℕ} (d : Input N M C B R Q F H) :
    Matrix (Fin N) (Fin M) ℝ :=
  fun i j => rescale (projection d *ᵥ fun k => d.G k j) i

def block {N M C B R Q F H : ℕ} (d : Input N M C B R Q F H) (b : Fin B) :
    Matrix (Fin N) {j : Fin M // d.blockOf j = b} ℝ :=
  (adjustedGenotypes d).submatrix id Subtype.val

def lambda {N M C B R Q F H : ℕ} (d : Input N M C B R Q F H) (r : Fin R) : ℝ :=
  M * (1 - d.h0 r) / d.h0 r

def omega {N M C B R Q F H : ℕ} (d : Input N M C B R Q F H) (q : Fin Q) : ℝ :=
  (B * R : ℕ) * (1 - d.h1 q) / d.h1 q

/-- The training restriction retains exactly the individuals outside the held-out fold. -/
def trainingMatrix {N F : ℕ} {p : Type} (fold : Fin N → Fin F)
    (D : Matrix (Fin N) p ℝ) (k : Fin F) :
    Matrix {i : Fin N // fold i ≠ k} p ℝ := D.submatrix Subtype.val id

def trainingTrait {N F : ℕ} (fold : Fin N → Fin F) (y : Fin N → ℝ) (k : Fin F) :
    {i : Fin N // fold i ≠ k} → ℝ := fun i => y i

def kinship {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := (1 / (M : ℝ)) • (G * Gᵀ)

/-- Independent infinitesimal marker effects and independent residual errors. -/
def effectLaw (M : ℕ) (sigmaG2 : ℝ) : Measure (Fin M → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 sigmaG2.toNNReal)

def errorLaw (N : ℕ) (sigmaE2 : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 sigmaE2.toNNReal)

def associationDesign {N C : ℕ} (X : Matrix (Fin N) (Fin C) ℝ) (g : Fin N → ℝ) :
    Matrix (Fin N) (Fin C ⊕ Unit) ℝ := fun i j =>
  match j with
  | .inl c => X i c
  | .inr _ => g i

/-- Firth's Jeffreys penalty uses the full-model information. The profile null constrains
the tested coefficient to zero within this same objective. -/
def firthObjective {N C : ℕ} (X : Matrix (Fin N) (Fin C) ℝ)
    (y g offset : Fin N → ℝ) (α : Fin C → ℝ) (β : ℝ) : ℝ :=
  let D := associationDesign X g
  let θ := Sum.elim α (fun _ => β)
  let a := offset + D *ᵥ θ
  let p := fun i => logisticMean (a i)
  (∑ i, (y i * a i - Real.log (1 + Real.exp (a i)))) +
    Real.log (Dᵀ * diagonal (fun i => p i * (1 - p i)) * D).det / 2

/-- Finite level-1 logistic fits are needed to form the source's binary predictions.
No existence of an ordinary logistic minimizer is asserted for separated covariates. -/
def LogisticFitsExist {N M C B R Q F H : ℕ} (d : Input N M C B R Q F H)
    (Wstar : Matrix (Fin N) (Fin B × Fin R) ℝ) : Prop :=
  ∀ q k, ∃ θ, IsMinOn
    (logisticLoss (trainingMatrix d.foldOf d.X k) (trainingMatrix d.foldOf Wstar k)
      (trainingTrait d.foldOf d.y k) (omega d q)) Set.univ θ

/-- Logistic stacking with unpenalized covariates, followed by offset association and the
Firth profile penalized likelihood-ratio alternative for rare or unbalanced traits. -/
structure BinaryResult {N M C B R Q F H : ℕ} (d : Input N M C B R Q F H)
    (Wstar : Matrix (Fin N) (Fin B × Fin R) ℝ) where
  logisticAlpha : Fin Q → Fin F → Fin C → ℝ
  logisticEta : Fin Q → Fin F → (Fin B × Fin R) → ℝ
  logisticStacking : ∀ q k, IsMinOn
    (logisticLoss (trainingMatrix d.foldOf d.X k) (trainingMatrix d.foldOf Wstar k)
      (trainingTrait d.foldOf d.y k) (omega d q)) Set.univ
      (logisticAlpha q k, logisticEta q k)
  logisticSelected : Fin Q
  logisticCV : ∀ q,
    (∑ i, (Real.log (1 + Real.exp ((d.X *ᵥ logisticAlpha logisticSelected (d.foldOf i) +
        Wstar *ᵥ logisticEta logisticSelected (d.foldOf i)) i)) -
      d.y i * (d.X *ᵥ logisticAlpha logisticSelected (d.foldOf i) +
        Wstar *ᵥ logisticEta logisticSelected (d.foldOf i)) i)) ≤
    ∑ i, (Real.log (1 + Real.exp
      ((d.X *ᵥ logisticAlpha q (d.foldOf i) + Wstar *ᵥ logisticEta q (d.foldOf i)) i)) -
      d.y i * (d.X *ᵥ logisticAlpha q (d.foldOf i) + Wstar *ᵥ logisticEta q (d.foldOf i)) i)
  logisticLOCO : Fin H → Fin N → ℝ
  logisticMask : ∀ c i, logisticLOCO c i =
    (Wstar *ᵥ fun j => if d.chromosome j.1 = c then 0 else
      logisticEta logisticSelected (d.foldOf i) j) i
  nullCovariates : Fin H → Option (Fin C → ℝ)
  nullCovariatesFits : ∀ c α, nullCovariates c = some α →
    IsMinOn (nullLogisticLoss d.X d.y (logisticLOCO c)) Set.univ α
  nullCovariatesExists : ∀ c,
    (∃ α, IsMinOn (nullLogisticLoss d.X d.y (logisticLOCO c)) Set.univ α) →
      ∃ α, nullCovariates c = some α
  binaryScore : Fin H → (Fin N → ℝ) → Option ℝ
  binaryScoreFormula : ∀ c g α, nullCovariates c = some α →
    let p := fun i => logisticMean ((d.X *ᵥ α + logisticLOCO c) i)
    let V := diagonal (fun i => p i * (1 - p i))
    let z := g - d.X *ᵥ ((d.Xᵀ * V * d.X)⁻¹ *ᵥ (d.Xᵀ *ᵥ (V *ᵥ g)))
    binaryScore c g = some ((z ⬝ᵥ (d.y - p)) / Real.sqrt (z ⬝ᵥ (V *ᵥ z)))
  binaryScoreUnavailable : ∀ c g,
    nullCovariates c = none → binaryScore c g = none
  binaryReference : Measure ℝ
  binaryNormalReference : binaryReference = gaussianReal 0 1
  firthLRT : Fin H → (Fin N → ℝ) → ℝ
  firthCorrection : ∀ c g, Function.Injective (fun θ : Fin C ⊕ Unit → ℝ =>
      associationDesign d.X g *ᵥ θ) →
    firthLRT c g = 2 *
      (sSup (Set.range (fun θ : (Fin C → ℝ) × ℝ =>
        firthObjective d.X d.y g (logisticLOCO c) θ.1 θ.2)) -
       sSup (Set.range (fun α : Fin C → ℝ =>
        firthObjective d.X d.y g (logisticLOCO c) α 0)))
  firthReference : Measure ℝ
  firthChiSquareReference : firthReference = (gaussianReal 0 1).map (fun z => z ^ 2)

/-- Fitted coefficients, block and fold predictions, selected penalties, and association
statistics, together with their optimization and calibration specifications. -/
structure Result {N M C B R Q F H : ℕ} (d : Input N M C B R Q F H) where
  ridge : ∀ (n p : Type) [Fintype n] [Fintype p] [DecidableEq p],
    Matrix n p ℝ → (n → ℝ) → ℝ → (p → ℝ)
  ridgeMinimizes : ∀ (n p : Type) [Fintype n] [Fintype p] [DecidableEq p]
    (D : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ), 0 < lam →
    IsMinOn (ridgeLoss D y lam) Set.univ (ridge n p D y lam)
  ridgeClosedForm : ∀ (n p : Type) [Fintype n] [Fintype p] [DecidableEq p]
    (D : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ), 0 < lam →
    ridge n p D y lam = (Dᵀ * D + lam • 1)⁻¹ *ᵥ (Dᵀ *ᵥ y)
  ridgeMAP : ∀ (n p : Type) [Fintype n] [Fintype p] [DecidableEq p]
    (D : Matrix n p ℝ) (y : n → ℝ) (lam sigma2 : ℝ), 0 < lam → 0 < sigma2 →
    IsMaxOn (ridgePosterior D y lam sigma2) Set.univ (ridge n p D y (sigma2 * lam))
  geneticLaw : ∀ (sigmaG2 : ℝ), 0 ≤ sigmaG2 →
    (effectLaw M sigmaG2).map (fun β => WithLp.toLp 2 (d.G *ᵥ β)) =
      multivariateGaussian 0 (((M : ℝ) * sigmaG2) • kinship d.G)
  phenotypeLaw : ∀ (α : Fin C → ℝ) (sigmaG2 sigmaE2 : ℝ), 0 ≤ sigmaG2 → 0 ≤ sigmaE2 →
    ((effectLaw M sigmaG2).prod (errorLaw N sigmaE2)).map
        (fun z => WithLp.toLp 2 (d.X *ᵥ α + d.G *ᵥ z.1 + z.2)) =
      multivariateGaussian (WithLp.toLp 2 (d.X *ᵥ α))
        (((M : ℝ) * sigmaG2) • kinship d.G + sigmaE2 • 1)
  covariatesRemoved : d.Xᵀ * projection d = 0
  rescaledVariance : ∀ v : Fin N → ℝ, 0 < empiricalVariance v →
    empiricalVariance (rescale v) = 1
  W : Matrix (Fin N) (Fin B × Fin R) ℝ
  fullDataBlocks : ∀ i b r, W i (b, r) =
    ((block d b) *ᵥ ridge _ _ (block d b) (adjustedTrait d) (lambda d r)) i
  rawOOF : Matrix (Fin N) (Fin B × Fin R) ℝ
  outOfFoldBlocks : ∀ i b r, rawOOF i (b, r) =
    ((block d b) *ᵥ ridge _ _
      (trainingMatrix d.foldOf (block d b) (d.foldOf i))
      (trainingTrait d.foldOf (adjustedTrait d) (d.foldOf i)) (lambda d r)) i
  Wstar : Matrix (Fin N) (Fin B × Fin R) ℝ
  standardizedOOF : ∀ i j, Wstar i j = rescale (fun k => rawOOF k j) i
  eta : Fin Q → Fin F → (Fin B × Fin R) → ℝ
  stackingFits : ∀ q k, eta q k = ridge _ _ (trainingMatrix d.foldOf Wstar k)
    (trainingTrait d.foldOf (adjustedTrait d) k) (omega d q)
  selected : Fin Q
  cvMinimizes : ∀ q,
    (∑ i, (adjustedTrait d i - (Wstar *ᵥ eta selected (d.foldOf i)) i) ^ 2) / N ≤
      (∑ i, (adjustedTrait d i - (Wstar *ᵥ eta q (d.foldOf i)) i) ^ 2) / N
  prediction : Fin N → ℝ
  foldwisePrediction : ∀ i, prediction i = (Wstar *ᵥ eta selected (d.foldOf i)) i
  loco : Fin H → Fin N → ℝ
  locoMask : ∀ c i, loco c i =
    (Wstar *ᵥ fun j => if d.chromosome j.1 = c then 0 else eta selected (d.foldOf i) j) i
  residual : Fin H → Fin N → ℝ
  locoResidual : ∀ c, residual c = adjustedTrait d - loco c
  varianceEstimate : Fin H → ℝ
  residualVariance : ∀ c, varianceEstimate c = sumSquares (residual c) / (N - C : ℕ)
  linearBeta : Fin H → (Fin N → ℝ) → ℝ
  linearFits : ∀ c g, IsMinOn
    (fun β => sumSquares (residual c - β • (projection d *ᵥ g))) Set.univ (linearBeta c g)
  linearScore : Fin H → (Fin N → ℝ) → ℝ
  linearScoreFormula : ∀ c g, linearScore c g =
    ((projection d *ᵥ g) ⬝ᵥ residual c) /
      (Real.sqrt (varianceEstimate c) * Real.sqrt (sumSquares (projection d *ᵥ g)))
  linearReference : Measure ℝ
  normalReference : linearReference = gaussianReal 0 1
  binary : binaryPhenotype d.y → LogisticFitsExist d Wstar → BinaryResult d Wstar

/-- Construct the REGENIE procedure for quantitative traits and its logistic/Firth binary
variant. The level-0 ridge solutions minimize penalized squared error and maximize the
independent Gaussian working posterior; error variance `sigma2` changes the penalty to
`sigma2 * lam`.
The genetic law has covariance `σa² K`, with `K = G Gᵀ / M` and `σa² = M sigmaG2`.
Covariates are projected out and nonzero-variance projected data and out-of-fold columns are
rescaled to unit empirical variance. Zero-variance columns are represented by zero.

Level 0 forms full-data block predictions as well as separately refitted out-of-fold
predictions. Level 1 uses the latter, selects the ridge penalty by held-out error, and forms
predictions fold by fold. Its nonempty heritability grid lies in `(0,1)` to give positive
penalties; the specified evenly spaced `[0.01,0.99]` range applies only to level 0.
LOCO masks chromosome-block coefficients in each fold's fitted
vector, keeping the original SNP blocks and out-of-fold predictors. This is approximate
LOCO, not refitting after removing a chromosome. Proximal contamination motivates LOCO;
this approximation is not identified with a chromosome-excluded mixed model.
The `N × BR` compression is intended for the regime
`BR ≪ M`; that informal computational regime is not an additional mathematical precondition.

Quantitative association uses the projected marker, LOCO residual, residual degrees of
freedom `N-C`, and a standard-normal reference with the prediction fixed. For `y i ∈ {0,1}`,
the binary variant jointly fits unpenalized covariates and penalized stacked coefficients
whenever all finite level-1 logistic minimizers exist (`LogisticFitsExist`). It uses a LOCO
logit offset and the covariate-adjusted logistic score at a fitted null covariate vector. Rare or
unbalanced cases use the source's
Firth likelihood-ratio correction (one of its alternatives to saddle-point correction).
An ordinary logistic null fit is returned when its finite minimizer exists; otherwise its
score is unavailable and the Firth correction remains specified. The Firth likelihood-ratio
formula uses one full-model Jeffreys objective under both the unrestricted and null
constraints, and is asserted for full-rank association designs. Reference measures specify
calibration, not exact finite-sample laws for the returned statistics.

Source: J. S. Mbatchou, L. Barnard, J. Backman et al., "Computationally efficient whole-genome
regression for quantitative and binary traits", Nature Genetics 53 (2021), 1097–1103,
Methods, Eqs. (1)–(7), Supplementary Methods, Eqs. (11)–(25), (27)–(34), and LOCO predictions,
https://doi.org/10.1038/s41588-021-00870-7;
bioRxiv, https://doi.org/10.1101/2020.06.19.162354. -/
public def_wanted regenie (N M C B R Q F H : ℕ) (d : Input N M C B R Q F H) : Result d

end

end WantedExt.Biology.RegenieWanted
