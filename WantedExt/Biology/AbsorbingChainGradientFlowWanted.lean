/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Moran
public import MathlibExt.Probability.ErgodicMarkovChain
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.AbsorbingChainGradientFlowWanted

open scoped BigOperators

/-- Column-oriented transient core after relabelling a row-stochastic kernel.
The original column-stochastic matrix is `P.toMatrix.transpose`. -/
def transientCore {N m k : ℕ} (P : StochasticMatrix N)
    (e : Fin (N + 1) ≃ Fin (m + 1) ⊕ Fin k) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => P.prob (e.symm (.inl j)) (e.symm (.inl i))

/-- Absorption block, with absorbing destinations indexing rows. -/
def absorptionBlock {N m k : ℕ} (P : StochasticMatrix N)
    (e : Fin (N + 1) ≃ Fin (m + 1) ⊕ Fin k) :
    Matrix (Fin k) (Fin (m + 1)) ℝ :=
  fun a i => P.prob (e.symm (.inl i)) (e.symm (.inr a))

/-- Definition 1: the relabelled column matrix has blocks `[core, 0; A, I]`,
an irreducible core, and every absorbing state accessible from the core. -/
def IsAdmissible {N m k : ℕ} (P : StochasticMatrix N)
    (e : Fin (N + 1) ≃ Fin (m + 1) ⊕ Fin k) : Prop :=
  1 ≤ k ∧ k < N - 1 ∧
    (transientCore P e).IsIrreducible ∧
    (∀ a s, P.prob (e.symm (.inr a)) s =
      if s = e.symm (.inr a) then 1 else 0) ∧
    (∀ a, ∃ i, 0 < absorptionBlock P e a i)

/-- Definition 2: positive left and right Perron vectors, with the two prescribed
normalizations. The spectral radius is taken over the complexified real core. -/
def IsCharacteristicTriple {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (μ : ℝ) (w z : Fin (m + 1) → ℝ) : Prop :=
  μ = (spectralRadius ℂ (C.map (fun x : ℝ => (x : ℂ)))).toReal ∧
    (∀ i, 0 < w i) ∧ (∀ i, 0 < z i) ∧
    Matrix.vecMul w C = μ • w ∧ C.mulVec z = μ • z ∧
    (∑ i, w i) = 1 ∧ (∑ i, w i * z i) = 1

/-- Equation (12), entrywise: `μ⁻¹ diag(w)⁻¹ Cᵀ diag(w)`. -/
noncomputable def qKernel {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (μ : ℝ) (w : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => C j i * w j / (μ * w i)

/-- Definition 3: symmetry of `diag(w) C diag(z)`. -/
def IsMicroReversible {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (w z : Fin (m + 1) → ℝ) : Prop :=
  (Matrix.diagonal w * C * Matrix.diagonal z).IsSymm

/-- A core supported on its main diagonal and the two adjacent diagonals. -/
def IsTridiagonal {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop :=
  ∀ i j, i.val + 1 < j.val ∨ j.val + 1 < i.val → C i j = 0

/-- Equation (17), continuously extended by zero if either argument is zero.
The formula outside the nonnegative quadrant has no metric interpretation. -/
noncomputable def logarithmicMean (x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    if x = y then x else (x - y) / (Real.log x - Real.log y)
  else 0

/-- Relative entropy on probability vectors; `Real.log 0 = 0` gives the
continuous convention `0 log 0 = 0` at the boundary. -/
noncomputable def relativeEntropy {m : ℕ}
    (π q : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i, q i * Real.log (q i / π i)

/-- Maas's Onsager operator in probability coordinates. A potential `ψ` gives
the tangent vector in the discrete continuity equation (19). -/
noncomputable def maasOnsager {m : ℕ} (K : StochasticMatrix m)
    (π q ψ : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun i => ∑ j, π i * K.prob i j * logarithmicMean (q i / π i) (q j / π j) *
    (ψ i - ψ j)

/-- The Maas metric on tangent vectors represented by potentials. Its quadratic
form is precisely the action density in the discrete Wasserstein formula (18). -/
noncomputable def maasPairing {m : ℕ} (K : StochasticMatrix m)
    (π q ψ φ : Fin (m + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j,
    π i * K.prob i j * logarithmicMean (q i / π i) (q j / π j) *
      (ψ i - ψ j) * (φ i - φ j)

/-- Intrinsic gradient for Maas's discrete Wasserstein Riemannian metric:
`g` is tangent and its metric pairing with every tangent vector equals the
differential of `F`. This definition applies on positive probability vectors
for irreducible reversible `K` with stationary law `π`. -/
def IsMaasGradient {m : ℕ} (K : StochasticMatrix m)
    (π q : Fin (m + 1) → ℝ) (F : (Fin (m + 1) → ℝ) → ℝ)
    (g : Fin (m + 1) → ℝ) : Prop :=
  (∑ i, g i) = 0 ∧ ∃ ψ, g = maasOnsager K π q ψ ∧
    ∀ φ, maasPairing K π q ψ φ = fderiv ℝ F q (maasOnsager K π q φ)

/-- Weighted transient mass in the original time variable. -/
noncomputable def weightedMass {N m k : ℕ}
    (e : Fin (N + 1) ≃ Fin (m + 1) ⊕ Fin k)
    (w : Fin (m + 1) → ℝ) (v : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i, w i * v (e.symm (.inl i))

/-- Equation (15): normalized transient law in the rescaled time variable. -/
noncomputable def rescaledLaw {N m k : ℕ}
    (e : Fin (N + 1) ≃ Fin (m + 1) ⊕ Fin k)
    (μ : ℝ) (w : Fin (m + 1) → ℝ) (p : ℝ → Fin (N + 1) → ℝ)
    (t : ℝ) : Fin (m + 1) → ℝ :=
  fun i => w i * p (t / μ) (e.symm (.inl i)) / weightedMass e w (p (t / μ))

/-- The original column-vector master equation on nonnegative times,
including a right derivative at time zero. -/
def IsEvolution {N : ℕ} (P : StochasticMatrix N)
    (p : ℝ → Fin (N + 1) → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt p
    (P.toMatrix.transpose.mulVec (p t) - p t) (Set.Ici 0) t

/-- Undo the normalization with the original initial weighted mass. -/
noncomputable def recoveredTransient {N m k : ℕ}
    (e : Fin (N + 1) ≃ Fin (m + 1) ⊕ Fin k)
    (μ : ℝ) (w : Fin (m + 1) → ℝ) (p₀ : StochasticMatrix.Distribution N)
    (q : ℝ → Fin (m + 1) → ℝ) (t : ℝ) : Fin (m + 1) → ℝ :=
  fun i => Real.exp (-(1 - μ) * t) * weightedMass e w p₀.val * q (μ * t) i / w i

/-- Recover transient coordinates and integrate the flux into each absorbing
coordinate, retaining the original initial absorbed masses. -/
noncomputable def reconstruction {N m k : ℕ} (P : StochasticMatrix N)
    (e : Fin (N + 1) ≃ Fin (m + 1) ⊕ Fin k)
    (μ : ℝ) (w : Fin (m + 1) → ℝ) (p₀ : StochasticMatrix.Distribution N)
    (q : ℝ → Fin (m + 1) → ℝ) (t : ℝ) : Fin (N + 1) → ℝ :=
  fun s => match e s with
    | .inl i => recoveredTransient e μ w p₀ q t i
    | .inr a => p₀.val (e.symm (.inr a)) +
        ∫ τ in 0..t, ∑ i, absorptionBlock P e a i * recoveredTransient e μ w p₀ q τ i

/-- **Gradient flow structure for absorbing evolutionary chains via the Q-process.**
An admissible column-stochastic chain, represented by the transpose of `P`, has
an irreducible row-stochastic Q-kernel and unique stationary law `π = w ◦ z`.
Micro-reversibility gives detailed balance; two absorbing states with a
tridiagonal core, and the canonical Moran model, satisfy it.

If the Q-kernel is reversible, every solution with nonzero initial transient
mass yields the entropy gradient flow in Maas's discrete Wasserstein geometry
after the normalization and time rescaling (15). Initial zero coordinates are
allowed: the rescaled law is continuous at time zero and strictly positive
for every positive time, where the Riemannian gradient equation holds.
The weighted transient mass decays by the exact factor `exp (-(1 - μ) * t)`.
The full trajectory is reconstructed uniquely from the rescaled law together
with its original initial distribution, including initial absorbed masses.

Source: F. A. C. C. Chalub, L. Monsaingeon, A. M. Ribeiro and M. O. Souza,
"Gradient flow formulations of discrete and continuous evolutionary models:
a unifying perspective", arXiv:1907.01681v2, Section 2, Definitions 1–4,
Lemmas 2–4, Theorems 1–2 and equations (14)–(22),
https://doi.org/10.48550/arXiv.1907.01681.
Published in Acta Applicandae Mathematicae 171 (2021), article 24,
https://doi.org/10.1007/s10440-021-00391-9. -/
public theorem_wanted absorbingChain_entropy_gradientFlow {N m k : ℕ}
    (P : StochasticMatrix N) (e : Fin (N + 1) ≃ Fin (m + 1) ⊕ Fin k)
    (μ : ℝ) (w z : Fin (m + 1) → ℝ)
    (hadmissible : IsAdmissible P e)
    (hcharacteristic : IsCharacteristicTriple (transientCore P e) μ w z) :
    0 < μ ∧ μ < 1 ∧
    ∃ (K : StochasticMatrix m) (π : StochasticMatrix.Distribution m),
      K.toMatrix = qKernel (transientCore P e) μ w ∧
      K.IsIrreducible ∧ π.val = (fun i => w i * z i) ∧
      (∀ i, 0 < π.val i) ∧ K.IsStationary π ∧
      (∀ σ : StochasticMatrix.Distribution m, K.IsStationary σ → σ = π) ∧
      (IsMicroReversible (transientCore P e) w z →
        K.DetailedBalance π ∧ K.IsReversible) ∧
      (k = 2 → IsTridiagonal (transientCore P e) →
        IsMicroReversible (transientCore P e) w z) ∧
      ((∃ (r : ℝ) (hr : 0 < r),
        P = MathlibExt.Biology.PopulationGenetics.Moran.moranMatrix N hr) →
        IsMicroReversible (transientCore P e) w z) ∧
      (K.IsReversible → ∀ (p₀ : StochasticMatrix.Distribution N)
        (p : ℝ → Fin (N + 1) → ℝ), p 0 = p₀.val → IsEvolution P p →
        (∃ i, 0 < p₀.val (e.symm (.inl i))) →
        let q := rescaledLaw e μ w p
        ContinuousOn q (Set.Ici 0) ∧
        (∀ t, 0 ≤ t → (∀ i, 0 ≤ q t i) ∧ (∑ i, q t i) = 1) ∧
        (∀ t, 0 < t → ∀ i, 0 < q t i) ∧
        (∀ t, 0 < t → ∃ g,
          IsMaasGradient K π.val (q t) (relativeEntropy π.val) g ∧
          HasDerivAt q (-g) t) ∧
        (∀ t, 0 ≤ t → weightedMass e w (p t) =
          Real.exp (-(1 - μ) * t) * weightedMass e w p₀.val) ∧
        (∀ t, 0 ≤ t → p t = reconstruction P e μ w p₀ q t) ∧
        (∀ (p' : ℝ → Fin (N + 1) → ℝ), p' 0 = p₀.val → IsEvolution P p' →
          (∀ t, 0 ≤ t → rescaledLaw e μ w p' t = q t) →
          ∀ t, 0 ≤ t → p' t = p t))

end WantedExt.Biology.AbsorbingChainGradientFlowWanted
