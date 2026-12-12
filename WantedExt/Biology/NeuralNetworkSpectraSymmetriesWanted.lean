/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Neural network spectra and symmetries

Formal target statements for four theorems of mathematical neuroscience:

1. **Rajan–Abbott spectra of Dale's-law synaptic matrices (2006).** An exact characteristic
   polynomial identity: adding column means to a zero-row-sum matrix moves one zero eigenvalue to
   the sum of the means and leaves the rest of the spectrum unchanged. Tao's theorem (2013) that
   the row-centred iid model with balanced means obeys the circular law with no outliers. The
   deterministic equivalent of Cook, Hachem, Najim and Renfrew (2018) for the two-population
   column variance profile: Rajan and Abbott's radially symmetric, non-uniform density on the disk
   of radius `√(f σ_E² + (1 - f) σ_I²)`.
2. **Bressloff–Cowan–Golubitsky V1 hallucination planforms (2001).** Shift-twist equivariance of
   the orientation-selective neural field under the Euclidean group `E(2)`, the classification of
   the axial planforms (rolls and squares) of the square-lattice shift-twist action on the
   critical eigenspace, and the equivariant branching of both planforms.
3. **Ermentrout–Kopell phase-locking in oscillator chains (1984).** For a nearest-neighbour chain
   with odd coupling, the exact partial-sum criterion for `1:1` phase-locking, the critical
   frequency gradient above which global `1:1` locking is lost for a linear gradient, and the
   linear stability of the locked state for sine coupling.
4. **The H/K theorem behind the Golubitsky–Stewart–Buono–Collins gait classification (1998–2001).**
   The pairs `K ⊆ H` of spatial and spatio-temporal symmetries realised by periodic solutions of
   equivariant systems of a finite group acting linearly on `ℝⁿ`.

Sources:
- K. Rajan and L. F. Abbott, *Eigenvalue spectra of random matrices for neural networks*, Phys.
  Rev. Lett. 97 (2006), 188104.
- T. Tao, *Outliers in the spectrum of iid matrices with bounded rank perturbations*, Probab.
  Theory Related Fields 155 (2013), 231–263, https://arxiv.org/abs/1012.4818, Definitions 1.1–1.2,
  Theorem 1.13 and Corollary 1.14.
- N. Cook, W. Hachem, J. Najim and D. Renfrew, *Non-Hermitian random matrices with a variance
  profile (I): deterministic equivalents and limiting ESDs*, Electron. J. Probab. 23 (2018),
  https://arxiv.org/abs/1612.04428, Assumptions A0–A2, Theorem 3.1 and Remark 3.1.
- P. C. Bressloff, J. D. Cowan, M. Golubitsky, P. J. Thomas and M. C. Wiener, *Geometric visual
  hallucinations, Euclidean symmetry and the functional architecture of striate cortex*, Philos.
  Trans. R. Soc. Lond. B 356 (2001), 299–330.
- G. B. Ermentrout and J. D. Cowan, *A mathematical theory of visual hallucination patterns*,
  Biol. Cybernet. 34 (1979), 137–150.
- G. Cicogna, *Symmetry breakdown from bifurcation*, Lett. Nuovo Cimento 31 (1981), 600–602;
  M. Golubitsky, I. Stewart and D. G. Schaeffer, *Singularities and Groups in Bifurcation Theory*,
  Vol. II, Springer (1988), Chapter XIII (the equivariant branching lemma).
- A. H. Cohen, P. J. Holmes and R. H. Rand, *The nature of the coupling between segmental
  oscillators of the lamprey spinal generator for locomotion: a mathematical model*, J. Math.
  Biol. 13 (1982), 345–369.
- G. B. Ermentrout and N. Kopell, *Frequency plateaus in a chain of weakly coupled oscillators,
  I*, SIAM J. Math. Anal. 15 (1984), 215–237.
- N. Kopell and G. B. Ermentrout, *Symmetry and phaselocking in chains of weakly coupled
  oscillators*, Comm. Pure Appl. Math. 39 (1986), 623–660.
- M. Golubitsky, I. Stewart, P.-L. Buono and J. J. Collins, *A modular network for legged
  locomotion*, Phys. D 115 (1998), 56–72, and *Symmetry in locomotor central pattern generators
  and animal gaits*, Nature 401 (1999), 693–695.
- P.-L. Buono and M. Golubitsky, *Models of central pattern generators for quadruped locomotion.
  I. Primary gaits*, J. Math. Biol. 42 (2001), 291–326; M. Golubitsky and I. Stewart, *The
  Symmetry Perspective*, Progress in Mathematics 200, Birkhäuser (2002), the H/K Theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace WantedExt.Biology.NeuralNetworkSpectraSymmetriesWanted

/-! ## Rajan–Abbott spectra of Dale's-law synaptic matrices -/

/-- The eigenvalues, with algebraic multiplicity, of a real square matrix: the roots of the
characteristic polynomial of its complexification. -/
noncomputable def complexEigenvalues {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Multiset ℂ :=
  (A.map (fun x : ℝ => (x : ℂ))).charpoly.roots

/-- The integral of `F` against the empirical spectral distribution `N⁻¹ ∑ᵢ δ_{λᵢ}` of a real
`N × N` matrix, the sum running over its eigenvalues with multiplicity. -/
noncomputable def esdIntegral {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (F : ℂ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ((complexEigenvalues A).map F).sum

/-- The integral of `F` against the circular law, the uniform probability measure
`π⁻¹ 𝟙_{|z| ≤ 1} dz` on the closed unit disk of `ℂ`. -/
noncomputable def circularIntegral (F : ℂ → ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, F z

/-- Dale's-law column means on `N` neurons: the `k` excitatory columns `j < k` have mean `μE` and
the inhibitory columns `j ≥ k` have mean `-μI`. -/
noncomputable def daleColumnMean {N : ℕ} (k : ℕ) (μE μI : ℝ) (j : Fin N) : ℝ :=
  if (j : ℕ) < k then μE else -μI

/-- **Rajan–Abbott row-sum identity** (Rajan and Abbott 2006; Tao 2013, the identity before
Corollary 1.14). Let `Y` be a real `N × N` matrix whose rows sum to zero, `Y *ᵥ 1 = 0`, and let
`m : Fin N → ℝ` be column means, added as the rank-one matrix `M i j = m j`. Then:

1. `X * charpoly (Y + M) = (X - C (∑ j, m j)) * charpoly Y`: the spectrum of `Y + M` is that of
   `Y` with one zero eigenvalue moved to the single outlier `∑ j, m j`;
2. under balance, `∑ j, m j = 0`, the matrices `Y + M` and `Y` have the same characteristic
   polynomial, so the means create no outlier at all;
3. for Dale's-law means with `k ≤ N` excitatory columns of mean `μE` and `N - k` inhibitory
   columns of mean `-μI`, the outlier is `∑ j, daleColumnMean k μE μI j = k μE - (N - k) μI`,
   which is `N (f μE - (1 - f) μI)` for `k = f N`. -/
theorem_wanted charpoly_add_columnMean_of_rowSum_eq_zero {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Y.mulVec (fun _ => (1 : ℝ)) = 0) (m : Fin N → ℝ) :
    Polynomial.X * (Y + Matrix.of fun _ j => m j).charpoly =
        (Polynomial.X - Polynomial.C (∑ j, m j)) * Y.charpoly ∧
      ((∑ j, m j) = 0 → (Y + Matrix.of fun _ j => m j).charpoly = Y.charpoly) ∧
      ∀ k : ℕ, k ≤ N → ∀ μE μI : ℝ,
        ∑ j : Fin N, daleColumnMean k μE μI j = (k : ℝ) * μE - ((N : ℝ) - k) * μI

/-- The row-centred synaptic matrix `n^{-1/2} Xₙ Pₙ + Mₙ` of size `n`, where `Pₙ = I - n⁻¹ 1 1ᵀ`
removes the mean of each row of the iid array `X`, and `Mₙ i j = m n j` adds the column means of
row `n` of `m`. -/
noncomputable def rowCenteredPlusMean {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (m : ℕ → ℕ → ℝ) (n : ℕ)
    (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (X i j ω - (n : ℝ)⁻¹ * ∑ l : Fin n, X i l ω) / Real.sqrt n + m n j

/-- **No outliers for row-centred matrices with balanced means** (Tao 2013, Theorem 1.13 and
Corollary 1.14, made rigorous from Rajan and Abbott 2006). Let `X i j` (`i, j ∈ ℕ`) be an iid
array of real random variables on a probability space, with mean zero and variance one, and let
`m n j` be deterministic column means with `∑_{j < n} m n j = 0` for every `n` (for example
balanced Dale's-law means). Let `Aₙ = rowCenteredPlusMean X m n`. Then:

1. (Circular law) for every continuous, compactly supported `F : ℂ → ℝ`, almost surely the
   empirical spectral integrals `esdIntegral Aₙ F` converge to `circularIntegral F`;
2. (No outliers) if moreover `X 0 0` has a finite fourth moment, then for every `ε > 0`, almost
   surely, for all sufficiently large `n` every eigenvalue of `Aₙ` has modulus at most `1 + ε`
   and some eigenvalue has modulus at least `1 - ε`; that is, the spectral radius tends to one,
   however large the means are. -/
theorem_wanted esd_rowCenteredPlusMean_tendsto_circular
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → ℕ → Ω → ℝ) (hindep : iIndepFun (fun p : ℕ × ℕ => X p.1 p.2) P)
    (hident : ∀ i j, IdentDistrib (X i j) (X 0 0) P P)
    (hmean : ∫ ω, X 0 0 ω ∂P = 0) (hvar : ∫ ω, X 0 0 ω ^ 2 ∂P = 1)
    (m : ℕ → ℕ → ℝ) (hbal : ∀ n, ∑ j ∈ Finset.range n, m n j = 0) :
    (∀ F : ℂ → ℝ, Continuous F → HasCompactSupport F →
      ∀ᵐ ω ∂P, Tendsto (fun n => esdIntegral (rowCenteredPlusMean X m n ω) F) atTop
        (𝓝 (circularIntegral F))) ∧
    (Integrable (fun ω => X 0 0 ω ^ 4) P →
      ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        (∀ z ∈ complexEigenvalues (rowCenteredPlusMean X m n ω), ‖z‖ ≤ 1 + ε) ∧
        ∃ z ∈ complexEigenvalues (rowCenteredPlusMean X m n ω), 1 - ε ≤ ‖z‖)

/-- The squared spectral radius `ρ = α a + (1 - α) b` of the two-population column variance
profile: a fraction `α` of the columns has variance `a / n` and the rest has variance `b / n`. -/
noncomputable def daleSpectralRadiusSq (α a b : ℝ) : ℝ :=
  α * a + (1 - α) * b

/-- The positive root `u(s)` of `a b u² + (s² (a + b) - a b) u + s⁴ - ρ s² = 0`, equivalently of
`α a / (s² + a u) + (1 - α) b / (s² + b u) = 1` for `0 < s < √ρ` (Cook, Hachem, Najim and
Renfrew 2018, Remark 3.1):
`u(s) = (a b - s² (a + b) + √(s⁴ (a - b)² + 2 s² a b (2 ρ - (a + b)) + a² b²)) / (2 a b)`. -/
noncomputable def daleU (α a b s : ℝ) : ℝ :=
  (a * b - s ^ 2 * (a + b) +
      Real.sqrt (s ^ 4 * (a - b) ^ 2 +
        2 * s ^ 2 * a * b * (2 * daleSpectralRadiusSq α a b - (a + b)) + a ^ 2 * b ^ 2)) /
    (2 * a * b)

/-- Rajan and Abbott's radial eigenvalue density for the two-population column variance profile
(Cook, Hachem, Najim and Renfrew 2018, Equation (3.1)): with `c = 2 ρ - (a + b)`,
`φ(r) = ((a + b) - (r² (a - b)² + a b c) / √(r⁴ (a - b)² + 2 r² a b c + a² b²)) / (2 π a b)`. -/
noncomputable def daleRadialDensity (α a b r : ℝ) : ℝ :=
  let c := 2 * daleSpectralRadiusSq α a b - (a + b)
  ((a + b) - (r ^ 2 * (a - b) ^ 2 + a * b * c) /
      Real.sqrt (r ^ 4 * (a - b) ^ 2 + 2 * r ^ 2 * a * b * c + a ^ 2 * b ^ 2)) /
    (2 * Real.pi * a * b)

/-- The limiting eigenvalue law of the two-population column variance profile: the measure on `ℂ`
with density `daleRadialDensity α a b |z|` on the open disk `|z|² < ρ` and zero outside it. -/
noncomputable def daleLimitMeasure (α a b : ℝ) : Measure ℂ :=
  (volume : Measure ℂ).withDensity
    (Set.indicator {z : ℂ | ‖z‖ ^ 2 < daleSpectralRadiusSq α a b}
      (fun z => ENNReal.ofReal (daleRadialDensity α a b ‖z‖)))

/-- The fluctuation part `Yₙ i j = σ_j X i j / √n` of a Dale's-law synaptic matrix of size `n`:
the `k n` excitatory columns `j < k n` have standard deviation `σE` and the others `σI`. -/
noncomputable def daleColumnProfileMatrix {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (k : ℕ → ℕ)
    (σE σI : ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if (j : ℕ) < k n then σE else σI) * X i j ω / Real.sqrt n

/-- **Rajan–Abbott spectrum of the Dale's-law variance profile** (Rajan and Abbott 2006, made
rigorous by Cook, Hachem, Najim and Renfrew 2018, Theorem 3.1 and Remark 3.1). Let `σE, σI > 0`,
`a = σE²`, `b = σI²`, and `0 ≤ α ≤ 1`, with `ρ = α a + (1 - α) b`. Then:

1. `daleLimitMeasure α a b` is a probability measure, and for `0 < s` with `s² < ρ` it gives the
   closed disk of radius `s` the mass `1 - u(s)`, where `u(s) = daleU α a b s` lies in `(0, 1)` and
   solves `α a / (s² + a u) + (1 - α) b / (s² + b u) = 1`;
2. (non-uniform density) if `0 < α < 1` and `σE ≠ σI`, the density at the centre exceeds the
   uniform density on the disk: `1 / (π ρ) < daleRadialDensity α a b 0`;
3. (deterministic equivalent) let `X i j` be an iid array of real random variables with mean
   zero, variance one and `𝔼 |X 0 0|^(4 + ε) < ∞` for some `ε > 0`, and let `k n ≤ n`. For every
   continuous, compactly supported `F : ℂ → ℝ` and every `δ > 0`, the probability that
   `esdIntegral (daleColumnProfileMatrix X k σE σI n) F` differs from
   `∫ F d(daleLimitMeasure (k n / n) a b)` by more than `δ` tends to zero. -/
theorem_wanted esd_daleColumnProfile_deterministicEquivalent (σE σI : ℝ) (hσE : 0 < σE)
    (hσI : 0 < σI) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → ℕ → Ω → ℝ) (hindep : iIndepFun (fun p : ℕ × ℕ => X p.1 p.2) P)
    (hident : ∀ i j, IdentDistrib (X i j) (X 0 0) P P)
    (hmean : ∫ ω, X 0 0 ω ∂P = 0) (hvar : ∫ ω, X 0 0 ω ^ 2 ∂P = 1)
    (hmom : ∃ ε : ℝ, 0 < ε ∧ Integrable (fun ω => |X 0 0 ω| ^ (4 + ε)) P)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      IsProbabilityMeasure (daleLimitMeasure α (σE ^ 2) (σI ^ 2)) ∧
      ∀ s : ℝ, 0 < s → s ^ 2 < daleSpectralRadiusSq α (σE ^ 2) (σI ^ 2) →
        daleLimitMeasure α (σE ^ 2) (σI ^ 2) (Metric.closedBall 0 s) =
          ENNReal.ofReal (1 - daleU α (σE ^ 2) (σI ^ 2) s) ∧
        0 < daleU α (σE ^ 2) (σI ^ 2) s ∧ daleU α (σE ^ 2) (σI ^ 2) s < 1 ∧
        α * σE ^ 2 / (s ^ 2 + σE ^ 2 * daleU α (σE ^ 2) (σI ^ 2) s) +
          (1 - α) * σI ^ 2 / (s ^ 2 + σI ^ 2 * daleU α (σE ^ 2) (σI ^ 2) s) = 1) ∧
    (∀ α : ℝ, 0 < α → α < 1 → σE ≠ σI →
      1 / (Real.pi * daleSpectralRadiusSq α (σE ^ 2) (σI ^ 2)) <
        daleRadialDensity α (σE ^ 2) (σI ^ 2) 0) ∧
    ∀ F : ℂ → ℝ, Continuous F → HasCompactSupport F → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n => P {ω | δ < |esdIntegral (daleColumnProfileMatrix X k σE σI n ω) F -
            ∫ z, F z ∂(daleLimitMeasure ((k n : ℝ) / n) (σE ^ 2) (σI ^ 2))|})
          atTop (𝓝 0)

/-! ## Bressloff–Cowan–Golubitsky V1 hallucination planforms -/

/-- Rotation of the plane `ℝ × ℝ` by the angle `θ`. -/
noncomputable def planeRotation (θ : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * r.1 - Real.sin θ * r.2, Real.sin θ * r.1 + Real.cos θ * r.2)

/-- The shift-twist action of the Euclidean group `E(2)` on cortical position `r ∈ ℝ × ℝ` and
preferred orientation `φ` (taken modulo `π`): the element with translation `s`, rotation angle
`θ` and reflection flag `e` maps `(r, φ)` to `(R_θ r + s, φ + θ)` if `e = false`, and to
`(R_θ κ r + s, θ - φ)` if `e = true`, where `κ (x, y) = (x, -y)`. -/
noncomputable def shiftTwist (s : ℝ × ℝ) (θ : ℝ) (e : Bool) (r : ℝ × ℝ) (φ : ℝ) :
    (ℝ × ℝ) × ℝ :=
  if e then (planeRotation θ (r.1, -r.2) + s, θ - φ) else (planeRotation θ r + s, φ + θ)

/-- `a` solves the Ermentrout–Cowan–Bressloff neural field equation on V1,
`∂ₜ a(r, φ, t) = -α a(r, φ, t) + (μ / π) ∫_{ℝ²} ∫_0^π w(r, φ | r', φ') σ(a(r', φ', t)) dφ' dr'`,
with decay rate `α`, coupling strength `μ`, firing-rate function `σ` and weights `w`. -/
def IsV1FieldSolution (α μ : ℝ) (σ : ℝ → ℝ) (w : ℝ × ℝ → ℝ → ℝ × ℝ → ℝ → ℝ)
    (a : ℝ → ℝ × ℝ → ℝ → ℝ) : Prop :=
  ∀ t r φ, HasDerivAt (fun τ => a τ r φ)
    (-α * a t r φ + μ / Real.pi *
      ∫ r' : ℝ × ℝ, ∫ φ' in (0 : ℝ)..Real.pi, w r φ r' φ' * σ (a t r' φ')) t

/-- **Shift-twist `E(2)` equivariance of the V1 neural field** (Bressloff, Cowan, Golubitsky,
Thomas and Wiener 2001). Suppose the weights `w` are invariant under the shift-twist action,
`w (g (r, φ)) (g (r', φ')) = w (r, φ) (r', φ')` for every `g = shiftTwist s θ e`, and are
`π`-periodic in the orientation `φ'`. If `a` solves the neural field equation
(`IsV1FieldSolution`) and is `π`-periodic in `φ`, then for every element `(s, θ, e)` of `E(2)`
the transformed activity `(t, r, φ) ↦ a t (shiftTwist s θ e r φ)` solves the same equation. -/
theorem_wanted v1FieldSolution_comp_shiftTwist (α μ : ℝ) (σ : ℝ → ℝ)
    (w : ℝ × ℝ → ℝ → ℝ × ℝ → ℝ → ℝ)
    (hw : ∀ s θ e r φ r' φ', w (shiftTwist s θ e r φ).1 (shiftTwist s θ e r φ).2
      (shiftTwist s θ e r' φ').1 (shiftTwist s θ e r' φ').2 = w r φ r' φ')
    (hwper : ∀ r φ r' φ', w r φ r' (φ' + Real.pi) = w r φ r' φ')
    (a : ℝ → ℝ × ℝ → ℝ → ℝ) (haper : ∀ t r φ, a t r (φ + Real.pi) = a t r φ)
    (ha : IsV1FieldSolution α μ σ w a) (s : ℝ × ℝ) (θ : ℝ) (e : Bool) :
    IsV1FieldSolution α μ σ w
      (fun t r φ => a t (shiftTwist s θ e r φ).1 (shiftTwist s θ e r φ).2)

/-- The action of `T² ⋊ D₄` on the amplitudes `(z₁, z₂) ∈ ℂ²` of the square-lattice critical
planforms `a(r, φ) = ∑ⱼ zⱼ u(φ - φⱼ) e^{i kⱼ · r} + c.c.` of the shift-twist neural field
(Bressloff et al. 2001), with `u` even (`odd = false`) or odd (`odd = true`). The element
`(θ₁, θ₂, k, e)` applies the reflection `κ (z₁, z₂) = (ε z₁, ε z̄₂)` (`ε = 1` for even and `-1`
for odd planforms) if `e = true`, then `k` times the rotation by `π / 2`,
`ξ (z₁, z₂) = (z̄₂, z₁)`, then the translation `(z₁, z₂) ↦ (e^{-i θ₁} z₁, e^{-i θ₂} z₂)`. -/
noncomputable def squareLatticeAction (odd : Bool) (θ₁ θ₂ : ℝ) (k : ℕ) (e : Bool)
    (z : ℂ × ℂ) : ℂ × ℂ :=
  let ε : ℂ := if odd then -1 else 1
  let κz : ℂ × ℂ := if e then (ε * z.1, ε * starRingEnd ℂ z.2) else z
  let ξz : ℂ × ℂ := (fun v : ℂ × ℂ => (starRingEnd ℂ v.2, v.1))^[k] κz
  (Complex.exp (-(θ₁ : ℂ) * Complex.I) * ξz.1, Complex.exp (-(θ₂ : ℂ) * Complex.I) * ξz.2)

/-- `z` is an axial planform: the fixed-point space of its isotropy subgroup in `T² ⋊ D₄` is the
real line `ℝ z`. -/
def IsAxialSquarePlanform (odd : Bool) (z : ℂ × ℂ) : Prop :=
  ∀ v : ℂ × ℂ,
    (∀ θ₁ θ₂ k e, squareLatticeAction odd θ₁ θ₂ k e z = z →
      squareLatticeAction odd θ₁ θ₂ k e v = v) ↔
    ∃ t : ℝ, v = ((t : ℂ) * z.1, (t : ℂ) * z.2)

/-- **Square-lattice V1 planforms** (Bressloff, Cowan, Golubitsky, Thomas and Wiener 2001, for
even and odd planforms; the equivariant branching lemma of Cicogna 1981 and Golubitsky, Stewart and
Schaeffer 1988). For the action `squareLatticeAction odd` of `T² ⋊ D₄` on `ℂ²`:

1. (Axial classification) a nonzero `z` is axial if and only if some group element maps it to a
   roll `(x, 0)` or a square `(x, x)` with real `x ≠ 0`;
2. (Equivariant branching) let `f : ℂ² × ℝ → ℂ²` be `C²` and equivariant,
   `f (g z, p) = g (f (z, p))`, with linearisation `D_z f (0, p) = c(p) id`, `c(0) = 0` and
   `c'(0) ≠ 0`. Then there are `δ > 0` and parameter curves `pR, pS` tending to `0` at `0` such
   that for `0 < |t| < δ` the roll `(t, 0)` solves `f ((t, 0), pR t) = 0` and the square `(t, t)`
   solves `f ((t, t), pS t) = 0`. -/
theorem_wanted squareLattice_axial_planforms_and_branches (odd : Bool) :
    (∀ z : ℂ × ℂ, z ≠ 0 →
      (IsAxialSquarePlanform odd z ↔
        ∃ θ₁ θ₂ k e, ∃ x : ℝ, x ≠ 0 ∧
          (squareLatticeAction odd θ₁ θ₂ k e z = ((x : ℂ), 0) ∨
            squareLatticeAction odd θ₁ θ₂ k e z = ((x : ℂ), (x : ℂ))))) ∧
    ∀ (f : (ℂ × ℂ) × ℝ → ℂ × ℂ) (c : ℝ → ℝ) (c' : ℝ), ContDiff ℝ 2 f →
      (∀ θ₁ θ₂ k e z p, f (squareLatticeAction odd θ₁ θ₂ k e z, p) =
        squareLatticeAction odd θ₁ θ₂ k e (f (z, p))) →
      (∀ p, HasFDerivAt (fun z => f (z, p)) (c p • ContinuousLinearMap.id ℝ (ℂ × ℂ)) 0) →
      c 0 = 0 → HasDerivAt c c' 0 → c' ≠ 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ pR pS : ℝ → ℝ,
        Tendsto pR (𝓝 0) (𝓝 0) ∧ Tendsto pS (𝓝 0) (𝓝 0) ∧
        ∀ t : ℝ, 0 < |t| → |t| < δ →
          f (((t : ℂ), 0), pR t) = 0 ∧ f (((t : ℂ), (t : ℂ)), pS t) = 0

/-! ## Ermentrout–Kopell phase-locking in chains of coupled oscillators -/

/-- The right-hand side of the nearest-neighbour chain
`θ̇_k = ω_k + H(θ_{k+1} - θ_k) + H(θ_{k-1} - θ_k)`, in which the first oscillator has no
`θ_{k-1}` term and the last has no `θ_{k+1}` term. -/
noncomputable def chainField {N : ℕ} (H : ℝ → ℝ) (ω θ : Fin N → ℝ) (k : Fin N) : ℝ :=
  ω k + (if h : (k : ℕ) + 1 < N then H (θ ⟨(k : ℕ) + 1, h⟩ - θ k) else 0) +
    (if 0 < (k : ℕ) then
      H (θ ⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le (k : ℕ) 1) k.isLt⟩ - θ k) else 0)

/-- `θ(t) = Ω t + c` is a `1:1` phase-locked solution of the chain with common frequency `Ω` and
phase offsets `c`. -/
def IsPhaseLockedChain {N : ℕ} (H : ℝ → ℝ) (ω : Fin N → ℝ) (Ω : ℝ) (c : Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ k : Fin N,
    HasDerivAt (fun s => Ω * s + c k) (chainField H ω (fun j => Ω * t + c j) k) t

/-- **Phase-locking criterion for chains with odd coupling** (Cohen, Holmes and Rand 1982;
Ermentrout and Kopell 1984). Let `N ≥ 1`, let the coupling `H` be continuous and odd with maximum
value `M`, and let `ω` be the intrinsic frequencies. Then:

1. the chain has a `1:1` phase-locked solution if and only if every partial sum of frequency
   deviations is at most `M` in absolute value: `|∑_{j ≤ k} (ω_j - ω̄)| ≤ M` for all `k`, where
   `ω̄ = N⁻¹ ∑ᵢ ωᵢ`;
2. every phase-locked solution oscillates at the mean frequency `ω̄`. -/
theorem_wanted phaseLockedChain_iff_partialSums_le {N : ℕ} (hN : 1 ≤ N) (H : ℝ → ℝ)
    (hHc : Continuous H) (hHodd : ∀ x, H (-x) = -H x) (M : ℝ) (hM : ∀ x, H x ≤ M)
    (hMatt : ∃ x, H x = M) (ω : Fin N → ℝ) :
    ((∃ Ω c, IsPhaseLockedChain H ω Ω c) ↔
      ∀ k : Fin N, |∑ j ∈ Finset.Iic k, (ω j - (∑ i, ω i) / N)| ≤ M) ∧
    ∀ Ω c, IsPhaseLockedChain H ω Ω c → Ω = (∑ i, ω i) / N

/-- **Critical frequency gradient for global 1:1 locking** (Ermentrout and Kopell 1984; Cohen,
Holmes and Rand 1982). For `N ≥ 1` oscillators (`_hN` is retained from the model setting; `N = 0`
holds trivially) with continuous odd coupling `H` of maximum value `M` and the linear frequency
gradient `ω_k = ω₀ + δ k`, the chain phase-locks if and only if `|δ| ⌊N² / 4⌋ ≤ 2 M`; above this
critical gradient (`8 M / N²` for even `N`) global `1:1` locking is lost. -/
theorem_wanted phaseLockedChain_linearGradient_iff {N : ℕ} (_hN : 1 ≤ N) (H : ℝ → ℝ)
    (hHc : Continuous H) (hHodd : ∀ x, H (-x) = -H x) (M : ℝ) (hM : ∀ x, H x ≤ M)
    (hMatt : ∃ x, H x = M) (ω₀ δ : ℝ) :
    (∃ Ω c, IsPhaseLockedChain H (fun k : Fin N => ω₀ + δ * ((k : ℕ) : ℝ)) Ω c) ↔
      |δ| * ((N ^ 2 / 4 : ℕ) : ℝ) ≤ 2 * M

/-- **Stability of the locked state for sine coupling** (Cohen, Holmes and Rand 1982; Kopell and
Ermentrout 1986). Let `N ≥ 1` (`_hN` is retained from the model setting; `N = 0` holds vacuously),
`H = a sin` with `a > 0`, and suppose every partial sum of frequency deviations is strictly below
`a`: `|∑_{j ≤ k} (ω_j - ω̄)| < a`. Then there is a phase-locked solution with offsets `c` at the
mean frequency `ω̄` whose linearisation `J = D chainField(c)` is negative definite transverse to
the phase-shift direction: for every `v` that is not constant, `∑ₖ vₖ (J v)ₖ < 0`. -/
theorem_wanted phaseLockedChain_sine_stable {N : ℕ} (_hN : 1 ≤ N) (a : ℝ) (ha : 0 < a)
    (ω : Fin N → ℝ) (hS : ∀ k : Fin N, |∑ j ∈ Finset.Iic k, (ω j - (∑ i, ω i) / N)| < a) :
    ∃ c : Fin N → ℝ, IsPhaseLockedChain (fun x => a * Real.sin x) ω ((∑ i, ω i) / N) c ∧
      ∀ v : Fin N → ℝ, (∃ i j, v i ≠ v j) →
        ∑ k, v k *
          fderiv ℝ (fun θ : Fin N → ℝ => chainField (fun x => a * Real.sin x) ω θ) c v k < 0

/-! ## The H/K theorem for central pattern generator gaits -/

/-- The fixed-point subspace `Fix(K) = {v | ∀ γ ∈ K, ρ γ v = v}` of a subgroup `K`. -/
noncomputable def fixSubspace {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ Γ V) (K : Subgroup Γ) : Submodule ℝ V :=
  ⨅ (γ : Γ) (_ : γ ∈ K), LinearMap.ker (ρ γ - LinearMap.id)

/-- The set `L_K = ⋃_{γ ∉ K} Fix(γ) ∩ Fix(K)` of points of `Fix(K)` with isotropy larger than
`K`. -/
def singularFixSet {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ Γ V) (K : Subgroup Γ) : Set V :=
  {v | v ∈ fixSubspace ρ K ∧ ∃ γ : Γ, γ ∉ K ∧ ρ γ v = v}

/-- **The H/K theorem** (Buono and Golubitsky 2001; Golubitsky and Stewart 2002), the
classification tool of the Golubitsky–Stewart–Buono–Collins gait theory. Let a finite group `Γ`
act linearly on `ℝⁿ` by `ρ`, and let `K, H` be subgroups. There is a `C¹` vector field `f` with
`f (ρ γ v) = ρ γ (f v)` having a nonconstant periodic solution `x` (`x' = f x`, `x (t + T) = x t`
for some `T > 0`) whose spatial symmetries `{γ | ∀ t, ρ γ (x t) = x t}` are exactly `K` and
whose spatio-temporal symmetries `{γ | ∃ θ, ∀ t, ρ γ (x t) = x (t + θ)}` are exactly `H`, if and
only if:

1. `K ⊆ H`, `K` is normal in `H`, and `H / K` is cyclic: some `g ∈ H` has `(g ^ m)⁻¹ h ∈ K` for
   an integer `m`, for each `h ∈ H`;
2. `K` is an isotropy subgroup: `K = {γ | ρ γ v = v}` for some `v`;
3. `dim Fix(K) ≥ 2`, and if `dim Fix(K) = 2` then `H = K` or `H` is the normaliser of `K`;
4. `H` leaves invariant a connected component of `Fix(K) \ L_K`. -/
theorem_wanted spatiotemporalSymmetries_iff {Γ : Type*} [Group Γ] [Finite Γ] {n : ℕ}
    (ρ : Representation ℝ Γ (EuclideanSpace ℝ (Fin n))) (K H : Subgroup Γ) :
    (∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 f ∧
        (∀ γ v, f (ρ γ v) = ρ γ (f v)) ∧
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n), (∀ t, HasDerivAt x (f (x t)) t) ∧
          (∃ T : ℝ, 0 < T ∧ Function.Periodic x T) ∧ (∃ t₁ t₂, x t₁ ≠ x t₂) ∧
          (∀ γ, γ ∈ K ↔ ∀ t, ρ γ (x t) = x t) ∧
          (∀ γ, γ ∈ H ↔ ∃ θ : ℝ, ∀ t, ρ γ (x t) = x (t + θ))) ↔
      (K ≤ H ∧ (∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K) ∧
        ∃ g ∈ H, ∀ h ∈ H, ∃ m : ℤ, (g ^ m)⁻¹ * h ∈ K) ∧
      (∃ v, ∀ γ, γ ∈ K ↔ ρ γ v = v) ∧
      2 ≤ Module.finrank ℝ ↥(fixSubspace ρ K) ∧
      (Module.finrank ℝ ↥(fixSubspace ρ K) = 2 →
        H = K ∨ ∀ γ, γ ∈ H ↔ ∀ k, k ∈ K ↔ γ * k * γ⁻¹ ∈ K) ∧
      ∃ v ∈ (fixSubspace ρ K : Set (EuclideanSpace ℝ (Fin n))) \ singularFixSet ρ K,
        ∀ h ∈ H,
          ρ h '' connectedComponentIn
              ((fixSubspace ρ K : Set (EuclideanSpace ℝ (Fin n))) \ singularFixSet ρ K) v =
            connectedComponentIn
              ((fixSubspace ρ K : Set (EuclideanSpace ℝ (Fin n))) \ singularFixSet ρ K) v

end WantedExt.Biology.NeuralNetworkSpectraSymmetriesWanted
