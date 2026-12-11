/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import MathlibExt.Analysis.PDE.KineticReconstructionLoss
public import MathlibExt.Analysis.PDE.TwoVelocityTransport

/-!
# Reconstruction of piecewise constant kinetic chemotaxis kernels

The observations use a single forward state for all test functions at a fixed kernel.
The parameter norm is the supremum norm on the two rates per cell; only the matrix norm
in the bound on measurement Hessians is Frobenius. All data on the inverse side are exact.
-/

@[expose] public noncomputable section

namespace KineticReconstruction

open Filter MeasureTheory Set Matrix
open scoped Topology Matrix.Norms.Frobenius ENNReal

/-- A nonnegative two-velocity initial profile belongs to `L¹ₓL∞ᵥ` and is essentially bounded;
 both the mixed integral norm and the spatial essential supremum of its velocity sup norm
 are at most `C`. Nonnegativity and the supremum bound are almost everywhere.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, Assumption 1. -/
def InitialBound (φ : ℝ → Bool → ℝ) (C : ℝ) : Prop :=
  Integrable φ ∧ (∫ x, ‖φ x‖) ≤ C ∧ ∀ᵐ x, (∀ v, 0 ≤ φ x v) ∧ ‖φ x‖ ≤ C

/-- In a kernel neighborhood `U` of `k`, all parameter sup norms are strictly positive
 and at most `C`. The physical ground-truth off-diagonal rates are nonnegative.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (1), Assumption 1, (12). -/
def KernelBound {R : ℕ} (k : Fin R × Bool → ℝ) (U : Set (Fin R × Bool → ℝ)) (C : ℝ) : Prop :=
  (∀ i, 0 ≤ k i) ∧ U ∈ 𝓝 k ∧ ∀ p ∈ U, 0 < ‖p‖ ∧ ‖p‖ ≤ C

/-- The test is Lebesgue integrable and the integral of its absolute value is at most `C`.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, Assumption 1. -/
def TestBound (μ : ℝ → ℝ) (C : ℝ) : Prop := Integrable μ ∧ (∫ x, |μ x|) ≤ C

/-- For a strictly increasing mesh with at least one cell, a nonnegative time `T`,
 a bounded integrable nonnegative initial profile and nonnegative rates, there exists a
 bounded mild density. Every other such density agrees at each time in `[0,T]`, a.e. in space.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, Appendix B,
Lemma B.1, homogeneous equation and semigroup uniqueness. -/
theorem_wanted exists_unique_mildDensity {R : ℕ} (hR : 0 < R) (a : Fin (R + 1) → ℝ)
    (ha : StrictMono a) (k : Fin R × Bool → ℝ) (hk : ∀ i, 0 ≤ k i)
    (φ : ℝ → Bool → ℝ) (Cφ T : ℝ) (hφ : InitialBound φ Cφ) (hT : 0 ≤ T) :
    ∃ f, IsMildDensity a k φ T f ∧ ∀ g, IsMildDensity a k φ T g →
      ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t

/-- The measurement is the velocity-summed observation at `T` of a mild solution for the
 specified mesh, rates and initial data. A solution is chosen independently of the test;
 outside the domain of existence the choice is unspecified. Equality of solution slices a.e.
 suffices for the observation to be independent of representatives.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (1)–(5). -/
def measurement {R : ℕ} (a : Fin (R + 1) → ℝ) (φ : ℝ → Bool → ℝ) (T : ℝ)
    (μ : ℝ → ℝ) (k : Fin R × Bool → ℝ) : ℝ :=
  observation μ ((Classical.epsilon (IsMildDensity a k φ T)) T)

/-- In `U` the finite family of measurements is differentiable, every coordinate partial
 is differentiable, and all their coordinate Hessians have Frobenius norm at most `B`.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, Proposition 3.1. -/
def HessianBound {ι κ : Type*} [Fintype κ] [DecidableEq κ] (M : ι → (κ → ℝ) → ℝ)
    (U : Set (κ → ℝ)) (B : ℝ) : Prop := ∀ p ∈ U, ∀ l, DifferentiableAt ℝ (M l) p ∧
  (∀ j, DifferentiableAt ℝ (coordDeriv (M l) j) p) ∧ ‖hessian (M l) p‖ ≤ B

/-- For positive numbers of cells and tests, a strictly increasing mesh, positive measurement
 time, Assumption 1 (local kernel bound, nonnegative bounded integrable initial data, uniformly
 integrable-in-norm tests), and noiseless data, suppose the loss Hessian at the true parameter
 is positive definite and the measurement Hessians exist and are uniformly Frobenius bounded in
 its parameter neighborhood. On a smaller open sup-norm ball the loss Hessian remains positive
 definite and its smallest eigenvalue differs from that at the center by at most a constant
 times the parameter distance. There the true parameter is the unique Tikhonov minimum and
 gradient descent with a suitable positive constant step converges to it from each start.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (6)–(8),
Definition 3.1, Proposition 3.1, (14), Theorem 3.2. -/
theorem_wanted local_reconstruction {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    (a : Fin (R + 1) → ℝ) (ha : StrictMono a) (φ : ℝ → Bool → ℝ) (μ : Fin L → ℝ → ℝ)
    (T CK Cφ Cμ B : ℝ) (hT : 0 < T) (k : Fin R × Bool → ℝ) (U : Set (Fin R × Bool → ℝ))
    (hk : KernelBound k U CK) (hφ : InitialBound φ Cφ) (hμ : ∀ l, TestBound (μ l) Cμ)
    (hB : HessianBound (fun l => measurement a φ T (μ l)) U B)
    (hpos : (hessian (loss (fun l => measurement a φ T (μ l))
      (fun l => measurement a φ T (μ l) k)) k).PosDef) :
    let F := loss (fun l => measurement a φ T (μ l)) (fun l => measurement a φ T (μ l) k)
    ∃ r > 0, ∃ C > 0, Metric.ball k r ⊆ U ∧
      (∀ p ∈ Metric.ball k r, (hessian F p).PosDef ∧
        |sInf (spectrum ℝ (hessian F k)) - sInf (spectrum ℝ (hessian F p))| ≤ C * ‖k - p‖) ∧
      TikhonovAt F (Metric.ball k r) k ∧ ∃ η > 0, ∀ p ∈ Metric.ball k r,
        Tendsto (fun n : ℕ => (fun q i => q i - η * coordDeriv F i q)^[n] p) atTop (𝓝 k)

/-- Use one measurement per rate (two per cell), with positive cell count and measurement
 time, strictly increasing mesh, the local kernel bound, and nonnegative bounded integrable
 initial data. Fix distinct measurement indices. Replace only the first index's test by a
 sequence, with the same `L¹` bound for all tests including all replacements. Suppose it tends
 to the second index's test strongly in `L¹`, or weakly against every `L∞` test with
 `exp(2 T CK) < 2`. For each experiment resample the exact data at the same true kernel.
 Then the smallest eigenvalue of its loss Hessian there tends to zero. This does not assert
 nonuniqueness or failure of every descent run at any finite index.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, Theorem 3.3,
Propositions 3.2–3.3 and the argument following (24). -/
theorem_wanted vanishing_curvature {R : ℕ} (hR : 0 < R) (a : Fin (R + 1) → ℝ)
    (ha : StrictMono a) (φ : ℝ → Bool → ℝ) (T CK Cφ Cμ : ℝ) (hT : 0 < T)
    (k : Fin R × Bool → ℝ) (U : Set (Fin R × Bool → ℝ)) (hk : KernelBound k U CK)
    (hφ : InitialBound φ Cφ) (μ : Fin R × Bool → ℝ → ℝ) (ν : ℕ → ℝ → ℝ)
    (i j : Fin R × Bool) (hij : i ≠ j) (hμ : ∀ l, TestBound (μ l) Cμ)
    (hν : ∀ n, TestBound (ν n) Cμ)
    (hconv : Tendsto (fun n => ∫ x, |ν n x - μ j x|) atTop (𝓝 0) ∨
      (Real.exp (T * 2 * CK) < 2 ∧ ∀ g : ℝ → ℝ, MemLp g ∞ volume →
        Tendsto (fun n => ∫ x, ν n x * g x) atTop (𝓝 (∫ x, μ j x * g x)))) :
    let M := fun (n : ℕ) (l : Fin R × Bool) => measurement a φ T (if l = i then ν n else μ l)
    Tendsto (fun n => sInf (spectrum ℝ (hessian (loss (M n) (fun l => M n l k)) k)))
      atTop (𝓝 0)

/-- For a mesh with at least one cell let `cᵣ` be its midpoint. Use a velocity-independent
 sum of nonnegative bumps of positive integral, each supported in `[cᵣ-d,cᵣ+d]`, symmetric
 and nonincreasing in distance to `cᵣ`. Take two tests of common positive amplitude, indicators
 of the closed intervals of half-width `0 < w ≤ d` centered at `cᵣ ± T`. Assume a strictly
 increasing mesh, `d < lengthᵣ/4`, the local kernel bound and the common initial and test bounds.
 For `T > 0`, `δ=(d+w)/T < exp(-2 T CK)`, and `T` strictly less than both
 `(1-δ)·0.09/(2 CK)` and every `lengthᵣ/4-d/2`, each measurement depends only on its cell's
 two rates. The Hessian is block diagonal on the neighborhood and each two-by-two diagonal
 block is positive definite at the true parameter. If the measurement Hessians there are
 uniformly bounded in Frobenius norm on a neighborhood, the exact-data loss is locally
 Tikhonov well-posed.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, Design (D),
(29)–(30), Propositions 4.1–4.2 and Theorem 4.2. -/
theorem_wanted decoupled_reconstruction {R : ℕ} (hR : 0 < R) (a : Fin (R + 1) → ℝ)
    (ha : StrictMono a) (bump : Fin R → ℝ → ℝ) (T d w A CK Cφ Cμ : ℝ)
    (hT : 0 < T) (hw : 0 < w) (hwd : w ≤ d) (hA : 0 < A)
    (k : Fin R × Bool → ℝ) (U : Set (Fin R × Bool → ℝ)) (hk : KernelBound k U CK) :
    let c := fun r : Fin R => (a r.castSucc + a r.succ) / 2
    let φ := fun (x : ℝ) (_ : Bool) => ∑ r, bump r x
    let μ := fun (l : Fin R × Bool) =>
      (Icc (c l.1 + speed l.2 * T - w) (c l.1 + speed l.2 * T + w)).indicator (fun _ => A)
    let M := fun l => measurement a φ T (μ l)
    let F := loss M (fun l => M l k)
    (∀ r, (∀ x, 0 ≤ bump r x) ∧ 0 < ∫ x, bump r x) →
    (∀ r, Function.support (bump r) ⊆ Icc (c r - d) (c r + d)) →
    (∀ r x z, |x - c r| ≤ |z - c r| → bump r z ≤ bump r x) →
    (∀ r : Fin R, d < (a r.succ - a r.castSucc) / 4) →
    InitialBound φ Cφ → (∀ l, TestBound (μ l) Cμ) →
    (d + w) / T < Real.exp (-T * 2 * CK) →
    T < (1 - (d + w) / T) * (0.09 / (CK * 2)) →
    (∀ r : Fin R, T < (a r.succ - a r.castSucc) / 4 - d / 2) →
    (∀ r v p q, (∀ u, p (r, u) = q (r, u)) → M (r, v) p = M (r, v) q) ∧
    (∀ p ∈ U, ∀ i j : Fin R × Bool, i.1 ≠ j.1 → hessian F p i j = 0) ∧
    (∀ r : Fin R, ((hessian F k).submatrix (fun v => (r, v)) (fun v => (r, v))).PosDef) ∧
    ((∃ V ∈ 𝓝 k, ∃ B, HessianBound M V B) → ∃ r > 0, TikhonovAt F (Metric.ball k r) k)

end KineticReconstruction
