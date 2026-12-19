/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
# The Hopf spectrum of a linearly coordinated two-component reaction–diffusion oscillator

A two-component reaction–diffusion system on `[0, π]` around a homogeneous steady state moved to
the origin, `∂ₜ u = L u + g(u, ε)` with `L = D ∂ₓ² + A + F`: the diffusion matrix
`D = diag (d₁, d₂)` with `dᵢ ≥ 0` not both zero, the linearization `A = (aᵢⱼ)` of the reaction and
a linear **coordinator** `F = (fᵢⱼ)`. Under Neumann, Dirichlet or periodic boundary conditions the
Laplacian has the eigenvalues `-kᵢ²`, `0 ≤ k₀² < k₁² < ⋯`, and the eigenvalues of `L` are the roots
of the quadratics `λ² + c₁(kᵢ) λ + c₀(kᵢ) = 0`, `c₁ = -tr M(kᵢ)`, `c₀ = det M(kᵢ)` for the matrices
`M(k) = -k² D + A + F`.

## Main results

* `Params.spectrum`: the eigenvalues of `L` in terms of the modes `kSq i = kᵢ²`, the union of the
  eigenvalues of the matrices `M(kᵢ)`; `Params.mem_spectrum_iff` (they are the roots of the
  quadratics), `Params.c1_eq_neg_trace`, `Params.c0_eq_det`.
* `Params.IsHopfPair`: the spectral condition of the Hopf bifurcation: a unique pair of purely
  imaginary eigenvalues `± i ω`, `ω > 0`, all other eigenvalues in the open left half-plane.
* `Params.hopf_spectrum` (Theorems 2, 3 and 4 of the source): under `IsHopfPair`, `c₀(kᵢ) > 0` for
  all `i`, the pair comes from the lowest mode, `c₁(k₀) = 0` and `c₀(k₀) = ω²`.
* `Params.eigenvalues_iff` (equation (13) of the source): with a traceless coordinator
  `f₁₁ + f₂₂ = 0` and `ω² := -(a₁₂ + f₁₂)(a₂₁ + f₂₁) - ξ² > 0`, the roots of the quadratic of the
  mode `k₀` are exactly `μ ± i ω`, with `μ = ½ (a₁₁ + a₂₂ - k₀² (d₁ + d₂))` and
  `ξ = f₁₁ + ½ (a₁₁ - a₂₂ + k₀² (d₂ - d₁))`; `eventually_eigenvalues_iff` gives `ω² > 0` near the
  critical parameter when the data depend continuously on `ε`.
* `Params.hopf_critical_set` (Theorem 1 of the source): the parameter values at which the Hopf trace
  condition `c₁(k₀) = 0` holds are the same with and without the coordinator if and only if
  `f₁₁ + f₂₂ = 0`; `Params.hopf_critical_values` is the pairwise form for the Hopf points of the
  two systems, which needs the uniqueness of the zero of `c₁(k₀)` (derived here).

## Modelling choices

* The eigenvalues of `L` are taken to be the eigenvalues of the matrices `M(kᵢ)` of the modes
  `kSq i` (the reduction by projection onto the Laplacian eigenfunctions of the source, Methods,
  equation (12)), for any sequence of modes with `kSq 0 < kSq 1 < ⋯`. If `d₁ d₂ = 0`, the operator
  `L` also has essential spectrum (for `d₁ = 0`, at `a₁₁ + f₁₁`), so `IsHopfPair`, a statement about
  eigenvalues, is Proposition 2 as the source states it and not the full spectral condition.
* The Hopf bifurcation enters through its spectral condition only (`IsHopfPair`, the hypothesis of
  the Hopf bifurcation theorem); the transversality condition, the existence of the bifurcating
  periodic solution and its amplitude (the first Lyapunov coefficient of the Poincaré normal form)
  are not stated.
* The critical value of the bifurcation parameter `ε` is read as a value at which `c₁(k₀) = 0`
  (Theorem 4 of the source); `hopf_critical_values` takes `ε ↦ (d, a)` as arbitrary real functions.

## References

* B.-W. Qin, L. Zhao, W. Lin, *A frequency-amplitude coordinator and its optimal energy consumption
  for biological oscillators*, Nature Communications 12 (2021), 5894,
  <https://doi.org/10.1038/s41467-021-26182-2>, Methods (equations (11)-(13), Propositions 1 and 2
  and Theorems 1-4), numbering of the published text.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.CoordinatedOscillatorHopf

open Complex Filter Topology MathlibExt.Biology.Dynamics.PlanarStability

/-- The data of the linearized system at one value of the bifurcation parameter: the diffusion
coefficients `d₁, d₂ ≥ 0`, not both zero, the matrix `A = (aᵢⱼ)` and the coordinator
`F = (fᵢⱼ)`. -/
structure Params where
  /-- The diffusion coefficient of the first component. -/
  d1 : ℝ
  /-- The diffusion coefficient of the second component. -/
  d2 : ℝ
  a11 : ℝ
  a12 : ℝ
  a21 : ℝ
  a22 : ℝ
  f11 : ℝ
  f12 : ℝ
  f21 : ℝ
  f22 : ℝ
  d1_nonneg : 0 ≤ d1
  d2_nonneg : 0 ≤ d2
  d_pos : 0 < d1 + d2

namespace Params

variable (p : Params)

/-- The matrix `M(k) = -k² D + A + F` of the mode with Laplacian eigenvalue `-k²`
(`k2 = k²`). -/
def modeMatrix (k2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-k2 * p.d1 + p.a11 + p.f11, p.a12 + p.f12; p.a21 + p.f21, -k2 * p.d2 + p.a22 + p.f22]

/-- The coefficient `c₁(k) = (d₁ + d₂) k² - a₁₁ - a₂₂ - f₁₁ - f₂₂` (`k2 = k²`). -/
def c1 (k2 : ℝ) : ℝ := (p.d1 + p.d2) * k2 - p.a11 - p.a22 - p.f11 - p.f22

/-- The coefficient `c₀(k) = d₁ d₂ k⁴ - [d₁ (a₂₂ + f₂₂) + d₂ (a₁₁ + f₁₁)] k² +
(a₁₁ + f₁₁)(a₂₂ + f₂₂) - (a₂₁ + f₂₁)(a₁₂ + f₁₂)` (`k2 = k²`). -/
def c0 (k2 : ℝ) : ℝ :=
  p.d1 * p.d2 * k2 ^ 2 - (p.d1 * (p.a22 + p.f22) + p.d2 * (p.a11 + p.f11)) * k2 +
    (p.a11 + p.f11) * (p.a22 + p.f22) - (p.a21 + p.f21) * (p.a12 + p.f12)

/-- `c₁ = -tr M`. -/
theorem c1_eq_neg_trace (k2 : ℝ) : p.c1 k2 = -(p.modeMatrix k2).trace := by
  simp [c1, modeMatrix, Matrix.trace_fin_two]
  ring

/-- `c₀ = det M`. -/
theorem c0_eq_det (k2 : ℝ) : p.c0 k2 = (p.modeMatrix k2).det := by
  simp [c0, modeMatrix, Matrix.det_fin_two]
  ring

/-- The eigenvalues of `L`: the eigenvalues of the matrices `M(kᵢ)` of the modes `kSq i = kᵢ²`. -/
noncomputable def spectrum (kSq : ℕ → ℝ) : Set ℂ :=
  ⋃ i, _root_.spectrum ℂ ((p.modeMatrix (kSq i)).map (algebraMap ℝ ℂ))

/-- The eigenvalues of `L` are the roots of the quadratics `λ² + c₁(kᵢ) λ + c₀(kᵢ) = 0`. -/
theorem mem_spectrum_iff (kSq : ℕ → ℝ) (l : ℂ) :
    l ∈ p.spectrum kSq ↔ ∃ i, l ^ 2 + (p.c1 (kSq i) : ℂ) * l + (p.c0 (kSq i) : ℂ) = 0 := by
  simp only [spectrum, Set.mem_iUnion]
  refine exists_congr fun i => ?_
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot, ← c0_eq_det,
    show (p.modeMatrix (kSq i)).trace = -p.c1 (kSq i) by rw [c1_eq_neg_trace]; ring]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- The roots `λ² + c₁ λ + c₀ = 0` as characteristic roots of trace `-c₁` and determinant `c₀`. -/
theorem isCharRoot_iff (c1 c0 : ℝ) (l : ℂ) :
    IsCharRoot (-c1) c0 l ↔ l ^ 2 + (c1 : ℂ) * l + (c0 : ℂ) = 0 := by
  unfold IsCharRoot
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- The spectral condition of the **Hopf bifurcation**: the eigenvalues `i ω` and `-i ω` with
`ω > 0` are the only eigenvalues on the imaginary axis, and all other eigenvalues lie in the open
left half-plane. -/
def IsHopfPair (kSq : ℕ → ℝ) (ω : ℝ) : Prop :=
  0 < ω ∧ (ω : ℂ) * I ∈ p.spectrum kSq ∧ -((ω : ℂ) * I) ∈ p.spectrum kSq ∧
    ∀ l ∈ p.spectrum kSq, l ≠ (ω : ℂ) * I → l ≠ -((ω : ℂ) * I) → l.re < 0

/-- **The Hopf spectrum** (Theorems 2, 3 and 4 of the source): if the eigenvalues of `L` on the
imaginary axis are exactly the pair `± i ω` and all others lie in the open left half-plane, then
`c₀(kᵢ) > 0` for all modes, the pair comes from the lowest mode `k₀` (`c₁(k₀) = 0`: the critical
value of the bifurcation parameter is determined by `c₁(k₀) = 0`) and `c₀(k₀) = ω²`, so `± i ω`
are the roots of `λ² + ω²`, the quadratic of the mode `k₀`. -/
theorem hopf_spectrum {kSq : ℕ → ℝ} (hk : StrictMono kSq) {ω : ℝ} (h : p.IsHopfPair kSq ω) :
    (∀ i, 0 < p.c0 (kSq i)) ∧ p.c1 (kSq 0) = 0 ∧ p.c0 (kSq 0) = ω ^ 2 := by
  obtain ⟨hω, hp, hm, hrest⟩ := h
  -- a root with nonnegative real part is `± i ω`, so its mode has `c₀ = ω²`
  have hpair : ∀ (i : ℕ) (l : ℂ), IsCharRoot (-p.c1 (kSq i)) (p.c0 (kSq i)) l → 0 ≤ l.re →
      l = (ω : ℂ) * I ∨ l = -((ω : ℂ) * I) := by
    intro i l hl hre
    by_contra hc
    obtain ⟨hc1, hc2⟩ := not_or.1 hc
    have := hrest l ((p.mem_spectrum_iff kSq l).2 ⟨i, (isCharRoot_iff _ _ _).1 hl⟩) hc1 hc2
    linarith
  have hroot : ∀ (i : ℕ) (l : ℂ), IsCharRoot (-p.c1 (kSq i)) (p.c0 (kSq i)) l → l.re = 0 →
      p.c0 (kSq i) = l.im ^ 2 ∧ p.c1 (kSq i) * l.im = 0 := by
    intro i l hl hre
    have h1 := hl.re_im
    rw [hre] at h1
    constructor <;> nlinarith [h1.1, h1.2]
  refine ⟨fun i => ?_, ?_⟩
  · by_contra hc
    obtain ⟨z, hz, -, -, hz3⟩ := exists_isCharRoot (-p.c1 (kSq i)) (p.c0 (kSq i))
    have hz0 := hz3 (not_lt.1 hc)
    rcases hpair i z hz hz0 with rfl | rfl
    · have := (hroot i _ hz (by simp)).1
      simp at this
      nlinarith [sq_pos_of_pos hω]
    · have := (hroot i _ hz (by simp)).1
      simp at this
      nlinarith [sq_pos_of_pos hω]
  -- the pair comes from some mode `i₀`
  obtain ⟨i₀, hi₀⟩ := (p.mem_spectrum_iff kSq _).1 hp
  have hre : p.c0 (kSq i₀) = ω ^ 2 ∧ p.c1 (kSq i₀) = 0 := by
    have him : ((ω : ℂ) * I).im = ω := by simp
    have := hroot i₀ ((ω : ℂ) * I) ((isCharRoot_iff _ _ _).2 hi₀) (by simp)
    rw [him] at this
    exact ⟨this.1, (mul_eq_zero.1 this.2).resolve_right hω.ne'⟩
  -- the lowest mode has `c₁ ≥ 0`
  have hc0 : 0 ≤ p.c1 (kSq 0) := by
    by_contra hc
    obtain ⟨z, hz, hz2, -, -⟩ := exists_isCharRoot (-p.c1 (kSq 0)) (p.c0 (kSq 0))
    have hzre : 0 < z.re := by linarith
    rcases hpair 0 z hz hzre.le with rfl | rfl <;> simp at hzre
  have hmono : p.c1 (kSq 0) ≤ p.c1 (kSq i₀) := by
    have := hk.monotone (Nat.zero_le i₀)
    simp only [c1]
    nlinarith [p.d_pos]
  have hc1 : p.c1 (kSq 0) = 0 := le_antisymm (hre.2 ▸ hmono) hc0
  have hi : i₀ = 0 := by
    apply hk.injective
    have : (p.d1 + p.d2) * (kSq i₀ - kSq 0) = 0 := by
      simp only [c1] at hre hc1
      linarith [hre.2, hc1]
    have := (mul_eq_zero.1 this).resolve_left p.d_pos.ne'
    linarith
  subst hi
  exact ⟨hc1, hre.1⟩

/-- The quantity `ξ = f₁₁ + ½ (a₁₁ - a₂₂ + k² (d₂ - d₁))` (`k2 = k²`). -/
noncomputable def xi (k2 : ℝ) : ℝ := p.f11 + (p.a11 - p.a22 + k2 * (p.d2 - p.d1)) / 2

/-- The real part `μ = ½ (a₁₁ + a₂₂ - k² (d₁ + d₂))` of the eigenvalues of a mode (`k2 = k²`)
under a traceless coordinator. -/
noncomputable def mu (k2 : ℝ) : ℝ := (p.a11 + p.a22 - k2 * (p.d1 + p.d2)) / 2

/-- The square `ω² = -(a₁₂ + f₁₂)(a₂₁ + f₂₁) - ξ²` of the imaginary part of the eigenvalues of a
mode under a traceless coordinator (`k2 = k²`). -/
noncomputable def omegaSq (k2 : ℝ) : ℝ := -(p.a12 + p.f12) * (p.a21 + p.f21) - p.xi k2 ^ 2

/-- With a traceless coordinator, `c₁ = -2 μ`. -/
theorem c1_eq_neg_two_mul_mu (hf : p.f11 + p.f22 = 0) (k2 : ℝ) : p.c1 k2 = -2 * p.mu k2 := by
  unfold c1 mu
  linarith

/-- With a traceless coordinator, `c₀ = μ² + ω²`. -/
theorem c0_eq_sq_add (hf : p.f11 + p.f22 = 0) (k2 : ℝ) : p.c0 k2 = p.mu k2 ^ 2 + p.omegaSq k2 := by
  have hf22 : p.f22 = -p.f11 := by linarith
  simp only [c0, mu, omegaSq, xi, hf22]
  ring

/-- **The eigenvalues of a mode under a traceless coordinator** (equation (13) of the source): if
`f₁₁ + f₂₂ = 0` and `ω² > 0`, the roots of `λ² + c₁(k) λ + c₀(k) = 0` are exactly `μ ± i ω`,
`ω = √(ω²)`. -/
theorem eigenvalues_iff (hf : p.f11 + p.f22 = 0) (k2 : ℝ) (hω : 0 < p.omegaSq k2) (l : ℂ) :
    l ^ 2 + (p.c1 k2 : ℂ) * l + (p.c0 k2 : ℂ) = 0 ↔
      l = (p.mu k2 : ℂ) + (Real.sqrt (p.omegaSq k2) : ℂ) * I ∨
        l = (p.mu k2 : ℂ) - (Real.sqrt (p.omegaSq k2) : ℂ) * I := by
  have hsq : ((Real.sqrt (p.omegaSq k2) : ℝ) : ℂ) ^ 2 = (p.omegaSq k2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hω.le]
  have key : l ^ 2 + (p.c1 k2 : ℂ) * l + (p.c0 k2 : ℂ) =
      (l - ((p.mu k2 : ℂ) + (Real.sqrt (p.omegaSq k2) : ℂ) * I)) *
        (l - ((p.mu k2 : ℂ) - (Real.sqrt (p.omegaSq k2) : ℂ) * I)) := by
    rw [p.c1_eq_neg_two_mul_mu hf, p.c0_eq_sq_add hf]
    push_cast
    linear_combination (-1 : ℂ) * hsq + ((Real.sqrt (p.omegaSq k2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
  rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **The imaginary part at the Hopf pair**: with a traceless coordinator, the Hopf pair `± i ω`
has `ω² = ` `omegaSq` of the lowest mode, and `μ = 0` there. -/
theorem omegaSq_eq_of_hopf {kSq : ℕ → ℝ} (hk : StrictMono kSq) {ω : ℝ} (h : p.IsHopfPair kSq ω)
    (hf : p.f11 + p.f22 = 0) : p.mu (kSq 0) = 0 ∧ p.omegaSq (kSq 0) = ω ^ 2 := by
  obtain ⟨-, h1, h2⟩ := p.hopf_spectrum hk h
  have hmu : p.mu (kSq 0) = 0 := by
    have := p.c1_eq_neg_two_mul_mu hf (kSq 0)
    linarith
  refine ⟨hmu, ?_⟩
  have := p.c0_eq_sq_add hf (kSq 0)
  rw [hmu] at this
  linarith

/-- The data `p` with the coordinator replaced by the entries `g₁₁, g₁₂, g₂₁, g₂₂`. -/
def withCoordinator (g11 g12 g21 g22 : ℝ) : Params :=
  { p with f11 := g11, f12 := g12, f21 := g21, f22 := g22 }

/-- The coordinator shifts `c₁` by minus its trace. -/
theorem c1_withCoordinator (g11 g12 g21 g22 k2 : ℝ) :
    (p.withCoordinator g11 g12 g21 g22).c1 k2 =
      (p.withCoordinator 0 0 0 0).c1 k2 - (g11 + g22) := by
  simp only [withCoordinator, c1]
  ring

/-- **The Hopf critical value of the coordinated system differs unless the coordinator is
traceless** (Theorem 1 of the source, one direction): if the original system (`F = 0`) and the
system with the coordinator `G` undergo the Hopf bifurcation at the same value `ε` of the parameter,
then `g₁₁ + g₂₂ = 0`. -/
theorem trace_eq_zero_of_same_critical_value {kSq : ℕ → ℝ} (hk : StrictMono kSq) (P : ℝ → Params)
    (g11 g12 g21 g22 : ℝ) {ε ω₀ ω₁ : ℝ} (h₀ : ((P ε).withCoordinator 0 0 0 0).IsHopfPair kSq ω₀)
    (h₁ : ((P ε).withCoordinator g11 g12 g21 g22).IsHopfPair kSq ω₁) : g11 + g22 = 0 := by
  have e₀ := ((P ε).withCoordinator 0 0 0 0).hopf_spectrum hk h₀
  have e₁ := ((P ε).withCoordinator g11 g12 g21 g22).hopf_spectrum hk h₁
  have := (P ε).c1_withCoordinator g11 g12 g21 g22 (kSq 0)
  linarith [e₀.2.1, e₁.2.1]

/-- **The Hopf critical values are the same with and without the coordinator if and only if the
coordinator is traceless** (Theorem 1 of the source, "the Hopf bifurcation always occurs at the
same system parameters if and only if `f₁₁ + f₂₂ = 0`"): if the original system (`F = 0`) satisfies
the Hopf condition at some `ε₀`, the parameter values at which `c₁(k₀) = 0` are the same for the
original system and for the system with the coordinator `G` if and only if `g₁₁ + g₂₂ = 0`. -/
theorem hopf_critical_set {kSq : ℕ → ℝ} (hk : StrictMono kSq) (P : ℝ → Params)
    (g11 g12 g21 g22 : ℝ) {ε₀ ω₀ : ℝ} (h₀ : ((P ε₀).withCoordinator 0 0 0 0).IsHopfPair kSq ω₀) :
    (∀ ε, ((P ε).withCoordinator g11 g12 g21 g22).c1 (kSq 0) = 0 ↔
      ((P ε).withCoordinator 0 0 0 0).c1 (kSq 0) = 0) ↔ g11 + g22 = 0 := by
  have e₀ := ((P ε₀).withCoordinator 0 0 0 0).hopf_spectrum hk h₀
  constructor
  · intro h
    have h1 := (h ε₀).2 e₀.2.1
    have := (P ε₀).c1_withCoordinator g11 g12 g21 g22 (kSq 0)
    linarith
  · intro ht ε
    rw [(P ε).c1_withCoordinator g11 g12 g21 g22 (kSq 0)]
    constructor <;> intro h <;> linarith

/-- **The pairwise form of Theorem 1** (derived here): if the original system (`F = 0`) satisfies
the Hopf condition at `ε₀` and the system with the coordinator `G` at `ε₁`, and the value of the
parameter at which `c₁(k₀) = 0` is unique (`hunique`: without it the two systems can be critical at
different zeros of `c₁(k₀)`), then `ε₀ = ε₁` if and only if `g₁₁ + g₂₂ = 0`. -/
theorem hopf_critical_values {kSq : ℕ → ℝ} (hk : StrictMono kSq) (P : ℝ → Params)
    (g11 g12 g21 g22 : ℝ)
    (hunique : ∀ ε ε' : ℝ, ((P ε).withCoordinator 0 0 0 0).c1 (kSq 0) = 0 →
      ((P ε').withCoordinator 0 0 0 0).c1 (kSq 0) = 0 → ε = ε') {ε₀ ε₁ ω₀ ω₁ : ℝ}
    (h₀ : ((P ε₀).withCoordinator 0 0 0 0).IsHopfPair kSq ω₀)
    (h₁ : ((P ε₁).withCoordinator g11 g12 g21 g22).IsHopfPair kSq ω₁) :
    ε₀ = ε₁ ↔ g11 + g22 = 0 := by
  have e₀ := ((P ε₀).withCoordinator 0 0 0 0).hopf_spectrum hk h₀
  have e₁ := ((P ε₁).withCoordinator g11 g12 g21 g22).hopf_spectrum hk h₁
  have hc := (P ε₁).c1_withCoordinator g11 g12 g21 g22 (kSq 0)
  constructor
  · rintro rfl
    linarith [e₀.2.1, e₁.2.1]
  · intro ht
    exact hunique ε₀ ε₁ e₀.2.1 (by linarith [e₁.2.1])

/-- The continuity at `ε` of the data of a family of systems that enter `ω²`. -/
def ContinuousAtData (P : ℝ → Params) (ε : ℝ) : Prop :=
  ContinuousAt (fun e => (P e).d1) ε ∧ ContinuousAt (fun e => (P e).d2) ε ∧
    ContinuousAt (fun e => (P e).a11) ε ∧ ContinuousAt (fun e => (P e).a12) ε ∧
    ContinuousAt (fun e => (P e).a21) ε ∧ ContinuousAt (fun e => (P e).a22) ε ∧
    ContinuousAt (fun e => (P e).f11) ε ∧ ContinuousAt (fun e => (P e).f12) ε ∧
    ContinuousAt (fun e => (P e).f21) ε

theorem continuousAt_omegaSq {P : ℝ → Params} {ε : ℝ} (h : ContinuousAtData P ε) (k2 : ℝ) :
    ContinuousAt (fun e => (P e).omegaSq k2) ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  unfold omegaSq xi
  fun_prop

/-- **The eigenvalues near the critical value** (equation (13) of the source): for a family of
systems with continuous data (`ContinuousAtData`, which makes the source's "for `ε` sufficiently
close to `ε*`" explicit) and a traceless coordinator, if the system at `ε₀` satisfies the Hopf
condition, then for `ε` near `ε₀` the roots of the quadratic of the lowest mode are exactly
`μ(ε) ± i ω(ε)` with `ω(ε) = √(-(a₁₂ + f₁₂)(a₂₁ + f₂₁) - ξ²) > 0`. -/
theorem eventually_eigenvalues_iff {kSq : ℕ → ℝ} (hk : StrictMono kSq) (P : ℝ → Params) {ε₀ ω : ℝ}
    (hc : ContinuousAtData P ε₀) (hf : ∀ ε, (P ε).f11 + (P ε).f22 = 0)
    (h : (P ε₀).IsHopfPair kSq ω) :
    ∀ᶠ ε in 𝓝 ε₀, 0 < (P ε).omegaSq (kSq 0) ∧ ∀ l : ℂ,
      l ^ 2 + ((P ε).c1 (kSq 0) : ℂ) * l + ((P ε).c0 (kSq 0) : ℂ) = 0 ↔
        l = ((P ε).mu (kSq 0) : ℂ) + (Real.sqrt ((P ε).omegaSq (kSq 0)) : ℂ) * I ∨
          l = ((P ε).mu (kSq 0) : ℂ) - (Real.sqrt ((P ε).omegaSq (kSq 0)) : ℂ) * I := by
  have h0 := ((P ε₀).omegaSq_eq_of_hopf hk h (hf ε₀)).2
  have hpos : 0 < (P ε₀).omegaSq (kSq 0) := by rw [h0]; exact pow_pos h.1 2
  filter_upwards [(continuousAt_omegaSq hc (kSq 0)).eventually (lt_mem_nhds hpos)] with ε hε
  exact ⟨hε, (P ε).eigenvalues_iff (hf ε) (kSq 0) hε⟩

end Params

end Domains.Biology.Dynamics.CoordinatedOscillatorHopf
