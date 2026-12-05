/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.FixedPointStability
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Partial migration with a migrant Allee effect

Trivedi, Singh and Mohapatra's stage-structured model of a partially migrating population in
which only migrants feel an Allee effect: eggs `x₁`, migrant adults `x_M` and resident adults
`x_N`, a fraction `φ` of the surviving eggs becoming migrants, and competition through
`z_M = x_M + p x_N` and `z_N = x_N + q x_M`.

## Main definitions

* `Model`: the fertilities `f_M`, `f_N`, the survival factors `s_M`, `s_N` and the competition
  weights `p`, `q`.
* `Model.ecoMap φ`: the ecological map
  `x ↦ (f_M(z_M) x_M + f_N(z_N) x_N, φ s_M x₁, (1 - φ) s_N x₁)`.
* `Model.netReproductiveNumber x v`: `R₀(x, v) = v s_M f_M(z_M) + (1 - v) s_N f_N(z_N)`.
* `Model.darwinianMap σ²`: the eco-evolutionary map that also moves `φ` by Lande's equation
  `φ ↦ φ + σ²/(2 R₀) ∂_v R₀`.
* `Model.IsEvolutionarilyStable` and `Model.IsIdealFree`: the source's evolutionarily stable
  strategy and ideal free distribution.

## Main results

* `Model.extinction_threshold_and_evolutionarily_stable_fraction`: under (H1)–(H3) and the existence
  of carrying capacities `x̃_N` and `x̂_M > C₀` (`s_N f_N(x̃_N) = 1`, `s_M f_M(x̂_M) = 1`), as in
  `Model.Assumptions`, the extinction state is unstable for `0 ≤ φ < φ₁` and locally asymptotically
  stable for `φ₁ < φ ≤ 1`, where a nonzero state is locally asymptotically stable too; and, when
  moreover `q x̂_M < x̃_N` and `p x̃_N < x̂_M`, the state `x*(φ*)` with `φ* = ρ / (ρ + s_M / s_N)`,
  `ρ = (x̂_M - p x̃_N)/(x̃_N - q x̂_M)`, has positive coordinates, `(x*(φ*), φ*)` is an equilibrium
  of the eco-evolutionary map for every `σ²`, `x*(φ*)` is locally asymptotically stable for the
  ecological map at `φ*`, no fraction other than `φ*` is evolutionarily stable, and `φ*` is the
  unique ideal free fraction; if in addition `Q_{φ*}(x) = 1` has at most one root in
  `(0, C₀ / d₁(φ*))`, then `x*(φ*)` is the only Lyapunov stable state of the ecological map at `φ*`
  with positive coordinates.

Not proved here: when moreover `f_M` and `f_N` are continuously differentiable on `(0, ∞)` and
`f_N'(x̃_N) < 0`, the local asymptotic stability of `(x*(φ*), φ*)` for the eco-evolutionary map
when `σ² > 0` is small, which, with the results above, makes `φ*` the unique evolutionarily stable
fraction; it is recorded in `WantedExt.Biology.Ecology.PartialMigrationAlleeWanted`.

The source's Remarks 2.1 and 2.3 assert that the carrying capacities exist under its (H1)–(H2);
they need not (`s_N f_N(z) = 2 + 1/(1 + z)` satisfies (H2) and never equals `1`, a case checked in
`DomainsTest.Biology.Ecology.PartialMigrationAllee`), so their existence is assumed here.

## Implementation notes

States are vectors `x : Fin 3 → ℝ` (eggs, migrant adults, resident adults) with the sup
distance, and stability is relative to the nonnegative orthant `Set.Ici 0`, as in
`MathlibExt.Dynamics.FixedPointStability`. Two steps of the ecological map send the egg density
`x₁` to `x₁ Q_φ(x₁)`, where `Q_φ(x) = φ s_M f_M(d₁ x) + (1 - φ) s_N f_N(d₂ x)`,
`d₁ = φ s_M + p (1 - φ) s_N` and `d₂ = q φ s_M + (1 - φ) s_N`; the stability proofs run through
this scalar map, whose derivative at a root of `Q_φ = 1` is `1 + x₁ Q_φ'(x₁)`, the square of the
source's eigenvalue `±√(1 + x₁ Q_φ'(x₁))`.

## References

* Y. Trivedi, R. Singh and A. Mohapatra, *The evolutionary stability of partial migration with Allee
  effects*, Journal of Difference Equations and Applications 30 (2024) 1172–1193,
  doi:10.1080/10236198.2024.2339334; numbering of arXiv:2203.00321v1, the version read (the journal
  version was not consulted): system (1), (H1)–(H3), Remarks 2.1 and 2.3, Lemmas 2.4 and 2.5,
  Theorem 2.10, system (13)–(14), Definition 3.2, Theorem 3.3, Definition 4.1 and Theorem 4.2.
-/

@[expose] public noncomputable section

open Set Filter Function MathlibExt.Dynamics.FixedPointStability
open scoped Topology

namespace Domains.Biology.Ecology.PartialMigrationAllee

/-- **The partial migration model with competition** (Trivedi, Singh and Mohapatra, J. Difference
Equ. Appl. 30 (2024), numbering of arXiv:2203.00321v1: system (1)). Its data are the fertilities
`f_M` of migrant and `f_N` of resident adults, the survival factors `s_M`, `s_N` from egg to migrant
and to resident adult, and the weights `p`, `q` of the other morph in the competition each morph
feels.

Trivedi, Singh and Mohapatra's version: `s_M, s_N ∈ (0, 1]`, `0 < p, q < 1`,
`f_M : [0, ∞) → [0, ∞)` and `f_N : [0, ∞) → (0, ∞)`.

Source: Y. Trivedi, R. Singh and A. Mohapatra, J. Difference Equ. Appl. 30 (2024) 1172–1193,
numbering of arXiv:2203.00321v1 (the version read): system (1) and Eqs. (2)–(3). -/
structure Model where
  /-- The fertility `f_M` of migrant adults, as a function of the competition density `z_M`. -/
  fM : ℝ → ℝ
  /-- The fertility `f_N` of resident adults, as a function of the competition density `z_N`. -/
  fN : ℝ → ℝ
  /-- The survival factor `s_M` from egg to migrant adult. -/
  sM : ℝ
  /-- The survival factor `s_N` from egg to resident adult. -/
  sN : ℝ
  /-- The weight `p` of resident adults in the competition density felt by migrants. -/
  p : ℝ
  /-- The weight `q` of migrant adults in the competition density felt by residents. -/
  q : ℝ

namespace Model

variable (M : Model)

-- The competition densities `z_M = x_M + p x_N` and `z_N = x_N + q x_M` of a state
-- `x = (x₁, x_M, x_N)`.
def zM (x : Fin 3 → ℝ) : ℝ := x 1 + M.p * x 2

def zN (x : Fin 3 → ℝ) : ℝ := x 2 + M.q * x 1

/-- **The ecological map of the partial migration model** (Trivedi, Singh and Mohapatra, J.
Difference Equ. Appl. 30 (2024), numbering of arXiv:2203.00321v1: system (1)). For a migrant
fraction `φ`, the state `x = (x₁, x_M, x_N)` of eggs, migrant adults and resident adults is sent to
`(f_M(z_M) x_M + f_N(z_N) x_N, φ s_M x₁, (1 - φ) s_N x₁)`, where `z_M = x_M + p x_N` and
`z_N = x_N + q x_M`.

Trivedi, Singh and Mohapatra's version: the same map for `φ ∈ [0, 1]` and states in `ℝ³₊`.

Source: Y. Trivedi, R. Singh and A. Mohapatra, J. Difference Equ. Appl. 30 (2024) 1172–1193,
numbering of arXiv:2203.00321v1 (the version read): system (1). -/
def ecoMap (φ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![M.fM (M.zM x) * x 1 + M.fN (M.zN x) * x 2, φ * M.sM * x 0, (1 - φ) * M.sN * x 0]

/-- **Inherent net reproductive number of the partial migration model** (Trivedi, Singh and
Mohapatra, J. Difference Equ. Appl. 30 (2024), numbering of arXiv:2203.00321v1: Eq. (6)). For a
state `x` and a migrant fraction `v`, `R₀(x, v) = v s_M f_M(z_M) + (1 - v) s_N f_N(z_N)`, with
`z_M = x_M + p x_N` and `z_N = x_N + q x_M`.

Trivedi, Singh and Mohapatra's version: `R₀(X, φ) = ρ(F (I - T)⁻¹)`, the spectral radius for the
fecundity part `F` and transition part `T` of the matrix of system (1), for
`(X, φ) ∈ ℝ³₊ × [0, 1]`, where they find it equal to this formula.

Source: Y. Trivedi, R. Singh and A. Mohapatra, J. Difference Equ. Appl. 30 (2024) 1172–1193,
numbering of arXiv:2203.00321v1 (the version read): Eq. (6). -/
def netReproductiveNumber (x : Fin 3 → ℝ) (v : ℝ) : ℝ :=
  v * M.sM * M.fM (M.zM x) + (1 - v) * M.sN * M.fN (M.zN x)

/-- **The eco-evolutionary map of the partial migration model** (Trivedi, Singh and Mohapatra, J.
Difference Equ. Appl. 30 (2024), numbering of arXiv:2203.00321v1: system (13)–(14)). For a speed of
evolution `σ²`, the pair `(x, φ)` of a state and the mean migrant fraction is sent to
`(F_φ(x), φ + σ² / (2 R₀(x, φ)) ∂_v R₀(x, v)|_{v = φ})`, where `F_φ` is the ecological map
`ecoMap φ` and `R₀` the net reproductive number, with a quotient by `R₀(x, φ) = 0` read as `0`.

Trivedi, Singh and Mohapatra's version: the same map on the points of `ℝ³₊ × [0, 1]` where
`R₀ ≠ 0`, for `σ² ≥ 0`.

Source: Y. Trivedi, R. Singh and A. Mohapatra, J. Difference Equ. Appl. 30 (2024) 1172–1193,
numbering of arXiv:2203.00321v1 (the version read): system (13)–(14), Lande's equation with fitness
`ln √R₀`. -/
def darwinianMap (σsq : ℝ) (y : (Fin 3 → ℝ) × ℝ) : (Fin 3 → ℝ) × ℝ :=
  (M.ecoMap y.2 y.1, y.2 + σsq / (2 * M.netReproductiveNumber y.1 y.2) *
    deriv (fun v => M.netReproductiveNumber y.1 v) y.2)

-- The coefficients `d₁(φ) = φ s_M + p (1 - φ) s_N` and `d₂(φ) = q φ s_M + (1 - φ) s_N`, and the
-- function `Q_φ(x) = φ s_M f_M(d₁ x) + (1 - φ) s_N f_N(d₂ x)` of Lemma 2.5, whose roots `x > 0`
-- of `Q_φ(x) = 1` are the egg densities of the positive fixed points of `ecoMap φ`.
def d₁ (φ : ℝ) : ℝ := φ * M.sM + M.p * (1 - φ) * M.sN

def d₂ (φ : ℝ) : ℝ := M.q * φ * M.sM + (1 - φ) * M.sN

def Q (φ x : ℝ) : ℝ := φ * M.sM * M.fM (M.d₁ φ * x) + (1 - φ) * M.sN * M.fN (M.d₂ φ * x)

-- The threshold `φ₁ = (1 - s_N f_N(0)) / (s_M f_M(0) - s_N f_N(0))` of Lemma 2.4.
def extinctionThreshold : ℝ := (1 - M.sN * M.fN 0) / (M.sM * M.fM 0 - M.sN * M.fN 0)

-- The fraction `φ* = ρ / (ρ + s_M / s_N)`, `ρ = (KM - p KN) / (KN - q KM)`, of Theorem 3.3, for
-- carrying capacities `KM = x̂_M` and `KN = x̃_N`.
def essFraction (KM KN : ℝ) : ℝ :=
  (KM - M.p * KN) / (KN - M.q * KM) / ((KM - M.p * KN) / (KN - M.q * KM) + M.sM / M.sN)

-- The state `x*(φ*) = (x_M*/s_M + x_N*/s_N, x_M*, x_N*)` with
-- `x_M* = (KM - p KN)/(1 - p q)` and `x_N* = (KN - q KM)/(1 - p q)`, Eqs. (18)–(19).
def essState (KM KN : ℝ) : Fin 3 → ℝ :=
  ![(KM - M.p * KN) / (1 - M.p * M.q) / M.sM + (KN - M.q * KM) / (1 - M.p * M.q) / M.sN,
    (KM - M.p * KN) / (1 - M.p * M.q), (KN - M.q * KM) / (1 - M.p * M.q)]

-- A stable equilibrium at the migrant fraction `φ ∈ [0, 1]`: a nonzero state of the nonnegative
-- orthant that is locally asymptotically stable for `ecoMap φ` (hence a fixed point of it).
def IsStableEquilibrium (φ : ℝ) (x : Fin 3 → ℝ) : Prop :=
  φ ∈ Icc (0 : ℝ) 1 ∧ x ∈ Ici 0 ∧ x ≠ 0 ∧
    IsLocallyAsymptoticallyStableOn (M.ecoMap φ) (Ici 0) x

/-- **Evolutionarily stable fraction in the partial migration model** (Trivedi, Singh and Mohapatra,
J. Difference Equ. Appl. 30 (2024), numbering of arXiv:2203.00321v1: Definition 3.2). A fraction
`φ ∈ [0, 1]` is evolutionarily stable when some nonzero state `x` of the nonnegative orthant is
locally asymptotically stable for the ecological map `ecoMap φ` (relative to the nonnegative
orthant) and, for some `σ₀ > 0`, `(x, φ)` is locally asymptotically stable for the eco-evolutionary
map `darwinianMap σ²` (relative to the nonnegative orthant times `[0, 1]`) for every `σ²` with
`0 < σ² < σ₀`.

Trivedi, Singh and Mohapatra's version: `x` is the stable fixed point `x*(φ)` of their
Theorem 2.10, and `(x, φ)` is a locally asymptotically stable fixed point of system (13)–(14) for
small positive `σ²`.

Source: Y. Trivedi, R. Singh and A. Mohapatra, J. Difference Equ. Appl. 30 (2024) 1172–1193,
numbering of arXiv:2203.00321v1 (the version read): Definition 3.2. -/
def IsEvolutionarilyStable (φ : ℝ) : Prop :=
  ∃ x, M.IsStableEquilibrium φ x ∧ ∃ σ₀ > 0, ∀ σsq, 0 < σsq → σsq < σ₀ →
    IsLocallyAsymptoticallyStableOn (M.darwinianMap σsq) (Ici 0 ×ˢ Icc 0 1) (x, φ)

/-- **Ideal free fraction in the partial migration model** (Trivedi, Singh and Mohapatra, J.
Difference Equ. Appl. 30 (2024), numbering of arXiv:2203.00321v1: Definition 4.1). A fraction
`φ ∈ [0, 1]` is ideal free when some nonzero state `x` of the nonnegative orthant that is locally
asymptotically stable for `ecoMap φ` (relative to the nonnegative orthant) gives the two morphs
equal payoffs, `s_M f_M(z_M) = s_N f_N(z_N)`, and no such state at any fraction `φ'` with equal
payoffs has a larger payoff `s_M f_M(z_M)`.

Trivedi, Singh and Mohapatra's version: the state is the stable fixed point `x*(φ)` of their
Theorem 2.10.

Source: Y. Trivedi, R. Singh and A. Mohapatra, J. Difference Equ. Appl. 30 (2024) 1172–1193,
numbering of arXiv:2203.00321v1 (the version read): Definition 4.1. -/
def IsIdealFree (φ : ℝ) : Prop :=
  ∃ x, M.IsStableEquilibrium φ x ∧ M.sM * M.fM (M.zM x) = M.sN * M.fN (M.zN x) ∧
    ∀ φ' x', M.IsStableEquilibrium φ' x' → M.sM * M.fM (M.zM x') = M.sN * M.fN (M.zN x') →
      M.sM * M.fM (M.zM x') ≤ M.sM * M.fM (M.zM x)

/-- **Hypotheses (H1)–(H3) of the partial migration model with a migrant Allee effect** (Trivedi,
Singh and Mohapatra, J. Difference Equ. Appl. 30 (2024), numbering of arXiv:2203.00321v1), with
carrying capacities. For a mode `C₀`, an Allee threshold `A`, and carrying capacities `KN` of
residents and `KM` of migrants: the survival factors lie in `[0, 1]` and `0 < p, q < 1`; (H1) `f_M`
is continuous on `[0, ∞)` and differentiable on `(0, ∞)`, strictly increasing on `[0, C₀]` and
strictly decreasing on `[C₀, ∞)` with `C₀ > 0`, its derivative vanishes at no `z > 0` other than
`C₀`, `f_M < 1` on `(0, A)` with `A > 0`, `s_M f_M(C₀) > 1`, and `z ↦ z f_M(z)` is nondecreasing on
`[0, ∞)`; (H2) `f_N` is continuous on `[0, ∞)`, differentiable on `(0, ∞)` and strictly decreasing
on `[0, ∞)`, `z ↦ z f_N(z)` is nondecreasing on `[0, ∞)`, and `s_N f_N(0) > 1`; (H3) `C₀ < p KN`;
and the carrying capacities exist: `s_N f_N(KN) = 1` and `s_M f_M(KM) = 1` with `KM > C₀`. This
existence is a hypothesis here, correcting the source's Remarks 2.1 and 2.3, which derive it from
(H1)–(H2).

Trivedi, Singh and Mohapatra's version: `s_M, s_N ∈ (0, 1]` and `0 < p, q < 1`; (H1)
`f_M : [0, ∞) → [0, ∞)` is smooth and unimodal, with a unique positive critical point `C₀`, its
maximum, `f_M' > 0` near `0`, `f_M(z) < 1` for every `z ∈ [0, A)` and `f_M(z) > 1` for some
`z > A`, `s_M f_M(C₀) > 1` and `(z f_M(z))' > 0`; (H2) `f_N : [0, ∞) → (0, ∞)` is smooth with
`f_N' < 0`, `(z f_N(z))' > 0` and `s_N f_N(0) > 1`; (H3) for every `φ ∈ (0, 1)`, `Q_φ = 1` has at
most one root in `(0, C₀ / d₁(φ))`, `C₀ < p x̃_N`, `q s_M < s_N` and `p s_N < s_M`; Remarks 2.1
and 2.3 assert that `s_M f_M(z) = 1` has exactly two solutions `x̃_M < C₀ < x̂_M` and that
`s_N f_N(z) = 1` has a unique solution `x̃_N > 0`.

Source: Y. Trivedi, R. Singh and A. Mohapatra, J. Difference Equ. Appl. 30 (2024) 1172–1193,
numbering of arXiv:2203.00321v1 (the version read): (H1)–(H3) and Remarks 2.1 and 2.3. -/
structure Assumptions (C₀ A KN KM : ℝ) : Prop where
  sM_nonneg : 0 ≤ M.sM
  sM_le_one : M.sM ≤ 1
  sN_nonneg : 0 ≤ M.sN
  sN_le_one : M.sN ≤ 1
  p_pos : 0 < M.p
  p_lt_one : M.p < 1
  q_pos : 0 < M.q
  q_lt_one : M.q < 1
  fM_continuousOn : ContinuousOn M.fM (Ici 0)
  fM_differentiableOn : DifferentiableOn ℝ M.fM (Ioi 0)
  C₀_pos : 0 < C₀
  fM_strictMonoOn : StrictMonoOn M.fM (Icc 0 C₀)
  fM_strictAntiOn : StrictAntiOn M.fM (Ici C₀)
  deriv_fM_ne_zero : ∀ z, 0 < z → z ≠ C₀ → deriv M.fM z ≠ 0
  A_pos : 0 < A
  fM_lt_one : ∀ z ∈ Ioo 0 A, M.fM z < 1
  one_lt_sM_mul_fM : 1 < M.sM * M.fM C₀
  monotoneOn_mul_fM : MonotoneOn (fun z => z * M.fM z) (Ici 0)
  fN_continuousOn : ContinuousOn M.fN (Ici 0)
  fN_differentiableOn : DifferentiableOn ℝ M.fN (Ioi 0)
  fN_strictAntiOn : StrictAntiOn M.fN (Ici 0)
  monotoneOn_mul_fN : MonotoneOn (fun z => z * M.fN z) (Ici 0)
  one_lt_sN_mul_fN : 1 < M.sN * M.fN 0
  sN_mul_fN_KN : M.sN * M.fN KN = 1
  sM_mul_fM_KM : M.sM * M.fM KM = 1
  C₀_lt_KM : C₀ < KM
  C₀_lt_p_mul_KN : C₀ < M.p * KN

variable {M}

/-! ### The scalar two-step map -/

-- The egg density two steps later, `x ↦ x Q_φ(x)`, and the states `(u, φ s_M u, (1 - φ) s_N u)`
-- on which the ecological map acts through it.
private def hmap (M : Model) (φ u : ℝ) : ℝ := u * M.Q φ u

private def diag (M : Model) (φ u : ℝ) : Fin 3 → ℝ := ![u, φ * M.sM * u, (1 - φ) * M.sN * u]

private theorem zM_ecoMap (φ : ℝ) (x : Fin 3 → ℝ) : M.zM (M.ecoMap φ x) = M.d₁ φ * x 0 := by
  simp [zM, ecoMap, d₁]; ring

private theorem zN_ecoMap (φ : ℝ) (x : Fin 3 → ℝ) : M.zN (M.ecoMap φ x) = M.d₂ φ * x 0 := by
  simp [zN, ecoMap, d₂]; ring

private theorem ecoMap_ecoMap_zero (φ : ℝ) (x : Fin 3 → ℝ) :
    M.ecoMap φ (M.ecoMap φ x) 0 = hmap M φ (x 0) := by
  have h1 := zM_ecoMap (M := M) φ x
  have h2 := zN_ecoMap (M := M) φ x
  simp only [ecoMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1 h2 ⊢
  rw [h1, h2]
  simp only [hmap, Q]
  ring

private theorem ecoMap_one (φ : ℝ) (x : Fin 3 → ℝ) : M.ecoMap φ x 1 = φ * M.sM * x 0 := by
  simp [ecoMap]

private theorem ecoMap_two (φ : ℝ) (x : Fin 3 → ℝ) : M.ecoMap φ x 2 = (1 - φ) * M.sN * x 0 := by
  simp [ecoMap]

private theorem iterate_ecoMap_even_odd (φ : ℝ) (y : Fin 3 → ℝ) (k : ℕ) :
    (M.ecoMap φ)^[2 * k] y 0 = (hmap M φ)^[k] (y 0) ∧
      (M.ecoMap φ)^[2 * k + 1] y 0 = (hmap M φ)^[k] (M.ecoMap φ y 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ z : Fin 3 → ℝ, (M.ecoMap φ)^[2] z 0 = hmap M φ (z 0) := fun z => by
      rw [iterate_succ_apply', iterate_one]
      exact ecoMap_ecoMap_zero φ z
    constructor
    · rw [show 2 * (k + 1) = 2 + 2 * k by ring, iterate_add_apply, hstep, ih.1,
        iterate_succ_apply']
    · rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring, iterate_add_apply, hstep, ih.2,
        iterate_succ_apply']

private theorem iterate_ecoMap_zero_eq (φ : ℝ) (y : Fin 3 → ℝ) (n : ℕ) :
    (M.ecoMap φ)^[n] y 0 = if Even n then (hmap M φ)^[n / 2] (y 0)
      else (hmap M φ)^[n / 2] (M.ecoMap φ y 0) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [(iterate_ecoMap_even_odd φ y k).1]
  · have hk : (2 * k + 1) / 2 = k := by omega
    have hodd : ¬ Even (2 * k + 1) := by simp
    simp [hk, hodd, (iterate_ecoMap_even_odd φ y k).2]

/-! ### Consequences of the hypotheses -/

private theorem nonneg_of_monotoneOn_mul {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hm : MonotoneOn (fun z => z * f z) (Ici 0)) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ f z := by
  have hpos : ∀ w : ℝ, 0 < w → 0 ≤ f w := fun w hw => by
    have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hw.le) hw.le
    simp only [zero_mul] at this
    exact (mul_nonneg_iff_of_pos_left hw).1 this
  rcases hz.lt_or_eq with hz | rfl
  · exact hpos z hz
  · have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      ((hc 0 (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self).tendsto
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun w hw => hpos w hw)

private theorem add_mul_deriv_nonneg {f : ℝ → ℝ} (hd : DifferentiableOn ℝ f (Ioi 0))
    (hm : MonotoneOn (fun z => z * f z) (Ici 0)) {z : ℝ} (hz : 0 < z) :
    0 ≤ f z + z * deriv f z := by
  have hfd : HasDerivAt f (deriv f z) z :=
    ((hd z hz).differentiableAt (Ioi_mem_nhds hz)).hasDerivAt
  have hg : HasDerivAt (fun w => w * f w) (1 * f z + z * deriv f z) z :=
    (hasDerivAt_id z).mul hfd
  have h0 := hm.derivWithin_nonneg (x := z)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hz), hg.deriv] at h0
  linarith

variable {C₀ A KN KM : ℝ}

namespace Assumptions

variable (h : M.Assumptions C₀ A KN KM)
include h

private theorem fM_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ M.fM z :=
  nonneg_of_monotoneOn_mul h.fM_continuousOn h.monotoneOn_mul_fM hz

private theorem fN_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ M.fN z :=
  nonneg_of_monotoneOn_mul h.fN_continuousOn h.monotoneOn_mul_fN hz

private theorem sM_pos : 0 < M.sM := by
  rcases h.sM_nonneg.lt_or_eq with hs | hs
  · exact hs
  · have := h.one_lt_sM_mul_fM
    rw [← hs, zero_mul] at this
    linarith

private theorem sN_pos : 0 < M.sN := by
  rcases h.sN_nonneg.lt_or_eq with hs | hs
  · exact hs
  · have := h.one_lt_sN_mul_fN
    rw [← hs, zero_mul] at this
    linarith

private theorem sM_mul_fM_zero_lt_one : M.sM * M.fM 0 < 1 := by
  set z₀ := min A C₀ / 2 with hz₀
  have hmin : 0 < min A C₀ := lt_min h.A_pos h.C₀_pos
  have hz₀pos : 0 < z₀ := by positivity
  have hz₀A : z₀ < A := by linarith [min_le_left A C₀]
  have hz₀C : z₀ ≤ C₀ := by linarith [min_le_right A C₀]
  have h1 : M.fM 0 < M.fM z₀ :=
    h.fM_strictMonoOn ⟨le_rfl, h.C₀_pos.le⟩ ⟨hz₀pos.le, hz₀C⟩ hz₀pos
  have h2 : M.fM z₀ < 1 := h.fM_lt_one z₀ ⟨hz₀pos, hz₀A⟩
  have h3 : M.sM * M.fM 0 ≤ M.fM 0 :=
    mul_le_of_le_one_left (h.fM_nonneg le_rfl) h.sM_le_one
  linarith

private theorem deriv_fM_neg {z : ℝ} (hz : C₀ < z) : deriv M.fM z < 0 := by
  have h0 := h.fM_strictAntiOn.antitoneOn.derivWithin_nonpos (x := z)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hz)] at h0
  exact lt_of_le_of_ne h0 (h.deriv_fM_ne_zero z (h.C₀_pos.trans hz) hz.ne')

private theorem deriv_fN_nonpos {z : ℝ} (hz : 0 < z) : deriv M.fN z ≤ 0 := by
  have h0 := h.fN_strictAntiOn.antitoneOn.derivWithin_nonpos (x := z)
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hz)] at h0

private theorem hasDerivAt_fM {z : ℝ} (hz : 0 < z) : HasDerivAt M.fM (deriv M.fM z) z :=
  ((h.fM_differentiableOn z hz).differentiableAt (Ioi_mem_nhds hz)).hasDerivAt

private theorem hasDerivAt_fN {z : ℝ} (hz : 0 < z) : HasDerivAt M.fN (deriv M.fN z) z :=
  ((h.fN_differentiableOn z hz).differentiableAt (Ioi_mem_nhds hz)).hasDerivAt

private theorem KN_pos : 0 < KN := by
  have := h.C₀_lt_p_mul_KN
  by_contra hK
  have hK' : KN ≤ 0 := not_lt.1 hK
  nlinarith [h.p_pos, h.C₀_pos]

private theorem d₁_pos {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) : 0 < M.d₁ φ := by
  have h1' : 0 ≤ 1 - φ := by linarith [hφ.2]
  have hb := mul_nonneg (mul_nonneg h.p_pos.le h1') h.sN_nonneg
  rcases hφ.1.lt_or_eq with h0 | h0
  · have ha := mul_pos h0 h.sM_pos
    unfold d₁; linarith
  · subst h0
    have := mul_pos (mul_pos h.p_pos one_pos) h.sN_pos
    unfold d₁; simpa using this

private theorem d₂_pos {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) : 0 < M.d₂ φ := by
  have ha := mul_nonneg (mul_nonneg h.q_pos.le hφ.1) h.sM_nonneg
  rcases hφ.2.lt_or_eq with h1 | h1
  · have hb := mul_pos (sub_pos.2 h1) h.sN_pos
    unfold d₂; linarith
  · subst h1
    have := mul_pos (mul_pos h.q_pos one_pos) h.sM_pos
    unfold d₂; simpa using this

private theorem Q_nonneg {φ x : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) : 0 ≤ M.Q φ x := by
  have h1 := h.fM_nonneg (mul_nonneg (h.d₁_pos hφ).le hx)
  have h2 := h.fN_nonneg (mul_nonneg (h.d₂_pos hφ).le hx)
  have := h.sM_nonneg; have := h.sN_nonneg
  have h1' : 0 ≤ 1 - φ := by linarith [hφ.2]
  unfold Q
  have := mul_nonneg (mul_nonneg hφ.1 h.sM_nonneg) h1
  have := mul_nonneg (mul_nonneg h1' h.sN_nonneg) h2
  linarith

private theorem continuousOn_Q {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) : ContinuousOn (M.Q φ) (Ici 0) := by
  have hd₁ := (h.d₁_pos hφ).le
  have hd₂ := (h.d₂_pos hφ).le
  have h1 : ContinuousOn (fun x => M.fM (M.d₁ φ * x)) (Ici 0) :=
    h.fM_continuousOn.comp (continuous_const.mul continuous_id).continuousOn
      fun x hx => mem_Ici.2 (mul_nonneg hd₁ (mem_Ici.1 hx))
  have h2 : ContinuousOn (fun x => M.fN (M.d₂ φ * x)) (Ici 0) :=
    h.fN_continuousOn.comp (continuous_const.mul continuous_id).continuousOn
      fun x hx => mem_Ici.2 (mul_nonneg hd₂ (mem_Ici.1 hx))
  exact (continuousOn_const.mul h1).add (continuousOn_const.mul h2)

private theorem continuousOn_hmap {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (hmap M φ) (Ici 0) :=
  continuousOn_id.mul (h.continuousOn_Q hφ)

private theorem mapsTo_hmap {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) :
    MapsTo (hmap M φ) (Ici 0) (Ici 0) :=
  fun _ hx => mem_Ici.2 (mul_nonneg (mem_Ici.1 hx) (h.Q_nonneg hφ (mem_Ici.1 hx)))

private theorem zM_nonneg {x : Fin 3 → ℝ} (hx : x ∈ Ici 0) : 0 ≤ M.zM x := by
  have hx' : ∀ i, 0 ≤ x i := fun i => (mem_Ici.1 hx) i
  unfold zM; nlinarith [hx' 1, hx' 2, h.p_pos]

private theorem zN_nonneg {x : Fin 3 → ℝ} (hx : x ∈ Ici 0) : 0 ≤ M.zN x := by
  have hx' : ∀ i, 0 ≤ x i := fun i => (mem_Ici.1 hx) i
  unfold zN; nlinarith [hx' 1, hx' 2, h.q_pos]

private theorem mapsTo_ecoMap {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) :
    MapsTo (M.ecoMap φ) (Ici 0) (Ici 0) := by
  intro x hx
  have hx' : ∀ i, 0 ≤ x i := fun i => (mem_Ici.1 hx) i
  have h1' : 0 ≤ 1 - φ := by linarith [hφ.2]
  refine mem_Ici.2 fun i => ?_
  fin_cases i
  · have := mul_nonneg (h.fM_nonneg (h.zM_nonneg hx)) (hx' 1)
    have := mul_nonneg (h.fN_nonneg (h.zN_nonneg hx)) (hx' 2)
    simp [ecoMap]
    linarith
  · simpa [ecoMap] using mul_nonneg (mul_nonneg hφ.1 h.sM_nonneg) (hx' 0)
  · simpa [ecoMap] using mul_nonneg (mul_nonneg h1' h.sN_nonneg) (hx' 0)

private theorem continuousOn_ecoMap_zero (φ : ℝ) :
    ContinuousOn (fun x : Fin 3 → ℝ => M.ecoMap φ x 0) (Ici 0) := by
  have hzM : Continuous M.zM := by unfold zM; fun_prop
  have hzN : Continuous M.zN := by unfold zN; fun_prop
  have h1 : ContinuousOn (fun x => M.fM (M.zM x)) (Ici 0) :=
    h.fM_continuousOn.comp hzM.continuousOn fun x hx => mem_Ici.2 (h.zM_nonneg hx)
  have h2 : ContinuousOn (fun x => M.fN (M.zN x)) (Ici 0) :=
    h.fN_continuousOn.comp hzN.continuousOn fun x hx => mem_Ici.2 (h.zN_nonneg hx)
  simp only [ecoMap, Matrix.cons_val_zero]
  exact (h1.mul (continuous_apply 1).continuousOn).add (h2.mul (continuous_apply 2).continuousOn)

end Assumptions

/-! ### Stability through the scalar map -/

private theorem ecoMap_diag_zero (φ u : ℝ) : M.ecoMap φ (diag M φ u) 0 = hmap M φ u := by
  have h1 : M.zM (diag M φ u) = M.d₁ φ * u := by simp [zM, diag, d₁]; ring
  have h2 : M.zN (diag M φ u) = M.d₂ φ * u := by simp [zN, diag, d₂]; ring
  have e : M.ecoMap φ (diag M φ u) 0 = M.fM (M.zM (diag M φ u)) * diag M φ u 1 +
      M.fN (M.zN (diag M φ u)) * diag M φ u 2 := by simp [ecoMap]
  rw [e, h1, h2]
  simp [diag, hmap, Q]
  ring

private theorem diag_zero (φ : ℝ) : diag M φ 0 = 0 := by
  ext i; fin_cases i <;> simp [diag]

private theorem diag_apply_zero (φ u : ℝ) : diag M φ u 0 = u := by simp [diag]

private theorem diag_apply_one (φ u : ℝ) : diag M φ u 1 = φ * M.sM * u := by simp [diag]

private theorem diag_apply_two (φ u : ℝ) : diag M φ u 2 = (1 - φ) * M.sN * u := by simp [diag]

private theorem dist_diag_le (φ u c : ℝ) :
    dist (diag M φ u) (diag M φ c) ≤ (1 + |φ * M.sM| + |(1 - φ) * M.sN|) * |u - c| := by
  have hK : 0 ≤ (1 + |φ * M.sM| + |(1 - φ) * M.sN|) * |u - c| := by positivity
  refine (dist_pi_le_iff hK).2 fun i => ?_
  have ha := abs_nonneg (φ * M.sM)
  have hb := abs_nonneg ((1 - φ) * M.sN)
  have hu := abs_nonneg (u - c)
  fin_cases i
  · change dist (diag M φ u 0) (diag M φ c 0) ≤ _
    rw [diag_apply_zero, diag_apply_zero, Real.dist_eq]
    nlinarith
  · change dist (diag M φ u 1) (diag M φ c 1) ≤ _
    rw [diag_apply_one, diag_apply_one, Real.dist_eq, ← mul_sub, abs_mul]
    nlinarith
  · change dist (diag M φ u 2) (diag M φ c 2) ≤ _
    rw [diag_apply_two, diag_apply_two, Real.dist_eq, ← mul_sub, abs_mul]
    nlinarith

private theorem dist_iterate_succ_le (φ c : ℝ) (y : Fin 3 → ℝ) (n : ℕ) :
    dist ((M.ecoMap φ)^[n + 1] y) (diag M φ c) ≤ (1 + |φ * M.sM| + |(1 - φ) * M.sN|) *
      max |(M.ecoMap φ)^[n + 1] y 0 - c| |(M.ecoMap φ)^[n] y 0 - c| := by
  set m := max |(M.ecoMap φ)^[n + 1] y 0 - c| |(M.ecoMap φ)^[n] y 0 - c| with hm
  have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg _)
  have hm1 : |(M.ecoMap φ)^[n + 1] y 0 - c| ≤ m := le_max_left _ _
  have hm2 : |(M.ecoMap φ)^[n] y 0 - c| ≤ m := le_max_right _ _
  have hK : 0 ≤ (1 + |φ * M.sM| + |(1 - φ) * M.sN|) * m := by positivity
  refine (dist_pi_le_iff hK).2 fun i => ?_
  have ha := abs_nonneg (φ * M.sM)
  have hb := abs_nonneg ((1 - φ) * M.sN)
  rw [iterate_succ_apply'] at hm1 ⊢
  fin_cases i
  · change dist (M.ecoMap φ ((M.ecoMap φ)^[n] y) 0) (diag M φ c 0) ≤ _
    rw [diag_apply_zero, Real.dist_eq]
    nlinarith
  · change dist (M.ecoMap φ ((M.ecoMap φ)^[n] y) 1) (diag M φ c 1) ≤ _
    rw [diag_apply_one, ecoMap_one, Real.dist_eq, ← mul_sub, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hm2 ha]
  · change dist (M.ecoMap φ ((M.ecoMap φ)^[n] y) 2) (diag M φ c 2) ≤ _
    rw [diag_apply_two, ecoMap_two, Real.dist_eq, ← mul_sub, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hm2 hb]

private theorem abs_iterate_zero_sub_le (φ c : ℝ) (y : Fin 3 → ℝ) (n : ℕ) :
    |(M.ecoMap φ)^[n] y 0 - c| ≤
      |(hmap M φ)^[n / 2] (y 0) - c| + |(hmap M φ)^[n / 2] (M.ecoMap φ y 0) - c| := by
  rw [iterate_ecoMap_zero_eq]
  split_ifs
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

namespace Assumptions

variable (h : M.Assumptions C₀ A KN KM)
include h

private theorem diag_mem {φ u : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u) :
    diag M φ u ∈ Ici 0 := by
  have h1' : 0 ≤ 1 - φ := by linarith [hφ.2]
  refine mem_Ici.2 fun i => ?_
  fin_cases i
  · change 0 ≤ diag M φ u 0
    rw [diag_apply_zero]; exact hu
  · change 0 ≤ diag M φ u 1
    rw [diag_apply_one]; exact mul_nonneg (mul_nonneg hφ.1 h.sM_nonneg) hu
  · change 0 ≤ diag M φ u 2
    rw [diag_apply_two]; exact mul_nonneg (mul_nonneg h1' h.sN_nonneg) hu

/-- Stability of a fixed point `c` of the scalar map passes to the state `diag φ c`. -/
private theorem isLAS_ecoMap_of_isLAS_hmap {φ c : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (h1 : IsLocallyAsymptoticallyStableOn (hmap M φ) (Ici 0) c) :
    IsLocallyAsymptoticallyStableOn (M.ecoMap φ) (Ici 0) (diag M φ c) := by
  have hfix : hmap M φ c = c := h1.1.isFixedPt (mem_Ici.2 hc)
  set K := 1 + |φ * M.sM| + |(1 - φ) * M.sN| with hKdef
  have hK1 : 1 ≤ K := by
    have := abs_nonneg (φ * M.sM); have := abs_nonneg ((1 - φ) * M.sN); linarith
  have hKpos : 0 < K := by linarith
  have hcont : ContinuousWithinAt (fun x : Fin 3 → ℝ => M.ecoMap φ x 0) (Ici 0)
      (diag M φ c) := h.continuousOn_ecoMap_zero φ _ (h.diag_mem hφ hc)
  have hval : M.ecoMap φ (diag M φ c) 0 = c := by rw [ecoMap_diag_zero, hfix]
  have hcoord : ∀ y : Fin 3 → ℝ, |y 0 - c| ≤ dist y (diag M φ c) := fun y => by
    simpa [diag, Real.dist_eq] using dist_le_pi_dist y (diag M φ c) 0
  have hnear : ∀ δ₁ > 0, ∃ δ₂ > 0, ∀ y ∈ Ici (0 : Fin 3 → ℝ), dist y (diag M φ c) < δ₂ →
      |M.ecoMap φ y 0 - c| < δ₁ := fun δ₁ hδ₁ => by
    obtain ⟨δ₂, hδ₂, hball⟩ := Metric.continuousWithinAt_iff.1 hcont δ₁ hδ₁
    refine ⟨δ₂, hδ₂, fun y hy hyd => ?_⟩
    have := hball hy hyd
    rwa [hval, Real.dist_eq] at this
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain ⟨δ₁, hδ₁, hstab⟩ := h1.1 (ε / K) (div_pos hε hKpos)
    obtain ⟨δ₂, hδ₂, hδ₂y⟩ := hnear δ₁ hδ₁
    refine ⟨min (min δ₁ δ₂) ε, lt_min (lt_min hδ₁ hδ₂) hε, fun y hy hyd n => ?_⟩
    have hyd₁ : dist y (diag M φ c) < δ₁ :=
      lt_of_lt_of_le hyd ((min_le_left _ _).trans (min_le_left _ _))
    have hyd₂ : dist y (diag M φ c) < δ₂ :=
      lt_of_lt_of_le hyd ((min_le_left _ _).trans (min_le_right _ _))
    have hu₀ : dist (y 0) c < δ₁ := by rw [Real.dist_eq]; exact (hcoord y).trans_lt hyd₁
    have hu₁ : dist (M.ecoMap φ y 0) c < δ₁ := by rw [Real.dist_eq]; exact hδ₂y y hy hyd₂
    have hy0 : y 0 ∈ Ici (0 : ℝ) := mem_Ici.2 ((mem_Ici.1 hy) 0)
    have hy1 : M.ecoMap φ y 0 ∈ Ici (0 : ℝ) := mem_Ici.2 ((mem_Ici.1 (h.mapsTo_ecoMap hφ hy)) 0)
    have hall : ∀ m : ℕ, |(M.ecoMap φ)^[m] y 0 - c| < ε / K := fun m => by
      rw [iterate_ecoMap_zero_eq]
      split_ifs
      · simpa [Real.dist_eq] using hstab (y 0) hy0 hu₀ (m / 2)
      · simpa [Real.dist_eq] using hstab _ hy1 hu₁ (m / 2)
    cases n with
    | zero => simpa using lt_of_lt_of_le hyd (min_le_right _ _)
    | succ n =>
      calc dist ((M.ecoMap φ)^[n + 1] y) (diag M φ c)
          ≤ K * max |(M.ecoMap φ)^[n + 1] y 0 - c| |(M.ecoMap φ)^[n] y 0 - c| :=
            dist_iterate_succ_le φ c y n
        _ < K * (ε / K) := mul_lt_mul_of_pos_left (max_lt (hall _) (hall _)) hKpos
        _ = ε := by field_simp
  · obtain ⟨δ₁, hδ₁, hattr⟩ := h1.2
    obtain ⟨δ₂, hδ₂, hδ₂y⟩ := hnear δ₁ hδ₁
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyd => ?_⟩
    have hu₀ : dist (y 0) c < δ₁ := by
      rw [Real.dist_eq]; exact (hcoord y).trans_lt (lt_of_lt_of_le hyd (min_le_left _ _))
    have hu₁ : dist (M.ecoMap φ y 0) c < δ₁ := by
      rw [Real.dist_eq]; exact hδ₂y y hy (lt_of_lt_of_le hyd (min_le_right _ _))
    have hy0 : y 0 ∈ Ici (0 : ℝ) := mem_Ici.2 ((mem_Ici.1 hy) 0)
    have hy1 : M.ecoMap φ y 0 ∈ Ici (0 : ℝ) := mem_Ici.2 ((mem_Ici.1 (h.mapsTo_ecoMap hφ hy)) 0)
    have ht₀ := tendsto_iff_dist_tendsto_zero.1 (hattr (y 0) hy0 hu₀)
    have ht₁ := tendsto_iff_dist_tendsto_zero.1 (hattr _ hy1 hu₁)
    set e : ℕ → ℝ := fun k => |(hmap M φ)^[k] (y 0) - c| + |(hmap M φ)^[k] (M.ecoMap φ y 0) - c|
      with he
    have he0 : Tendsto e atTop (𝓝 0) := by
      have := ht₀.add ht₁
      simp only [Real.dist_eq, add_zero] at this
      exact this
    have he2 : Tendsto (fun n : ℕ => e (n / 2)) atTop (𝓝 0) :=
      he0.comp (Nat.tendsto_div_const_atTop two_ne_zero)
    have he2' : Tendsto (fun n : ℕ => e ((n + 1) / 2)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 he2
    rw [tendsto_iff_dist_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
    have hlim : Tendsto (fun n : ℕ => K * (e ((n + 1) / 2) + e (n / 2))) atTop (𝓝 0) := by
      simpa using (he2'.add he2).const_mul K
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
    have e1 := abs_iterate_zero_sub_le (M := M) φ c y (n + 1)
    have e2 := abs_iterate_zero_sub_le (M := M) φ c y n
    have he1 : 0 ≤ e ((n + 1) / 2) := by positivity
    have he2 : 0 ≤ e (n / 2) := by positivity
    calc dist ((M.ecoMap φ)^[n + 1] y) (diag M φ c)
        ≤ K * max |(M.ecoMap φ)^[n + 1] y 0 - c| |(M.ecoMap φ)^[n] y 0 - c| :=
          dist_iterate_succ_le φ c y n
      _ ≤ K * (e ((n + 1) / 2) + e (n / 2)) := by
          refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hKpos.le
          · exact e1.trans (le_add_of_nonneg_right he2)
          · exact e2.trans (le_add_of_nonneg_left he1)

end Assumptions

/-! ### The extinction state -/

private theorem Q_zero (φ : ℝ) :
    M.Q φ 0 = φ * (M.sM * M.fM 0) + (1 - φ) * (M.sN * M.fN 0) := by
  simp only [Q, mul_zero]; ring

private theorem Q_zero_sub_one (φ : ℝ) (h0 : M.sN * M.fN 0 - M.sM * M.fM 0 ≠ 0) :
    M.Q φ 0 - 1 = (M.sN * M.fN 0 - M.sM * M.fM 0) * (M.extinctionThreshold - φ) := by
  rw [Q_zero, extinctionThreshold]
  have : M.sM * M.fM 0 - M.sN * M.fN 0 ≠ 0 := fun h' => h0 (by linarith)
  field_simp
  ring

namespace Assumptions

variable (h : M.Assumptions C₀ A KN KM)
include h

private theorem extinctionThreshold_mem : M.extinctionThreshold ∈ Ioo (0 : ℝ) 1 := by
  have ha := h.sM_mul_fM_zero_lt_one
  have hb := h.one_lt_sN_mul_fN
  have hd : M.sM * M.fM 0 - M.sN * M.fN 0 < 0 := by linarith
  unfold extinctionThreshold
  constructor
  · exact div_pos_of_neg_of_neg (by linarith) hd
  · rw [div_lt_one_of_neg hd]; linarith

private theorem one_lt_Q_zero {φ : ℝ} (hφ : φ < M.extinctionThreshold) : 1 < M.Q φ 0 := by
  have hpos : 0 < M.sN * M.fN 0 - M.sM * M.fM 0 := by
    linarith [h.sM_mul_fM_zero_lt_one, h.one_lt_sN_mul_fN]
  have := Q_zero_sub_one (M := M) φ hpos.ne'
  nlinarith [mul_pos hpos (sub_pos.2 hφ)]

private theorem Q_zero_lt_one {φ : ℝ} (hφ : M.extinctionThreshold < φ) : M.Q φ 0 < 1 := by
  have hpos : 0 < M.sN * M.fN 0 - M.sM * M.fM 0 := by
    linarith [h.sM_mul_fM_zero_lt_one, h.one_lt_sN_mul_fN]
  have := Q_zero_sub_one (M := M) φ hpos.ne'
  nlinarith [mul_pos hpos (sub_pos.2 hφ)]

private theorem isLAS_zero {φ : ℝ} (hφ : φ ∈ Ioc M.extinctionThreshold 1) :
    IsLocallyAsymptoticallyStableOn (M.ecoMap φ) (Ici 0) 0 := by
  have hφ' : φ ∈ Icc (0 : ℝ) 1 := ⟨(h.extinctionThreshold_mem.1).le.trans hφ.1.le, hφ.2⟩
  have hQ0 := h.Q_zero_lt_one hφ.1
  have hQnn := h.Q_nonneg hφ' (le_refl 0)
  have hcont : ContinuousWithinAt (M.Q φ) (Ici 0) 0 := h.continuousOn_Q hφ' 0 (mem_Ici.2 le_rfl)
  obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.1 hcont ((1 - M.Q φ 0) / 2)
    (by linarith)
  have h1 : IsLocallyAsymptoticallyStableOn (hmap M φ) (Ici 0) 0 := by
    refine isLocallyAsymptoticallyStableOn_of_dist_le_mul (k := (1 + M.Q φ 0) / 2) (η := η)
      (by linarith) (by linarith) hη (h.mapsTo_hmap hφ') fun u hu hud => ?_
    have hu0 : 0 ≤ u := mem_Ici.1 hu
    have hQu := hball hu hud
    rw [Real.dist_eq, abs_lt] at hQu
    have hQu' : 0 ≤ M.Q φ u := h.Q_nonneg hφ' hu0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hu0, hmap,
      abs_of_nonneg (mul_nonneg hu0 hQu')]
    nlinarith
  simpa [diag_zero] using h.isLAS_ecoMap_of_isLAS_hmap hφ' le_rfl h1

private theorem not_isLyapunovStable_zero {φ : ℝ} (hφ : φ ∈ Ico 0 M.extinctionThreshold) :
    ¬ IsLyapunovStableOn (M.ecoMap φ) (Ici 0) 0 := by
  have hφ' : φ ∈ Icc (0 : ℝ) 1 := ⟨hφ.1, hφ.2.le.trans (h.extinctionThreshold_mem.2).le⟩
  have hQ0 := h.one_lt_Q_zero hφ.2
  have hcont : ContinuousWithinAt (M.Q φ) (Ici 0) 0 := h.continuousOn_Q hφ' 0 (mem_Ici.2 le_rfl)
  obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.1 hcont ((M.Q φ 0 - 1) / 2)
    (by linarith)
  set κ := (1 + M.Q φ 0) / 2 with hκ
  have hκ1 : 1 < κ := by linarith
  have hgrow : ∀ u, 0 ≤ u → u < η → κ * u ≤ hmap M φ u := fun u hu0 hu => by
    have hQu := hball (mem_Ici.2 hu0) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hu0])
    rw [Real.dist_eq, abs_lt] at hQu
    rw [hmap]
    nlinarith
  set K := 1 + |φ * M.sM| + |(1 - φ) * M.sN| with hK
  have hKpos : 0 < K := by
    have := abs_nonneg (φ * M.sM); have := abs_nonneg ((1 - φ) * M.sN); linarith
  refine not_isLyapunovStableOn_of_escape hη fun δ hδ => ?_
  set u := min (η / 2) (δ / (2 * K)) with hu
  have hupos : 0 < u := lt_min (by linarith) (by positivity)
  have huη : u < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- the orbit of `u` under the scalar map leaves `[0, η)`
  have hescape : ∃ k : ℕ, η ≤ (hmap M φ)^[k] u := by
    by_contra hno
    push Not at hno
    have hlow : ∀ k : ℕ, κ ^ k * u ≤ (hmap M φ)^[k] u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_apply', pow_succ]
        have hk0 : 0 ≤ (hmap M φ)^[k] u :=
          mem_Ici.1 ((h.mapsTo_hmap hφ').iterate k (mem_Ici.2 hupos.le))
        have := hgrow _ hk0 (hno k)
        nlinarith
    have hlim : Tendsto (fun k : ℕ => κ ^ k * u) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hκ1).atTop_mul_const hupos
    obtain ⟨k, hk⟩ := (hlim.eventually_ge_atTop η).exists
    exact absurd ((hk.trans (hlow k)).trans_lt (hno k)) (lt_irrefl _)
  obtain ⟨k, hk⟩ := hescape
  refine ⟨diag M φ u, h.diag_mem hφ' hupos.le, ?_, 2 * k, ?_⟩
  · have := dist_diag_le (M := M) φ u 0
    rw [diag_zero, sub_zero, abs_of_pos hupos] at this
    have hu2 : u ≤ δ / (2 * K) := min_le_right _ _
    have : K * u ≤ δ / 2 := by
      calc K * u ≤ K * (δ / (2 * K)) := mul_le_mul_of_nonneg_left hu2 hKpos.le
        _ = δ / 2 := by field_simp
    linarith
  · have h0 := dist_le_pi_dist ((M.ecoMap φ)^[2 * k] (diag M φ u)) 0 0
    rw [(iterate_ecoMap_even_odd φ (diag M φ u) k).1, diag_apply_zero] at h0
    have hk0 : 0 ≤ (hmap M φ)^[k] u :=
      mem_Ici.1 ((h.mapsTo_hmap hφ').iterate k (mem_Ici.2 hupos.le))
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg hk0] at h0
    linarith

end Assumptions

/-! ### Positive fixed points -/

namespace Assumptions

variable (h : M.Assumptions C₀ A KN KM)
include h

private theorem hasDerivAt_Q {φ x : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) (hx : 0 < x) :
    HasDerivAt (M.Q φ) (φ * M.sM * (deriv M.fM (M.d₁ φ * x) * M.d₁ φ) +
      (1 - φ) * M.sN * (deriv M.fN (M.d₂ φ * x) * M.d₂ φ)) x := by
  have hd₁ : HasDerivAt (fun y => M.d₁ φ * y) (M.d₁ φ) x := by
    simpa using (hasDerivAt_id x).const_mul (M.d₁ φ)
  have hd₂ : HasDerivAt (fun y => M.d₂ φ * y) (M.d₂ φ) x := by
    simpa using (hasDerivAt_id x).const_mul (M.d₂ φ)
  have h1 : HasDerivAt (fun y => M.fM (M.d₁ φ * y)) (deriv M.fM (M.d₁ φ * x) * M.d₁ φ) x :=
    (h.hasDerivAt_fM (mul_pos (h.d₁_pos hφ) hx)).comp x hd₁
  have h2 : HasDerivAt (fun y => M.fN (M.d₂ φ * y)) (deriv M.fN (M.d₂ φ * x) * M.d₂ φ) x :=
    (h.hasDerivAt_fN (mul_pos (h.d₂_pos hφ) hx)).comp x hd₂
  exact (h1.const_mul (φ * M.sM)).add (h2.const_mul ((1 - φ) * M.sN))

/-- A root `c > C₀ / d₁` of `Q_φ = 1` gives a locally asymptotically stable fixed point. -/
private theorem isLAS_diag_of_root {φ c : ℝ} (hφ : φ ∈ Ioc (0 : ℝ) 1) (hc : 0 < c)
    (hcC : C₀ < M.d₁ φ * c) (hQ : M.Q φ c = 1) :
    IsLocallyAsymptoticallyStableOn (M.ecoMap φ) (Ici 0) (diag M φ c) := by
  have hφ' : φ ∈ Icc (0 : ℝ) 1 := ⟨hφ.1.le, hφ.2⟩
  set a := deriv M.fM (M.d₁ φ * c) with ha_def
  set b := deriv M.fN (M.d₂ φ * c) with hb_def
  have hh : HasDerivAt (hmap M φ)
      (1 * M.Q φ c + c * (φ * M.sM * (a * M.d₁ φ) + (1 - φ) * M.sN * (b * M.d₂ φ))) c :=
    (hasDerivAt_id c).mul (h.hasDerivAt_Q hφ' hc)
  have hz1 : 0 < M.d₁ φ * c := mul_pos (h.d₁_pos hφ') hc
  have hz2 : 0 < M.d₂ φ * c := mul_pos (h.d₂_pos hφ') hc
  have ha : a < 0 := h.deriv_fM_neg hcC
  have hb : b ≤ 0 := h.deriv_fN_nonpos hz2
  have hga := add_mul_deriv_nonneg h.fM_differentiableOn h.monotoneOn_mul_fM hz1
  have hgb := add_mul_deriv_nonneg h.fN_differentiableOn h.monotoneOn_mul_fN hz2
  rw [← ha_def] at hga
  rw [← hb_def] at hgb
  have hα : 0 < φ * M.sM := mul_pos hφ.1 h.sM_pos
  have hβ : 0 ≤ (1 - φ) * M.sN := mul_nonneg (by linarith [hφ.2]) h.sN_nonneg
  have hQc : φ * M.sM * M.fM (M.d₁ φ * c) + (1 - φ) * M.sN * M.fN (M.d₂ φ * c) = 1 := hQ
  have hD : c * (φ * M.sM * (a * M.d₁ φ) + (1 - φ) * M.sN * (b * M.d₂ φ)) =
      φ * M.sM * (M.d₁ φ * c * a) + (1 - φ) * M.sN * (M.d₂ φ * c * b) := by ring
  have hlt : φ * M.sM * (M.d₁ φ * c * a) < 0 :=
    mul_neg_of_pos_of_neg hα (mul_neg_of_pos_of_neg hz1 ha)
  have hle : (1 - φ) * M.sN * (M.d₂ φ * c * b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβ (mul_nonpos_of_nonneg_of_nonpos hz2.le hb)
  have hge1 : -(φ * M.sM * M.fM (M.d₁ φ * c)) ≤ φ * M.sM * (M.d₁ φ * c * a) := by
    nlinarith [mul_le_mul_of_nonneg_left hga hα.le]
  have hge2 : -((1 - φ) * M.sN * M.fN (M.d₂ φ * c)) ≤ (1 - φ) * M.sN * (M.d₂ φ * c * b) := by
    nlinarith [mul_le_mul_of_nonneg_left hgb hβ]
  have hderiv : |1 * M.Q φ c + c * (φ * M.sM * (a * M.d₁ φ) + (1 - φ) * M.sN * (b * M.d₂ φ))|
      < 1 := by
    rw [hQ, hD, abs_lt]
    constructor <;> linarith
  apply h.isLAS_ecoMap_of_isLAS_hmap hφ' hc.le
  exact isLocallyAsymptoticallyStableOn_of_hasDerivAt hh (by simp [hmap, hQ]) hderiv
    (h.mapsTo_hmap hφ')

private theorem one_lt_Q_div {φ : ℝ} (hφ : φ ∈ Ioc (0 : ℝ) 1) :
    1 < M.Q φ (C₀ / M.d₁ φ) := by
  have hφ' : φ ∈ Icc (0 : ℝ) 1 := ⟨hφ.1.le, hφ.2⟩
  have hd₁ := h.d₁_pos hφ'
  have hd₂ := h.d₂_pos hφ'
  have hp := h.p_pos
  have hpq : M.p * M.q ≤ 1 := by nlinarith [h.p_lt_one, h.q_lt_one, h.q_pos]
  have harg1 : M.d₁ φ * (C₀ / M.d₁ φ) = C₀ := by field_simp
  -- `d₂ C₀ / d₁ ≤ C₀ / p < KN`
  have hle : M.d₂ φ * (C₀ / M.d₁ φ) ≤ C₀ / M.p := by
    rw [mul_div_assoc', div_le_div_iff₀ hd₁ hp]
    have : M.p * M.d₂ φ ≤ M.d₁ φ := by
      unfold d₁ d₂
      have := mul_nonneg hφ.1.le h.sM_nonneg
      nlinarith
    nlinarith [h.C₀_pos]
  have hltK : C₀ / M.p < KN := by rw [div_lt_iff₀ hp]; linarith [h.C₀_lt_p_mul_KN]
  have hfN : M.fN KN < M.fN (M.d₂ φ * (C₀ / M.d₁ φ)) :=
    h.fN_strictAntiOn (mem_Ici.2 (mul_nonneg hd₂.le (div_pos h.C₀_pos hd₁).le))
      (mem_Ici.2 h.KN_pos.le) (lt_of_le_of_lt hle hltK)
  have hsN : 1 < M.sN * M.fN (M.d₂ φ * (C₀ / M.d₁ φ)) := by
    rw [← h.sN_mul_fN_KN]; exact mul_lt_mul_of_pos_left hfN h.sN_pos
  have hsM := h.one_lt_sM_mul_fM
  unfold Q
  rw [harg1]
  have h1 : φ < φ * M.sM * M.fM C₀ := by
    rw [mul_assoc]; exact lt_mul_of_one_lt_right hφ.1 hsM
  have h2 : 1 - φ ≤ (1 - φ) * M.sN * M.fN (M.d₂ φ * (C₀ / M.d₁ φ)) := by
    rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith [hφ.2]) hsN.le
  linarith

private theorem exists_root {φ : ℝ} (hφ : φ ∈ Ioc (0 : ℝ) 1) :
    ∃ c, C₀ / M.d₁ φ < c ∧ M.Q φ c = 1 := by
  have hφ' : φ ∈ Icc (0 : ℝ) 1 := ⟨hφ.1.le, hφ.2⟩
  have hd₁ := h.d₁_pos hφ'
  have hd₂ := h.d₂_pos hφ'
  set X := (KM + 1) / M.d₁ φ + (KN + 1) / M.d₂ φ with hX
  have hX1 : KM < M.d₁ φ * X := by
    have : M.d₁ φ * ((KM + 1) / M.d₁ φ) = KM + 1 := by field_simp
    have h2 : 0 ≤ M.d₁ φ * ((KN + 1) / M.d₂ φ) :=
      mul_nonneg hd₁.le (div_pos (by linarith [h.KN_pos]) hd₂).le
    rw [hX, mul_add, this]; linarith
  have hX2 : KN < M.d₂ φ * X := by
    have : M.d₂ φ * ((KN + 1) / M.d₂ φ) = KN + 1 := by field_simp
    have h2 : 0 ≤ M.d₂ φ * ((KM + 1) / M.d₁ φ) :=
      mul_nonneg hd₂.le (div_pos (by linarith [h.C₀_pos, h.C₀_lt_KM]) hd₁).le
    rw [hX, mul_add, this]; linarith
  have hCX : C₀ / M.d₁ φ ≤ X := by
    rw [div_le_iff₀ hd₁, mul_comm]; linarith [h.C₀_lt_KM]
  have hQX : M.Q φ X < 1 := by
    have hfM : M.fM (M.d₁ φ * X) < M.fM KM :=
      h.fM_strictAntiOn (mem_Ici.2 h.C₀_lt_KM.le) (mem_Ici.2 (by linarith [h.C₀_lt_KM])) hX1
    have hfN : M.fN (M.d₂ φ * X) < M.fN KN :=
      h.fN_strictAntiOn (mem_Ici.2 h.KN_pos.le) (mem_Ici.2 (by linarith [h.KN_pos])) hX2
    have e1 : φ * M.sM * M.fM (M.d₁ φ * X) < φ := by
      have := mul_lt_mul_of_pos_left hfM (mul_pos hφ.1 h.sM_pos)
      have hK : φ * M.sM * M.fM KM = φ := by rw [mul_assoc, h.sM_mul_fM_KM, mul_one]
      linarith
    have e2 : (1 - φ) * M.sN * M.fN (M.d₂ φ * X) ≤ 1 - φ := by
      have := mul_le_mul_of_nonneg_left hfN.le (mul_nonneg (by linarith [hφ.2] : (0:ℝ) ≤ 1 - φ)
        h.sN_nonneg)
      have hK : (1 - φ) * M.sN * M.fN KN = 1 - φ := by rw [mul_assoc, h.sN_mul_fN_KN, mul_one]
      linarith
    unfold Q; linarith
  have hcont : ContinuousOn (M.Q φ) (Icc (C₀ / M.d₁ φ) X) :=
    (h.continuousOn_Q hφ').mono fun x hx => mem_Ici.2 ((div_pos h.C₀_pos hd₁).le.trans hx.1)
  obtain ⟨c, hc, hcQ⟩ := intermediate_value_Ioo' hCX hcont ⟨hQX, h.one_lt_Q_div hφ⟩
  exact ⟨c, hc.1, hcQ⟩

private theorem exists_stable_nonzero {φ : ℝ} (hφ : φ ∈ Ioc (0 : ℝ) 1) :
    ∃ x ∈ Ici (0 : Fin 3 → ℝ), x ≠ 0 ∧ IsFixedPt (M.ecoMap φ) x ∧
      IsLocallyAsymptoticallyStableOn (M.ecoMap φ) (Ici 0) x := by
  have hφ' : φ ∈ Icc (0 : ℝ) 1 := ⟨hφ.1.le, hφ.2⟩
  obtain ⟨c, hc, hQ⟩ := h.exists_root hφ
  have hd₁ := h.d₁_pos hφ'
  have hcpos : 0 < c := (div_pos h.C₀_pos hd₁).trans hc
  have hcC : C₀ < M.d₁ φ * c := by rwa [div_lt_iff₀ hd₁, mul_comm] at hc
  have hlas := h.isLAS_diag_of_root hφ hcpos hcC hQ
  refine ⟨diag M φ c, h.diag_mem hφ' hcpos.le, fun h0 => ?_, hlas.1.isFixedPt
    (h.diag_mem hφ' hcpos.le), hlas⟩
  have := congr_fun h0 0
  rw [diag_apply_zero, Pi.zero_apply] at this
  exact hcpos.ne' this

private theorem Q_strictAntiOn {φ : ℝ} (hφ : φ ∈ Ioc (0 : ℝ) 1) :
    StrictAntiOn (M.Q φ) (Ici (C₀ / M.d₁ φ)) := by
  have hφ' : φ ∈ Icc (0 : ℝ) 1 := ⟨hφ.1.le, hφ.2⟩
  have hd₁ := h.d₁_pos hφ'
  have hd₂ := h.d₂_pos hφ'
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := (div_pos h.C₀_pos hd₁).le.trans hx
  have hxC : C₀ ≤ M.d₁ φ * x := by rw [mem_Ici, div_le_iff₀ hd₁, mul_comm] at hx; exact hx
  have hyC : C₀ ≤ M.d₁ φ * y := by rw [mem_Ici, div_le_iff₀ hd₁, mul_comm] at hy; exact hy
  have hfM : M.fM (M.d₁ φ * y) < M.fM (M.d₁ φ * x) :=
    h.fM_strictAntiOn (mem_Ici.2 hxC) (mem_Ici.2 hyC) (mul_lt_mul_of_pos_left hxy hd₁)
  have hfN : M.fN (M.d₂ φ * y) < M.fN (M.d₂ φ * x) :=
    h.fN_strictAntiOn (mem_Ici.2 (mul_nonneg hd₂.le hx0))
      (mem_Ici.2 (mul_nonneg hd₂.le (hx0.trans hxy.le))) (mul_lt_mul_of_pos_left hxy hd₂)
  have e1 := mul_lt_mul_of_pos_left hfM (mul_pos hφ.1 h.sM_pos)
  have e2 := mul_le_mul_of_nonneg_left hfN.le
    (mul_nonneg (by linarith [hφ.2] : (0:ℝ) ≤ 1 - φ) h.sN_nonneg)
  unfold Q; linarith

end Assumptions

/-! ### The eco-evolutionary equilibrium -/

private theorem ecoMap_zero (φ : ℝ) (x : Fin 3 → ℝ) :
    M.ecoMap φ x 0 = M.fM (M.zM x) * x 1 + M.fN (M.zN x) * x 2 := by simp [ecoMap]

private theorem essState_zero (KM KN : ℝ) : M.essState KM KN 0 =
    (KM - M.p * KN) / (1 - M.p * M.q) / M.sM + (KN - M.q * KM) / (1 - M.p * M.q) / M.sN := by
  simp [essState]

private theorem essState_one (KM KN : ℝ) :
    M.essState KM KN 1 = (KM - M.p * KN) / (1 - M.p * M.q) := by simp [essState]

private theorem essState_two (KM KN : ℝ) :
    M.essState KM KN 2 = (KN - M.q * KM) / (1 - M.p * M.q) := by simp [essState]

private theorem deriv_netReproductiveNumber (x : Fin 3 → ℝ) (φ : ℝ) :
    deriv (fun v => M.netReproductiveNumber x v) φ =
      M.sM * M.fM (M.zM x) - M.sN * M.fN (M.zN x) := by
  have hd : HasDerivAt (fun v => M.netReproductiveNumber x v)
      (1 * M.sM * M.fM (M.zM x) + (0 - 1) * M.sN * M.fN (M.zN x)) φ := by
    unfold netReproductiveNumber
    exact (((hasDerivAt_id φ).mul_const M.sM).mul_const _).add
      ((((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_id φ)).mul_const M.sN).mul_const _)
  rw [hd.deriv]; ring

private theorem fixed_coords {φ : ℝ} {x : Fin 3 → ℝ} (hfix : IsFixedPt (M.ecoMap φ) x) :
    x 1 = φ * M.sM * x 0 ∧ x 2 = (1 - φ) * M.sN * x 0 ∧ x = diag M φ (x 0) := by
  have h1 : x 1 = φ * M.sM * x 0 := by rw [← ecoMap_one, hfix.eq]
  have h2 : x 2 = (1 - φ) * M.sN * x 0 := by rw [← ecoMap_two, hfix.eq]
  refine ⟨h1, h2, ?_⟩
  ext i
  fin_cases i
  · change x 0 = diag M φ (x 0) 0; rw [diag_apply_zero]
  · change x 1 = diag M φ (x 0) 1; rw [diag_apply_one, h1]
  · change x 2 = diag M φ (x 0) 2; rw [diag_apply_two, h2]

private theorem coords_algebra {a b r sM sN : ℝ} (hr : r ≠ 0) (hsM : sM ≠ 0) (hsN : sN ≠ 0)
    (hN : a * sN + b * sM ≠ 0) :
    a / r = a * sN / (a * sN + b * sM) * sM * (a / r / sM + b / r / sN) ∧
      b / r = (1 - a * sN / (a * sN + b * sM)) * sN * (a / r / sM + b / r / sN) := by
  constructor
  · field_simp
  · field_simp; ring

private theorem competition_algebra {K K' u v : ℝ} (hr : 1 - u * v ≠ 0) :
    (K - u * K') / (1 - u * v) + u * ((K' - v * K) / (1 - u * v)) = K := by
  rw [mul_div_assoc', ← add_div, div_eq_iff hr]; ring

private theorem stage_algebra {x0 φ sM sN : ℝ} (hsM : sM ≠ 0) (hsN : sN ≠ 0) :
    φ * sM * x0 / sM + (1 - φ) * sN * x0 / sN = x0 := by
  field_simp; ring

private theorem netReproductiveNumber_eq_one {φ : ℝ} {x : Fin 3 → ℝ}
    (hfix : IsFixedPt (M.ecoMap φ) x) (hx0 : x ≠ 0) : M.netReproductiveNumber x φ = 1 := by
  obtain ⟨h1, h2, -⟩ := fixed_coords hfix
  have hx00 : x 0 ≠ 0 := by
    intro h0
    apply hx0
    ext i; fin_cases i
    · exact h0
    · change x 1 = 0; rw [h1, h0, mul_zero]
    · change x 2 = 0; rw [h2, h0, mul_zero]
  have e : x 0 = M.ecoMap φ x 0 := (congr_fun hfix.eq 0).symm
  rw [ecoMap_zero, h1, h2] at e
  have : x 0 * (M.netReproductiveNumber x φ - 1) = 0 := by
    unfold netReproductiveNumber; linear_combination -e
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hx00
  · linarith

namespace Assumptions

variable (h : M.Assumptions C₀ A KN KM)
include h

private theorem one_sub_mul_pos : 0 < 1 - M.p * M.q := by
  nlinarith [h.p_pos, h.p_lt_one, h.q_pos, h.q_lt_one]

private theorem zM_essState : M.zM (M.essState KM KN) = KM := by
  rw [zM, essState_one, essState_two]
  exact competition_algebra h.one_sub_mul_pos.ne'

private theorem zN_essState : M.zN (M.essState KM KN) = KN := by
  rw [zN, essState_one, essState_two]
  have hr : 1 - M.q * M.p ≠ 0 := by rw [mul_comm]; exact h.one_sub_mul_pos.ne'
  have := competition_algebra (K := KN) (K' := KM) hr
  rw [mul_comm M.q M.p] at this
  exact this

variable (hq : M.q * KM < KN) (hp : M.p * KN < KM)
include hq hp

private theorem essState_pos (i : Fin 3) : 0 < M.essState KM KN i := by
  have hr := h.one_sub_mul_pos
  have ha : 0 < KM - M.p * KN := by linarith
  have hb : 0 < KN - M.q * KM := by linarith
  have := h.sM_pos; have := h.sN_pos
  fin_cases i
  · change 0 < M.essState KM KN 0; rw [essState_zero]; positivity
  · change 0 < M.essState KM KN 1; rw [essState_one]; positivity
  · change 0 < M.essState KM KN 2; rw [essState_two]; positivity

private theorem essFraction_eq : M.essFraction KM KN = (KM - M.p * KN) * M.sN /
    ((KM - M.p * KN) * M.sN + (KN - M.q * KM) * M.sM) := by
  have ha : 0 < KM - M.p * KN := by linarith
  have hb : 0 < KN - M.q * KM := by linarith
  have hsM := h.sM_pos; have hsN := h.sN_pos
  have hN : 0 < (KM - M.p * KN) * M.sN + (KN - M.q * KM) * M.sM :=
    add_pos (mul_pos ha hsN) (mul_pos hb hsM)
  unfold essFraction
  rw [div_add_div _ _ hb.ne' hsN.ne', div_div_div_eq,
    div_eq_div_iff (mul_pos hb hN).ne' hN.ne']
  ring

private theorem essFraction_mem : M.essFraction KM KN ∈ Ioo (0 : ℝ) 1 := by
  have ha : 0 < KM - M.p * KN := by linarith
  have hb : 0 < KN - M.q * KM := by linarith
  have h1 : 0 < (KM - M.p * KN) * M.sN := mul_pos ha h.sN_pos
  have h2 : 0 < (KN - M.q * KM) * M.sM := mul_pos hb h.sM_pos
  rw [essFraction_eq h hq hp]
  exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

private theorem essState_coords :
    M.essState KM KN 1 = M.essFraction KM KN * M.sM * M.essState KM KN 0 ∧
      M.essState KM KN 2 = (1 - M.essFraction KM KN) * M.sN * M.essState KM KN 0 := by
  have ha : 0 < KM - M.p * KN := by linarith
  have hb : 0 < KN - M.q * KM := by linarith
  have hsM := h.sM_pos; have hsN := h.sN_pos
  have hN : (KM - M.p * KN) * M.sN + (KN - M.q * KM) * M.sM ≠ 0 :=
    (add_pos (mul_pos ha hsN) (mul_pos hb hsM)).ne'
  rw [essFraction_eq h hq hp, essState_zero, essState_one, essState_two]
  exact coords_algebra h.one_sub_mul_pos.ne' hsM.ne' hsN.ne' hN

private theorem essState_eq_diag :
    M.essState KM KN = diag M (M.essFraction KM KN) (M.essState KM KN 0) := by
  obtain ⟨h1, h2⟩ := essState_coords h hq hp
  ext i; fin_cases i
  · change M.essState KM KN 0 = diag M _ _ 0; rw [diag_apply_zero]
  · change M.essState KM KN 1 = diag M _ _ 1; rw [diag_apply_one, ← h1]
  · change M.essState KM KN 2 = diag M _ _ 2; rw [diag_apply_two, ← h2]

private theorem d₁_mul_essState :
    M.d₁ (M.essFraction KM KN) * M.essState KM KN 0 = KM := by
  have e := zM_essState h
  obtain ⟨h1, h2⟩ := essState_coords h hq hp
  rw [zM, h1, h2] at e
  unfold d₁; linear_combination e

private theorem d₂_mul_essState :
    M.d₂ (M.essFraction KM KN) * M.essState KM KN 0 = KN := by
  have e := zN_essState h
  obtain ⟨h1, h2⟩ := essState_coords h hq hp
  rw [zN, h1, h2] at e
  unfold d₂; linear_combination e

private theorem Q_essState : M.Q (M.essFraction KM KN) (M.essState KM KN 0) = 1 := by
  unfold Q
  rw [d₁_mul_essState h hq hp, d₂_mul_essState h hq hp, mul_assoc, h.sM_mul_fM_KM, mul_assoc,
    h.sN_mul_fN_KN]
  ring

private theorem isFixedPt_essState :
    IsFixedPt (M.ecoMap (M.essFraction KM KN)) (M.essState KM KN) := by
  have hd := essState_eq_diag h hq hp
  have hQ := Q_essState h hq hp
  obtain ⟨h1, h2⟩ := essState_coords h hq hp
  ext i; fin_cases i
  · change M.ecoMap _ (M.essState KM KN) 0 = M.essState KM KN 0
    conv_lhs => rw [hd]
    rw [ecoMap_diag_zero, hmap, hQ, mul_one]
  · change M.ecoMap _ (M.essState KM KN) 1 = M.essState KM KN 1
    rw [ecoMap_one, h1]
  · change M.ecoMap _ (M.essState KM KN) 2 = M.essState KM KN 2
    rw [ecoMap_two, h2]

private theorem isFixedPt_darwinianMap_essState (σsq : ℝ) :
    IsFixedPt (M.darwinianMap σsq) (M.essState KM KN, M.essFraction KM KN) := by
  have hfix := isFixedPt_essState h hq hp
  have hzero : deriv (fun v => M.netReproductiveNumber (M.essState KM KN) v)
      (M.essFraction KM KN) = 0 := by
    rw [deriv_netReproductiveNumber, zM_essState h, zN_essState h,
      h.sM_mul_fM_KM, h.sN_mul_fN_KN, sub_self]
  simp only [IsFixedPt, darwinianMap, hzero, mul_zero, add_zero, hfix.eq]

private theorem isLAS_essState :
    IsLocallyAsymptoticallyStableOn (M.ecoMap (M.essFraction KM KN)) (Ici 0)
      (M.essState KM KN) := by
  have hφ := essFraction_mem h hq hp
  rw [essState_eq_diag h hq hp]
  refine h.isLAS_diag_of_root ⟨hφ.1, hφ.2.le⟩ (essState_pos h hq hp 0) ?_ (Q_essState h hq hp)
  rw [d₁_mul_essState h hq hp]; exact h.C₀_lt_KM

/-- Every nonzero fixed point at which the two morphs have equal payoffs is `x*(φ*)`. -/
private theorem eq_of_payoff_eq {φ : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ Ici 0) (hx0 : x ≠ 0) (hfix : IsFixedPt (M.ecoMap φ) x)
    (hpay : M.sM * M.fM (M.zM x) = M.sN * M.fN (M.zN x)) :
    φ = M.essFraction KM KN ∧ x = M.essState KM KN := by
  have hx' : ∀ i, 0 ≤ x i := fun i => (mem_Ici.1 hx) i
  have hR := netReproductiveNumber_eq_one hfix hx0
  obtain ⟨h1, h2, -⟩ := fixed_coords hfix
  unfold netReproductiveNumber at hR
  have hM1 : M.sM * M.fM (M.zM x) = 1 := by
    have : φ * (M.sM * M.fM (M.zM x)) + (1 - φ) * (M.sN * M.fN (M.zN x)) = 1 := by
      linarith [hR]
    rw [← hpay] at this; linarith
  have hN1 : M.sN * M.fN (M.zN x) = 1 := by rw [← hpay]; exact hM1
  have hsM := h.sM_pos; have hsN := h.sN_pos
  have hzN : M.zN x = KN := by
    have hf : M.fN (M.zN x) = M.fN KN := by
      have e : M.sN * M.fN (M.zN x) = M.sN * M.fN KN := by rw [hN1, h.sN_mul_fN_KN]
      exact mul_left_cancel₀ hsN.ne' e
    exact h.fN_strictAntiOn.injOn (mem_Ici.2 (h.zN_nonneg hx)) (mem_Ici.2 h.KN_pos.le) hf
  have hr := h.one_sub_mul_pos
  have hx1 : x 1 * (1 - M.p * M.q) = M.zM x - M.p * KN := by
    rw [← hzN]; unfold zM zN; ring
  have hzM : M.zM x = KM := by
    by_cases hC : C₀ ≤ M.zM x
    · have hf : M.fM (M.zM x) = M.fM KM := by
        have e : M.sM * M.fM (M.zM x) = M.sM * M.fM KM := by rw [hM1, h.sM_mul_fM_KM]
        exact mul_left_cancel₀ hsM.ne' e
      exact h.fM_strictAntiOn.injOn (mem_Ici.2 hC) (mem_Ici.2 h.C₀_lt_KM.le) hf
    · have : x 1 * (1 - M.p * M.q) < 0 := by
        rw [hx1]; linarith [h.C₀_lt_p_mul_KN, not_le.1 hC]
      nlinarith [hx' 1]
  have hx1' : x 1 = M.essState KM KN 1 := by
    rw [essState_one, eq_div_iff hr.ne', hx1, hzM]
  have hx2' : x 2 = M.essState KM KN 2 := by
    have e : x 2 = KN - M.q * x 1 := by rw [← hzN]; unfold zN; ring
    have hc : M.q * ((KM - M.p * KN) / (1 - M.p * M.q)) * (1 - M.p * M.q) =
        M.q * (KM - M.p * KN) := by rw [mul_assoc, div_mul_cancel₀ _ hr.ne']
    rw [e, hx1', essState_one, essState_two, eq_div_iff hr.ne']
    linear_combination (-1 : ℝ) * hc
  have hx0' : x 0 = M.essState KM KN 0 := by
    have e : x 0 = x 1 / M.sM + x 2 / M.sN := by
      rw [h1, h2]; exact (stage_algebra hsM.ne' hsN.ne').symm
    rw [e, hx1', hx2', essState_zero, essState_one, essState_two]
  have hxe : x = M.essState KM KN := by
    ext i; fin_cases i
    · exact hx0'
    · exact hx1'
    · exact hx2'
  refine ⟨?_, hxe⟩
  obtain ⟨e1, -⟩ := essState_coords h hq hp
  have hpos := essState_pos h hq hp 0
  rw [← hx1', h1, hx0'] at e1
  have hne : M.sM * M.essState KM KN 0 ≠ 0 := (mul_pos hsM hpos).ne'
  have : (φ - M.essFraction KM KN) * (M.sM * M.essState KM KN 0) = 0 := by
    linear_combination e1
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · exact absurd h0 hne

end Assumptions

namespace Assumptions

variable (h : M.Assumptions C₀ A KN KM)
include h

/-- A positive fixed point whose egg density lies below `C₀ / d₁` is unstable when `Q_φ = 1` has
no other root there. -/
private theorem not_isLyapunovStable_of_lt {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    (hH3 : ∀ x ∈ Ioo 0 (C₀ / M.d₁ φ), ∀ y ∈ Ioo 0 (C₀ / M.d₁ φ),
      M.Q φ x = 1 → M.Q φ y = 1 → x = y)
    {c : ℝ} (hc : c ∈ Ioo 0 (C₀ / M.d₁ φ)) (hQ : M.Q φ c = 1) :
    ¬ IsLyapunovStableOn (M.ecoMap φ) (Ici 0) (diag M φ c) := by
  have hφ' : φ ∈ Icc (0 : ℝ) 1 := ⟨hφ.1.le, hφ.2.le⟩
  have hφ'' : φ ∈ Ioc (0 : ℝ) 1 := ⟨hφ.1, hφ.2.le⟩
  set r := C₀ / M.d₁ φ with hr
  have hgt : ∀ v ∈ Ioo c r, 1 < M.Q φ v := by
    intro v hv
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hlt | heq
    · have hcont : ContinuousOn (M.Q φ) (Icc v r) := (h.continuousOn_Q hφ').mono
        fun x hx => mem_Ici.2 (hc.1.le.trans (hv.1.le.trans hx.1))
      obtain ⟨w, hw, hwQ⟩ := intermediate_value_Ioo hv.2.le hcont ⟨hlt, h.one_lt_Q_div hφ''⟩
      have := hH3 w ⟨hc.1.trans (hv.1.trans hw.1), hw.2⟩ c hc hwQ hQ
      linarith [hw.1, hv.1]
    · have := hH3 v ⟨hc.1.trans hv.1, hv.2⟩ c hc heq hQ
      linarith [hv.1]
  set ε := (r - c) / 2 with hε
  have hεpos : 0 < ε := by linarith [hc.2]
  have hstep : ∀ v, c < v → v < c + ε → v < hmap M φ v := fun v hv1 hv2 => by
    have hQv := hgt v ⟨hv1, by linarith⟩
    have hv0 : 0 < v := hc.1.trans hv1
    rw [hmap]; nlinarith
  set K := 1 + |φ * M.sM| + |(1 - φ) * M.sN| with hK
  have hKpos : 0 < K := by
    have := abs_nonneg (φ * M.sM); have := abs_nonneg ((1 - φ) * M.sN); linarith
  refine not_isLyapunovStableOn_of_escape hεpos fun δ hδ => ?_
  set t := min ε (δ / (2 * K)) with ht
  have htpos : 0 < t := lt_min hεpos (by positivity)
  set u := c + t / 2 with hu
  have hcu : c < u := by linarith
  have huε : u < c + ε := by linarith [min_le_left ε (δ / (2 * K))]
  have hu0 : 0 < u := hc.1.trans hcu
  have hescape : ∃ k : ℕ, c + ε ≤ (hmap M φ)^[k] u := by
    by_contra hno
    push Not at hno
    have hlow : ∀ k : ℕ, c < (hmap M φ)^[k] u := by
      intro k
      induction k with
      | zero => simpa using hcu
      | succ k ih =>
        rw [iterate_succ_apply']
        exact ih.trans (hstep _ ih (hno k))
    have hinc : ∀ k : ℕ, (hmap M φ)^[k] u < (hmap M φ)^[k + 1] u := fun k => by
      rw [iterate_succ_apply']; exact hstep _ (hlow k) (hno k)
    have hmono : StrictMono fun k : ℕ => (hmap M φ)^[k] u := strictMono_nat_of_lt_succ hinc
    have hbdd : BddAbove (range fun k : ℕ => (hmap M φ)^[k] u) :=
      ⟨c + ε, by rintro _ ⟨k, rfl⟩; exact (hno k).le⟩
    have hlim := tendsto_atTop_ciSup hmono.monotone hbdd
    set L := ⨆ k : ℕ, (hmap M φ)^[k] u with hL
    have huL : u ≤ L := by simpa using le_ciSup hbdd 0
    have hLε : L ≤ c + ε := ciSup_le fun k => (hno k).le
    have hL0 : 0 < L := hu0.trans_le huL
    have hfix : hmap M φ L = L := isFixedPt_of_tendsto_iterate hlim
      ((h.continuousOn_hmap hφ').continuousAt (Ici_mem_nhds hL0))
    have hQL : M.Q φ L = 1 := by
      rw [hmap] at hfix
      have : L * (M.Q φ L - 1) = 0 := by linear_combination hfix
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hL0.ne'
      · linarith
    have := hH3 L ⟨hL0, by linarith⟩ c hc hQL hQ
    linarith
  obtain ⟨k, hk⟩ := hescape
  refine ⟨diag M φ u, h.diag_mem hφ' hu0.le, ?_, 2 * k, ?_⟩
  · have hd := dist_diag_le (M := M) φ u c
    rw [abs_of_pos (by linarith : 0 < u - c)] at hd
    have ht2 : t ≤ δ / (2 * K) := min_le_right _ _
    have : K * (u - c) ≤ δ / 4 := by
      calc K * (u - c) = K * t / 2 := by rw [hu]; ring
        _ ≤ K * (δ / (2 * K)) / 2 := by gcongr
        _ = δ / 4 := by field_simp; ring
    linarith
  · have h0 := dist_le_pi_dist ((M.ecoMap φ)^[2 * k] (diag M φ u)) (diag M φ c) 0
    rw [(iterate_ecoMap_even_odd φ (diag M φ u) k).1, diag_apply_zero, diag_apply_zero,
      Real.dist_eq, abs_of_nonneg (by linarith)] at h0
    linarith

variable (hq : M.q * KM < KN) (hp : M.p * KN < KM)
include hq hp

private theorem eq_essState_of_isLyapunovStable
    (hH3 : ∀ x ∈ Ioo 0 (C₀ / M.d₁ (M.essFraction KM KN)),
      ∀ y ∈ Ioo 0 (C₀ / M.d₁ (M.essFraction KM KN)),
      M.Q (M.essFraction KM KN) x = 1 → M.Q (M.essFraction KM KN) y = 1 → x = y)
    {y : Fin 3 → ℝ} (hy : ∀ i, 0 < y i)
    (hst : IsLyapunovStableOn (M.ecoMap (M.essFraction KM KN)) (Ici 0) y) :
    y = M.essState KM KN := by
  have hφ := essFraction_mem h hq hp
  have hφ'' : M.essFraction KM KN ∈ Ioc (0 : ℝ) 1 := ⟨hφ.1, hφ.2.le⟩
  have hd₁ := h.d₁_pos ⟨hφ.1.le, hφ.2.le⟩
  have hyS : y ∈ Ici (0 : Fin 3 → ℝ) := mem_Ici.2 fun i => (hy i).le
  have hfix := hst.isFixedPt hyS
  obtain ⟨-, -, hdiag⟩ := fixed_coords hfix
  have hQy : M.Q (M.essFraction KM KN) (y 0) = 1 := by
    have e : M.ecoMap (M.essFraction KM KN) (diag M (M.essFraction KM KN) (y 0)) 0 = y 0 := by
      rw [← hdiag]; exact congr_fun hfix.eq 0
    rw [ecoMap_diag_zero, hmap] at e
    have : y 0 * (M.Q (M.essFraction KM KN) (y 0) - 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (hy 0).ne'
    · linarith
  have hx₀ : C₀ / M.d₁ (M.essFraction KM KN) ≤ M.essState KM KN 0 := by
    rw [div_le_iff₀ hd₁, mul_comm, d₁_mul_essState h hq hp]; exact h.C₀_lt_KM.le
  by_cases hle : C₀ / M.d₁ (M.essFraction KM KN) ≤ y 0
  · have he : y 0 = M.essState KM KN 0 :=
      (h.Q_strictAntiOn hφ'').injOn (mem_Ici.2 hle) (mem_Ici.2 hx₀)
        (hQy.trans (Q_essState h hq hp).symm)
    rw [hdiag, he, ← essState_eq_diag h hq hp]
  · exfalso
    refine h.not_isLyapunovStable_of_lt hφ hH3 ⟨hy 0, not_le.1 hle⟩ hQy ?_
    rwa [← hdiag]

private theorem eq_of_isEvolutionarilyStable {φ : ℝ} (hess : M.IsEvolutionarilyStable φ) :
    φ = M.essFraction KM KN := by
  obtain ⟨x, ⟨hφ, hx, hx0, hlas⟩, σ₀, hσ₀, hall⟩ := hess
  have hfix := hlas.1.isFixedPt hx
  have hd := hall (σ₀ / 2) (by positivity) (by linarith)
  have hfixD := hd.1.isFixedPt (mk_mem_prod hx hφ)
  have e := congr_arg Prod.snd hfixD.eq
  simp only [darwinianMap] at e
  rw [netReproductiveNumber_eq_one hfix hx0, deriv_netReproductiveNumber] at e
  have hpay : M.sM * M.fM (M.zM x) = M.sN * M.fN (M.zN x) := by
    have h0 : σ₀ / 2 / (2 * 1) * (M.sM * M.fM (M.zM x) - M.sN * M.fN (M.zN x)) = 0 := by
      linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith
  exact (eq_of_payoff_eq h hq hp hx hx0 hfix hpay).1

private theorem isIdealFree_iff {φ : ℝ} : M.IsIdealFree φ ↔ φ = M.essFraction KM KN := by
  constructor
  · rintro ⟨x, ⟨-, hx, hx0, hlas⟩, hpay, -⟩
    exact (eq_of_payoff_eq h hq hp hx hx0 (hlas.1.isFixedPt hx) hpay).1
  · rintro rfl
    have hpos := essState_pos h hq hp
    have hS : M.essState KM KN ∈ Ici (0 : Fin 3 → ℝ) := mem_Ici.2 fun i => (hpos i).le
    have hne : M.essState KM KN ≠ 0 := fun h0 => (hpos 0).ne' (by rw [h0, Pi.zero_apply])
    have hmem := essFraction_mem h hq hp
    refine ⟨M.essState KM KN, ⟨⟨hmem.1.le, hmem.2.le⟩, hS, hne, isLAS_essState h hq hp⟩,
      ?_, ?_⟩
    · rw [zM_essState h, zN_essState h, h.sM_mul_fM_KM, h.sN_mul_fN_KN]
    · rintro φ' x' ⟨-, hx', hx0', hlas'⟩ hpay'
      rw [zM_essState h, h.sM_mul_fM_KM]
      have hR := netReproductiveNumber_eq_one (hlas'.1.isFixedPt hx') hx0'
      unfold netReproductiveNumber at hR
      have : φ' * (M.sM * M.fM (M.zM x')) + (1 - φ') * (M.sN * M.fN (M.zN x')) = 1 := by
        linarith
      rw [← hpay'] at this
      linarith

end Assumptions

/-! ### The main theorem -/

/-- **Extinction threshold and eco-evolutionary equilibrium of partial migration.** Let `f_M`,
`f_N`, `s_M`, `s_N`, `p`, `q`, with a mode `C₀` and an Allee threshold `A`, satisfy (H1)–(H3) as in
`Assumptions`, and let the resident and migrant carrying capacities `x̃_N` (`KN`) and
`x̂_M > C₀` (`KM`) exist, `s_N f_N(x̃_N) = 1` and `s_M f_M(x̂_M) = 1`, as `Assumptions` also
requires. Write `F_φ` for the ecological map `ecoMap φ`, with stability relative to the
nonnegative orthant, and `φ₁ = (1 - s_N f_N(0)) / (s_M f_M(0) - s_N f_N(0))`. Then:

1. `0 < φ₁ < 1`; the extinction state `0` is unstable (not Lyapunov stable) for `F_φ` when
   `0 ≤ φ < φ₁`; and when `φ₁ < φ ≤ 1` it is locally asymptotically stable for `F_φ`, and so is
   some nonzero fixed point of `F_φ` in the nonnegative orthant.
2. Suppose `q x̂_M < x̃_N` and `p x̃_N < x̂_M`. Let `φ* = ρ / (ρ + s_M / s_N)` with
   `ρ = (x̂_M - p x̃_N)/(x̃_N - q x̂_M)` (`essFraction`) and
   `x*(φ*) = (x_M*/s_M + x_N*/s_N, x_M*, x_N*)` with `x_M* = (x̂_M - p x̃_N)/(1 - p q)` and
   `x_N* = (x̃_N - q x̂_M)/(1 - p q)` (`essState`). Then `0 < φ* < 1`, every coordinate of
   `x*(φ*)` is positive, `(x*(φ*), φ*)` is a fixed point of the eco-evolutionary map
   `darwinianMap σ²` for every `σ²`, and `x*(φ*)` is locally asymptotically stable for `F_{φ*}`;
   if moreover `Q_{φ*}(x) = 1` has at most one root in `(0, C₀ / d₁(φ*))`, where
   `Q_φ(x) = φ s_M f_M(d₁ x) + (1 - φ) s_N f_N(d₂ x)`, `d₁(φ) = φ s_M + p (1 - φ) s_N` and
   `d₂(φ) = q φ s_M + (1 - φ) s_N`, then `x*(φ*)` is the only state with positive coordinates
   that is Lyapunov stable for `F_{φ*}`. Every evolutionarily stable fraction
   (`IsEvolutionarilyStable`) equals `φ*`, and a fraction is ideal free (`IsIdealFree`) if and
   only if it equals `φ*`.

Trivedi, Singh and Mohapatra's version: (H1)–(H2) as they state them (see `Assumptions`), and
(H3) for every `φ ∈ (0, 1)`, together with `q s_M < s_N` and `p s_N < s_M`; they take the carrying
capacities from their Remarks 2.1 and 2.3, which assert that they exist under (H1)–(H2), and read
stability off the eigenvalues `0, ±√(1 + x₁ Q_φ'(x₁))` of the Jacobian. Here the carrying
capacities' existence is a hypothesis, correcting those remarks (see `Assumptions`).

Source: Y. Trivedi, R. Singh and A. Mohapatra, J. Difference Equ. Appl. 30 (2024) 1172–1193,
numbering of arXiv:2203.00321v1 (the version read): Lemma 2.4 and Theorem 2.10(1) (the threshold),
Lemma 2.5 and Theorem 2.10(2)–(3) (the stable nonzero fixed points and the unique stable positive
one), Theorem 3.3 (the equilibrium, its formula and the uniqueness of the evolutionarily stable
strategy) and Theorem 4.2 (the ideal free distribution). -/
theorem extinction_threshold_and_evolutionarily_stable_fraction {C₀ A KN KM : ℝ}
    (h : M.Assumptions C₀ A KN KM) :
    (M.extinctionThreshold ∈ Ioo (0 : ℝ) 1 ∧
      (∀ φ ∈ Ico 0 M.extinctionThreshold, ¬ IsLyapunovStableOn (M.ecoMap φ) (Ici 0) 0) ∧
      ∀ φ ∈ Ioc M.extinctionThreshold 1,
        IsLocallyAsymptoticallyStableOn (M.ecoMap φ) (Ici 0) 0 ∧
        ∃ x ∈ Ici (0 : Fin 3 → ℝ), x ≠ 0 ∧ IsFixedPt (M.ecoMap φ) x ∧
          IsLocallyAsymptoticallyStableOn (M.ecoMap φ) (Ici 0) x) ∧
    (M.q * KM < KN → M.p * KN < KM →
      M.essFraction KM KN ∈ Ioo (0 : ℝ) 1 ∧ (∀ i, 0 < M.essState KM KN i) ∧
      (∀ σsq, IsFixedPt (M.darwinianMap σsq) (M.essState KM KN, M.essFraction KM KN)) ∧
      IsLocallyAsymptoticallyStableOn (M.ecoMap (M.essFraction KM KN)) (Ici 0)
        (M.essState KM KN) ∧
      ((∀ x ∈ Ioo 0 (C₀ / M.d₁ (M.essFraction KM KN)),
        ∀ y ∈ Ioo 0 (C₀ / M.d₁ (M.essFraction KM KN)),
        M.Q (M.essFraction KM KN) x = 1 → M.Q (M.essFraction KM KN) y = 1 → x = y) →
        ∀ y : Fin 3 → ℝ, (∀ i, 0 < y i) →
          IsLyapunovStableOn (M.ecoMap (M.essFraction KM KN)) (Ici 0) y →
            y = M.essState KM KN) ∧
      (∀ φ, M.IsEvolutionarilyStable φ → φ = M.essFraction KM KN) ∧
      ∀ φ, M.IsIdealFree φ ↔ φ = M.essFraction KM KN) := by
  refine ⟨⟨h.extinctionThreshold_mem, fun φ hφ => h.not_isLyapunovStable_zero hφ,
    fun φ hφ => ⟨h.isLAS_zero hφ, ?_⟩⟩, fun hq hp => ⟨h.essFraction_mem hq hp,
    h.essState_pos hq hp, h.isFixedPt_darwinianMap_essState hq hp, h.isLAS_essState hq hp,
    fun hH3 y hy hst => h.eq_essState_of_isLyapunovStable hq hp hH3 hy hst,
    fun φ hess => h.eq_of_isEvolutionarilyStable hq hp hess, fun φ => h.isIdealFree_iff hq hp⟩⟩
  exact h.exists_stable_nonzero ⟨h.extinctionThreshold_mem.1.trans hφ.1, hφ.2⟩

end Model

end Domains.Biology.Ecology.PartialMigrationAllee
