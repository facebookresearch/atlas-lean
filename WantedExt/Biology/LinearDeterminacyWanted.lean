/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Linear determinacy of spreading speeds in cooperative reaction–diffusion systems
-/

@[expose] public section

namespace WantedExt.Biology.LinearDeterminacyWanted

open Filter Topology Matrix
open scoped ContDiff

/-- Strong positivity means positivity in every species, rather than strictness of the
partial order on vectors. -/
def StronglyPositive (n : ℕ) (v : Fin (n + 1) → ℝ) : Prop :=
  ∀ i, 0 < v i

/-- The mode matrix for positive diagonal diffusion coefficients `d`. -/
noncomputable def modeMatrix (n : ℕ) (J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (d : Fin (n + 1) → ℝ) (μ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  J + μ ^ 2 • diagonal d

/-- A nonempty ordered partition gives a Frobenius form. A diagonal shift makes each
irreducible Metzler block nonnegative. Its positive block eigenvectors identify `γ` as the
principal eigenvalue of that block, for every nonnegative mode parameter. -/
def IsFrobeniusData (n k : ℕ) (J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (d : Fin (n + 1) → ℝ) (block : Fin (n + 1) → Fin (k + 1))
    (γ : Fin (k + 1) → ℝ → ℝ) : Prop :=
  Function.Surjective block ∧
  (∀ i j, block i < block j → J i j = 0) ∧
  (∀ b, ∃ shift : ℝ,
    Matrix.IsIrreducible (J.submatrix (fun i : {i // block i = b} => i.val)
      (fun i : {i // block i = b} => i.val) + shift • 1)) ∧
  ∀ μ, 0 ≤ μ → ∀ b, ∃ w : {i // block i = b} → ℝ,
    (∀ i, 0 < w i) ∧
    (modeMatrix n J d μ).submatrix (fun i : {i // block i = b} => i.val)
      (fun i : {i // block i = b} => i.val) *ᵥ w = γ b μ • w

/-- The variational speed of a block. Extended reals retain the value `−∞` for a stable
block whose quotient is unbounded below as the mode parameter tends to zero. -/
noncomputable def linearSpeed (k : ℕ) (γ : Fin (k + 1) → ℝ → ℝ)
    (b : Fin (k + 1)) : EReal :=
  sInf {c : EReal | ∃ μ : ℝ, 0 < μ ∧ c = ((γ b μ / μ : ℝ) : EReal)}

/-- The maximum of the finitely many, nonempty collection of linear block speeds. -/
noncomputable def fastestLinearSpeed (k : ℕ) (γ : Fin (k + 1) → ℝ → ℝ) : EReal :=
  sSup (Set.range (linearSpeed k γ))

/-- Bounded classical solutions on nonnegative time, continuous up to time zero and
with values in the invariant order interval. Spatial derivatives and the time derivative
are required at positive times. -/
def IsSolution (n : ℕ) (f : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (d β : Fin (n + 1) → ℝ) (p : ℝ → ℝ → Fin (n + 1) → ℝ) : Prop :=
  ContinuousOn (fun tx : ℝ × ℝ => p tx.1 tx.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ t, 0 ≤ t → ∀ x, p t x ∈ Set.Icc 0 β) ∧
  ∃ px pxx : ℝ → ℝ → Fin (n + 1) → ℝ,
    ContinuousOn (fun tx : ℝ × ℝ => px tx.1 tx.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
    ContinuousOn (fun tx : ℝ × ℝ => pxx tx.1 tx.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
    ∀ t, 0 < t → ∀ x,
      HasDerivAt (p t) (px t x) x ∧
      HasDerivAt (px t) (pxx t x) x ∧
      HasDerivAt (fun s => p s x) (f (p t x) + d * pxx t x) t

/-- Compactly supported initial data in the order interval, bounded below by the
positive seed `η` on some interval of length `L`. -/
def IsAdmissibleInitialData (n : ℕ) (β η : Fin (n + 1) → ℝ) (L : ℝ)
    (p₀ : ℝ → Fin (n + 1) → ℝ) : Prop :=
  HasCompactSupport p₀ ∧
  (∀ x, p₀ x ∈ Set.Icc 0 β) ∧
  ∃ a : ℝ, ∀ x ∈ Set.Icc a (a + L), η ≤ p₀ x

/-- The slowest speed: every species approaches its upper equilibrium inside the slower
cone, and some species decays outside the faster cone. Suprema are componentwise real
suprema; bounded nonnegative profiles have supremum zero on an empty cone. -/
def IsSlowestSpreadingSpeed (n : ℕ) (β : Fin (n + 1) → ℝ)
    (p : ℝ → ℝ → Fin (n + 1) → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∀ i, Tendsto (fun t : ℝ =>
      sSup {y : ℝ | ∃ x : ℝ, |x| ≤ (c - ε) * t ∧ y = β i - p t x i})
      atTop (𝓝 0)) ∧
    ∃ i, Tendsto (fun t : ℝ =>
      sSup {y : ℝ | ∃ x : ℝ, (c + ε) * t ≤ |x| ∧ y = p t x i})
      atTop (𝓝 0)

/-- The fastest speed: every species decays outside the faster cone, and some species
has positive limsup of its interior infimum. Extended-real infima give an empty interior
cone the value `+∞`, so the clause is vacuous when `ε` exceeds the speed. -/
def IsFastestSpreadingSpeed (n : ℕ) (p : ℝ → ℝ → Fin (n + 1) → ℝ)
    (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∀ i, Tendsto (fun t : ℝ =>
      sSup {y : ℝ | ∃ x : ℝ, (c + ε) * t ≤ |x| ∧ y = p t x i})
      atTop (𝓝 0)) ∧
    ∃ i, 0 < Filter.limsup (fun t : ℝ =>
      sInf {y : EReal | ∃ x : ℝ, |x| ≤ (c - ε) * t ∧ y = (p t x i : EReal)}) atTop

/-- **Linear determinacy for cooperative reaction–diffusion systems.** For smooth
cooperative kinetics with equilibria `0` and `β ≫ 0` and no intermediate strongly positive
equilibrium, positive diagonal diffusion, and Frobenius spectral data, assume (I): the first
principal eigenvalue at zero is positive and its first-block full-system eigenvector is
strongly positive. There exist slowest and fastest spreading speeds, ordered and bounded
below by the first linear speed and the maximum linear speed, respectively. They characterize
all admissible bounded classical solutions. If (II) the first variational infimum is attained
at a positive mode parameter and its eigenvalue strictly dominates the other blocks there,
and (III) the reaction lies below its linearization along the corresponding positive
eigenvector ray, both spreading speeds equal the maximum linear speed and the first
variational infimum.

Smoothness means `C∞`, encoded by `ContDiff ℝ ∞ f` with the `ContDiff` scope.
The finite nonempty species and block sets are indexed by `Fin (n + 1)` and `Fin (k + 1)`.
The first block is indexed by `0`. Block eigenvectors are supplied in `IsFrobeniusData`;
`ζ₀` and the refinement's `ζ` are eigenvectors of the full mode matrix. The strict separation
`γ b 0 < γ 0 0` for later blocks in (I) excludes independent tied blocks and identifies `ζ₀`
with the source's first-block eigenvector up to positive scaling. In this setting, (II)
implies strong positivity of the corresponding full-system eigenvector used in the refinement.
Vector limits are componentwise. The source's bounded classical solution setting includes
continuity at time zero and the invariant interval. “Sufficiently long” is quantified by a
length depending on the positive lower seed `η`, before quantifying over the translated
initial interval and solutions. Extended reals preserve possibly infinite block infima and
the empty-interior infimum convention in the source's speed characterization.

Sources: H. F. Weinberger, M. A. Lewis and B. Li, "Analysis of linear determinacy for spread
in cooperative models", Journal of Mathematical Biology 45 (2002), 183–218,
https://doi.org/10.1007/s002850200145; V. Hrynkiv and S. Koshkin, "Invasion waves in the
presence of a mutualist", Theorem 1 and equations (5)–(6) of the arXiv version,
https://doi.org/10.48550/arXiv.1705.05474, published in Mathematical Methods in the Applied
Sciences 37 (2014), 2185–2197, https://doi.org/10.1002/mma.2964. -/
public theorem_wanted linear_determinacy (n k : ℕ)
    (f : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (β d : Fin (n + 1) → ℝ) (J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (block : Fin (n + 1) → Fin (k + 1)) (γ : Fin (k + 1) → ℝ → ℝ)
    (ζ₀ : Fin (n + 1) → ℝ)
    (hsmooth : ContDiff ℝ ∞ f) (hzero : f 0 = 0) (hbeta : f β = 0)
    (hpositive : StronglyPositive n β)
    (hequilibria : ∀ ν : Fin (n + 1) → ℝ,
      StronglyPositive n ν → ν ≤ β → ν ≠ β → f ν ≠ 0)
    (hcooperative : ∀ u ∈ Set.Icc (0 : Fin (n + 1) → ℝ) β,
      ∀ i j, i ≠ j → 0 ≤ fderiv ℝ f u (Pi.single j 1) i)
    (hdiffusion : ∀ i, 0 < d i)
    (hjacobian : ∀ i j, J i j = fderiv ℝ f 0 (Pi.single j 1) i)
    (hfrobenius : IsFrobeniusData n k J d block γ)
    (hI : 0 < γ 0 0 ∧ StronglyPositive n ζ₀ ∧ J *ᵥ ζ₀ = γ 0 0 • ζ₀ ∧
      ∀ b : Fin (k + 1), 0 < b → γ b 0 < γ 0 0) :
    ∃ cSlow cFast : ℝ,
      cSlow ≤ cFast ∧
      linearSpeed k γ 0 ≤ (cSlow : EReal) ∧
      fastestLinearSpeed k γ ≤ (cFast : EReal) ∧
      (∀ η : Fin (n + 1) → ℝ, StronglyPositive n η → η ≤ β →
        ∃ L : ℝ, 0 < L ∧ ∀ p : ℝ → ℝ → Fin (n + 1) → ℝ,
          IsSolution n f d β p → IsAdmissibleInitialData n β η L (p 0) →
          IsSlowestSpreadingSpeed n β p cSlow ∧ IsFastestSpreadingSpeed n p cFast) ∧
      (∀ (μ : ℝ) (ζ : Fin (n + 1) → ℝ),
        0 < μ → linearSpeed k γ 0 = ((γ 0 μ / μ : ℝ) : EReal) →
        StronglyPositive n ζ → modeMatrix n J d μ *ᵥ ζ = γ 0 μ • ζ →
        (∀ b : Fin (k + 1), 0 < b → γ b μ < γ 0 μ) →
        (∀ ρ : ℝ, 0 < ρ → f (ρ • ζ) ≤ ρ • (J *ᵥ ζ)) →
        cFast = cSlow ∧ (cSlow : EReal) = fastestLinearSpeed k γ ∧
        fastestLinearSpeed k γ = linearSpeed k γ 0 ∧
        linearSpeed k γ 0 = ((γ 0 μ / μ : ℝ) : EReal))

end WantedExt.Biology.LinearDeterminacyWanted
