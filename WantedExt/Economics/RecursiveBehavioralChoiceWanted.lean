/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Recursive, behavioral and random choice

Koopmans's stationary recursive utility, Kreps–Porteus temporal lotteries, Epstein–Zin
recursive preferences, Rabin's calibration theorem, and the Block–Marschak–Falmagne random
utility theorem.

## References

* T. C. Koopmans (1960), https://doi.org/10.2307/1907722
* D. M. Kreps, E. L. Porteus (1978), https://doi.org/10.2307/1913656
* L. G. Epstein, S. E. Zin (1989), https://doi.org/10.2307/1913778
* M. Rabin (2000), https://doi.org/10.1111/1468-0262.00158
* J.-C. Falmagne (1978), https://doi.org/10.1016/0022-2496(78)90048-2
  (with H. D. Block, J. Marschak, 1960)
-/

@[expose] public section

namespace WantedExt.Economics.RecursiveBehavioralChoiceWanted

open MeasureTheory

universe u

/-! ### Koopmans -/

/-- Programs with values in `X`: sequences `x 0, x 1, ...` (period `t + 1` is index `t`).
See https://doi.org/10.2307/1907722. -/
def Programs {m : ℕ} (X : Set (Fin m → ℝ)) : Set (ℕ → Fin m → ℝ) :=
  {x | ∀ t, x t ∈ X}

/-- The program `(a, y)`: `a` first, then `y`. See https://doi.org/10.2307/1907722. -/
def consProgram {E : Type*} (a : E) (y : ℕ → E) : ℕ → E
  | 0 => a
  | t + 1 => y t

/-- The shift `σ x = (x 2, x 3, ...)`. See https://doi.org/10.2307/1907722. -/
def shiftProgram {E : Type*} (x : ℕ → E) : ℕ → E :=
  fun t => x (t + 1)

/-- Koopmans's postulates K1–K5; K1 is continuity for `d x y = sup_t ‖x t - y t‖`.
See https://doi.org/10.2307/1907722. -/
structure KoopmansPostulates {m : ℕ} (X : Set (Fin m → ℝ)) (U : (ℕ → Fin m → ℝ) → ℝ) :
    Prop where
  /-- K1: continuity for the uniform metric. -/
  k1 : ∀ x ∈ Programs X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Programs X,
    (∀ t, dist (x t) (y t) ≤ δ) → |U y - U x| < ε
  /-- K2: sensitivity. -/
  k2 : ∃ a ∈ X, ∃ a' ∈ X, ∃ y ∈ Programs X, U (consProgram a y) ≠ U (consProgram a' y)
  /-- K3: limited noncomplementarity. -/
  k3 : ∀ a ∈ X, ∀ a' ∈ X, ∀ y ∈ Programs X, ∀ y' ∈ Programs X,
    (U (consProgram a' y) ≤ U (consProgram a y) ↔
      U (consProgram a' y') ≤ U (consProgram a y')) ∧
    (U (consProgram a y') ≤ U (consProgram a y) ↔
      U (consProgram a' y') ≤ U (consProgram a' y))
  /-- K4: stationarity. -/
  k4 : ∃ a ∈ X, ∀ y ∈ Programs X, ∀ y' ∈ Programs X,
    (U (consProgram a y') ≤ U (consProgram a y) ↔ U y' ≤ U y)
  /-- K5: extreme programs. -/
  k5 : ∃ xl ∈ Programs X, ∃ xu ∈ Programs X, ∀ x ∈ Programs X, U xl ≤ U x ∧ U x ≤ U xu

/-- **Koopmans's stationary recursive utility theorem** (1960). Under K1–K5 on a nonempty
compact convex `X ⊆ ℝ^m` there are a continuous nonconstant `u` and a continuous `V`,
strictly increasing in each argument on `u(X) × U(X^ℕ)`, with `U x = V (u x₁) (U (σ x))`.
See https://doi.org/10.2307/1907722. -/
theorem_wanted koopmans_stationary_recursive_utility (m : ℕ) (X : Set (Fin m → ℝ))
    (U : (ℕ → Fin m → ℝ) → ℝ) :
    X.Nonempty → IsCompact X → Convex ℝ X → KoopmansPostulates X U →
    ∃ u : (Fin m → ℝ) → ℝ, ContinuousOn u X ∧ (∃ a ∈ X, ∃ a' ∈ X, u a ≠ u a') ∧
      ∃ V : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry V) ((u '' X) ×ˢ (U '' Programs X)) ∧
        (∀ r ∈ u '' X, StrictMonoOn (V r) (U '' Programs X)) ∧
        (∀ w ∈ U '' Programs X, StrictMonoOn (fun r => V r w) (u '' X)) ∧
        ∀ x ∈ Programs X, U x = V (u (x 0)) (U (shiftProgram x))

/-! ### Kreps–Porteus temporal lotteries -/

/-- Outcome space of temporal lotteries, with periods re-indexed backwards: index `k` is the
period `t = T - k`, and `Z k` is that period's consumption set. `Outcome Z 0 = Z 0` (the last
period) and `Outcome Z (k + 1) = Z (k + 1) × D_k`, where `D_k`, the lotteries from period
`T - k` on, are the functions `Outcome Z k → ℝ` satisfying `IsTL Z k`.
See https://doi.org/10.2307/1913656. -/
def Outcome (Z : ℕ → Type u) : ℕ → Type u
  | 0 => Z 0
  | k + 1 => Z (k + 1) × (Outcome Z k → ℝ)

/-- `p` is a simple lottery. See https://doi.org/10.2307/1913656. -/
def IsSimpleLottery {Y : Type*} (p : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ ∃ t : Finset Y, (∀ y ∉ t, p y = 0) ∧ ∑ y ∈ t, p y = 1

/-- `p ∈ D_k`: a simple lottery whose continuation lotteries are again temporal lotteries.
See https://doi.org/10.2307/1913656. -/
def IsTL (Z : ℕ → Type u) : (k : ℕ) → (Outcome Z k → ℝ) → Prop
  | 0, p => IsSimpleLottery p
  | k + 1, p => IsSimpleLottery p ∧ ∀ zd : Outcome Z (k + 1), p zd ≠ 0 → IsTL Z k zd.2

/-- Mixture `a p + (1 - a) q`. See https://doi.org/10.2307/1913656. -/
def mixLottery {Y : Type*} (a : ℝ) (p q : Y → ℝ) : Y → ℝ :=
  fun y => a * p y + (1 - a) * q y

/-- Expectation `E_p[V]`. See https://doi.org/10.2307/1913656. -/
noncomputable def expectation {Y : Type*} (p V : Y → ℝ) : ℝ :=
  ∑ᶠ y, p y * V y

open Classical in
/-- Degenerate lottery `δ_y`. See https://doi.org/10.2307/1913656. -/
noncomputable def dirac {Y : Type*} (y : Y) : Y → ℝ :=
  fun y' => if y' = y then 1 else 0

/-- Axioms KP1–KP4 on relations `R k` over `D_k`, `k < T`.
See https://doi.org/10.2307/1913656. -/
structure KPAxioms (Z : ℕ → Type u) (T : ℕ)
    (R : (k : ℕ) → (Outcome Z k → ℝ) → (Outcome Z k → ℝ) → Prop) : Prop where
  /-- KP1: weak order. -/
  kp1 : ∀ k < T, (∀ p q, IsTL Z k p → IsTL Z k q → R k p q ∨ R k q p) ∧
    ∀ p q r, IsTL Z k p → IsTL Z k q → IsTL Z k r → R k p q → R k q r → R k p r
  /-- KP2: continuity. -/
  kp2 : ∀ k < T, ∀ p q r, IsTL Z k p → IsTL Z k q → IsTL Z k r →
    (R k p q ∧ ¬ R k q p) → (R k q r ∧ ¬ R k r q) →
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
      (R k (mixLottery a p r) q ∧ ¬ R k q (mixLottery a p r)) ∧
      (R k q (mixLottery b p r) ∧ ¬ R k (mixLottery b p r) q)
  /-- KP3: independence. -/
  kp3 : ∀ k < T, ∀ p q r, IsTL Z k p → IsTL Z k q → IsTL Z k r →
    (R k p q ∧ ¬ R k q p) → ∀ a ∈ Set.Ioc (0 : ℝ) 1,
      R k (mixLottery a p r) (mixLottery a q r) ∧ ¬ R k (mixLottery a q r) (mixLottery a p r)
  /-- KP4: temporal consistency. -/
  kp4 : ∀ k, k + 1 < T → ∀ (z : Z (k + 1)) (d d' : Outcome Z k → ℝ), IsTL Z k d →
    IsTL Z k d' →
    (R (k + 1) (dirac (Y := Outcome Z (k + 1)) (z, d)) (dirac (Y := Outcome Z (k + 1)) (z, d'))
      ↔ R k d d')

/-- `I_k = {E_d[U_k] | d ∈ D_k}`. See https://doi.org/10.2307/1913656. -/
def continuationValues (Z : ℕ → Type u) (U : (k : ℕ) → Outcome Z k → ℝ) (k : ℕ) : Set ℝ :=
  {r | ∃ d : Outcome Z k → ℝ, IsTL Z k d ∧ r = expectation d (U k)}

/-- Recursive expected utility representation `(U, u)`.
See https://doi.org/10.2307/1913656. -/
def IsRecursiveEURep (Z : ℕ → Type u) (T : ℕ)
    (R : (k : ℕ) → (Outcome Z k → ℝ) → (Outcome Z k → ℝ) → Prop)
    (U : (k : ℕ) → Outcome Z k → ℝ) (v : (k : ℕ) → Z (k + 1) → ℝ → ℝ) : Prop :=
  (∀ k < T, ∀ p q, IsTL Z k p → IsTL Z k q →
    (R k p q ↔ expectation q (U k) ≤ expectation p (U k))) ∧
  ∀ k, k + 1 < T → (∀ z, StrictMonoOn (v k z) (continuationValues Z U k)) ∧
    ∀ (z : Z (k + 1)) (d : Outcome Z k → ℝ), IsTL Z k d →
      U (k + 1) (z, d) = v k z (expectation d (U k))

/-- `R (k + 1)` weakly prefers early resolution of uncertainty.
See https://doi.org/10.2307/1913656. -/
def PrefersEarlyResolution (Z : ℕ → Type u)
    (R : (k : ℕ) → (Outcome Z k → ℝ) → (Outcome Z k → ℝ) → Prop) (k : ℕ) : Prop :=
  ∀ (z : Z (k + 1)) (d d' : Outcome Z k → ℝ), IsTL Z k d → IsTL Z k d' →
    ∀ a ∈ Set.Icc (0 : ℝ) 1,
      R (k + 1) (mixLottery a (dirac (Y := Outcome Z (k + 1)) (z, d))
          (dirac (Y := Outcome Z (k + 1)) (z, d')))
        (dirac (Y := Outcome Z (k + 1)) (z, mixLottery a d d'))

/-- **Kreps–Porteus temporal lotteries theorem** (1978). For a horizon `T ≥ 1` and nonempty
consumption sets: (1) a family of relations on temporal lotteries satisfies KP1–KP4 iff it
has a recursive expected utility representation `(U, u)`; (2) given such a representation,
at a non-final period early resolution of uncertainty is weakly preferred iff each
`u_t(z, ·)` is convex on `I_{t+1}`.
See https://doi.org/10.2307/1913656 and https://doi.org/10.2307/1913778. -/
theorem_wanted kreps_porteus_temporal_lotteries (Z : ℕ → Type u) (T : ℕ)
    (R : (k : ℕ) → (Outcome Z k → ℝ) → (Outcome Z k → ℝ) → Prop) :
    (∀ k < T, Nonempty (Z k)) → 1 ≤ T →
    (KPAxioms Z T R ↔ ∃ (U : (k : ℕ) → Outcome Z k → ℝ) (v : (k : ℕ) → Z (k + 1) → ℝ → ℝ),
      IsRecursiveEURep Z T R U v) ∧
    ∀ (U : (k : ℕ) → Outcome Z k → ℝ) (v : (k : ℕ) → Z (k + 1) → ℝ → ℝ),
      IsRecursiveEURep Z T R U v → ∀ k, k + 1 < T →
        (PrefersEarlyResolution Z R k ↔ ∀ z, ConvexOn ℝ (continuationValues Z U k) (v k z))

/-! ### Epstein–Zin recursive preferences -/

/-- Epstein–Zin aggregate `[(1 - β) c^ρ + β (∫ U^α dm)^(ρ/α)]^(1/ρ)`.
See https://doi.org/10.2307/1913778. -/
noncomputable def epsteinZinAggregate {D : Type*} [MeasurableSpace D] (β ρ α c : ℝ)
    (m : Measure D) (U : D → ℝ) : ℝ :=
  ((1 - β) * c ^ ρ + β * (∫ e, U e ^ α ∂m) ^ (ρ / α)) ^ (1 / ρ)

/-- **Epstein–Zin recursive preferences theorem** (1989). Let `D` be a compact metric space
with a homeomorphism `ψ : D ≃ C × 𝓜(D)`, `C = [cl, ch]`, `0 < cl`, where `𝓜(D)` carries the
topology of weak convergence. For `0 < β < 1` and nonzero `ρ, α < 1` there is a unique
continuous positive `U` with `U(c, m) = [(1 - β) c^ρ + β (∫ U^α dm)^(ρ/α)]^(1/ρ)`, and every
such `U` is `C`-valued. The logarithmic limits: as `ρ → 0` the aggregator (for `c > 0` and
positive certainty-equivalent base `I = ∫ U^α dm`) tends to
`exp ((1 - β) log c + (β / α) log I)`, and as `α → 0` the certainty equivalent
`(∫ U^α dm)^(1/α)` of a continuous positive `U` tends to `exp ∫ log U dm`.
See https://doi.org/10.2307/1913778. -/
theorem_wanted epstein_zin_recursive_preferences (D : Type u) [MetricSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] (cl ch β ρ α : ℝ)
    (ψ : D ≃ₜ (Set.Icc cl ch × ProbabilityMeasure D)) :
    0 < cl → cl ≤ ch → 0 < β → β < 1 → ρ ≠ 0 → ρ < 1 → α ≠ 0 → α < 1 →
    (∃! W : D → ℝ, Continuous W ∧ (∀ d, 0 < W d) ∧ ∀ d,
      W d = epsteinZinAggregate β ρ α ((ψ d).1 : ℝ) ((ψ d).2 : Measure D) W) ∧
    (∀ W : D → ℝ, Continuous W → (∀ d, 0 < W d) →
      (∀ d, W d = epsteinZinAggregate β ρ α ((ψ d).1 : ℝ) ((ψ d).2 : Measure D) W) →
      ∀ d, W d ∈ Set.Icc cl ch) ∧
    (∀ c I : ℝ, 0 < c → 0 < I →
      Filter.Tendsto (fun r : ℝ => ((1 - β) * c ^ r + β * I ^ (r / α)) ^ (1 / r))
        (nhdsWithin 0 {0}ᶜ)
        (nhds (Real.exp ((1 - β) * Real.log c + β / α * Real.log I)))) ∧
    ∀ W : D → ℝ, Continuous W → (∀ d, 0 < W d) → ∀ m : ProbabilityMeasure D,
      Filter.Tendsto (fun a : ℝ => (∫ e, W e ^ a ∂(m : Measure D)) ^ (1 / a))
        (nhdsWithin 0 {0}ᶜ) (nhds (Real.exp (∫ e, Real.log (W e) ∂(m : Measure D))))

/-! ### Rabin -/

/-- **Rabin's calibration theorem** (2000, global form). If a strictly increasing concave `u`
rejects the even-odds gamble lose `l`, gain `g` (`0 < l < g`) at every wealth, and
`(g/l)^(k-1) ≥ 1 + l/g`, then lose `k (l + g)`, gain any `G > 0` is rejected at every
wealth. See https://doi.org/10.1111/1468-0262.00158. -/
theorem_wanted rabin_calibration (u : ℝ → ℝ) (l g : ℝ) (k : ℕ) :
    StrictMono u → ConcaveOn ℝ Set.univ u → 0 < l → l < g →
    (∀ w : ℝ, 1 / 2 * u (w - l) + 1 / 2 * u (w + g) < u w) →
    0 < k → 1 + l / g ≤ (g / l) ^ (k - 1) →
    ∀ w G : ℝ, 0 < G → 1 / 2 * u (w - (k : ℝ) * (l + g)) + 1 / 2 * u (w + G) < u w

/-! ### Random utility -/

/-- `p` is a random choice rule: on each nonempty menu, nonnegative and summing to `1`.
See https://doi.org/10.1016/0022-2496(78)90048-2. -/
def IsRandomChoiceRule {X : Type*} (p : X → Finset X → ℝ) : Prop :=
  ∀ A : Finset X, A.Nonempty → (∀ x ∈ A, 0 ≤ p x A) ∧ ∑ x ∈ A, p x A = 1

/-- `p` is a random utility rule: there is a probability distribution `π` on strict linear
orders of `X`, encoded as bijections `r : X ≃ Fin |X|` (lower rank is better), such that
`p x A` is the `π`-probability that `x` is ranked above every other element of `A`.
See https://doi.org/10.1016/0022-2496(78)90048-2. -/
def IsRandomUtilityRule {X : Type*} [Fintype X] (p : X → Finset X → ℝ) : Prop :=
  ∃ π : (X ≃ Fin (Fintype.card X)) → ℝ, (∀ r, 0 ≤ π r) ∧ ∑ᶠ r, π r = 1 ∧
    ∀ A : Finset X, A.Nonempty → ∀ x ∈ A,
      p x A = ∑ᶠ (r : X ≃ Fin (Fintype.card X)) (_ : ∀ y ∈ A, y ≠ x → r x < r y), π r

/-- Block–Marschak polynomial `q(x, A) = ∑_{B ⊇ A} (-1)^|B \ A| p(x, B)`.
See https://doi.org/10.1016/0022-2496(78)90048-2. -/
def blockMarschak {X : Type*} [Fintype X] [DecidableEq X] (p : X → Finset X → ℝ) (x : X)
    (A : Finset X) : ℝ :=
  ∑ B ∈ (Finset.univ : Finset X).powerset.filter (fun B => A ⊆ B),
    (-1 : ℝ) ^ (B \ A).card * p x B

/-- **Block–Marschak–Falmagne theorem.** A random choice rule on a finite nonempty set is a
random utility rule iff all Block–Marschak polynomials are nonnegative.
See https://doi.org/10.1016/0022-2496(78)90048-2. -/
theorem_wanted block_marschak_falmagne_random_utility {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] (p : X → Finset X → ℝ) :
    IsRandomChoiceRule p →
    (IsRandomUtilityRule p ↔ ∀ A : Finset X, A.Nonempty → ∀ x ∈ A, 0 ≤ blockMarschak p x A)

end WantedExt.Economics.RecursiveBehavioralChoiceWanted
