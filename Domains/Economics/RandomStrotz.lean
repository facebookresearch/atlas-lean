/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Defs
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Domains.Economics.Preference.Basic

/-!
# Random Strotz representations and temptation aversion

The setting of Dekel and Lipman's random Strotz model: a finite set `Z` of prizes, the lotteries
over `Z` (main's `StdSimplex ℝ Z`), the menus (compact nonempty sets of lotteries), and a
preference over menus represented by `V(x) = ∫ max_{β ∈ B_w(x)} u(β) μ(dw)`. This module defines
the representation, the decompositions of the measure `μ` into directions and intensities of
temptation in the normalization of the source's proof, conditional dominance, and the comparison
"more temptation averse".

An expected-utility function is used as its vector `w ∈ ℝ^Z` of utilities of the pure prizes, as
the source identifies them with `ℝ^K`, and evaluated on a lottery by main's `expectedUtility`.
`Menu` is a helper with no source of its own; it has the meaning of
`TemptationDrivenPreferences.Menu` of the open pull request #52861, which can replace it once that
pull request has merged.

## Main definitions

* `Menu`, `Menu.singleton`: menus of lotteries, and the menu `{α}` of one lottery.
* `bestSet`, `rsValue`: the best elements `B_w(x)` of a menu and the random Strotz value.
* `IsRandomStrotzRepresentation`: the pair `(u, μ)` represents a preference over menus.
* `normalizedEU`, `temptationDirections`: the sets `𝒲` and `𝒱` of the normalization.
* `IsDecomposition`, `FOSD`, `ConditionallyDominates`: decompositions of `μ`, first-order
  stochastic dominance on `ℝ`, and conditional dominance of one measure by another.
* `MoreTemptationAverse`: the second preference is more temptation averse than the first.

## References

* [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence*, Econometrica
  80(3) (2012), 1271–1302][dekel2012costly]: Sections 2–4, and the normalization of Appendices B
  and C (pp. 1289–1290 and 1295–1296).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open MathlibExt.Economics.PreferenceRelation (StrictPref)
open MathlibExt.Economics.ExpectedUtility (expectedUtility)

namespace Domains.Economics.RandomStrotz

universe u v

variable {Z : Type u} [Fintype Z]

/-- Menu of lotteries: a compact nonempty set of lotteries over `Z`, compact in the topology of the
standard simplex. -/
@[ext, nolint docBlame]
structure Menu (Z : Type u) [Fintype Z] where
  carrier : Set (Convexity.StdSimplex ℝ Z)
  isCompact : IsCompact carrier
  nonempty : carrier.Nonempty

attribute [nolint docBlame] Menu.carrier

/-- The menu `{α}` of one lottery. -/
@[nolint docBlame]
def Menu.singleton (α : Convexity.StdSimplex ℝ Z) : Menu Z :=
  ⟨{α}, isCompact_singleton, Set.singleton_nonempty α⟩

/-- **Trivial expected-utility function.** A scalar times the vector of ones.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Section
2)][dekel2012costly]. -/
def IsTrivialEU (w : Z → ℝ) : Prop :=
  ∃ c : ℝ, ∀ z, w z = c

/-- **Best elements of a menu.** `B_w(x) = {β ∈ x | w(β) ≥ w(α) for all α ∈ x}`.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Section
2)][dekel2012costly]. -/
def bestSet (w : Z → ℝ) (x : Menu Z) : Set (Convexity.StdSimplex ℝ Z) :=
  {β | β ∈ x.carrier ∧ ∀ α ∈ x.carrier, expectedUtility w α ≤ expectedUtility w β}

/-- **Random Strotz value.** `V_RS(x) = ∫ max_{β ∈ B_w(x)} u(β) μ(dw)`. The maximum over the
compact nonempty set `B_w(x)` is written as the supremum of the values `u(β)`. That this
integrand is measurable in `w` is not proved here; the Bochner integral is the integral of the
source when it is.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Section 2,
Definition 1)][dekel2012costly]. -/
def rsValue (u : Z → ℝ) (μ : Measure (Z → ℝ)) (x : Menu Z) : ℝ :=
  ∫ w, sSup (expectedUtility u '' bestSet w x) ∂μ

/-- **Random Strotz representation.** The pair `(u, μ)` of a nontrivial expected-utility function
`u` and a nontrivial probability measure `μ` on `ℝ^Z`, that is, one giving the trivial
expected-utility functions measure zero, such that the random Strotz value represents `R`:
`R x y` holds, that is `x ≿ y`, exactly when `V_RS(x) ≥ V_RS(y)`. That `μ` is a probability
measure is a normalization: the value of a singleton menu `{α}` is `u(α)` times the total mass of
`μ`, so the total mass is finite, and scaling `μ` by a positive constant keeps the representation.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Section 2,
Definition 1)][dekel2012costly]. -/
structure IsRandomStrotzRepresentation (R : Menu Z → Menu Z → Prop) (u : Z → ℝ)
    (μ : ProbabilityMeasure (Z → ℝ)) : Prop where
  /-- `u` is nontrivial. -/
  u_nontrivial : ¬ IsTrivialEU u
  /-- `μ` gives the trivial expected-utility functions measure zero. -/
  mu_nontrivial : (μ : Measure (Z → ℝ)) {w | IsTrivialEU w} = 0
  /-- The random Strotz value represents the preference. -/
  represents : ∀ x y, R x y ↔ rsValue u μ y ≤ rsValue u μ x

/-- **Nontrivial preference.** There are menus `x`, `y` with `x ≻ y`.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Section
2)][dekel2012costly]. -/
def IsNontrivialPref (R : Menu Z → Menu Z → Prop) : Prop :=
  ∃ x y, StrictPref R x y

/-- **Normalized expected-utility functions.** `𝒲 = {w ∈ ℝ^Z | w · 1 = 0, w · w = 1}`: every
nontrivial expected-utility preference is represented by exactly one `w ∈ 𝒲`, and the source takes
its measures over `𝒲`.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Appendix B,
p. 1289)][dekel2012costly]. -/
def normalizedEU (Z : Type u) [Fintype Z] : Set (Z → ℝ) :=
  {w | ∑ z, w z = 0 ∧ ∑ z, w z ^ 2 = 1}

/-- **Directions of temptation.** `𝒱 = {v ∈ 𝒲 | v · u = 0}`, for the normalized `u`.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Appendix B,
p. 1289)][dekel2012costly]. -/
def temptationDirections (u : Z → ℝ) : Set (Z → ℝ) :=
  {v | v ∈ normalizedEU Z ∧ ∑ z, v z * u z = 0}

/-- **Decomposition of a measure.** The probability measure `μV` on the directions `𝒱` of
temptation and the conditional probability measures `κ v` on `[-1, 1]` form a decomposition of the
normalized measure `μ` along `u` if
`μ(E) = ∫_𝒱 κ v {A | v √(1 - A²) + A u ∈ E} μV(dv)` for every Borel set `E`. This is the form
`w = v √(1 - A²) + A u`, `v ∈ 𝒱`, `A ∈ [-1, 1]`, of every `w ∈ 𝒲` (Lemma 2 of the source), in which
the proof of the source builds its decompositions; a larger `A` is a less intense temptation. The
decomposition displayed in the source before Theorem 2 writes `v + A u` for the unnormalized
expected-utility functions, for which the comparison below fails, as a point mass at `w` and one
at `2 w` represent the same preference. The conditional measures form a Markov kernel, which the
source leaves implicit.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Appendix B,
Lemma 2, p. 1289, and Appendix C, pp. 1295–1296)][dekel2012costly]. -/
def IsDecomposition (u : Z → ℝ) (μ : Measure (Z → ℝ)) (μV : Measure (temptationDirections u))
    (κ : Kernel (temptationDirections u) ℝ) : Prop :=
  (∀ v, κ v (Set.Icc (-1) 1)ᶜ = 0) ∧
    ∀ E : Set (Z → ℝ), MeasurableSet E →
      μ E = ∫⁻ v, κ v {A : ℝ | Real.sqrt (1 - A ^ 2) • (v : Z → ℝ) + A • u ∈ E} ∂μV

/-- **First-order stochastic dominance.** The measure `ν₁` on `ℝ` first-order stochastically
dominates `ν₂` if `ν₂ (t, ∞) ≤ ν₁ (t, ∞)` for every `t`, the standard definition for probability
measures.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Section
4)][dekel2012costly]. -/
def FOSD (ν₁ ν₂ : Measure ℝ) : Prop :=
  ∀ t : ℝ, ν₂ (Set.Ioi t) ≤ ν₁ (Set.Ioi t)

/-- **Conditional dominance.** `μ₂` conditionally dominates `μ₁` (along `u`) if they have
decompositions with the same `μV` such that, for `μV`-almost every `v`, the conditional measure of
`μ₁` first-order stochastically dominates that of `μ₂`.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Section 4,
before Theorem 4)][dekel2012costly]. -/
def ConditionallyDominates (u : Z → ℝ) (μ₁ μ₂ : Measure (Z → ℝ)) : Prop :=
  ∃ (μV : Measure (temptationDirections u)) (_ : IsProbabilityMeasure μV)
    (κ₁ κ₂ : Kernel (temptationDirections u) ℝ) (_ : IsMarkovKernel κ₁) (_ : IsMarkovKernel κ₂),
    IsDecomposition u μ₁ μV κ₁ ∧ IsDecomposition u μ₂ μV κ₂ ∧ ∀ᵐ v ∂μV, FOSD (κ₁ v) (κ₂ v)

/-- **More temptation averse.** `R₂` is more temptation averse than `R₁` if the two agree on
singleton menus and, for every menu `x` and lottery `α ∈ x`, `{α} ≻₁ x` implies `{α} ≻₂ x`.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Section
4)][dekel2012costly]. -/
def MoreTemptationAverse (R₁ R₂ : Menu Z → Menu Z → Prop) : Prop :=
  (∀ α β : Convexity.StdSimplex ℝ Z, R₁ (Menu.singleton α) (Menu.singleton β) ↔
      R₂ (Menu.singleton α) (Menu.singleton β)) ∧
    ∀ (x : Menu Z) (α : Convexity.StdSimplex ℝ Z), α ∈ x.carrier →
      StrictPref R₁ (Menu.singleton α) x → StrictPref R₂ (Menu.singleton α) x

end Domains.Economics.RandomStrotz
