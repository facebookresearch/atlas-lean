/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.SupClosed

@[expose] public section

open MeasureTheory Set

namespace WantedExt.Economics.StochasticMonotoneComparativeStaticsProblemWanted

abbrev CoordinateProduct (k : ℕ) (Y : Fin k → Set ℝ) := (i : Fin k) → Y i

def StrongSetOrder (α : Type*) [Lattice α] (A B : Set α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ⊔ b ∈ A ∧ a ⊓ b ∈ B

def StrongSetNondecreasing (α : Type*) [Lattice α] (T : Set ℝ)
    (A : T → Set α) : Prop :=
  ∀ tH tL : T, tL < tH → StrongSetOrder α (A tH) (A tL)

def LogSupermodular (α : Type*) [Lattice α] (h : α → ℝ) : Prop :=
  (∀ y, 0 ≤ h y) ∧
    ∀ y y', h y * h y' ≤ h (y ⊔ y') * h (y ⊓ y')

def DensityLogSupermodularAE (S : Type*) [MeasurableSpace S] [Lattice S]
    (Θ : Set ℝ) (μ : Measure S) (f : S × Θ → ℝ) : Prop :=
  (∀ s θ, 0 ≤ f (s, θ)) ∧
    ∀ θ θ' : Θ, ∀ᵐ p : S × S ∂μ.prod μ,
      f (p.1, θ) * f (p.2, θ') ≤
        f (p.1 ⊔ p.2, θ ⊔ θ') * f (p.1 ⊓ p.2, θ ⊓ θ')

def UtilityLogSupermodularAE (X S : Type*) [Lattice X] [MeasurableSpace S]
    [Lattice S] (μ : Measure S) (u : X × S → ℝ) : Prop :=
  (∀ x s, 0 ≤ u (x, s)) ∧
    ∀ x x' : X, ∀ᵐ p : S × S ∂μ.prod μ,
      u (x, p.1) * u (x', p.2) ≤
        u (x ⊔ x', p.1 ⊔ p.2) * u (x ⊓ x', p.1 ⊓ p.2)

noncomputable def expectedObjective (X S : Type*) [MeasurableSpace S]
    (Θ : Set ℝ) (μ : Measure S) (u : X × S → ℝ) (f : S × Θ → ℝ)
    (x : X) (θ : Θ) : ℝ :=
  ∫ s, u (x, s) * f (s, θ) ∂μ

def argmax (X S : Type*) [MeasurableSpace S] (Θ : Set ℝ) (μ : Measure S)
    (u : X × S → ℝ) (f : S × Θ → ℝ) (θ : Θ) (B : Set X) : Set X :=
  {x ∈ B | IsMaxOn (fun y => expectedObjective X S Θ μ u f y θ) B x}

/-- **Stochastic monotone comparative statics problem.** Let `Θ ⊆ ℝ`,
`X = ∏ i, Xᵢ` and `S = ∏ j, Sⱼ`, with real coordinate subsets represented by
`CoordinateProduct`, with their induced Borel measurable structures. All
orders, joins and meets are coordinatewise. Let
`μ = Measure.pi ν` be a nonnegative sigma-finite product measure on `S`, and
let `u : X × S → ℝ` and `f : S × Θ → ℝ` be bounded measurable functions with
`f(·, θ)` integrable for every `θ`. Set
`U(x, θ) = ∫ s, u(x, s) * f(s, θ) ∂μ` and
`x*(θ, B) = {x ∈ B | ∀ y ∈ B, U(y, θ) ≤ U(x, θ)}`.

Strong set order `A ≽ B` means `a ⊔ b ∈ A` and `a ⊓ b ∈ B` for every
`a ∈ A` and `b ∈ B`; a sublattice is a set closed under both operations.
A set-valued map on a real subset is strong-set nondecreasing when
`tH > tL` implies `A(tH) ≽ A(tL)`. Log-supermodularity of a nonnegative
function means `h(y) * h(y') ≤ h(y ⊔ y') * h(y ⊓ y')`.
For nonnegative `f`, its almost-everywhere version requires, for each `θ, θ'`,
`f(s, θ) * f(s', θ') ≤ f(s ⊔ s', θ ⊔ θ') * f(s ⊓ s', θ ⊓ θ')`
for `μ.prod μ`-almost every `(s, s')`; for nonnegative `u`, it requires, for
each `x, x'`, `u(x, s) * u(x', s') ≤ u(x ⊔ x', s ⊔ s') * u(x ⊓ x', s ⊓ s')`
almost everywhere. The exceptional sets may depend on these fixed pairs.

The returned proposition `MCS` holds exactly when
`x*(θH, BH) ≽ x*(θL, BL)` for every `θH ≥ θL` and sublattices `BH ≽ BL`.
No nonemptiness or existence of maximizers is required; empty sets are allowed.
The density-section integrability makes explicit the source's footnote 7.

Source: S. Athey, "Monotone comparative statics under uncertainty",
The Quarterly Journal of Economics 117(1):187–223, 2002,
https://doi.org/10.1162/003355302753399481, Section II.A, footnotes 6–8,
Definitions 1–3, and Section II.C, footnotes 17–19. -/
public def_wanted stochasticMonotoneComparativeStaticsProblem
    (n m : ℕ) (X : Fin n → Set ℝ) (S : Fin m → Set ℝ) (Θ : Set ℝ)
    (ν : (j : Fin m) → Measure (S j)) [SigmaFinite (Measure.pi ν)]
    (u : CoordinateProduct n X × CoordinateProduct m S → ℝ)
    (f : CoordinateProduct m S × Θ → ℝ)
    (hu : Measurable u) (hf : Measurable f)
    (hu_bounded : ∃ C : ℝ, ∀ p, |u p| ≤ C)
    (hf_bounded : ∃ C : ℝ, ∀ p, |f p| ≤ C)
    (hf_integrable : ∀ θ : Θ, Integrable (fun s => f (s, θ)) (Measure.pi ν)) :
    { MCS : Prop // MCS ↔
      ∀ θH θL : Θ, θL ≤ θH →
        ∀ BH BL : Set (CoordinateProduct n X),
          IsSublattice BH → IsSublattice BL →
          StrongSetOrder (CoordinateProduct n X) BH BL →
          StrongSetOrder (CoordinateProduct n X)
            (argmax (CoordinateProduct n X) (CoordinateProduct m S) Θ
              (Measure.pi ν) u f θH BH)
            (argmax (CoordinateProduct n X) (CoordinateProduct m S) Θ
              (Measure.pi ν) u f θL BL) }

end WantedExt.Economics.StochasticMonotoneComparativeStaticsProblemWanted
