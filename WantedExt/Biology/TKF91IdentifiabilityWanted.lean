/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Constructive initial-state identifiability of the TKF91 process

Finite DNA sequences use `List (Fin 4)`, with `0 = A`, `1 = C`, `2 = G`, `3 = T`;
the immortal link is implicit. The transition laws are specified independently of the
inversion formulas by their edit generator,
initial point masses, and Chapman–Kolmogorov and backward Kolmogorov equations.
-/

@[expose] public section

namespace WantedExt.Biology.TKF91IdentifiabilityWanted

open MeasureTheory
open scoped BigOperators

noncomputable section

local instance : MeasurableSpace (List (Fin 4)) := ⊤

/-- TKF91 generator: substitution by a draw from `π`, deletion, and insertion at every
site. Insertion index `0` is immediately after the immortal link. -/
def generator (ν lam μ : ℝ) (π : Fin 4 → ℝ)
    (f : List (Fin 4) → ℝ) (x : List (Fin 4)) : ℝ :=
  ν * (∑ i : Fin x.length, ∑ σ : Fin 4, π σ * (f (x.set i.val σ) - f x)) +
    μ * (∑ i : Fin x.length, (f (x.eraseIdx i.val) - f x)) +
    lam * (∑ i : Fin (x.length + 1), ∑ σ : Fin 4,
      π σ * (f (x.insertIdx i.val σ) - f x))

/-- Transition laws `P t x` of the TKF91 edge process, specified by three conditions: `P 0 x` is the
point mass at `x`; `P (s + t) x = (P s x).bind (P t)` for `s, t ≥ 0`; and for `t ≥ 0`, `u ↦ P u x y`
has derivative `generator ν lam μ π (fun z => (P t z y).toReal) x` at `t` within `[0, ∞)`.
Source: Fan–Roch, Definition 1. -/
structure IsTKF91 (P : ℝ → List (Fin 4) → PMF (List (Fin 4)))
    (ν lam μ : ℝ) (π : Fin 4 → ℝ) : Prop where
  initial : ∀ x, P 0 x = PMF.pure x
  semigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x,
    P (s + t) x = (P s x).bind (P t)
  backward : ∀ (x y : List (Fin 4)) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun u => (P u x y).toReal)
      (generator ν lam μ π (fun z => (P t z y).toReal) x) (Set.Ici 0) t

/-- Expected nucleotide count under the actual transition law from `x`. -/
def expectedLength (P : ℝ → List (Fin 4) → PMF (List (Fin 4)))
    (t : ℝ) (x : List (Fin 4)) : ℝ :=
  ∫ y, (y.length : ℝ) ∂(P t x).toMeasure

/-- Unconditional first-nucleotide event probability; the event excludes empty outcomes. -/
def firstNucleotideProb (P : ℝ → List (Fin 4) → PMF (List (Fin 4)))
    (t : ℝ) (x : List (Fin 4)) (σ : Fin 4) : ℝ :=
  ((P t x).toMeasure {y | y.head? = some σ}).toReal

/-- Insertion-to-deletion rate ratio. -/
def gamma (lam μ : ℝ) : ℝ := lam / μ

/-- `beta lam μ t = Real.exp (-(μ - lam) * t)`, the exponential factor in the expected-length
formula. -/
def beta (lam μ t : ℝ) : ℝ := Real.exp (-(μ - lam) * t)

/-- `eta lam μ t = (1 - Real.exp ((lam - μ) * t)) / (1 - gamma lam μ * Real.exp ((lam - μ) * t))`.
Fan–Roch read it as the probability that a normal link has died and left no descendant by time `t`.
-/
def eta (lam μ t : ℝ) : ℝ :=
  (1 - Real.exp ((lam - μ) * t)) / (1 - gamma lam μ * Real.exp ((lam - μ) * t))

/-- `phi ν lam μ t = (1 - gamma lam μ * eta lam μ t) * (Real.exp (-μ * t) * (1 - Real.exp (-ν *
t)) + (1 - Real.exp (-μ * t) - eta lam μ t)) / (1 - eta lam μ t)`, the coefficient of the
stationary-nucleotide term in Fan–Roch's first-nucleotide formula. -/
def phi (ν lam μ t : ℝ) : ℝ :=
  (1 - gamma lam μ * eta lam μ t) *
    (Real.exp (-μ * t) * (1 - Real.exp (-ν * t)) +
      (1 - Real.exp (-μ * t) - eta lam μ t)) / (1 - eta lam μ t)

/-- `psi ν lam μ t = (1 - gamma lam μ * eta lam μ t) * Real.exp (-(μ + ν) * t)`, the coefficient of
the root-nucleotide term in Fan–Roch's first-nucleotide formula. -/
def psi (ν lam μ t : ℝ) : ℝ :=
  (1 - gamma lam μ * eta lam μ t) * Real.exp (-(μ + ν) * t)

/-- Nucleotide indicator matrix, with zero-based root positions. -/
def nucleotideIndicators (M : ℕ) (x : Fin M → Fin 4) : Matrix (Fin M) (Fin 4) ℝ :=
  fun i σ => if x i = σ then 1 else 0

/-- Entry `(j, σ)` is `firstNucleotideProb P (h + t j) (List.ofFn x) σ - π σ * phi ν lam μ (h + t
j) * (1 - eta lam μ (h + t j) ^ M) - π σ * gamma lam μ * eta lam μ (h + t j)`: the first-nucleotide
probabilities at the shifted times minus the two stationary-nucleotide terms. -/
def centeredObservations (P : ℝ → List (Fin 4) → PMF (List (Fin 4)))
    (ν lam μ : ℝ) (π : Fin 4 → ℝ) (h : ℝ) (M : ℕ) (t : Fin M → ℝ)
    (x : Fin M → Fin 4) : Matrix (Fin M) (Fin 4) ℝ :=
  fun j σ => firstNucleotideProb P (h + t j) (List.ofFn x) σ -
    π σ * phi ν lam μ (h + t j) * (1 - eta lam μ (h + t j) ^ M) -
    π σ * gamma lam μ * eta lam μ (h + t j)

/-- **Constructive initial-state identifiability of TKF91.** With `ν > 0`, `0 < lam < μ`,
and a nonnegative normalized nucleotide law `π`, actual expected lengths identify the
initial length by the stated affine inverse. Actual first-nucleotide probabilities obey
Fan–Roch's explicit formula. At any `M` strictly increasing nonnegative sampling offsets
from `h ≥ 0`, these probabilities identify a root sequence of length `M`, with indicator
matrix recovered as `V⁻¹ * Ψ⁻¹ * H` from `H = Ψ * V * Y`.

The process hypothesis uses only its dynamics, not these desired formulas. Length
integrability is part of the conclusion. Frequencies may vanish. The time-zero formula
and the empty-sequence case extend the source's positive-time and nonempty-sequence
statements by the initial point mass and the unique empty sequence, respectively.

Source: W.-T. L. Fan and S. Roch, "Statistically consistent and computationally efficient
inference of ancestral DNA sequences in the TKF91 model under dense taxon sampling",
arXiv:1707.05711, Definition 1, Lemmas 1–2, Sections 2.3 and 3,
https://doi.org/10.48550/arXiv.1707.05711; published in Bulletin of Mathematical Biology
82 (2020), 21, https://doi.org/10.1007/s11538-020-00693-3. -/
theorem_wanted constructive_initial_state_identifiability
    (ν lam μ : ℝ) (π : Fin 4 → ℝ) (hν : 0 < ν) (hlam : 0 < lam) (hlamμ : lam < μ)
    (hπ_nonneg : ∀ σ, 0 ≤ π σ) (hπ_sum : ∑ σ, π σ = 1)
    (P : ℝ → List (Fin 4) → PMF (List (Fin 4))) (hP : IsTKF91 P ν lam μ π)
    (h : ℝ) (hh : 0 ≤ h) :
    (∀ (t : ℝ), 0 ≤ t → ∀ x : List (Fin 4),
      Integrable (fun y : List (Fin 4) => (y.length : ℝ)) (P t x).toMeasure ∧
      expectedLength P t x = (x.length : ℝ) * beta lam μ t +
        gamma lam μ * (1 - beta lam μ t) / (1 - gamma lam μ)) ∧
    Function.Injective (fun M : ℕ => expectedLength P h (List.replicate M 0)) ∧
    (∀ x : List (Fin 4),
      (beta lam μ h)⁻¹ * (expectedLength P h x -
        gamma lam μ * (1 - beta lam μ h) / (1 - gamma lam μ)) = (x.length : ℝ)) ∧
    (∀ (t : ℝ), 0 ≤ t → 0 < psi ν lam μ t) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ (x : List (Fin 4)) (σ : Fin 4),
      firstNucleotideProb P t x σ =
        π σ * phi ν lam μ t * (1 - eta lam μ t ^ x.length) +
        psi ν lam μ t * (∑ i : Fin x.length,
          (if x.get i = σ then 1 else 0) * eta lam μ t ^ i.val) +
        π σ * gamma lam μ * eta lam μ t) ∧
    (∀ (M : ℕ) (t : Fin M → ℝ), (∀ j, 0 ≤ t j) → StrictMono t →
      let Ψ := Matrix.diagonal (fun j => psi ν lam μ (h + t j))
      let V := Matrix.vandermonde (fun j => eta lam μ (h + t j))
      Function.Injective (fun x : Fin M → Fin 4 =>
        fun (σ : Fin 4) (j : Fin M) =>
          firstNucleotideProb P (h + t j) (List.ofFn x) σ) ∧
      V.det ≠ 0 ∧ Ψ.det ≠ 0 ∧
      ∀ x : Fin M → Fin 4,
        centeredObservations P ν lam μ π h M t x = Ψ * V * nucleotideIndicators M x ∧
        nucleotideIndicators M x = V⁻¹ * Ψ⁻¹ * centeredObservations P ν lam μ π h M t x)

end

end WantedExt.Biology.TKF91IdentifiabilityWanted
