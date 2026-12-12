/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.MaturationSelectionAlgebra
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Measure limits for phenotype-structured maturation

The feedback clock is a separate limit variable; taking a weak limit of mature
mass does not commute with the nonlinear feedback. Tied maxima confine the
support but need not all survive. The definitions use measures on the real
line supported on the original compact trait interval.

Source: Lorenzi, Marciniak-Czochra and Stiehl, <https://arxiv.org/abs/1907.02842v1>, §3.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace Domains.Biology.Demography.MaturationSelection

/-- The maximizing traits of a renewal function restricted to the state space.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eqs. (14), (33). -/
def bestTraits (a : ℝ → ℝ) : Set ℝ := {x ∈ traits | ∀ y ∈ traits, a y ≤ a x}

/-- Bounded weakly measurable measure-valued sections. Test integrals are
measurable in time, and mass is essentially bounded on the observation interval.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Theorem 1, Eq. (9). -/
structure BoundedSections (T : ℝ) (μ : ℝ → Measure ℝ) : Prop where
  measurable_test : ∀ f : BoundedContinuousFunction ℝ ℝ,
    AEStronglyMeasurable (fun t => ∫ x, f x ∂(μ t)) (volume.restrict (Ioo 0 T))
  mass_bound : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), μ t univ ≤ C

/-- Weak-star convergence tested on time `L¹` functions times bounded
continuous trait tests. For uniformly bounded masses these separated tests
extend by simple-function approximation to `L¹`-in-time, continuous-in-trait
Bochner tests on the compact trait interval.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Theorem 1, Eq. (9). -/
def WeakStar (T : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (μ : ℝ → Measure ℝ) : Prop :=
  BoundedSections T μ ∧
  ∀ f : BoundedContinuousFunction ℝ ℝ, ∀ g : ℝ → ℝ, IntegrableOn g (Ioo 0 T) →
    Tendsto (fun k => ∫ t in Ioo 0 T, g t * ∫ x in traits, f x * u k t x) atTop
      (𝓝 (∫ t in Ioo 0 T, g t * ∫ x, f x ∂(μ t)))

/-- Uniform convergence of time histories on the closed observation interval.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Theorem 1, Eq. (10). -/
def UniformHistory (T : ℝ) (u : ℕ → ℝ → ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, |u k t - v t| < δ

/-- Uniform convergence of accumulated net-growth scores on time and trait.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Theorem 1, Eqs. (10)–(11). -/
def UniformScores (T : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, ∀ x ∈ traits, |u k t x - v t x| < δ

end Domains.Biology.Demography.MaturationSelection
