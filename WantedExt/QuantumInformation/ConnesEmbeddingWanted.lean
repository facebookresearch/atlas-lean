/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace MathlibExt.QuantumInformation.ConnesEmbeddingWanted

/-- A faithful normal tracial state. Normality is weak-operator continuity on the
unit ball, equivalently ultraweak continuity of the functional. A von Neumann
algebra admitting such a state is finite, not necessarily finite-dimensional. -/
def IsFaithfulNormalTracialState
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) : Prop :=
  τ 1 = 1 ∧
  (∀ a, (τ (star a * a)).im = 0 ∧ 0 ≤ (τ (star a * a)).re) ∧
  (∀ a, τ (star a * a) = 0 → a = 0) ∧
  (∀ a b, τ (a * b) = τ (b * a)) ∧
  Continuous (fun a : {a : H →WOT[ℂ] H //
      a.toCLM ∈ M ∧ ‖a.toCLM‖ ≤ 1} =>
    τ ⟨a.val.toCLM, a.property.1⟩)

/-- The factor and diffuseness conditions for a finite factor to have type II₁,
and hyperfiniteness as an increasing weakly dense union of finite-dimensional
unital star subalgebras. The faithful normal tracial state is specified separately. -/
def IsHyperfiniteII₁
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : VonNeumannAlgebra H) : Prop :=
  (∀ a : R.toStarSubalgebra, (∀ b : R.toStarSubalgebra, a * b = b * a) →
    ∃ c : ℂ, a = algebraMap ℂ R.toStarSubalgebra c) ∧
  (∀ p : R.toStarSubalgebra, IsStarProjection p → p ≠ 0 →
    ∃ q : R.toStarSubalgebra, IsStarProjection q ∧ q ≠ 0 ∧ q ≠ p ∧
      q * p = q ∧ p * q = q) ∧
  ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H),
    Monotone A ∧ (∀ n, A n ≤ R.toStarSubalgebra) ∧
    (∀ n, FiniteDimensional ℂ (A n)) ∧
    closure (ContinuousLinearMapWOT.ofCLM ''
      (⋃ n, (A n : Set (H →L[ℂ] H)))) =
      ContinuousLinearMapWOT.ofCLM '' (R : Set (H →L[ℂ] H))

/-- The tracial null ideal criterion: the squared 2-norm tends to zero along ω. -/
def TracialNull {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (ω : Ultrafilter ℕ) (a : ℕ → A) : Prop :=
  Tendsto (fun n => (τ (star (a n) * a n)).re) (ω : Filter ℕ) (𝓝 0)

/-- A trace-preserving embedding into the tracial ultrapower, written using
uniformly bounded representatives. Algebra and star operations hold modulo
`TracialNull`, injectivity holds modulo that ideal, and the ultrapower trace
is the ultralimit of the traces of representatives. -/
def EmbedsInTracialUltrapower
    {A B : Type*} [NormedRing A] [StarRing A] [Algebra ℂ A]
    [NormedRing B] [StarRing B] [Algebra ℂ B]
    (τ : A →ₗ[ℂ] ℂ) (ρ : B →ₗ[ℂ] ℂ) (ω : Ultrafilter ℕ) : Prop :=
  ∃ f : A → ℕ → B,
    (∀ a, ∃ C : ℝ, ∀ n, ‖f a n‖ ≤ C) ∧
    TracialNull ρ ω (f 0) ∧
    TracialNull ρ ω (fun n => f 1 n - 1) ∧
    (∀ a b, TracialNull ρ ω (fun n => f (a + b) n - (f a n + f b n))) ∧
    (∀ a b, TracialNull ρ ω (fun n => f (a * b) n - f a n * f b n)) ∧
    (∀ (c : ℂ) a, TracialNull ρ ω (fun n => f (c • a) n - c • f a n)) ∧
    (∀ a, TracialNull ρ ω (fun n => f (star a) n - star (f a n))) ∧
    (∀ a b, TracialNull ρ ω (fun n => f a n - f b n) → a = b) ∧
    (∀ a, Tendsto (fun n => ρ (f a n)) (ω : Filter ℕ) (𝓝 (τ a)))

/-- Matricial microstates with individual operator-norm bounds and all ordered
mixed moments, including repetitions and the empty word, through the cutoff. -/
def HasMatricialMicrostates {A : Type*} [NormedRing A] [StarRing A] [Algebra ℂ A]
    (τ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ (m : ℕ) (x : Fin m → A), (∀ i, IsSelfAdjoint (x i)) →
    ∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
      ∃ n : ℕ, 0 < n ∧ ∃ X : Fin m → Matrix (Fin n) (Fin n) ℂ,
        (∀ i, IsSelfAdjoint (X i)) ∧
        (∀ i, ‖X i‖ ≤ ‖x i‖) ∧
        ∀ w : List (Fin m), w.length ≤ k →
          ‖Matrix.trace ((w.map X).prod) / (n : ℂ) - τ ((w.map x).prod)‖ < ε


/-- The Connes embedding conjecture asserts that every finite von Neumann algebra
with a faithful normal tracial state on a separable complex Hilbert space embeds
trace-preservingly into the tracial ultrapower of the hyperfinite II₁ factor along
any free ultrafilter on ℕ. This conjecture was refuted by Ji, Natarajan, Vidick,
Wright, and Yuen in “MIP* = RE” (2020). -/
def ConnesEmbeddingConjecture : Prop :=
  ∀ (H K : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ)
    (_ : IsFaithfulNormalTracialState M τ)
    (R : VonNeumannAlgebra K) (ρ : R.toStarSubalgebra →ₗ[ℂ] ℂ)
    (_ : IsFaithfulNormalTracialState R ρ) (_ : IsHyperfiniteII₁ R)
    (ω : Ultrafilter ℕ) (_ : (ω : Filter ℕ) ≤ Filter.cofinite),
    EmbedsInTracialUltrapower τ ρ ω

/-- A finite von Neumann algebra with a faithful normal tracial state acting on a
separable complex Hilbert space embeds trace-preservingly into the tracial
ultrapower of the hyperfinite II₁ factor along a free ultrafilter on ℕ if and only
if every finite self-adjoint family has matricial microstates with individual
operator-norm bounds and normalized-trace mixed moments accurate to every positive
tolerance at every finite cutoff.

The standard hyperfinite II₁ factor is realized on a separable Hilbert space.
Freeness is expressed by domination of the cofinite filter; finiteness follows
from the faithful tracial state. The embedding is expressed by representatives
modulo the tracial null ideal, rather than by the operator-norm ultrapower.

Sources: A. Connes, “Classification of injective factors. Cases II₁, II∞,
IIIλ, λ ≠ 1”, Annals of Mathematics 104 (1976); N. Ozawa, “About the Connes
embedding conjecture: algebraic approaches”, Japanese Journal of Mathematics
8 (2013). -/
public theorem_wanted connes_embedding
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ)
    (hτ : IsFaithfulNormalTracialState M τ)
    (R : VonNeumannAlgebra K) (ρ : R.toStarSubalgebra →ₗ[ℂ] ℂ)
    (hρ : IsFaithfulNormalTracialState R ρ) (hR : IsHyperfiniteII₁ R)
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ Filter.cofinite) :
    EmbedsInTracialUltrapower τ ρ ω ↔ HasMatricialMicrostates τ

end MathlibExt.QuantumInformation.ConnesEmbeddingWanted
