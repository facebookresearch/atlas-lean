/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The largest irreducible component of a canonical arc diagram

A diagram decomposes uniquely into an alternating sequence of gaps and irreducible
subdiagrams. This module defines that decomposition through its cut positions, counts the
irreducible canonical diagrams, and states how large the largest component is and how the
irreducible count rescales when the minimum stack length grows by one.

The return-location half of the same source is already stated on main, as
`WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted.returnLocationAsymptotics`,
and is not restated here; the canonical diagram, its count and the exponent are reused from
that module.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 (the decomposition into gaps and irreducible subdiagrams), §3 (Proposition 1) and §5
(Lemma 2 and Lemma 3).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.LargestIrreducibleComponentWanted

open WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted
  (IsCanonical diagramCount exponent)
open MetaMathlibExt (PartialChordDiagram)
open Filter
open scoped Asymptotics

variable {n : ℕ}

/-- Position `i` cuts the diagram when no arc spans it: every vertex before `i` is matched
before `i`. The cuts at `0` and at `n` are trivial, and the decomposition into gaps and
irreducible subdiagrams is the decomposition at the cuts.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1: a diagram "can be decomposed into a (nontrivial) sequence of gaps and subdiagrams"
exactly when it has a cut strictly inside. -/
def IsCut (D : PartialChordDiagram n) (i : ℕ) : Prop :=
  ∀ j : Fin n, j.val < i → (D.val j).val < i

/-- The block from `a` to `b` is a component: `a` and `b` are consecutive cuts and the block
carries an arc, so it is an irreducible subdiagram rather than a gap.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 (gaps are the exterior runs of isolated vertices; the rest are the irreducible
subdiagrams). -/
def IsComponent (D : PartialChordDiagram n) (a b : ℕ) : Prop :=
  a < b ∧ b ≤ n ∧ IsCut D a ∧ IsCut D b ∧ (∀ i, a < i → i < b → ¬ IsCut D i) ∧
    ∃ j : Fin n, a ≤ j.val ∧ j.val < b ∧ D.val j ≠ j

/-- A diagram is irreducible when the whole of it is one component.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1: "A diagram and subdiagram is called irreducible, if it cannot be decomposed into a
(nontrivial) sequence of gaps and subdiagrams." -/
def IsIrreducible (D : PartialChordDiagram n) : Prop := IsComponent D 0 n

/-- The size of the largest component, and `0` when the diagram carries no arc. -/
noncomputable def largestComponentSize (D : PartialChordDiagram n) : ℕ :=
  open Classical in
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun p => IsComponent D p.1 p.2).sup fun p => p.2 - p.1

/-- The number of components of the diagram. -/
noncomputable def componentCount (D : PartialChordDiagram n) : ℕ :=
  open Classical in
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun p => IsComponent D p.1 p.2).card

/-- The number `Rₖ,σ(n)` of irreducible canonical diagrams at length `n`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§3: `Rₖ,σ(n) = [zⁿ](-1/Tₖ,σ(z))` "denotes the number of irreducible structures over `n`
nucleotides". -/
noncomputable def irreducibleCount (k σ n : ℕ) : ℕ :=
  Nat.card {D : PartialChordDiagram n // IsCanonical D k σ ∧ IsIrreducible D}

/-- The number of canonical diagrams of length `n` with exactly `m` components, the largest
of them of size `x`. -/
noncomputable def componentProfileCount (k σ n m x : ℕ) : ℕ :=
  Nat.card {D : PartialChordDiagram n //
    IsCanonical D k σ ∧ componentCount D = m ∧ largestComponentSize D = x}

/-- The probability that the largest component has size `x`, conditioned on the diagram
having exactly `m` components, under uniform sampling at length `n`. -/
noncomputable def largestComponentProbability (k σ n m x : ℕ) : ℝ :=
  (componentProfileCount k σ n m x : ℝ) /
    (∑ y ∈ Finset.range (n + 1), (componentProfileCount k σ n m y : ℝ))

/-- Lemma 2: a unique irreducible component has size `n - O(1)`.

Let `2 ≤ k`, `1 ≤ σ`, `0 < c`, `0 < α < 1` and `μ = exponent k`, and assume the counting
asymptotics `Tₖ,σ(n) ~ c · n^(-μ) · α^(-n)` and `Rₖ,σ(n) ~ c · n^(-μ) · α^(-n)`. Conditioned
on a canonical diagram of length `n` having exactly one component, the probability that the
component has size `xₙ` is asymptotic to

`(n - xₙ + 1) · c · xₙ^(-μ) · α^(-xₙ) / (c · (1 - α)^(-2) · n^(-μ) · α^(-n))`,

read along any sequence `xₙ = n - a` with `a` fixed. In particular that probability has a
positive limit for each fixed `a`, so the unique component has size `n - O(1)`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§5, Lemma 2 with equation (5.1): "any unique irreducible substructure has size of at least
`n - O(1)`". Equations (5.2) and (5.3), the monotonicity range and the maximizing value, are
not stated here. -/
theorem_wanted uniqueComponentSize (k σ : ℕ) (c α : ℝ) :
    2 ≤ k → 1 ≤ σ → 0 < c → 0 < α → α < 1 →
    ((fun m : ℕ => (diagramCount k σ m : ℝ)) ~[atTop]
      fun m => c * (m : ℝ) ^ (-exponent k) * α ^ (-(m : ℝ))) →
    ((fun m : ℕ => (irreducibleCount k σ m : ℝ)) ~[atTop]
      fun m => c * (m : ℝ) ^ (-exponent k) * α ^ (-(m : ℝ))) →
    ∀ a : ℕ, Tendsto (fun m : ℕ => largestComponentProbability k σ m 1 (m - a)) atTop
      (nhds (((a : ℝ) + 1) * (1 - α) ^ 2 * α ^ (a : ℝ)))

/-- Lemma 3: with exactly two components, the larger still has size `n - O(1)`.

Under the hypotheses of `uniqueComponentSize`, conditioned on a canonical diagram of length
`n` having exactly two components, the probability that the larger has size `xₙ` tends to
`0` when `n - xₙ → ∞`, and for each fixed `a ≥ 1` tends to `2 · (1 - α)^3 · cₐ · α^a`, where
`cₐ = Σ_{i=1}^{a} C(a - i + 2, 2) · Rₖ,σ(i)`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§5, Lemma 3 with equations (5.4) and (5.5), and its §7 proof for `cₐ`, which that section
gives as `cₐ = Σ_{i=1}^{a} C(a - i + 2, 2) · Rₖ,σ(i)`. -/
theorem_wanted twoComponentSizes (k σ : ℕ) (c α : ℝ) :
    2 ≤ k → 1 ≤ σ → 0 < c → 0 < α → α < 1 →
    ((fun m : ℕ => (diagramCount k σ m : ℝ)) ~[atTop]
      fun m => c * (m : ℝ) ^ (-exponent k) * α ^ (-(m : ℝ))) →
    ((fun m : ℕ => (irreducibleCount k σ m : ℝ)) ~[atTop]
      fun m => c * (m : ℝ) ^ (-exponent k) * α ^ (-(m : ℝ))) →
    (∀ a : ℕ, 1 ≤ a →
      Tendsto (fun m : ℕ => largestComponentProbability k σ m 2 (m - a)) atTop
        (nhds (2 * (1 - α) ^ 3 *
          (∑ i ∈ Finset.Icc 1 a, (Nat.choose (a - i + 2) 2 : ℝ) * (irreducibleCount k σ i : ℝ)) *
          α ^ (a : ℝ)))) ∧
      ∀ b : ℕ, Tendsto (fun ma : ℕ × ℕ =>
          largestComponentProbability k σ (ma.1 + ma.2 + b) 2 ma.1) atTop (nhds 0)

/-- Proposition 1: raising the minimum stack length by one rescales the length by
`λ = ln α / ln α'`.

Let `0 < α < α' < 1` be the dominant singularities at stack lengths `σ` and `σ + 1`, and
assume `Rₖ,σ(n) ~ c · n^(-μ) · α^(-n)` and `Rₖ,σ₊₁(n) ~ c' · n^(-μ) · α'^(-n)` with
`0 < c`, `0 < c'`. Then `λ > 1` and

`Rₖ,σ(n) / Rₖ,σ₊₁(⌊λn⌋) ~ (c / c') · λ^μ · α'^(-(λn - ⌊λn⌋))`.

The choice of `λ` makes the exponentials cancel exactly: `α'^(-λn) = α^(-n)`. What is left
is the polynomial factor `λ^μ`, the ratio of the constants, and the bounded oscillation of
the floor.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§3, Proposition 1. Stated as the proof's equation (7.4) establishes, which computes
`Rₖ,σ₊₁(n + xₙ) / Rₖ,σ(n) ~ λ^(-μ)` with `n + xₙ = ⌊λn⌋`; the printed (3.1),
`Rₖ,σ(n) ~ λ^(-μ) · Rₖ,σ₊₁(⌊λn⌋)`, has the exponent's sign reversed. Equation (3.2), the
approximate rescaling of `βₖ,σ,j`, is not stated here. -/
theorem_wanted stackLengthRescaling (k σ : ℕ) (c c' α α' : ℝ) :
    2 ≤ k → 1 ≤ σ → 0 < c → 0 < c' → 0 < α → α < α' → α' < 1 →
    ((fun m : ℕ => (irreducibleCount k σ m : ℝ)) ~[atTop]
      fun m => c * (m : ℝ) ^ (-exponent k) * α ^ (-(m : ℝ))) →
    ((fun m : ℕ => (irreducibleCount k (σ + 1) m : ℝ)) ~[atTop]
      fun m => c' * (m : ℝ) ^ (-exponent k) * α' ^ (-(m : ℝ))) →
    1 < Real.log α / Real.log α' ∧
      ((fun m : ℕ => (irreducibleCount k σ m : ℝ) /
          (irreducibleCount k (σ + 1) ⌊Real.log α / Real.log α' * m⌋₊ : ℝ)) ~[atTop]
        fun m => c / c' * (Real.log α / Real.log α') ^ exponent k *
          α' ^ (-(Real.log α / Real.log α' * m - ⌊Real.log α / Real.log α' * m⌋₊)))

end WantedExt.Biology.ComputationalBiology.LargestIrreducibleComponentWanted
