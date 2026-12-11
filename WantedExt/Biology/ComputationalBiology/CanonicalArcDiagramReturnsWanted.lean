/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Return locations in canonical arc diagrams

A partial matching of linearly ordered vertices represents an arc diagram. A return is the
right endpoint of an irreducible component, not the end of a gap or of an arc crossed by a
later part of the diagram. The distribution here samples diagrams uniformly at fixed length.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4 and the proof of Proposition 2. The numerator of equation (7.7) counts diagrams with a
return. For uniform sampling we divide it by the number of diagrams of length `n`, not by
the sum of the counts over all return positions. This retains the count's leading constant.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures (IsStructure)
open MetaMathlibExt (PartialChordDiagram)
open Filter
open scoped Asymptotics

variable {n : ℕ}

/-- A `k`-crossing has distinct increasing left endpoints followed by distinct increasing
right endpoints, paired in the same order.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 (definition of a `k`-crossing). -/
def HasCrossing (D : PartialChordDiagram n) (k : ℕ) : Prop :=
  ∃ l r : Fin k → Fin n, StrictMono l ∧ StrictMono r ∧
    (∀ s t, l s < r t) ∧ ∀ t, D.val (l t) = r t

/-- A `k`-noncrossing diagram with minimum arc length four and minimum stack length `σ`.
The arc and stack requirements are those of `TopologicalRNAStructures.IsStructure`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 (definition of a `k`-noncrossing, `σ`-canonical structure). -/
def IsCanonical (D : PartialChordDiagram n) (k σ : ℕ) : Prop :=
  ¬ HasCrossing D k ∧ IsStructure 4 σ D

/-- The one-based position `i` is a return when it is the right endpoint of an arc and
no arc crosses the cut immediately after it. The endpoint condition excludes gaps.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 and §4 (irreducible subdiagrams and their right endpoints). -/
def HasReturn (D : PartialChordDiagram n) (i : ℕ) : Prop :=
  (∃ j : Fin n, j.val + 1 = i ∧ D.val j < j) ∧
    ∀ j : Fin n, j.val < i → (D.val j).val < i

/-- The number `Tₖ,σ(n)` of canonical diagrams at length `n`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4 (the coefficients of the total generating function). -/
noncomputable def diagramCount (k σ n : ℕ) : ℕ :=
  Nat.card {D : PartialChordDiagram n // IsCanonical D k σ}

/-- The number of canonical diagrams at length `n` with a return at one-based position `i`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4 (the count `aᵢ(n)`). -/
noncomputable def returnCount (k σ n i : ℕ) : ℕ :=
  Nat.card {D : PartialChordDiagram n // IsCanonical D k σ ∧ HasReturn D i}

/-- Probability of a return at one-based position `i` under uniform sampling at length `n`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4 (return counts). Uniform sampling divides that count by `Tₖ,σ(n)`, not by the total over
all positions in equation (7.7). -/
noncomputable def returnProbability (k σ n i : ℕ) : ℝ :=
  (returnCount k σ n i : ℝ) / (diagramCount k σ n : ℝ)

/-- The count asymptotics use the exponent `(k-1)² + (k-1)/2`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4, Proposition 2. -/
noncomputable def exponent (k : ℕ) : ℝ := ((k : ℝ) - 1) ^ 2 + ((k : ℝ) - 1) / 2

/-- For `2 ≤ k`, `1 ≤ σ`, and `1 ≤ i ≤ n`, the number of canonical diagrams of length `n`
with a return at position `i` is `Tₖ,σ(n - i) * (Tₖ,σ(i) - Tₖ,σ(i - 1))`.

The prefix ending at `i` must not be obtained from a length-`i-1` diagram by appending an
isolated vertex. The suffix is an arbitrary length-`n-i` diagram.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
proof of Proposition 2 (the count in the numerator of equation (7.7)). -/
theorem_wanted returnCount_eq_mul_sub (k σ n i : ℕ) :
    2 ≤ k → 1 ≤ σ → 1 ≤ i → i ≤ n →
    returnCount k σ n i =
      diagramCount k σ (n - i) * (diagramCount k σ i - diagramCount k σ (i - 1))

/-- Return-location asymptotics for a uniform sample. For `2 ≤ k` and `1 ≤ σ`, assume
`0 < c`, `0 < α < 1`, and `Tₖ,σ(n) ~ c * n^(-μ) * α^(-n)`, where `μ = exponent k`.

Let `Pₙ(i)` be the probability of a return at one-based position `i` and let `j = n - i`.
As `i` and `j` tend to infinity componentwise, `Pₙ(i)` is asymptotic to
`c * (1 - i/n)^(-μ) * (i^(-μ) - α * (i - 1)^(-μ))`, and the ratio
`Pₙ(i + 1) / Pₙ(i)` is asymptotic to `(j / (j - 1))^μ`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4, Proposition 2 and the proof's equation (7.7). The source's display omits the prefactor
`c`: the present statement normalizes the same return count by `Tₖ,σ(n)` to give the
uniform probability, rather than by the sum of counts over return positions. This does not
state the largest-component distribution or stack-length rescaling. -/
theorem_wanted returnLocationAsymptotics (k σ : ℕ) (c α : ℝ) :
    2 ≤ k → 1 ≤ σ → 0 < c → 0 < α → α < 1 →
    ((fun n : ℕ => (diagramCount k σ n : ℝ)) ~[atTop]
      fun n => c * (n : ℝ) ^ (-exponent k) * α ^ (-(n : ℝ))) →
    ((fun ij : ℕ × ℕ => returnProbability k σ (ij.1 + ij.2) ij.1) ~[atTop]
      fun ij => c * (1 - (ij.1 : ℝ) / ((ij.1 + ij.2 : ℕ) : ℝ)) ^ (-exponent k) *
        ((ij.1 : ℝ) ^ (-exponent k) - ((ij.1 - 1 : ℕ) : ℝ) ^ (-exponent k) * α)) ∧
    ((fun ij : ℕ × ℕ => returnProbability k σ (ij.1 + ij.2) (ij.1 + 1) /
        returnProbability k σ (ij.1 + ij.2) ij.1) ~[atTop]
      fun ij => ((ij.2 : ℝ) / ((ij.2 - 1 : ℕ) : ℝ)) ^ exponent k)

end WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted
