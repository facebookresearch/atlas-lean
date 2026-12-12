/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The Lieb–Yngvason axiomatic entropy theorem -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open Filter Topology

/-- A state of a multiple scaled copy `Γ^{(t₁)} × ⋯ × Γ^{(t_N)}` of the state space `Γ`, encoded
as the finite multiset of its factors `(tᵢ, Xᵢ)`, each standing for the scaled state `tᵢ Xᵢ`.
Using a multiset identifies products that differ only by the order of the factors. A multiset is
a genuine compound state when it is nonempty and every scale factor is positive; the convention
`Γ^{(0)} × Γ^{(t)} = Γ^{(t)}` is built in by never writing factors of scale `0`. -/
def IsCompoundState {Γ : Type*} (X : Multiset (ℝ × Γ)) : Prop :=
  X ≠ 0 ∧ ∀ p ∈ X, 0 < p.1

/-- The scaled compound state `t X`, using the convention `s (t X) = (s t) X` on each factor. -/
def scaleState {Γ : Type*} (t : ℝ) (X : Multiset (ℝ × Γ)) : Multiset (ℝ × Γ) :=
  X.map fun p => (t * p.1, p.2)

/-- The total scale `t₁ + ⋯ + t_N` of the compound state `(t₁ X₁, …, t_N X_N)`. -/
def totalScale {Γ : Type*} (X : Multiset (ℝ × Γ)) : ℝ :=
  (X.map Prod.fst).sum

/-- The additive, extensive extension `∑ᵢ tᵢ S(Xᵢ)` of an entropy `S : Γ → ℝ` to the compound
state `(t₁ X₁, …, t_N X_N)`. -/
def entropySum {Γ : Type*} (S : Γ → ℝ) (X : Multiset (ℝ × Γ)) : ℝ :=
  (X.map fun p => p.1 * S p.2).sum

/-- The Lieb–Yngvason axioms (A1)–(A6) for a relation `prec` ("is adiabatically accessible to",
written `X ≺ Y`) on the compound states of `Γ`, where `X ∼ Y` means `X ≺ Y ∧ Y ≺ X`, the
composition `(X, Y)` is the multiset sum `X + Y`, and every quantified multiset is a compound
state (`IsCompoundState`):

* (A1) reflexivity: `X ∼ X`;
* (A2) transitivity: `X ≺ Y` and `Y ≺ Z` imply `X ≺ Z`;
* (A3) consistency: `X ≺ X'` and `Y ≺ Y'` imply `(X, Y) ≺ (X', Y')`;
* (A4) scaling invariance: `X ≺ Y` implies `t X ≺ t Y` for every `t > 0`;
* (A5) splitting and recombination: `X ∼ ((1 - s) X, s X)` for `0 < s < 1`;
* (A6) stability: if `(X, ε Z₀) ≺ (Y, ε Z₁)` for some states `Z₀, Z₁` and every term `ε` of a
  sequence of positive reals tending to `0`, then `X ≺ Y`. -/
structure LiebYngvasonAxioms {Γ : Type*} (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) :
    Prop where
  /-- (A1) reflexivity. -/
  refl : ∀ X, IsCompoundState X → prec X X
  /-- (A2) transitivity. -/
  trans : ∀ X Y Z, IsCompoundState X → IsCompoundState Y → IsCompoundState Z →
    prec X Y → prec Y Z → prec X Z
  /-- (A3) consistency. -/
  consistency : ∀ X X' Y Y', IsCompoundState X → IsCompoundState X' → IsCompoundState Y →
    IsCompoundState Y' → prec X X' → prec Y Y' → prec (X + Y) (X' + Y')
  /-- (A4) scaling invariance. -/
  scaling : ∀ X Y, IsCompoundState X → IsCompoundState Y → ∀ t : ℝ, 0 < t →
    prec X Y → prec (scaleState t X) (scaleState t Y)
  /-- (A5) splitting and recombination. -/
  splitting : ∀ X, IsCompoundState X → ∀ s : ℝ, 0 < s → s < 1 →
    prec X (scaleState (1 - s) X + scaleState s X) ∧
      prec (scaleState (1 - s) X + scaleState s X) X
  /-- (A6) stability. -/
  stability : ∀ X Y Z₀ Z₁, IsCompoundState X → IsCompoundState Y → IsCompoundState Z₀ →
    IsCompoundState Z₁ → ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
      (∀ k, prec (X + scaleState (ε k) Z₀) (Y + scaleState (ε k) Z₁)) → prec X Y

/-- The comparison hypothesis (CH) on every multiple scaled copy of `Γ`: any two compound states
of the same space `Γ^{(t₁)} × ⋯ × Γ^{(t_N)}` (same multiset of scale factors) are comparable. -/
def ComparisonHypothesis {Γ : Type*} (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) :
    Prop :=
  ∀ X Y, IsCompoundState X → IsCompoundState Y → X.map Prod.fst = Y.map Prod.fst →
    prec X Y ∨ prec Y X

/-- `S : Γ → ℝ` is an entropy for `prec`: whenever `t₁ + ⋯ + t_N = t'₁ + ⋯ + t'_M`,
`(t₁ X₁, …, t_N X_N) ≺ (t'₁ Y₁, …, t'_M Y_M) ↔ ∑ᵢ tᵢ S(Xᵢ) ≤ ∑ⱼ t'ⱼ S(Yⱼ)`. -/
def IsEntropyFor {Γ : Type*} (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) (S : Γ → ℝ) :
    Prop :=
  ∀ X Y, IsCompoundState X → IsCompoundState Y → totalScale X = totalScale Y →
    (prec X Y ↔ entropySum S X ≤ entropySum S Y)

/-- The reference comparison `((1 - s) X₀, s X₁) ≺ X` for a real parameter `s`, with the factor of
negative coefficient moved to the other side of `≺`:

* `s < 0`: `(1 - s) X₀ ≺ (X, (-s) X₁)`;
* `s = 0`: `X₀ ≺ X`;
* `0 < s < 1`: `((1 - s) X₀, s X₁) ≺ X`;
* `s = 1`: `X₁ ≺ X`;
* `s > 1`: `s X₁ ≺ (X, (s - 1) X₀)`. -/
noncomputable def referenceComparison {Γ : Type*}
    (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) (X₀ X₁ : Γ) (s : ℝ) (X : Γ) : Prop :=
  if s < 0 then prec {(1 - s, X₀)} ({(1, X)} + {(-s, X₁)})
  else if s = 0 then prec {(1, X₀)} {(1, X)}
  else if s < 1 then prec {(1 - s, X₀), (s, X₁)} {(1, X)}
  else if s = 1 then prec {(1, X₁)} {(1, X)}
  else prec {(s, X₁)} ({(1, X)} + {(s - 1, X₀)})

/-- **The Lieb–Yngvason entropy theorem (existence and uniqueness).** Let `≺` be a relation on
the compound states of a state space `Γ` satisfying the axioms (A1)–(A6) and the comparison
hypothesis on every multiple scaled copy of `Γ`, and let `X₀, X₁ ∈ Γ` with `X₀ ≺≺ X₁`, that is,
`X₀ ≺ X₁` and not `X₁ ≺ X₀`. Then:

1. the function `S(X) = sup {s ∈ ℝ | ((1 - s) X₀, s X₁) ≺ X}` (with the reading of
   `referenceComparison` for `s ∉ (0, 1)`) is an entropy for `≺`: whenever
   `t₁ + ⋯ + t_N = t'₁ + ⋯ + t'_M` with all scales positive,
   `(t₁ X₁, …, t_N X_N) ≺ (t'₁ Y₁, …, t'_M Y_M) ↔ ∑ᵢ tᵢ S(Xᵢ) ≤ ∑ⱼ t'ⱼ S(Yⱼ)`; and
2. if `S` is any entropy for `≺`, a function `S'` is an entropy for `≺` if and only if
   `S' = a S + B` for constants `a > 0` and `B ∈ ℝ`.

In particular an entropy exists, it is monotone, additive and extensive, and it is unique up to
positive affine changes. Without a pair `X₀ ≺≺ X₁` all states are equivalent and every constant
function represents `≺`; that degenerate case is excluded by the hypothesis.

Source: E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of
thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96,
https://doi.org/10.1016/s0370-1573(98)00082-9. -/
public theorem_wanted liebYngvason_entropy_exists_unique {Γ : Type*}
    (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) (hA : LiebYngvasonAxioms prec)
    (hCH : ComparisonHypothesis prec) (X₀ X₁ : Γ) (h₀₁ : prec {(1, X₀)} {(1, X₁)})
    (h₁₀ : ¬ prec {(1, X₁)} {(1, X₀)}) :
    IsEntropyFor prec (fun X => sSup {s : ℝ | referenceComparison prec X₀ X₁ s X}) ∧
    ∀ S S' : Γ → ℝ, IsEntropyFor prec S →
      (IsEntropyFor prec S' ↔ ∃ a B : ℝ, 0 < a ∧ ∀ X, S' X = a * S X + B)

/-- **The Lieb–Yngvason entropy theorem (converse).** If a relation `≺` on the compound states of
`Γ` relates only compound states of equal total scale and is represented by a function
`S : Γ → ℝ` (`IsEntropyFor prec S`), then `≺` satisfies the axioms (A1)–(A6) and the comparison
hypothesis on every multiple scaled copy of `Γ`.

The equal-total-scale hypothesis makes precise that the represented relation compares only states
of the same amount of matter, which is all the representation formula speaks about.

Source: E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of
thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96,
https://doi.org/10.1016/s0370-1573(98)00082-9. -/
public theorem_wanted liebYngvason_axioms_of_entropy {Γ : Type*}
    (prec : Multiset (ℝ × Γ) → Multiset (ℝ × Γ) → Prop) (S : Γ → ℝ)
    (hscale : ∀ X Y, IsCompoundState X → IsCompoundState Y → prec X Y →
      totalScale X = totalScale Y)
    (hS : IsEntropyFor prec S) :
    LiebYngvasonAxioms prec ∧ ComparisonHypothesis prec

end WantedExt.Chemistry.ThermodynamicsCoagulation
