/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Search.ConvolutionThreeSum
public import CSLibExt.Algorithms.Lean.Search.ThreeSumHashingModulus
public import Mathlib.Data.Finset.SDiff

/-!
# One node of the Chan–He recursion

The light-element Convolution-3SUM instance and the three heavy-element children of a
3SUM recursion node.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ThreeSum

/-- The length-`2 * M` input array: light elements at their residues in the first half,
and filler `K` everywhere else. -/
noncomputable def chanHeRecursionInputArray (S : Finset ℤ) (M : ℕ) (K : ℤ) :
    Fin (2 * M) → ℤ := by
  classical
  exact fun i =>
    if i.val < M then
      if h : ∃ a ∈ S \ heavyElements S M, a % (M : ℤ) = (i.val : ℤ) then
        Classical.choose h
      else K
    else K

/-- The length-`2 * M` output array: the negation of each light element appears at its
negated residue in both halves, and all remaining entries are `4 * K`. -/
noncomputable def chanHeRecursionOutputArray (R : Finset ℤ) (M : ℕ) (K : ℤ) :
    Fin (2 * M) → ℤ := by
  classical
  exact fun i =>
    if h : ∃ r ∈ R \ heavyElements R M, (-r) % (M : ℤ) = ((i.val % M : ℕ) : ℤ) then
      -Classical.choose h
    else 4 * K

/-- **One node of the Chan–He recursion.** Let `P`, `Q`, and `R` be finite sets of integers,
let `M ≥ 1`, and choose an integer `K ≥ 1` with `3 * |a| < K` for every element of their
union. An element is light when no other element of its own set is congruent to it modulo
`M`; otherwise it is heavy. Thus the light elements of a set `S` are `S \ heavyElements S M`.
Form arrays of length `2 * M`: `X` and `Y` store the light elements of `P` and `Q` at their
residues in the first half, with filler `K` elsewhere; `Z` stores `-r` at both `ρ` and
`ρ + M` for each light `r ∈ R`, where `ρ = (-r) mod M`, with filler `4 * K` elsewhere.
There is a zero-sum triple of light elements exactly when these arrays have a
Convolution-3SUM solution. Every zero-sum triple using a heavy element of `P`, `Q`, or `R`
remains the same triple in the child replacing that set by its heavy elements. The
magnitude bound is stated elementwise, so empty input sets are allowed.

Source: T. M. Chan and Q. He, *Reducing 3SUM to Convolution-3SUM*, Symposium on Simplicity
in Algorithms (SOSA), SIAM, 2020, pp. 1–7, Sections 2 and 5,
<https://doi.org/10.1137/1.9781611976014.1>. -/
theorem_wanted chanHeRecursion_node (P Q R : Finset ℤ) (M : ℕ) (K : ℤ)
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hbound : ∀ a ∈ P ∪ Q ∪ R, 3 * |a| < K) :
    ((∃ p ∈ P \ heavyElements P M, ∃ q ∈ Q \ heavyElements Q M,
        ∃ r ∈ R \ heavyElements R M, p + q + r = 0) ↔
      ConvolutionThreeSum (chanHeRecursionInputArray P M K)
        (chanHeRecursionInputArray Q M K) (chanHeRecursionOutputArray R M K)) ∧
    (∀ p q r : ℤ, p ∈ P → q ∈ Q → r ∈ R → p + q + r = 0 →
      (p ∈ heavyElements P M →
        p ∈ heavyElements P M ∧ q ∈ Q ∧ r ∈ R ∧ p + q + r = 0) ∧
      (q ∈ heavyElements Q M →
        p ∈ P ∧ q ∈ heavyElements Q M ∧ r ∈ R ∧ p + q + r = 0) ∧
      (r ∈ heavyElements R M →
        p ∈ P ∧ q ∈ Q ∧ r ∈ heavyElements R M ∧ p + q + r = 0))

end Cslib.Algorithms.Lean.ThreeSum

end
