/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.RangedHashFunction

public section

namespace Cslib.Algorithms.Lean.RangedHashFunction

open scoped Classical in
/-- **Representation, family laws and monotonicity of ranged hash functions, as a statement.**
A view is any nonempty subset of the buckets. A ranged hash
function assigns every item a bucket in every view. Conversely, every assignment respecting
all views is represented by a ranged hash function. A family is indexed by `S`; drawing an
index with law `μ` gives the law `μ.map family` on whole functions, so evaluations in different
views use the same draw. No uniformity or independence is required.

Monotonicity means that, for nested views, a bucket chosen in the larger view that belongs
to the smaller view is also chosen there. A π-hash function chooses the first available
bucket in an item-specific permutation. For this refinement only, the source's finite bucket
universe is encoded by `rank : I → B ≃ Fin n`, with rank zero first; the general ranged hash
function and family definitions impose no finiteness assumption on items or buckets.

Source: D. Karger, E. Lehman, T. Leighton, R. Panigrahy, M. Levine and D. Lewin,
*Consistent hashing and random trees: distributed caching protocols for relieving hot spots
on the World Wide Web*, Proceedings of the 29th Annual ACM Symposium on Theory of Computing,
654–663, 1997, §4.1 (views, ranged hash functions, families and monotonicity) and §4.4
(π-hash functions). -/
theorem_wanted rangedHashFunction_specification {I B S : Type*}
    (f : RangedHashFunction I B) (family : S → RangedHashFunction I B) (μ : PMF S) :
    (∀ (V : Set B) (hV : V.Nonempty) (i : I), (f V hV i).val ∈ V) ∧
    (∀ g : ∀ V : Set B, V.Nonempty → I → B,
      (∀ V hV i, g V hV i ∈ V) → ∃ h : RangedHashFunction I B,
        ∀ V hV i, (h V hV i).val = g V hV i) ∧
    (∀ g : RangedHashFunction I B,
      (μ.map family) g = ∑' s, if g = family s then μ s else 0) ∧
    (f.IsMonotone ↔ ∀ (V W : Set B) (hV : V.Nonempty) (hW : W.Nonempty),
      V ⊆ W → ∀ i : I, (f W hW i).val ∈ V → (f V hV i).val = (f W hW i).val) ∧
    (∀ (n : ℕ) (rank : I → B ≃ Fin n),
      f = ofRanks rank ↔ ∀ (V : Set B) (hV : V.Nonempty) (i : I) (b : B),
        (f V hV i).val = b ↔ b ∈ V ∧ ∀ c ∈ V, rank i b ≤ rank i c)

end Cslib.Algorithms.Lean.RangedHashFunction
