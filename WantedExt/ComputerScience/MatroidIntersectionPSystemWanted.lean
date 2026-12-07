/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Matroid.PSystem
public import Mathlib.Combinatorics.Matroid.Basic

/-! # Intersections of k matroids are k-systems -/

namespace MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted

/-- **Intersections of k matroids are k-systems, and the blocked-set characterization of
p-systems.** Let `E` be a finite ground set and `M : Fin k → Matroid α` a family of `k ≥ 1`
matroids, all with ground set `↑E`. Then the family of sets contained in `E` and independent
in every `M i` is a `k`-system on `E` in the sense of `Finset.IsPSystem`: it contains `∅`, is
closed under subsets, and any two members maximal within one `Y ⊆ E` have sizes within a
factor of `k`. The case `k = 1` says every matroid is a `1`-system. The hypothesis `1 ≤ k` is
from the source; the `k = 0` bound would be false.

More generally, for an independence family `𝓘` on `E` (containing `∅`, closed under subsets,
contained in `E`) and `p ≥ 1`, `E.IsPSystem 𝓘 p` holds if and only if every independent set
blocked in `Y` (no element of `Y` outside it extends it within `𝓘`) has size at least `1/p`
times every independent subset of `Y`, stated multiplicatively as `I.card ≤ p * A.card`.

Sources: T. A. Jenkyns, *The Efficacy of the “Greedy” Algorithm*, Proceedings of the 7th
Southeastern Conference on Combinatorics, Graph Theory and Computing (1976), pp. 341–350;
Gruia Călinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák, *Maximizing a Monotone
Submodular Function Subject to a Matroid Constraint*, SIAM Journal on Computing 40(6)
(2011), Appendix B, p. 1762. -/
public theorem_wanted isPSystem_matroidIntersection
    {α : Type*} [DecidableEq α] (E : Finset α) (k : ℕ) (hk : 1 ≤ k)
    (M : Fin k → Matroid α) (hE : ∀ i, (M i).E = ↑E) :
    E.IsPSystem {I | I ⊆ E ∧ ∀ i, (M i).Indep (I : Set α)} k ∧
    ∀ (𝓘 : Set (Finset α)) (p : ℕ), ∅ ∈ 𝓘 → IsLowerSet 𝓘 → 𝓘 ⊆ Set.Iic E →
      1 ≤ p → (E.IsPSystem 𝓘 p ↔ ∀ (Y : Finset α), Y ⊆ E → ∀ A I : Finset α,
        (A ∈ 𝓘 ∧ A ⊆ Y ∧ ∀ e ∈ Y \ A, insert e A ∉ 𝓘) → (I ∈ 𝓘 ∧ I ⊆ Y) →
        I.card ≤ p * A.card)

end MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted
