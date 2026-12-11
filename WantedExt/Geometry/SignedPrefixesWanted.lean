/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Signed prefixes and bounded orderings
-/

@[expose] public section

namespace MathlibExt.Geometry.SignedPrefixesWanted

open scoped BigOperators

/-- **Signed prefixes imply bounded orderings.** Let a nonempty indexed family of vectors in
a real normed vector space have total sum zero, and let `B ≥ 0`. Suppose that for every
permutation there is one choice of signs in `{−1, 1}` bounding the norm of every signed
prefix by `B`. Then some permutation has every unsigned prefix bounded by the same `B`.
Prefix lengths include both zero and the size of the family.

Source: Sergei Chobanyan, Levon Chobanyan, Zaza Gorgadze, and Giorgi Ghlonti,
*An Algorithm for Finding a Near-Optimal Rearrangement in the Steinitz Functional*,
Bulletin of TICMI 27(1), 21–27 (2023), Theorem 2.1 and Remark 1, p. 22. -/
theorem_wanted exists_ordering_of_signed_prefixes
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (hN : 1 ≤ N) (x : Fin N → E) (hsum : ∑ i, x i = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hsigned : ∀ π : Equiv.Perm (Fin N), ∃ ε : Fin N → ℝ,
      (∀ i, ε i = -1 ∨ ε i = 1) ∧
      ∀ k : ℕ, k ≤ N →
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), ε i • x (π i)‖ ≤ B) :
    ∃ σ : Equiv.Perm (Fin N), ∀ k : ℕ, k ≤ N →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), x (σ i)‖ ≤ B

end MathlibExt.Geometry.SignedPrefixesWanted
