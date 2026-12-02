/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement is adapted from OpenAI's `openai/math`, file
`lean/ComparatorChallenges/EgyptianFractions.lean`, revision
`3344da59991ed94f9ba711217b29c1d760badfa6`, under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). The source has no individual author or copyright
notice. Authors: OpenAI (project attribution in `lean/formalization.yaml`). No proof is copied.
-/

module

public import Mathlib.Order.Lattice.Nat
public import MathlibExt.NumberTheory.EgyptianFraction
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.NumberTheory.ShortEgyptianFractionsGreedy

/-!
# The minimum length of an Egyptian expansion is attained

For a proper positive rational, the infimum of the lengths of strictly increasing Egyptian
expansions is itself an expansion length. The denominators are at least two and the sum is in `ℚ`.
The input need not be reduced.

## References

* OpenAI, [`EgyptianFractions.lean`, expansion and length definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L11-L23)
  and [the minimum theorem statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L48-L54).
-/

@[expose] public section

open scoped BigOperators

namespace EgyptianFraction

/-- The lengths of strictly increasing denominator tuples with reciprocal sum `q`.
Every denominator is at least two, as required by `IsStrictEgyptian`. -/
def expansionLengths (q : ℚ) : Set ℕ :=
  {k | ∃ n : Fin k → ℕ, IsStrictEgyptian n ∧ (∑ i, (1 : ℚ) / n i) = q}

/-- The natural infimum of the lengths of Egyptian expansions of `a / b`. -/
noncomputable def egyptianLength (a b : ℕ) : ℕ :=
  sInf (expansionLengths ((a : ℚ) / b))

private theorem expansionLengths_nonempty {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (expansionLengths ((a : ℚ) / b)).Nonempty := by
  obtain ⟨ns, hinc, htwo, hsum⟩ := exists_expansion_of_proper_rational a b ha hab
  let n : Fin ns.length → ℕ := fun i ↦ ns[i.val]
  refine ⟨ns.length, n, ⟨?_, ?_⟩, ?_⟩
  · exact fun i ↦ htwo (n i) (List.getElem_mem i.isLt)
  · intro i j hij
    exact List.pairwise_iff_getElem.mp hinc i.val j.val i.isLt j.isLt hij
  · let reciprocal : ℕ → ℚ := fun d ↦ (1 : ℚ) / d
    change (∑ i, reciprocal (n i)) = (a : ℚ) / b
    rw [← Fin.sum_ofFn]
    have hlist : List.ofFn n = ns := List.ofFn_getElem
    have hmap : List.ofFn (fun i ↦ reciprocal (n i)) = ns.map reciprocal :=
      (List.map_ofFn (f := n) (g := reciprocal)).symm.trans (congrArg (List.map reciprocal) hlist)
    have hcast : ns.flatMap (fun (d : ℕ) ↦ [(d : ℚ)]) =
        ns.map (fun (d : ℕ) ↦ (d : ℚ)) := List.map_eq_flatMap.symm
    change ((ns.flatMap (fun (d : ℕ) ↦ [(d : ℚ)])).map (fun (d : ℚ) ↦ 1 / d)).sum = _ at hsum
    refine (congrArg List.sum hmap).trans ?_
    simpa only [hcast, List.map_map, Function.comp_def, reciprocal] using hsum

/-- **The minimum Egyptian length is attained.** If `1 ≤ a < b`, the natural infimum of
Egyptian expansion lengths of `a / b` is an expansion length, and it is at most the length of
every strictly increasing Egyptian expansion of the same rational. No coprimality is assumed.

Source: OpenAI, [`OAI.Problem337.egyptian_length_is_minimum`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L48-L54). -/
theorem egyptian_length_is_minimum {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    IsLeast (expansionLengths ((a : ℚ) / b)) (egyptianLength a b) :=
  ⟨Nat.sInf_mem (expansionLengths_nonempty ha hab), fun _ hk ↦ Nat.sInf_le hk⟩

end EgyptianFraction
