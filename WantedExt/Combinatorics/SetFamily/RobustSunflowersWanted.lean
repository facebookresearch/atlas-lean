/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Robust sunflowers

Robust sunflowers, the sunflowers they contain, and the near-sharpness of the robust sunflower
bound.

Sources:
R. Alweiss, S. Lovett, K. Wu and J. Zhang, "Improved bounds for the sunflower lemma", Annals of
Mathematics 194 (2021), arXiv:1908.08483v3, Definitions 1.5 and 1.7, Lemma 1.8 and Lemma 3.1.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace MathlibExt.Combinatorics.RobustSunflowersWanted

open Finset

/-!
# Robust sunflowers

For a family `F` of subsets of a finite ground type `X`, the kernel is the intersection
`F.inf id` of its members (all of `X` for the empty family). The family is an `(α, β)`-robust
sunflower (`IsRobustSunflower`) when `0 < α, β < 1`, the kernel is not a member, and a random
subset `W` of `X` that contains each element independently with probability `α` contains the
petal `A \ K` of some member `A` with probability greater than `1 - β`. The probability is the
explicit sum of the weights `α ^ |W| * (1 - α) ^ (|X| - |W|)` over the subsets `W` with this
property.

A `(1 / r, 1 / r)`-robust sunflower contains `r` members with pairwise disjoint petals
(`exists_pairwise_disjoint_petals_of_isRobustSunflower`), and there are large uniform families
without `(1 / 2, 1 / 2)`-robust sunflowers (`exists_uniform_family_not_isRobustSunflower`).
-/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Robust sunflower.** Let `X` be a finite type and `F` a finite family of subsets of `X`, with
kernel `K = F.inf id`, the intersection of all members of `F` (all of `X` when `F` is empty). For
real numbers `α` and `β`, `F` is an `(α, β)`-robust sunflower when `0 < α < 1`, `0 < β < 1`,
`K ∉ F`, and
`1 - β < ∑ W, α ^ |W| * (1 - α) ^ (|X| - |W|)`, the sum over the subsets `W` of `X` for which some
member `A ∈ F` has `A \ K ⊆ W`.

The sum is the probability that a random subset `W` of `X`, containing each element of `X`
independently with probability `α`, contains the petal `A \ K` of some member `A`. Whether `W`
contains a petal depends only on `W ∩ ⋃ F`, so this probability does not depend on the ground
type chosen to contain the members.

Source: R. Alweiss, S. Lovett, K. Wu and J. Zhang, *Improved bounds for the sunflower lemma*,
Annals of Mathematics 194 (2021), arXiv:1908.08483v3, Definition 1.7 (robust sunflower: the kernel
is not a member and the link at the kernel is `(α, β)`-satisfying) with Definition 1.5 (a family is
`(α, β)`-satisfying when an `α`-biased random subset contains one of its members with probability
greater than `1 - β`). The name quasi-sunflower is Rossman's. -/
def IsRobustSunflower (α β : ℝ) (F : Finset (Finset X)) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ F.inf id ∉ F ∧
    1 - β < ∑ W ∈ (univ : Finset (Finset X)).filter (fun W => ∃ A ∈ F, A \ F.inf id ⊆ W),
      α ^ W.card * (1 - α) ^ (Fintype.card X - W.card)

/-- **Robust sunflowers contain sunflowers.** Let `X` be a finite type, `r` a natural number and
`F` a finite family of subsets of `X` that is a `(1 / r, 1 / r)`-robust sunflower
(`IsRobustSunflower`), with kernel `K = F.inf id`. Then `F` contains `r` members whose petals
`A \ K` are pairwise disjoint: a subfamily `S ⊆ F` with `|S| = r` such that `A \ K` and `B \ K`
are disjoint for distinct `A, B ∈ S`. These `r` members form an `r`-sunflower.

For `r ≤ 1` the hypothesis fails, since `IsRobustSunflower` requires `0 < 1 / r < 1`.

Source: R. Alweiss, S. Lovett, K. Wu and J. Zhang, *Improved bounds for the sunflower lemma*,
Annals of Mathematics 194 (2021), arXiv:1908.08483v3, Lemma 1.8 and its proof (which finds `r`
pairwise disjoint sets in the link at the kernel, Lemma 1.6, and adds the kernel back). -/
public theorem_wanted exists_pairwise_disjoint_petals_of_isRobustSunflower (r : ℕ)
    (F : Finset (Finset X)) (hF : IsRobustSunflower (1 / r) (1 / r) F) :
    ∃ S ⊆ F, S.card = r ∧
      (S : Set (Finset X)).Pairwise (fun A B => Disjoint (A \ F.inf id) (B \ F.inf id))

/-- **The robust sunflower bound is sharp up to lower-order terms.** Two statements.

First, there is `ℓ₀` such that for every `ℓ ≥ ℓ₀` some finite family `F` of `ℓ`-element subsets
of a finite set `Fin n` has at least `(log₂ ℓ / 8) ^ (ℓ - √ℓ)` members and no subfamily `G ⊆ F`
that is a `(1 / 2, 1 / 2)`-robust sunflower (`IsRobustSunflower`).

Second, for all `0 < α < 1`, `0 < β < 1` and `η > 0`, the threshold cannot be lowered to
`(log ℓ) ^ (ℓ (1 - η))` (natural logarithm): there is no `ℓ₀` such that for every `ℓ ≥ ℓ₀` every
finite family of `ℓ`-element subsets of a finite set `Fin n` with more than
`(log ℓ) ^ (ℓ (1 - η))` members contains an `(α, β)`-robust sunflower.

Powers with real exponents are `Real.rpow`. Families over an arbitrary finite ground set are
represented, up to relabelling, by families over `Fin n`.

Source: R. Alweiss, S. Lovett, K. Wu and J. Zhang, *Improved bounds for the sunflower lemma*,
Annals of Mathematics 194 (2021), arXiv:1908.08483v3, Lemma 3.1 (a family of the stated size
without a `(1 / 2, 1 / 2)`-robust sunflower, for `w` sufficiently large) and the remark after
Theorem 1.9 that the bound `(log w) ^ (w (1 + o(1)))` is sharp for fixed `α, β`, which Section 3
supports with the construction for `α = β = 1 / 2` and says can be modified for other constants.
The source does not prove the second statement for constants other than `1 / 2`. -/
public theorem_wanted exists_uniform_family_not_isRobustSunflower :
    (∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, A.card = ℓ) ∧
      (Real.logb 2 ℓ / 8) ^ ((ℓ : ℝ) - Real.sqrt ℓ) ≤ (F.card : ℝ) ∧
      ∀ G ⊆ F, ¬ IsRobustSunflower (1 / 2) (1 / 2) G) ∧
    ∀ α β η : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 < η →
      ¬ ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
        (∀ A ∈ F, A.card = ℓ) → Real.log ℓ ^ ((ℓ : ℝ) * (1 - η)) < (F.card : ℝ) →
          ∃ G ⊆ F, IsRobustSunflower α β G

end MathlibExt.Combinatorics.RobustSunflowersWanted
