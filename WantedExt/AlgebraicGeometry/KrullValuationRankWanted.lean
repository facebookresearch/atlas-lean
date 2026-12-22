/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rank of a Krull valuation and correspondence with convex subgroups

For a Krull valuation `v` on a field `K` with value group `Γ_v` and valuation ring `O_v`, the
prime ideals of `O_v` are in order-reversing bijection with the convex subgroups of `Γ_v`, by
`p ↦ Δ_p`, and with the valuation overrings of `O_v`, by `p ↦ (O_v)_p`, whose value group is
`Γ_v / Δ_p`; convex subgroups and valuation overrings therefore correspond order-preservingly.
The rank of `v` is the order type of the set of nonzero prime ideals of `O_v`, which the
correspondence reverses into the order type of the proper convex subgroups of `Γ_v`; its
cardinality is the Krull dimension of `O_v`, and `v` has rank one exactly when `Γ_v` is
nontrivial and Archimedean, equivalently embeds order-preservingly into `(ℝ, +)`.
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.KrullValuationRankWanted

variable {K : Type*} [Field K] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

def IsConvexAddSubgroup (Δ : AddSubgroup Γ) : Prop :=
  ∀ γ δ : Γ, δ ∈ Δ → 0 ≤ γ → γ ≤ δ → γ ∈ Δ

def idealValues (v : AddValuation K (WithTop Γ)) {A : ValuationSubring K} (p : Ideal A) : Set Γ :=
  {γ : Γ | ∃ x : A, x ∈ p ∧ (x : K) ≠ 0 ∧ v (x : K) = (γ : WithTop Γ)}

def convexSubgroupOfPrime (v : AddValuation K (WithTop Γ)) {A : ValuationSubring K}
    (p : Ideal A) : Set Γ :=
  {γ : Γ | γ ∉ idealValues v p ∧ -γ ∉ idealValues v p}

/-- **Rank of a Krull valuation and correspondence with convex subgroups.** Let `K` be a field,
let `(Γ, +, ≤)` be a totally ordered abelian group (`AddCommGroup Γ`, `LinearOrder Γ` and
`IsOrderedAddMonoid Γ`, so that the order is translation invariant), and let `v` be a Krull
valuation on `K` with values in `Γ ∪ {∞}` (`AddValuation K (WithTop Γ)`, so `v 0 = ∞`, `v 1 = 0`,
`v (x * y) = v x + v y` and `min (v x) (v y) ≤ v (x + y)`, where `∞` is `⊤`) that takes every
value in `Γ` (`hv`), so `Γ` is the value group `Γ_v` of `v`. Let `O_v` be the valuation ring of
`v`: the valuation subring `A` of `K` with `x ∈ A` if and only if `v x ≥ 0` (`hA`; this includes
`x = 0`, since `v 0 = ∞ ≥ 0`). Prime ideals of `O_v` are the points of `PrimeSpectrum A`, ordered
by inclusion of ideals, and the valuation overrings of `O_v` are the valuation subrings `B` of
`K` with `A ≤ B`; `(O_v)_p` is `A.ofPrime p`, the localization of `O_v` at `p` as a valuation
subring of `K`. For an ideal `p` of `O_v`, `v(p \ {0})` is `idealValues v p`, the set of values
of the nonzero elements of `p`, and `Δ_p` is
`convexSubgroupOfPrime v p = {γ ∈ Γ : γ ∉ v(p \ {0}) and -γ ∉ v(p \ {0})}`. A subgroup `Δ` of `Γ`
is convex, or isolated, when `0 ≤ γ ≤ δ` with `δ ∈ Δ` implies `γ ∈ Δ` (`IsConvexAddSubgroup`).

The statement is the conjunction of ten parts.

1. For every prime ideal `p` of `O_v`, `Δ_p` is (the underlying set of) a convex subgroup of
`Γ_v`.

2. Every convex subgroup of `Γ_v` is `Δ_p` for some prime ideal `p` of `O_v`.

3. `p ⊆ q` if and only if `Δ_q ⊆ Δ_p`. With parts 1 and 2 this is the page's order-reversing
bijection `p ↦ Δ_p` between the prime ideals of `O_v` and the convex subgroups of `Γ_v`: the
equivalence gives both directions of the order reversal, and with them injectivity.

4. A valuation subring `B` of `K` contains `O_v` if and only if `B = (O_v)_p` for some prime
ideal `p` of `O_v`.

5. `p ⊆ q` if and only if `(O_v)_q ⊆ (O_v)_p`. With part 4 this is the page's order-reversing
bijection `p ↦ (O_v)_p` between the prime ideals of `O_v` and the valuation overrings of `O_v`.

6. The set of values of the units of `(O_v)_p` is exactly `Δ_p`. This is the page's clause that
the value group of `(O_v)_p` is `Γ_v / Δ_p`: `v` carries `Kˣ` onto `Γ_v` with kernel the units
of `O_v`, the value group of a valuation subring `B` of `K` is `Kˣ / Bˣ` ordered by `[x] ≥ 0`
exactly for `x ∈ B`, and so this part says that the valuation of `(O_v)_p` is `v` followed by
the quotient map `Γ_v → Γ_v / Δ_p`. The quotient ordered group itself is not constructed here.

7. `Δ_p ⊆ Δ_q` if and only if `(O_v)_p ⊆ (O_v)_q`: the bijection between the convex subgroups of
`Γ_v` and the valuation overrings of `O_v` that parts 1 to 5 give is order-preserving.

8. The Krull dimension of `O_v` (`ringKrullDim`, valued in `WithBot ℕ∞`) is the number of
nonzero prime ideals of `O_v` (`ENat.card`, which is `⊤` when there are infinitely many). This
is the page's rank of `v` in its cardinality form; the order type of the set of nonzero prime
ideals, which the page gives as the definition of the rank and which parts 1 to 3 reverse into
the source's order type of the proper convex subgroups of `Γ_v`, is not expressed here.

9. `v` has rank one, that is `O_v` has exactly one nonzero prime ideal, if and only if `Γ_v` is
nontrivial and Archimedean (`Archimedean Γ`: for every `x : Γ` and every `y > 0` there is a
natural number `n` with `x ≤ n • y`).

10. `Γ_v` is Archimedean if and only if `Γ_v` embeds order-preservingly into `(ℝ, +)`, written
as an additive group homomorphism `Γ →+ ℝ` that is strictly monotone, hence injective and
order-reflecting as well as order-preserving. This part is stated for every totally ordered
abelian group, the trivial one included, and the page gives it as a restatement of the
Archimedean property in part 9.

Source: [A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics,
Springer, 2005](https://doi.org/10.1007/3-540-30035-X), Section 2.1, p. 26, whose text is
public in the publisher's preview of the chapter's first two pages: it defines a convex
subgroup exactly as above; it defines the rank of an ordered abelian group as the order type of
the collection of its proper convex subgroups, so that rank one says `{0}` is the only proper
convex subgroup; it defines an Archimedean ordering in the form `Archimedean Γ` states; it
records that an Archimedean ordered group has no nontrivial proper convex subgroup and that
every subgroup of `(ℝ, +)` is Archimedean; and its Proposition 2.1.1 is that an ordered abelian
group has rank one exactly when it is order-isomorphic to a nontrivial subgroup of `(ℝ, +)`
with the ordering induced from `ℝ`. Parts 9
and 10 are that material read through parts 1 to 3, which match the nonzero prime ideals of
`O_v` with the proper convex subgroups of `Γ_v`; part 10 also covers the trivial group, where
the zero homomorphism is strictly monotone, and takes an order-isomorphism onto a nontrivial
subgroup of `(ℝ, +)` as a strictly monotone homomorphism into `(ℝ, +)`. Section 2.3,
Theorem 2.3.4, pp. 42–44 (not read; unverified), for parts 1 to 8: that section is not public,
and its text was not read; the book's public table of contents puts Section 2.1 at pp. 25–30
and Section 2.3, "Dependent Valuations – Induced Topology", at pp. 42–47. -/
theorem_wanted krull_valuation_rank_and_convex_subgroups
    (v : AddValuation K (WithTop Γ)) (A : ValuationSubring K)
    (hv : ∀ γ : Γ, ∃ x : K, v x = (γ : WithTop Γ)) (hA : ∀ x : K, x ∈ A ↔ 0 ≤ v x) :
    (∀ p : PrimeSpectrum A, ∃ Δ : AddSubgroup Γ,
        (Δ : Set Γ) = convexSubgroupOfPrime v p.asIdeal ∧ IsConvexAddSubgroup Δ) ∧
    (∀ Δ : AddSubgroup Γ, IsConvexAddSubgroup Δ →
        ∃ p : PrimeSpectrum A, convexSubgroupOfPrime v p.asIdeal = (Δ : Set Γ)) ∧
    (∀ p q : PrimeSpectrum A,
        p ≤ q ↔ convexSubgroupOfPrime v q.asIdeal ⊆ convexSubgroupOfPrime v p.asIdeal) ∧
    (∀ B : ValuationSubring K, A ≤ B ↔ ∃ p : PrimeSpectrum A, A.ofPrime p.asIdeal = B) ∧
    (∀ p q : PrimeSpectrum A, p ≤ q ↔ A.ofPrime q.asIdeal ≤ A.ofPrime p.asIdeal) ∧
    (∀ p : PrimeSpectrum A,
        {γ : Γ | ∃ u : Kˣ, u ∈ (A.ofPrime p.asIdeal).unitGroup ∧ v (u : K) = (γ : WithTop Γ)} =
          convexSubgroupOfPrime v p.asIdeal) ∧
    (∀ p q : PrimeSpectrum A,
        convexSubgroupOfPrime v p.asIdeal ⊆ convexSubgroupOfPrime v q.asIdeal ↔
          A.ofPrime p.asIdeal ≤ A.ofPrime q.asIdeal) ∧
    ringKrullDim A = ((ENat.card {p : PrimeSpectrum A // p.asIdeal ≠ ⊥} : ℕ∞) : WithBot ℕ∞) ∧
    ((∃! p : PrimeSpectrum A, p.asIdeal ≠ ⊥) ↔ Nontrivial Γ ∧ Archimedean Γ) ∧
    (Archimedean Γ ↔ ∃ f : Γ →+ ℝ, StrictMono f)

end WantedExt.AlgebraicGeometry.KrullValuationRankWanted
