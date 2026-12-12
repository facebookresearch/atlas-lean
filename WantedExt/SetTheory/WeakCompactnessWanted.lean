/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.Mahlo
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.Measurable
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.TreeProperty
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.WeaklyCompact
public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation

/-!
# Weak compactness

Wanted statements about weakly compact cardinals: their characterizations by inaccessibility
together with the linear order property or the tree property, and by partition relations;
stationary reflection at a weakly compact cardinal; weakly compact cardinals are Mahlo; and
measurable cardinals are weakly compact.

`MetaMathlibExt.IsWeaklyCompact` is defined for cardinals in universe zero, so every statement
here is about `Cardinal.{0}`.

## References

* J. D. Monk, *Notes on Set Theory*, edition of July 22, 2024, Chapter 26,
  <https://euclid.colorado.edu/~monkd/full.pdf>.
-/

@[expose] public section

open Cardinal

namespace MathlibExt.SetTheory.WeakCompactnessWanted

/-- **Characterizations of weakly compact cardinals.** For every uncountable cardinal `κ` in
universe zero the following are equivalent:

1. `κ` is weakly compact (`MetaMathlibExt.IsWeaklyCompact`, that is `κ → (κ)²₂`);
2. `κ` is inaccessible and has the linear order property: every linear order of cardinality
   `κ` has a subset order-isomorphic to `κ` (as the initial ordinal `κ.ord`) or to the reverse
   of `κ`;
3. `κ` is inaccessible and has the tree property (`MetaMathlibExt.HasTreeProperty`);
4. `κ → (κ)²_λ` for every cardinal `λ` with `1 < λ < κ`, that is
   `MetaMathlibExt.PartitionRelation κ 2 λ` with every target equal to `κ`.

In particular, by the implication from the first condition to the third, every weakly compact
cardinal is inaccessible.

Source: J. D. Monk, *Notes on Set Theory* (2024), Chapter 26: the definitions of weak
compactness, of the tree property and of the linear order property before Lemma 26.6, and
Theorem 26.7, which proves the four conditions equivalent for every uncountable cardinal. -/
theorem_wanted isWeaklyCompact_tfae {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) :
    List.TFAE
      [MetaMathlibExt.IsWeaklyCompact κ,
        κ.IsInaccessible ∧
          ∀ (L : Type) [LinearOrder L], #L = κ →
            ∃ S : Set L, Nonempty (S ≃o κ.ord.ToType) ∨ Nonempty (S ≃o (κ.ord.ToType)ᵒᵈ),
        κ.IsInaccessible ∧ MetaMathlibExt.HasTreeProperty κ,
        ∀ μ : Cardinal.{0}, 1 < μ → μ < κ → MetaMathlibExt.PartitionRelation κ 2 μ fun _ ↦ κ]

/-- **Measurable cardinals are weakly compact.** Every measurable cardinal `κ` in universe zero
(`MetaMathlibExt.IsMeasurable`) is weakly compact (`MetaMathlibExt.IsWeaklyCompact`).

Source: J. D. Monk, *Notes on Set Theory* (2024), Chapter 26: the definition of measurable
cardinals before Theorem 26.21 (an uncountable cardinal carrying a nonprincipal ultrafilter
closed under intersections of fewer than `κ` members), and Theorem 26.21. -/
theorem_wanted isWeaklyCompact_of_isMeasurable {κ : Cardinal.{0}}
    (hκ : MetaMathlibExt.IsMeasurable κ) : MetaMathlibExt.IsWeaklyCompact κ

/-- **Stationary reflection at a weakly compact cardinal.** Let `κ` be a weakly compact
cardinal in universe zero and let `S` be a stationary set of ordinals below `κ` (as a subset of
`Set.Iio κ.ord`). Then there is a regular cardinal `μ < κ` such that `S ∩ μ`, the set of
ordinals below `μ.ord` that lie in `S`, is stationary in `μ` (as a subset of `Set.Iio μ.ord`).

Source: J. D. Monk, *Notes on Set Theory* (2024), Chapter 26, Lemma 26.10. -/
theorem_wanted exists_isRegular_isStationary_of_isWeaklyCompact {κ : Cardinal.{0}}
    (hκ : MetaMathlibExt.IsWeaklyCompact κ) {S : Set (Set.Iio κ.ord)} (hS : IsStationary S) :
    ∃ μ : Cardinal.{0}, μ.IsRegular ∧ μ < κ ∧
      IsStationary {α : Set.Iio μ.ord | (α : Ordinal) ∈ Subtype.val '' S}

/-- **Weakly compact cardinals are Mahlo.** Every weakly compact cardinal `κ` in universe zero
is Mahlo (`MetaMathlibExt.IsMahlo`): `κ` is inaccessible and the set of inaccessible cardinals
below `κ` is stationary in `κ`.

Source: J. D. Monk, *Notes on Set Theory* (2024), Chapter 26: Theorem 26.11, by which a weakly
compact cardinal is Mahlo in Monk's sense (inaccessible, with the regular cardinals below it
stationary), and Proposition 26.4, by which for an uncountable cardinal this is equivalent to
the stationarity of the set of inaccessible cardinals below it. -/
theorem_wanted isMahlo_of_isWeaklyCompact {κ : Cardinal.{0}}
    (hκ : MetaMathlibExt.IsWeaklyCompact κ) : MetaMathlibExt.IsMahlo κ

end MathlibExt.SetTheory.WeakCompactnessWanted
