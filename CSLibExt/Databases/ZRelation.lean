/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.KRelation
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring

/-!
# Z-relations and delta rules for incremental maintenance

A `ℤ`-relation is a `K`-relation with integer coefficients: a finitely supported function from
tuples to `ℤ`, an abelian group under pointwise addition. Bags (`ℕ`-relations) embed by casting the
multiplicities and sets by their indicator functions. Selection, projection and union of the
positive algebra are additive, so the change of their output is their value on the change of
their input; join multiplies coefficients, so it is additive in each argument and its change has
three terms. Duplicate elimination, which keeps multiplicity `1` for positive multiplicities and
`0` otherwise, is not additive.

Source: M. Budiu, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic incremental view
maintenance for rich query languages*, VLDB 2023, arXiv:2203.16684, §4.1 and Definition 4.3.
-/

@[expose] public section

namespace Cslib.Databases

open KRelation

variable {A : Type*}

local notation "Rows(" D ", " S ")" => Subtype (Tuple.IsOver (D := D) S)

/-- **Duplicate elimination on `ℤ`-relations.** The `ℤ`-relation that gives coefficient `1` to
each tuple of positive coefficient and `0` to every other tuple. -/
noncomputable def ZRelation.distinct {D : Type*} {S : Finset A} (r : KRelation D ℤ S) :
    KRelation D ℤ S :=
  Finsupp.mapRange (fun n : ℤ => if 0 < n then 1 else 0) (by simp) r

/-- **Z-relations and delta rules for incremental maintenance.** For `ℤ`-relations on finite
headings `S` and `T`, with the operations of the positive algebra:

1. bags embed: casting multiplicities is injective from `ℕ`-relations to `ℤ`-relations, with image
   the `ℤ`-relations with nonnegative coefficients;
2. sets embed: sending a finite set of tuples to its indicator is injective, with image the
   `ℤ`-relations with coefficients in `{0, 1}`;
3. selection, projection and union are additive, so for a change `ΔR`,
   `Q(R + ΔR) - Q(R) = Q(ΔR)`;
4. join is additive in each argument:
   `(R + ΔR) ⋈ (S + ΔS) - R ⋈ S = ΔR ⋈ S + R ⋈ ΔS + ΔR ⋈ ΔS`; and
5. duplicate elimination is not additive on any heading with a tuple.

The abelian group of `ℤ`-relations under pointwise addition is Mathlib's group of finitely
supported functions.

Source: M. Budiu, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic incremental view
maintenance for rich query languages*, VLDB 2023, arXiv:2203.16684, §4.1 and Definition 4.3. -/
theorem ZRelation.deltaRules [DecidableEq A] {D : Type*} {S T : Finset A} :
    (Function.Injective (Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero :
        KRelation D ℕ S → KRelation D ℤ S) ∧
      Set.range (Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero :
        KRelation D ℕ S → KRelation D ℤ S) = {r | ∀ t, 0 ≤ r t}) ∧
    (Function.Injective (fun X : Finset (Rows(D, S)) => ∑ t ∈ X, Finsupp.single t (1 : ℤ)) ∧
      Set.range (fun X : Finset (Rows(D, S)) => ∑ t ∈ X, Finsupp.single t (1 : ℤ)) =
        {r | ∀ t, r t = 0 ∨ r t = 1}) ∧
    (∀ (p : Rows(D, S) → Prop) (R ΔR : KRelation D ℤ S),
      (positiveAlgebra A D ℤ).select p (R + ΔR) - (positiveAlgebra A D ℤ).select p R =
        (positiveAlgebra A D ℤ).select p ΔR) ∧
    (∀ (h : T ⊆ S) (R ΔR : KRelation D ℤ S),
      (positiveAlgebra A D ℤ).project h (R + ΔR) - (positiveAlgebra A D ℤ).project h R =
        (positiveAlgebra A D ℤ).project h ΔR) ∧
    (∀ R ΔR R' ΔR' : KRelation D ℤ S,
      (positiveAlgebra A D ℤ).union (R + ΔR) (R' + ΔR') - (positiveAlgebra A D ℤ).union R R' =
        (positiveAlgebra A D ℤ).union ΔR ΔR') ∧
    (∀ (R ΔR : KRelation D ℤ S) (R' ΔR' : KRelation D ℤ T),
      (positiveAlgebra A D ℤ).join (R + ΔR) (R' + ΔR') - (positiveAlgebra A D ℤ).join R R' =
        (positiveAlgebra A D ℤ).join ΔR R' + (positiveAlgebra A D ℤ).join R ΔR' +
          (positiveAlgebra A D ℤ).join ΔR ΔR') ∧
    ∀ _t : Rows(D, S), ¬ ∀ R ΔR : KRelation D ℤ S,
      ZRelation.distinct (R + ΔR) - ZRelation.distinct R = ZRelation.distinct ΔR := by
  classical
  have hind : ∀ (X : Finset (Rows(D, S))) (t : Rows(D, S)),
      (∑ u ∈ X, Finsupp.single u (1 : ℤ)) t = if t ∈ X then 1 else 0 := by
    intro X t
    induction X using Finset.induction_on with
    | empty => simp
    | insert a X ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
      by_cases h1 : a = t
      · subst h1
        simp [ha]
      · by_cases h2 : t ∈ X
        · simp [h1, h2]
        · simp [h1, h2, Ne.symm h1]
  refine ⟨⟨fun r s h => ?_, ?_⟩, ⟨fun X Y h => ?_, ?_⟩, fun p R ΔR => ?_, fun h R ΔR => ?_,
    fun R ΔR R' ΔR' => ?_, fun R ΔR R' ΔR' => ?_, fun t hlin => ?_⟩
  · ext t
    have := congrArg (fun f => f t) h
    simpa using this
  · ext r
    constructor
    · rintro ⟨s, rfl⟩ t
      simp
    · intro hr
      refine ⟨Finsupp.mapRange Int.toNat (by simp) r, ?_⟩
      ext t
      simp [Int.toNat_of_nonneg (hr t)]
  · ext t
    have := congrArg (fun f => f t) h
    simp only [hind] at this
    by_cases hX : t ∈ X <;> by_cases hY : t ∈ Y <;> simp_all
  · ext r
    constructor
    · rintro ⟨X, rfl⟩ t
      rw [hind]
      split_ifs <;> simp
    · intro hr
      refine ⟨r.support, ?_⟩
      ext t
      rw [hind]
      by_cases ht : t ∈ r.support
      · simp only [ht, ↓reduceIte]
        rcases hr t with h0 | h1
        · exact absurd h0 (Finsupp.mem_support_iff.mp ht)
        · exact h1.symm
      · simp only [ht, ↓reduceIte]
        exact (Finsupp.notMem_support_iff.mp ht).symm
  · ext t
    simp only [Finsupp.coe_sub, Pi.sub_apply, select_apply, Finsupp.coe_add, Pi.add_apply]
    split_ifs <;> ring
  · change Finsupp.mapDomain (onSubheading h) (R + ΔR) - Finsupp.mapDomain (onSubheading h) R =
      Finsupp.mapDomain (onSubheading h) ΔR
    rw [Finsupp.mapDomain_add, add_sub_cancel_left]
  · ext t
    simp only [Finsupp.coe_sub, Pi.sub_apply, union_apply, Finsupp.coe_add, Pi.add_apply]
    ring
  · ext t
    simp only [Finsupp.coe_sub, Pi.sub_apply, join_apply, Finsupp.coe_add, Pi.add_apply]
    ring
  · have := congrArg (fun f => f t) (hlin (Finsupp.single t 1) (Finsupp.single t 1))
    simp [ZRelation.distinct] at this

end Cslib.Databases
