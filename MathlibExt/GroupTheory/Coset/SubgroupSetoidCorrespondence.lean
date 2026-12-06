/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Overgroups of a subgroup and left-invariant equivalence relations

Subgroups `K` containing a subgroup `H` correspond bijectively to equivalence relations `P` on `G`
that are left-invariant (`a ~ b → g * a ~ g * b`) and relate `1` to every element of `H`: send `K`
to `a ~ b ↔ a⁻¹ * b ∈ K` (the relation `QuotientGroup.leftRel K`) and `P` to the class of `1`.
The correspondence is an order isomorphism.

## Main results

* `Subgroup.exists_equiv_leftInvariant_setoid`: the correspondence and its monotonicity.
-/

@[expose] public section

namespace Subgroup

/-- The subgroups of `G` containing `H` correspond to the left-invariant equivalence relations on
`G` relating `1` to every element of `H`, by an equivalence that preserves and reflects order. -/
theorem exists_equiv_leftInvariant_setoid (G : Type*) [Group G] (H : Subgroup G) :
    ∃ e : {K : Subgroup G // H ≤ K} ≃
        {P : Setoid G // (∀ g {a b}, P.r a b → P.r (g * a) (g * b)) ∧ ∀ h : G, h ∈ H → P.r 1 h},
      ∀ K L, K.1 ≤ L.1 ↔ ∀ a b : G, (e K).1.r a b → (e L).1.r a b := by
  have setoid_ext :
      ∀ {P Q : Setoid G}, (∀ a b, P.r a b ↔ Q.r a b) → P = Q := by
    intro P Q h
    cases P with
    | mk prel piseqv =>
      cases Q with
      | mk qrel qiseqv =>
        have hrel : prel = qrel := by
          funext a b
          exact propext (h a b)
        subst qrel
        rfl
  let e : {K : Subgroup G // H ≤ K} ≃
      {P : Setoid G //
        (∀ g {a b}, P.r a b → P.r (g * a) (g * b)) ∧
          ∀ h : G, h ∈ H → P.r 1 h} :=
    { toFun := fun K =>
        ⟨
          { r := fun a b => a⁻¹ * b ∈ K.1
            iseqv := {
              refl := by
                intro a
                simp
              symm := by
                intro a b hab
                have h := K.1.inv_mem hab
                simpa using h
              trans := by
                intro a b c hab hbc
                have h := K.1.mul_mem hab hbc
                simpa [mul_assoc] using h
            } },
          by
            constructor
            · intro g a b hab
              change (g * a)⁻¹ * (g * b) ∈ K.1
              simpa [mul_assoc] using hab
            · intro h hh
              change 1⁻¹ * h ∈ K.1
              simpa using K.2 hh
        ⟩
      invFun := fun P =>
        ⟨
          { carrier := {g | P.1.r 1 g}
            one_mem' := P.1.iseqv.refl 1
            mul_mem' := by
              intro a b ha hb
              apply P.1.iseqv.trans ha
              simpa using P.2.1 a hb
            inv_mem' := by
              intro a ha
              apply P.1.iseqv.symm
              simpa using P.2.1 (a⁻¹) ha },
          by
            intro h hh
            exact P.2.2 h hh
        ⟩
      left_inv := by
        intro K
        apply Subtype.ext
        apply Subgroup.ext
        intro g
        change (1 : G)⁻¹ * g ∈ K.1 ↔ g ∈ K.1
        simp
      right_inv := by
        intro P
        apply Subtype.ext
        apply setoid_ext
        intro a b
        change P.1.r 1 (a⁻¹ * b) ↔ P.1.r a b
        constructor
        · intro hab
          have h := P.2.1 a hab
          simpa [mul_assoc] using h
        · intro hab
          have h := P.2.1 (a⁻¹) hab
          simpa [mul_assoc] using h }
  refine ⟨e, ?_⟩
  intro K L
  constructor
  · intro hKL a b hab
    have hk : a⁻¹ * b ∈ K.1 := by
      change a⁻¹ * b ∈ K.1 at hab
      exact hab
    change a⁻¹ * b ∈ L.1
    exact hKL hk
  · intro hrel g hg
    have hk : (e K).1.r 1 g := by
      change 1⁻¹ * g ∈ K.1
      simpa using hg
    have hl := hrel 1 g hk
    change 1⁻¹ * g ∈ L.1 at hl
    simpa using hl

end Subgroup
