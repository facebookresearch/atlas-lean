/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Transfer

/-!
# Infinite finitely generated nilpotent groups map onto `ℤ`

Every infinite finitely generated nilpotent group admits a surjective homomorphism onto the
infinite cyclic group. This is one of the inputs of the inductive step in the proof of Gromov's
theorem on groups of polynomial growth (M. Gromov, *Groups of polynomial growth and expanding
maps*, Publ. Math. IHÉS 53 (1981), 53–73; see also T. Tao, "A proof of Gromov's theorem",
What's new (blog), 2010).

The proof inducts on the nilpotency class through the quotient by the centre. If `N / Z(N)` is
infinite, the inductive hypothesis applies to it. Otherwise the centre `Z(N)` has finite index
`n`, so it is finitely generated (Schreier) and infinite, and the transfer `N → Z(N)`,
`g ↦ gⁿ`, is a homomorphism whose image is an infinite finitely generated abelian group
(were it finite, every central element would have finite order, making the finitely generated
abelian group `Z(N)` finite). By the structure theorem, an infinite finitely generated abelian
group has a free part of positive rank, which maps onto `ℤ`.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.exists_surjective_int_of_isMulCommutative`: an
  infinite finitely generated commutative group maps onto `ℤ`.
* `MathlibExt.GroupTheory.PolynomialGrowth.exists_surjective_int_of_isNilpotent`: an infinite
  finitely generated nilpotent group maps onto `ℤ`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Subgroup

/-- **Infinite finitely generated abelian groups map onto `ℤ`.** Every infinite finitely
generated commutative group `A` admits a surjective homomorphism `A →* Multiplicative ℤ`. -/
theorem exists_surjective_int_of_isMulCommutative {A : Type*} [Group A] [IsMulCommutative A]
    [Group.FG A] [Infinite A] : ∃ φ : A →* Multiplicative ℤ, Function.Surjective φ := by
  let : CommGroup A := { mul_comm := fun a b => (IsMulCommutative.is_comm (M := A)).comm a b }
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Additive A)
  cases n with
  | zero =>
    exfalso
    have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
      Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
    have : Finite A := Finite.of_equiv _ (f.symm.toEquiv.trans Additive.toMul)
    exact not_finite A
  | succ k =>
    let g : Additive A →+ ℤ :=
      (Finsupp.applyAddHom 0).comp ((AddMonoidHom.fst _ _).comp f.toAddMonoidHom)
    refine ⟨AddMonoidHom.toMultiplicativeRight g, fun z => ?_⟩
    refine ⟨Additive.toMul (f.symm (Finsupp.single 0 (Multiplicative.toAdd z), 0)), ?_⟩
    simp [g]

/-- **Infinite finitely generated nilpotent groups map onto `ℤ`.** Every infinite finitely
generated nilpotent group `N` admits a surjective homomorphism `N →* Multiplicative ℤ`. -/
theorem exists_surjective_int_of_isNilpotent {N : Type*} [Group N] [Group.FG N]
    [Group.IsNilpotent N] [Infinite N] : ∃ φ : N →* Multiplicative ℤ, Function.Surjective φ := by
  refine (Group.nilpotent_center_quotient_ind
    (P := fun G _ _ => Group.FG G → Infinite G →
      ∃ φ : G →* Multiplicative ℤ, Function.Surjective φ) N ?_ ?_) inferInstance inferInstance
  · intro G _ _ _ _
    exact (not_finite G).elim
  · intro G _ _ ih hfg hinf
    by_cases hQ : Finite (G ⧸ center G)
    · have := Subgroup.finiteIndex_of_finite_quotient (H := center G)
      set τ := MonoidHom.transferCenterPow G
      have hn : (center G).index ≠ 0 := FiniteIndex.index_ne_zero
      have hR : Infinite τ.range := by
        by_contra hfin
        rw [not_infinite_iff_finite] at hfin
        have htors : IsMulTorsion (center G) := by
          intro z
          have h1 : IsOfFinOrder (⟨τ z, z, rfl⟩ : τ.range) := isOfFinOrder_of_finite _
          have h2 : IsOfFinOrder (τ z) := by
            obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h1
            exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by simpa using congrArg Subtype.val hpow⟩
          have h3 : τ z = z ^ (center G).index := Subtype.ext (by simp [τ])
          rw [h3] at h2
          exact h2.of_pow hn
        let : CommGroup (center G) :=
          { mul_comm := fun a b => (IsMulCommutative.is_comm (M := center G)).comm a b }
        have : Finite (center G) := CommGroup.finite_of_fg_isMulTorsion _ htors
        have : Finite G :=
          Finite.of_equiv _ (groupEquivQuotientProdSubgroup (s := center G)).symm
        exact not_finite G
      obtain ⟨χ, hχ⟩ := exists_surjective_int_of_isMulCommutative (A := τ.range)
      exact ⟨χ.comp τ.rangeRestrict, hχ.comp τ.rangeRestrict_surjective⟩
    · rw [not_finite_iff_infinite] at hQ
      obtain ⟨ψ, hψ⟩ := ih inferInstance hQ
      exact ⟨ψ.comp (QuotientGroup.mk' _), hψ.comp (QuotientGroup.mk'_surjective _)⟩

end MathlibExt.GroupTheory.PolynomialGrowth
