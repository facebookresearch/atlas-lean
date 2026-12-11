/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.TorsionDimension
import Mathlib.GroupTheory.Perm.Sign

/-! # Cyclic torsion inside finite and infinite ambient groups -/

open CategoryTheory Limits Rep

noncomputable section

namespace TorsionDimensionTest

private abbrev G := Equiv.Perm (Fin 3) × Multiplicative ℤ
private abbrev s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev g : G := (s, 1)

private lemma order_two : orderOf g = 2 := by
  have h : orderOf s = 2 := orderOf_eq_prime_iff.mpr ⟨by decide, by decide⟩
  exact (orderOf_injective (MonoidHom.inl (Equiv.Perm (Fin 3)) (Multiplicative ℤ))
    (fun _ _ e => congrArg Prod.fst e) s).trans h

-- The ambient group is infinite and nonabelian. Its chosen subgroup has order two, not six.
-- The same induced and coinduced modules detect this subgroup in degrees 17 and 18.
example :
    let S := Subgroup.zpowers g
    let A := ind S.subtype (trivial ℤ S ℤ)
    let B := coind.{0, 0, 0, 0} S.subtype (trivial ℤ S ℤ)
    Nat.card (groupHomology A 17) = 2 ∧ Nat.card (groupCohomology B 18) = 2 := by
  intro S A B
  have hg : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [order_two]; decide)
  have e := groupHomology.inducedCyclicHomologyIso g hg 8
  have f := groupCohomology.coinducedCyclicCohomologyIso g hg 8
  exact ⟨(Nat.card_congr e.toLinearEquiv.toEquiv).trans ((Nat.card_zmod _).trans order_two),
    (Nat.card_congr f.toLinearEquiv.toEquiv).trans ((Nat.card_zmod _).trans order_two)⟩

-- No choice of integral projective resolution of the trivial G-representation can remove
-- degree 101; the projective dimension itself is infinite.
example (P : ProjectiveResolution (trivial ℤ G ℤ)) :
    ¬ IsZero (P.complex.X 101) ∧ projectiveDimension (trivial ℤ G ℤ) = ⊤ := by
  have hg : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [order_two]; decide)
  have hn : g ≠ 1 := orderOf_eq_one_iff.not.mp (by rw [order_two]; decide)
  exact ⟨groupHomology.not_isZero_odd_resolution g hg hn P 50,
    groupCohomology.projectiveDimension_trivial_eq_top g hg hn⟩

-- The nonidentity hypothesis matters. For the identity (order one) induction from its cyclic
-- subgroup yields a zero odd homology group, even inside that same ambient group.
example : IsZero (groupHomology
    (ind (Subgroup.zpowers (1 : G)).subtype (trivial ℤ (Subgroup.zpowers (1 : G)) ℤ)) 17) := by
  let e := groupHomology.inducedCyclicHomologyIso (1 : G) IsOfFinOrder.one 8
  exact (ModuleCat.isZero_iff_subsingleton.mpr (ZMod.subsingleton_iff.mpr orderOf_one)).of_iso e

end TorsionDimensionTest
