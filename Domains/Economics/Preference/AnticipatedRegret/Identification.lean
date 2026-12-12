/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.AnticipatedRegret.Model
import MathlibExt.Analysis.Convex.AffineOrderEquivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common scale for commitment utility and anticipated regret -/

open MeasureTheory Set
open MathlibExt.Economics.LotteryMenu MathlibExt.Economics.MenuSupportFunctionsWanted
open Domains.Economics.AffineOrderEquivalence (affineOrderEquivalence)

@[expose] public section

namespace Domains.Economics.AnticipatedRegret

variable {Z : Type*} [Fintype Z]

/-- Two representations induce the same weak order on all lottery menus, including ties.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Theorem 3. -/
def SamePreference (R S : Representation Z) : Prop :=
  ∀ A B : Menu Z, value R A ≤ value R B ↔ value S A ≤ value S B

private theorem prizes_nonempty (R : Representation Z) : Nonempty Z := by
  rcases isEmpty_or_nonempty Z with h | h
  · have hn (u : tangentSphere Z) : False := by
      have hu := u.property.2
      simp at hu
    have he : (univ : Set (tangentSphere Z)) = ∅ := by
      ext u
      exact (hn u).elim
    have hm : R.μ (univ : Set (tangentSphere Z)) = 1 := measure_univ
    simp [he] at hm
  · exact h

/-- If two regret values induce the same preference, their normalized menu values
are positive multiples. This includes the constant-value case.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Theorem 3 and footnotes 9–10.

Apply affine order equivalence to the convex set of attainable pairs of values.
The uniform singleton forces zero intercept. If the affine slope vanishes, both
values are identically zero and one can choose slope one. -/
theorem exists_pos_scale_value {R S : Representation Z} (h : SamePreference R S) :
    ∃ a : ℝ, 0 < a ∧ ∀ A : Menu Z, value S A = a * value R A := by
  let : Nonempty Z := prizes_nonempty R
  let U := singleton (uniformLottery Z) uniform_mem
  have hR₀ : value R U = 0 := (value_singleton R _ _).trans (commitment_uniform R)
  have hS₀ : value S U = 0 := (value_singleton S _ _).trans (commitment_uniform S)
  let f : Menu Z → ℝ × ℝ := fun A => (value R A, value S A)
  let C := range f
  have hc : Convex ℝ C := by
    apply convex_iff_add_mem.mpr
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ a b ha hb hab
    have hb' : b = 1 - a := by linarith
    have ha' : a ≤ 1 := by linarith
    rw [hb']
    refine ⟨mix A B a ha ha', Prod.ext ?_ ?_⟩
    · exact value_mix R A B a ha ha'
    · exact value_mix S A B a ha ha'
  have hne : C.Nonempty := ⟨f U, mem_range_self U⟩
  have hor : ∀ x ∈ C, ∀ y ∈ C, y.1 ≤ x.1 → y.2 ≤ x.2 := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hx
    exact (h B A).mp hx
  obtain ⟨a, b, ha, hab⟩ :=
    (affineOrderEquivalence C hc hne Prod.fst Prod.snd
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)).mpr hor
  have hscale (A : Menu Z) : value S A = a * value R A + b := hab (f A) (mem_range_self A)
  have hb : b = 0 := by
    have hu := hscale U
    rw [hR₀, hS₀, mul_zero, zero_add] at hu
    exact hu.symm
  have hmul (A : Menu Z) : value S A = a * value R A := by simpa [hb] using hscale A
  rcases ha.eq_or_lt with hzero | hp
  · refine ⟨1, zero_lt_one, fun A => ?_⟩
    have hz (A : Menu Z) : value S A = 0 := by simpa [← hzero] using hmul A
    have hUR : value R U = value R A := le_antisymm
      ((h U A).mpr ((hz U).trans (hz A).symm).le)
      ((h A U).mpr ((hz A).trans (hz U).symm).le)
    rw [hz A, ← hUR, hR₀, mul_zero]
  · exact ⟨a, hp, hmul⟩

private theorem support_scale_of_commitment {R S : Representation Z} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ p ∈ lotterySimplex Z, commitment S p = a * commitment R p)
    (A : Menu Z) : supportFunction Z A.carrier (meanUtility S) =
      a * supportFunction Z A.carrier (meanUtility R) := by
  obtain ⟨p, hp, hep, hmaxp⟩ := support_attained A (meanUtility S)
  obtain ⟨q, hq, heq, hmaxq⟩ := support_attained A (meanUtility R)
  have he (x : Z → ℝ) (hx : x ∈ A.carrier) :
      payoff (meanUtility S) x = a * payoff (meanUtility R) x := by
    simpa only [← commitment_eq_payoff] using h x (A.subset_simplex hx)
  rw [hep, heq]
  exact le_antisymm ((he p hp).trans_le (mul_le_mul_of_nonneg_left (hmaxq p hp) ha))
    ((he q hq).symm.trans_le (hmaxp q hq))

/-- **Identification of commitment utility and regret.** Two regret representations
of menus on a finite prize space rank all menus the same exactly when their commitment
utilities on lotteries and minimal expected regrets on menus differ by a common positive
scale. Neither representation need have a nonzero commitment vector or nontrivial regret.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Theorem 3 and Eqs. (6)–(8). -/
theorem samePreference_iff_common_scale (R S : Representation Z) :
    SamePreference R S ↔ ∃ a : ℝ, 0 < a ∧
      (∀ p ∈ lotterySimplex Z, commitment S p = a * commitment R p) ∧
      (∀ A : Menu Z, regret S A = a * regret R A) := by
  constructor
  · intro h
    obtain ⟨a, ha, hv⟩ := exists_pos_scale_value h
    have hc (p : Z → ℝ) (hp : p ∈ lotterySimplex Z) :
        commitment S p = a * commitment R p := by
      simpa only [value_singleton] using hv (singleton p hp)
    refine ⟨a, ha, hc, fun A => ?_⟩
    have he := hv A
    rw [value_eq, value_eq, support_scale_of_commitment ha.le hc] at he
    linarith only [he]
  · rintro ⟨a, ha, hc, hr⟩
    have hh (A : Menu Z) : value S A = a * value R A := by
      rw [value_eq, value_eq, support_scale_of_commitment ha.le hc, hr]
      ring
    intro A B
    rw [hh A, hh B, mul_le_mul_iff_of_pos_left ha]

/-- The same identification can be stated for the normalized commitment vector.
Pure-prize lotteries separate its coordinates, and the scale on regret is the same.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Theorem 3 and Eq. (8).

Equivalence between the vector and lottery formulations follows by evaluation at pure prizes. -/
theorem samePreference_iff_common_scale_vector (R S : Representation Z) :
    SamePreference R S ↔ ∃ a : ℝ, 0 < a ∧
      meanUtility S = a • meanUtility R ∧ (∀ A : Menu Z, regret S A = a * regret R A) := by
  classical
  rw [samePreference_iff_common_scale]
  constructor
  · rintro ⟨a, ha, hc, hr⟩
    refine ⟨a, ha, ?_, hr⟩
    funext z
    let p : Z → ℝ := fun i => if i = z then 1 else 0
    have hp : p ∈ lotterySimplex Z := by
      refine ⟨fun i => by by_cases h : i = z <;> simp [p, h], ?_⟩
      simp [p]
    have hv (T : Representation Z) : commitment T p = meanUtility T z := by
      rw [commitment_eq_payoff]
      simp [payoff, p, mul_ite]
    simpa only [hv, Pi.smul_apply, smul_eq_mul] using hc p hp
  · rintro ⟨a, ha, hc, hr⟩
    refine ⟨a, ha, fun p _ => ?_, hr⟩
    simp only [commitment_eq_payoff, hc, payoff, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum]

end Domains.Economics.AnticipatedRegret
