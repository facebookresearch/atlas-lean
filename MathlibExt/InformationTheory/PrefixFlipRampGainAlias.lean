/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Unknown ramp drift in prefix-flip measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures relative distance by the fraction of differing
coordinates. The signed increment meter, drift threshold and sharp four-site ambiguity are derived
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PrefixFlipRampGainAlias
open Finset

/-- **A signed prefix-flip increment with a drifting baseline.** Toggling one more
reference bit changes unnormalized Hamming distance by one in either direction.
Here the common distance scale is $g>0$ and the increment baseline at position
$i$ is $b+d i$. A constant added to the whole distance trace is irrelevant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance as a fraction of disagreeing
coordinates. The drift and uncalibrated increment model are defined here. -/
def meter (x : Bool) (g b d : ℝ) (i : ℕ) := (if x then g else -g)+b+d*i

private theorem codes {n : ℕ} (x y : ℕ → Bool) (g b d G B D : ℝ) (diff : d ≠ D)
    (obs : ∀ i < n, meter (x i) g b d i = meter (y i) G B D i) :
    Function.Injective (fun i : Fin n ↦ (x i.val,y i.val)) := by
  intro i j same; have l := congrArg Prod.fst same; have r := congrArg Prod.snd same
  have e := obs i.val i.isLt; have h := obs j.val j.isLt
  change x i.val=x j.val at l; change y i.val=y j.val at r
  dsimp only [meter] at e h; rw [l,r] at e
  apply Fin.ext; exact_mod_cast (show (i.val:ℝ)=j.val by
    apply mul_left_cancel₀ (sub_ne_zero.mpr diff); linear_combination e-h)

/-- **Five increments identify a mixed word and the unknown gain and drift.** Both
signs occur among the $n$ tested bits. If $n\ge5$, no other positive-gain fit can
alter the drift slope, intercept, gain, or any tested bit. With four sites a
nonparallel rival must exhaust all four ordered sign pairs. Such a rival exists
with positive gains one and two and different bits, intercepts and drift slopes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan uses coordinate distance on words. The five-site threshold
and mixed four-site ambiguity for a drifting meter are derived here. -/
theorem classify (n : ℕ) (x y : ℕ → Bool) (g b d G B D : ℝ) (gain : 0 < g ∧ 0 < G)
    (mixed : ∃ i < n, ∃ j < n, x i = true ∧ x j = false) :
    let agrees := ∀ i<n,meter (x i) g b d i=meter (y i) G B D i
    (5≤n → (agrees ↔ d=D ∧ b=B ∧ g=G ∧ ∀ i<n,x i=y i)) ∧
      (n=4 → agrees → d≠D → ∀ u v : Bool,∃ i<n,x i=u ∧ y i=v) ∧
      (let u := fun i : ℕ ↦ decide (i%2=1); let v := fun i : ℕ ↦ decide (i<2)
       ∀ i<4,meter (u i) 1 0 0 i=meter (v i) 2 (-3) 2 i) := by
  intro agrees; refine ⟨?_,?_,?_⟩
  · intro hn; constructor
    · intro obs; have slope : d=D := by
        by_contra bad; have e := Fintype.card_le_of_injective _ (codes x y g b d G B D bad obs)
        simp at e; omega
      subst D; obtain ⟨i,hi,j,hj,l,r⟩ := mixed; have e := obs i hi; have h := obs j hj
      dsimp only [meter] at e h; rw [l] at e; rw [r] at h
      have ends : g=G ∧ b=B := by
        cases a : y i <;> cases z : y j <;> simp [a,z] at e h <;>
          constructor <;> linarith only [e,h,gain.1,gain.2]
      obtain ⟨rfl,rfl⟩ := ends; refine ⟨rfl,rfl,rfl,?_⟩; intro k hk; have t := obs k hk
      cases u : x k <;> cases v : y k <;> simp [meter,u,v] at t ⊢ <;> linarith only [t,gain.1]
    · rintro ⟨rfl,rfl,rfl,h⟩ i hi; rw [h i hi]
  · rintro rfl obs ne u v; let f := fun i : Fin 4 ↦ (x i.val,y i.val)
    have size : (univ.image f).card=4 := by
      rw [card_image_of_injective _ (codes x y g b d G B D ne obs)]; decide
    have full : univ.image f=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [size]; decide)
    have hit : (u,v)∈univ.image f := full ▸ mem_univ _
    obtain ⟨i,_,e⟩ := mem_image.mp hit; exact ⟨i,i.isLt,congrArg Prod.fst e,congrArg Prod.snd e⟩
  · intro u v i hi; interval_cases i <;> norm_num [u,v,meter]

end MathlibExt.InformationTheory.PrefixFlipRampGainAlias
