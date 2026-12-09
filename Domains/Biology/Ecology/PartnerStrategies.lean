/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MultichannelPartnerStrategies

/-!
# A linked partner forgiving one game after defections in two

In `m ≥ 2` donation games with `0 < c k < b k`, some linked reactive strategy is a partner
for every first move and, after the profile in which the co-player defected exactly in games
`0` and `1`, cooperates in game `0` above the unlinked bound `1 - c 0 / b 0` and in game `1`
below the unlinked bound `1 - c 1 / b 1`. The witness plays `1` after full cooperation, the
balanced values `1 - (c 0 - θ) / b 0` and `1 - (c 1 + θ) / b 1` in games `0` and `1` after
the two-defection profile, and the global floor `x = (1 - ∑ c / ∑ b) / 2` in every other case,
for a small `θ > 0` with `θ < c 0` and `c 1 + θ < b 1`. At the two-defection profile the two
balanced terms contribute exactly the defected costs `c 0 + c 1`, and the other games add
nonnegative terms. At full cooperation both sides vanish. At every other profile the floor
gives `∑ c ≤ (1 - x) * ∑ b`. So the partner inequality holds at every profile. Generosity
gives self-cooperation for every first move, and the partner inequality in every profile
gives the Nash property.

## Main results

* `WantedExt.Biology.PartnerStrategiesWanted.linked_partner_forgiving_after_two_defections`:
  the linked partner above, proved from the characterizations of
  `Domains.Biology.Ecology.MultichannelPartnerStrategies`.

## References

* K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, "Evolving cooperation in multichannel
  games", Nature Communications 11 (2020), 3885, Results, "Characterization of partners,
  semi-partners, and defectors", after Eqs. (4)–(5).
  https://doi.org/10.1038/s41467-020-17730-3
-/

@[expose] public section

namespace WantedExt.Biology.PartnerStrategiesWanted

open Domains.Biology.Ecology.MultichannelGameDistribution
open Domains.Biology.Ecology.MultichannelPartnerStrategies
open Finset

/-- **A linked partner forgiving one game after defections in two.** In `m ≥ 2` donation games
with `0 < c k < b k`, some linked reactive strategy `p` is a partner for every first move and,
after some profile `a` in which the co-player defected in two distinct games `i` and `j`,
cooperates in game `i` with probability above `1 - c i / b i`, the bound that every unlinked
partner obeys in game `i`, and in game `j` with probability below `1 - c j / b j`.

Source: K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, "Evolving cooperation in multichannel
games", Nature Communications 11 (2020), 3885, https://doi.org/10.1038/s41467-020-17730-3,
Results, "Characterization of partners, semi-partners, and defectors", after Eqs. (4)–(5). The
source does not prove this statement; it says informally, for two games, that players can afford
to be more forgiving in one game by being more restrictive in the other. -/
public theorem linked_partner_forgiving_after_two_defections (m : ℕ) (hm : 2 ≤ m)
    (b c : Fin m → ℝ) (hbc : ∀ k, 0 < c k ∧ c k < b k) :
    ∃ (p : Fin m → (Fin m → Bool) → ℝ) (hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1)
      (a : Fin m → Bool) (i j : Fin m),
      (∀ (p₀ : Fin m → ℝ) (hp₀ : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1),
        IsPartner b c (reactive p p₀ hp hp₀)) ∧
      i ≠ j ∧ a i = false ∧ a j = false ∧
      1 - c i / b i < p i a ∧ p j a < 1 - c j / b j := by
  have hc : ∀ k, 0 < c k := fun k => (hbc k).1
  have hcb : ∀ k, c k < b k := fun k => (hbc k).2
  have hb : ∀ k, 0 < b k := fun k => (hc k).trans (hcb k)
  set k0 : Fin m := ⟨0, by omega⟩ with hk0
  set k1 : Fin m := ⟨1, by omega⟩ with hk1
  have hk01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
  set allC : Fin m → Bool := fun _ => true with hallC
  set a₂ : Fin m → Bool := fun k => decide (k ≠ k0 ∧ k ≠ k1) with ha₂
  set sB := ∑ k, b k with hsB
  set sC := ∑ k, c k with hsC
  have hsC0 : 0 < sC := Finset.sum_pos (fun k _ => hc k) ⟨k0, Finset.mem_univ _⟩
  have hsCB : sC < sB :=
    Finset.sum_lt_sum_of_nonempty ⟨k0, Finset.mem_univ _⟩ fun k _ => hcb k
  set x := (1 - sC / sB) / 2 with hx
  have hsB0 : 0 < sB := hsC0.trans hsCB
  have hx0 : 0 < x := by
    have : sC / sB < 1 := (div_lt_one hsB0).2 hsCB
    linarith
  have hx1 : x ≤ 1 / 2 := by
    have : 0 ≤ sC / sB := div_nonneg hsC0.le hsB0.le
    linarith
  have hxs : sC ≤ (1 - x) * sB := by
    have e : (1 - x) * sB = (sB + sC) / 2 := by
      rw [hx]
      field_simp
      ring
    rw [e]
    linarith
  set θ := min (c k0) (b k1 - c k1) / 2 with hθ
  have hθ0 : 0 < θ := by have := lt_min (hc k0) (sub_pos.2 (hcb k1)); positivity
  have hθc : θ ≤ c k0 / 2 := by have := min_le_left (c k0) (b k1 - c k1); linarith
  have hθb : θ ≤ (b k1 - c k1) / 2 := by
    have := min_le_right (c k0) (b k1 - c k1)
    linarith
  set y := 1 - (c k0 - θ) / b k0 with hy
  have hyc : b k0 * (1 - y) = c k0 - θ := by
    rw [hy]
    field_simp [(hb k0).ne']
    ring
  have hy1 : y < 1 := by
    have : 0 < (c k0 - θ) / b k0 := div_pos (by linarith) (hb k0)
    linarith
  have hy0 : 0 < y := by
    have : (c k0 - θ) / b k0 < 1 := (div_lt_one (hb k0)).2 (by linarith [hcb k0])
    linarith
  have hyf : 1 - c k0 / b k0 < y := by
    have : (c k0 - θ) / b k0 < c k0 / b k0 :=
      div_lt_div_of_pos_right (by linarith) (hb k0)
    linarith
  set z := 1 - (c k1 + θ) / b k1 with hz
  have hzc : b k1 * (1 - z) = c k1 + θ := by
    rw [hz]
    field_simp [(hb k1).ne']
    ring
  have hz1 : z < 1 := by
    have : 0 < (c k1 + θ) / b k1 := div_pos (by linarith [hc k1]) (hb k1)
    linarith
  have hz0 : 0 < z := by
    have : (c k1 + θ) / b k1 < 1 := (div_lt_one (hb k1)).2 (by linarith [hcb k1, hθb])
    linarith
  have hzr : z < 1 - c k1 / b k1 := by
    have : c k1 / b k1 < (c k1 + θ) / b k1 :=
      div_lt_div_of_pos_right (by linarith) (hb k1)
    linarith
  set p : Fin m → (Fin m → Bool) → ℝ := fun k a =>
    if a = allC then 1
    else if k = k0 ∧ a = a₂ then y else if k = k1 ∧ a = a₂ then z else x with hpdef
  have hp : ∀ k a, p k a ∈ Set.Icc (0 : ℝ) 1 := by
    intro k a
    simp only [hpdef]
    split_ifs
    · simp
    · exact ⟨hy0.le, hy1.le⟩
    · exact ⟨hz0.le, hz1.le⟩
    · exact ⟨hx0.le, by linarith⟩
  have ha₂C : a₂ ≠ allC := by
    intro h
    simpa [a₂, allC] using congrFun h k0
  have hpC : ∀ k, p k allC = 1 := fun k => by simp [hpdef]
  have hp00 : p k0 a₂ = y := by simp [hpdef, ha₂C]
  have hp10 : p k1 a₂ = z := by simp [hpdef, ha₂C, hk01.symm]
  have e0 : a₂ k0 = false := by simp [a₂]
  have e1 : a₂ k1 = false := by simp [a₂]
  have hcond : ∀ a : Fin m → Bool, ∑ k, c k * (1 - (if a k then 1 else 0)) ≤
      ∑ k, b k * (1 - p k a) := by
    intro a
    by_cases haC : a = allC
    · subst haC
      simp [hpC, allC]
    by_cases ha2 : a = a₂
    · subst ha2
      have hterm : ∀ k, k ≠ k0 → k ≠ k1 →
          c k * (1 - (if a₂ k then (1 : ℝ) else 0)) = 0 := by
        intro k hk0 hk1
        have hak : a₂ k = true := by simp [a₂, hk0, hk1]
        simp [hak]
      have hsub : ∑ k ∈ ({k0, k1} : Finset (Fin m)),
          c k * (1 - (if a₂ k then (1 : ℝ) else 0)) =
          ∑ k, c k * (1 - (if a₂ k then (1 : ℝ) else 0)) :=
        Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by
          have hkk : k ≠ k0 ∧ k ≠ k1 := by simpa using hk
          exact hterm k hkk.1 hkk.2)
      have hl : ∑ k, c k * (1 - (if a₂ k then 1 else 0)) = c k0 + c k1 := by
        rw [← hsub, Finset.sum_pair hk01]
        simp [e0, e1]
      have hr : b k0 * (1 - p k0 a₂) + b k1 * (1 - p k1 a₂) ≤
          ∑ k, b k * (1 - p k a₂) := by
        rw [← Finset.sum_pair (f := fun k => b k * (1 - p k a₂)) hk01]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => ?_
        exact mul_nonneg (hb k).le (by linarith [(hp k a₂).2])
      rw [hl]
      rw [hp00, hp10] at hr
      linarith [hr, hyc, hzc]
    · have hpx : ∀ k, p k a = x := fun k => by
        simp only [hpdef, haC, ite_false, ha2, and_false]
      have hl : ∑ k, c k * (1 - (if a k then 1 else 0)) ≤ sC :=
        Finset.sum_le_sum fun k _ => by
          have := hc k
          split_ifs <;> nlinarith
      have hr : ∑ k, b k * (1 - p k a) = (1 - x) * sB := by
        simp only [hpx, hsB, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      linarith
  have hgen : ∀ k a, min x (min y z) ≤ p k a := by
    intro k a
    simp only [hpdef]
    split_ifs
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact min_le_left _ _
  refine ⟨p, hp, a₂, k0, k1, fun p₀ hp₀ => ?_, hk01, e0, e1, ?_, ?_⟩
  · have hsc := isSelfCooperative_of_generous (p₀ := p₀) (hp := hp) (hp₀ := hp₀) hpC
      (lt_min hx0 (lt_min hy0 hz0)) hgen
    exact ⟨isNash_of_condition hc hcb hsc hcond, hsc⟩
  · rw [hp00]
    exact hyf
  · rw [hp10]
    exact hzr

end WantedExt.Biology.PartnerStrategiesWanted
