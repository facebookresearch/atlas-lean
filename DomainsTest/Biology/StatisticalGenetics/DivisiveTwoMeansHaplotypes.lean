/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.DivisiveTwoMeansHaplotypes

open Finset DivisiveHaplotypes

-- All words coincide. Nonempty classes must survive ties and equality with M must split.
private noncomputable def tied := divisiveTable (fun (_ : Fin 2 × Bool) (_ : Fin 1) => false)
  univ 2 (by decide) (by decide)

example (i : Fin 2 × Bool) : (tied.row i).1 = {i} := by
  have v := tied.valid i (mem_univ _)
  have hp : 0 < (tied.row i).1.card := card_pos.mpr ⟨i, v.1⟩
  have hc : (tied.row i).1.card < 2 := v.2.2.1
  obtain ⟨j, hj⟩ := card_eq_one.mp (show (tied.row i).1.card = 1 by omega)
  have hij : i = j := mem_singleton.mp (hj ▸ v.1)
  simpa [hij] using hj

-- Three equidistant donor words, one slot: the quantile tie may not overfill.
example : (topUp (fun (_ : Fin 4) (_ : Fin 1) => true) {0} {1, 2, 3} 2).card = 2 :=
  (topUp_spec _ (by decide) (by decide) (by decide)).2

-- Excluding the only other individual leaves no states, even for a large requested quota.
example (H : Fin 2 × Bool → Fin 1 → Bool) : conditioningSet H tied 0 {1} 5 = ∅ := by
  have he : candidates tied 0 {1} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨j, b⟩ hj
    obtain ⟨-, hn, hx⟩ := mem_filter.mp hj
    have h1 : j ≠ 1 := by simpa using hx
    have h0 : j ≠ 0 := hn
    omega
  apply card_eq_zero.mp
  rw [(conditioningSet_spec H tied 0 {1} 5).2.1, he]
  decide

-- Two distinct singleton siblings at threshold two are both compared after top-up.
example {J : Type*} [Fintype J] (H : Bool → J → Bool) :
    topUp H {false} {true} 2 = univ := by
  apply eq_univ_of_card
  simpa using (topUp_spec H (a := {false}) (b := {true}) (M := 2)
    (by decide) (by decide) (by decide)).2

-- Only the second copy of the other individual matches the target's second word.
private def window (p : Fin 2 × Bool) (j : Fin 2) : Bool :=
  if p.1 = 0 then p.2 else p.2 || decide (j = 0)

example : divisiveConditioningHaplotypes window 4 (by decide) (by decide) 0 ∅ 1 = {(1, true)} := by
  let T := divisiveTable window univ 4 (by decide) (by decide)
  change conditioningSet window T 0 ∅ 1 = _
  have hfull (b : Bool) : (T.row (0, b)).2 = univ :=
    eq_univ_of_card _ ((T.valid (0, b) (mem_univ _)).2.2.2.2.trans (by decide))
  have he : candidates T 0 ∅ = {(1, false), (1, true)} := by
    unfold candidates
    rw [hfull, hfull]
    decide
  obtain ⟨hsub, hc, hr⟩ := conditioningSet_spec window T 0 ∅ 1
  rw [he] at hsub hc hr
  obtain ⟨p, hp⟩ := card_eq_one.mp (hc.trans (by decide))
  rw [hp] at hsub hr ⊢
  have hm := hsub (mem_singleton_self p)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl
  · have h := hr (1, false) (by simp) (1, true) (by simp) (by simp)
    exact False.elim ((by decide : ¬ min (hammingDist (window (1, false)) (window (0, false)))
      (hammingDist (window (1, false)) (window (0, true))) ≤
      min (hammingDist (window (1, true)) (window (0, false)))
        (hammingDist (window (1, true)) (window (0, true)))) h)
  · rfl
