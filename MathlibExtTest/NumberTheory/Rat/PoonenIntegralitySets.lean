/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.PoonenIntegralitySets

/-!
# Tests for Poonen's Lemmas 2.5 and 2.7
-/

set_option autoImplicit false

@[expose] public section

namespace PoonenIntegralitySetsTest

/-- Lemma 2.5 with $a < 0 < b$: $T_{-1,2}$ is the semilocal ring of $\Delta_{-1,2}$. -/
example : Rat.integralitySet (-1) 2 = Rat.integralAtPrimes (Rat.quaternionRamifiedPrimes (-1) 2) :=
  Rat.integralitySet_eq_integralAtPrimes (by norm_num) (by norm_num) (Or.inr (by norm_num))

/-- Every integer lies in $T_{2,3}$, by Lemma 2.5. -/
example (m : ℤ) : (m : ℚ) ∈ Rat.integralitySet 2 3 := by
  rw [Rat.integralitySet_eq_integralAtPrimes (by norm_num) (by norm_num) (Or.inl (by norm_num))]
  exact Rat.intCast_mem_integralAtPrimes _ m

/-- By Lemma 2.7, `-7` lies in $T_{a,b}$ for all $a, b > 0$. -/
example (a b : ℚ) (ha : 0 < a) (hb : 0 < b) : (-7 : ℚ) ∈ Rat.integralitySet a b := by
  have h : (-7 : ℚ) ∈ ⋂ (a : ℚ) (_ : 0 < a) (b : ℚ) (_ : 0 < b), Rat.integralitySet a b :=
    Rat.iInter_integralitySet_eq_range_intCast ▸ ⟨-7, by norm_num⟩
  simp only [Set.mem_iInter] at h
  exact h a ha b hb

/-- By Lemma 2.7, $1/2 \notin T_{a,b}$ for some $a, b > 0$. -/
example : ¬∀ a b : ℚ, 0 < a → 0 < b → (1 / 2 : ℚ) ∈ Rat.integralitySet a b := by
  intro h
  have h' : (1 / 2 : ℚ) ∈ ⋂ (a : ℚ) (_ : 0 < a) (b : ℚ) (_ : 0 < b), Rat.integralitySet a b := by
    simp only [Set.mem_iInter]
    exact fun a ha b hb => h a b ha hb
  rw [Rat.iInter_integralitySet_eq_range_intCast] at h'
  obtain ⟨n, hn⟩ := h'
  have := congrArg Rat.den hn
  simp [one_div] at this

#check @Rat.integralitySet_eq_integralAtPrimes
#check @Rat.iInter_integralitySet_eq_range_intCast

end PoonenIntegralitySetsTest
