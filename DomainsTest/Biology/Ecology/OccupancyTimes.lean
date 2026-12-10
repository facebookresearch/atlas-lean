/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.OccupancyTimes

/-!
# Tests for `Domains.Biology.Ecology.OccupancyTimes`

* The immortal chain: one stage, `B(n) = 1`, and an individual that stays in its stage forever,
  on a one-point space. It satisfies `IsStageChain`, checked from the definition.
* On it, the lifetime and the lifetime occupancy time are `∞`, the lifetime law and the
  recursions give the expected values, and the counterexample of the implementation notes: with
  `R = ∅` the individual never visits `R`, and the law of the lifetime occupancy time gives
  `P{τ_R = 0} = 0`, as `τ_R = ∞`.
* For any chain with one stage and `B(n) = 1/2`, the lifetime law gives `P{N = 1} = 1/2` and
  `P{N = 2} = 1/4`.
-/

@[expose] public section

open MeasureTheory Finset Matrix Domains.Biology.Ecology.OccupancyTimes
open scoped ENNReal

namespace DomainsTest.Biology.Ecology.OccupancyTimes

/-! ### The immortal chain -/

/-- The transition matrices of the immortal chain. -/
def immortalB : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1

/-- The immortal chain on a one-point space: always in stage `0`. -/
def immortal : ℕ → Unit → Option (Fin 1) := fun _ _ => some 0

private lemma immortal_deathProb (n : ℕ) (j : Fin 1) : deathProb immortalB n j = 0 := by
  rw [deathProb, Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) j]
  simp [immortalB]

private lemma option_fin_one (o : Option (Fin 1)) : o = none ∨ o = some 0 := by
  rcases o with _ | i
  · exact Or.inl rfl
  · exact Or.inr (by rw [Subsingleton.elim i 0])

theorem immortal_isStageChain :
    IsStageChain immortalB ![1] (Measure.dirac ()) immortal where
  isProbabilityMeasure := inferInstance
  nonneg n i j := by
    fin_cases i
    fin_cases j
    simp [immortalB]
  sum_le_one n j := by simp [immortalB, Subsingleton.elim _ j]
  v_nonneg j := by simp
  sum_v := by simp
  measurableSet _ _ := MeasurableSet.of_discrete
  real_path n x := by
    by_cases h : ∀ k, x k = some 0
    · have hset : {ω : Unit | ∀ k : Fin (n + 1), immortal k ω = x k} = Set.univ := by
        ext ω
        simp [immortal, h]
      rw [hset, h 0]
      simp [initProb, stepProb, h, immortalB, measureReal_def]
    · have hset : {ω : Unit | ∀ k : Fin (n + 1), immortal k ω = x k} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        simp only [not_forall] at h
        obtain ⟨k, hk⟩ := h
        exact ⟨k, by simp [immortal, Ne.symm hk]⟩
      rw [hset, measureReal_empty]
      simp only [not_forall] at h
      have hnone : ∃ k : ℕ, ∃ hk : k < n + 1, x ⟨k, hk⟩ = none := by
        obtain ⟨k, hk⟩ := h
        exact ⟨k, k.2, (option_fin_one (x k)).resolve_right hk⟩
      classical
      let m := Nat.find hnone
      obtain ⟨hm, hxm⟩ := Nat.find_spec hnone
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · have : x 0 = none := by
          have : (⟨m, hm⟩ : Fin (n + 1)) = 0 := Fin.ext h0
          rwa [this] at hxm
        simp [this, initProb]
      · refine (mul_eq_zero.mpr (Or.inr ?_)).symm
        refine prod_eq_zero (i := ⟨m - 1, by omega⟩) (mem_univ _) ?_
        have hsucc : (⟨m - 1, by omega⟩ : Fin n).succ = ⟨m, hm⟩ := Fin.ext (by simp; omega)
        have hprev : x (⟨m - 1, by omega⟩ : Fin n).castSucc = some 0 := by
          have hlt : m - 1 < m := by omega
          have := Nat.find_min hnone hlt
          simp only [not_exists] at this
          exact (option_fin_one _).resolve_left (this (by omega))
        rw [hsucc, hxm, hprev]
        simp [stepProb, immortal_deathProb]

private lemma immortal_lifetime (ω : Unit) : lifetime immortal ω = ⊤ := by
  simp [lifetime, immortal]

private lemma immortal_lifetimeOccupancy (R : Finset (Fin 1)) (ω : Unit) :
    lifetimeOccupancy R immortal ω = ⊤ := by
  simp [lifetimeOccupancy, immortal]

-- The individual never visits `R = ∅`: its occupancy time is `0` at every time.
example (n : ℕ) (ω : Unit) : occupancy ∅ immortal n ω = 0 := by
  simp [occupancy]

-- It is in `R = {0}` at every time.
example (n : ℕ) (ω : Unit) : occupancy {0} immortal n ω = n := by
  simp [occupancy, immortal]

-- It never dies, so its lifetime has no finite value, as the lifetime law says.
example (n : ℕ) :
    (Measure.dirac ()).real {ω | lifetime immortal ω = ((n + 1 : ℕ) : ℕ∞)} = 0 := by
  rw [real_lifetime_eq immortal_isStageChain]
  simp [immortal_deathProb]

-- The counterexample of the implementation notes: with `R = ∅` the formula of the source gives
-- `P{τ_R = 0} = 0`, and indeed `τ_R = ∞`, although the individual never visits `R`.
example : (Measure.dirac ()).real {ω | lifetimeOccupancy ∅ immortal ω = 0} = 0 := by
  have h := (hasSum_real_lifetimeOccupancy_eq immortal_isStageChain ∅).1
  simp only [immortal_deathProb, zero_mul, sum_const_zero] at h
  exact h.unique hasSum_zero

example : {ω : Unit | lifetimeOccupancy ∅ immortal ω = 0} = ∅ := by
  ext ω
  simp [immortal_lifetimeOccupancy]

-- The occupancy recursion: one step in `R = {0}` from the initial distribution.
example : occupancyLaw {0} immortal (Measure.dirac ()) 1 1 0 = 1 := by
  have h := (occupancyLaw_recursion immortal_isStageChain {0}).2.2 0 0 0
  have h0 := (occupancyLaw_recursion immortal_isStageChain {0}).1 0 0
  have hc : ({0}ᶜ : Finset (Fin 1)) = ∅ := by decide
  simp only [immortalB, one_apply_eq, hc, sum_empty, add_zero, sum_singleton, one_mul,
    ite_true] at h h0
  rw [h, h0]
  simp

-- The moment recursion starts from `v`.
example : occupancyMoment {0} immortal (Measure.dirac ()) 0 0 0 = 1 := by
  rw [(occupancyMoment_recursion immortal_isStageChain {0}).1 0]
  simp

-- The moments on the event of death are `0`: the immortal individual never dies.
example (k : ℕ) :
    ∫⁻ ω in {ω | lifetime immortal ω ≠ ⊤}, (lifetimeOccupancy {0} immortal ω : ℝ≥0∞) ^ k
      ∂Measure.dirac () = 0 := by
  have : {ω : Unit | lifetime immortal ω ≠ ⊤} = ∅ := by
    ext ω
    simp [immortal_lifetime]
  rw [this, Measure.restrict_empty, lintegral_zero_measure]

/-! ### A chain with one stage and survival probability `1/2` -/

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Option (Fin 1)}
    (hX : IsStageChain (fun _ => Matrix.of fun _ _ => (1 / 2 : ℝ)) ![1] P X) :
    P.real {ω | lifetime X ω = ((0 + 1 : ℕ) : ℕ∞)} = 1 / 2 ∧
      P.real {ω | lifetime X ω = ((1 + 1 : ℕ) : ℕ∞)} = 1 / 4 := by
  rw [real_lifetime_eq hX, real_lifetime_eq hX]
  simp [deathProb, transitionOperator, mulVec, dotProduct]
  norm_num

end DomainsTest.Biology.Ecology.OccupancyTimes
