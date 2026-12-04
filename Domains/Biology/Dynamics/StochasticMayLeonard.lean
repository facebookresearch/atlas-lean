/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNErgodicity
import Mathlib.Analysis.PSeries

/-!
# Stationary distributions of stochastic May–Leonard models

Scratch version.
-/

@[expose] public section

open Finset Real

namespace Domains.Biology.Dynamics.StochasticMayLeonard

open MathlibExt.Biology.Dynamics.ComplexBalanced MathlibExt.Biology.Dynamics.SystemsBiology
  MathlibExt.Biology.Dynamics.StochasticCRNErgodicity

-- The reactions of species `i`: birth, death, homocidal competition and the two heterocidal
-- competitions.
inductive Reaction : Type
  | birth (i : Fin 3)
  | death (i : Fin 3)
  | homocidal (i : Fin 3)
  | killedByNext (i : Fin 3)
  | killedBySecond (i : Fin 3)

-- `Reaction` as five copies of `Fin 3`.
def Reaction.equivSum : Reaction ≃ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 where
  toFun
    | .birth i => .inl i
    | .death i => .inr (.inl i)
    | .homocidal i => .inr (.inr (.inl i))
    | .killedByNext i => .inr (.inr (.inr (.inl i)))
    | .killedBySecond i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl i => .birth i
    | .inr (.inl i) => .death i
    | .inr (.inr (.inl i)) => .homocidal i
    | .inr (.inr (.inr (.inl i))) => .killedByNext i
    | .inr (.inr (.inr (.inr i))) => .killedBySecond i
  left_inv r := by cases r <;> rfl
  right_inv s := by rcases s with i | i | i | i | i <;> rfl

instance : Fintype Reaction := Fintype.ofEquiv _ Reaction.equivSum.symm

theorem sum_reaction {M : Type*} [AddCommMonoid M] (f : Reaction → M) :
    ∑ r, f r = ∑ i, (f (.birth i) + f (.death i) + f (.homocidal i) + f (.killedByNext i) +
      f (.killedBySecond i)) := by
  rw [← Equiv.sum_comp Reaction.equivSum.symm]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, add_assoc]
  rfl

/-- The stochastic May–Leonard reaction network. -/
def network : ReactionNetwork (Fin 3) Reaction where
  src
    | .birth i => Pi.single i 1
    | .death i => Pi.single i 1
    | .homocidal i => Pi.single i 2
    | .killedByNext i => Pi.single i 1 + Pi.single (i + 1) 1
    | .killedBySecond i => Pi.single i 1 + Pi.single (i + 2) 1
  prod
    | .birth i => Pi.single i 2
    | .death _ => 0
    | .homocidal i => Pi.single i 1
    | .killedByNext i => Pi.single (i + 1) 1
    | .killedBySecond i => Pi.single (i + 2) 1

/-- The rate constants. -/
noncomputable def rateConstants (b d α β Ω : ℝ) : Reaction → ℝ
  | .birth _ => b
  | .death _ => d
  | .homocidal _ => 2 / Ω / 2
  | .killedByNext _ => α / Ω
  | .killedBySecond _ => β / Ω

theorem prod_descFactorial_single (x : Fin 3 → ℕ) (i : Fin 3) (k : ℕ) :
    ∏ s, ((x s).descFactorial ((Pi.single i k : Fin 3 → ℕ) s) : ℝ) = (x i).descFactorial k := by
  rw [Finset.prod_eq_single i (fun s _ hs => by simp [Pi.single_apply, hs])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem prod_descFactorial_pair (x : Fin 3 → ℕ) (i j : Fin 3) (hij : i ≠ j) :
    ∏ s, ((x s).descFactorial ((Pi.single i 1 + Pi.single j 1 : Fin 3 → ℕ) s) : ℝ) =
      x i * x j := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.prod_univ_three, Pi.single_apply] <;> ring

theorem cast_descFactorial_two (n : ℕ) : ((n.descFactorial 2 : ℕ) : ℝ) = n * ((n : ℝ) - 1) := by
  rcases n with _ | n
  · simp
  · simp [Nat.descFactorial_succ]
    ring

theorem add_one_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide

theorem add_two_ne (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide

theorem add_two_ne_add_one (i : Fin 3) : i + 2 ≠ i + 1 := by fin_cases i <;> decide

theorem single_le_iff (x : Fin 3 → ℕ) (i : Fin 3) (k : ℕ) :
    (Pi.single i k : Fin 3 → ℕ) ≤ x ↔ k ≤ x i := by
  constructor
  · intro h
    simpa using h i
  · intro h s
    by_cases hs : s = i
    · subst hs; simpa using h
    · simp [Pi.single_apply, hs]

section Propensity

variable (κ : Reaction → ℝ) (x : Fin 3 → ℕ) (i : Fin 3)

theorem propensity_birth : propensity network κ (.birth i) x = κ (.birth i) * x i := by
  show κ (.birth i) * ∏ s, ((x s).descFactorial ((Pi.single i 1 : Fin 3 → ℕ) s) : ℝ) = _
  rw [prod_descFactorial_single, Nat.descFactorial_one]

theorem propensity_death : propensity network κ (.death i) x = κ (.death i) * x i := by
  show κ (.death i) * ∏ s, ((x s).descFactorial ((Pi.single i 1 : Fin 3 → ℕ) s) : ℝ) = _
  rw [prod_descFactorial_single, Nat.descFactorial_one]

theorem propensity_homocidal :
    propensity network κ (.homocidal i) x = κ (.homocidal i) * (x i * ((x i : ℝ) - 1)) := by
  show κ (.homocidal i) * ∏ s, ((x s).descFactorial ((Pi.single i 2 : Fin 3 → ℕ) s) : ℝ) = _
  rw [prod_descFactorial_single, cast_descFactorial_two]

theorem propensity_killedByNext :
    propensity network κ (.killedByNext i) x = κ (.killedByNext i) * (x i * x (i + 1)) := by
  show κ (.killedByNext i) * ∏ s, ((x s).descFactorial
    ((Pi.single i 1 + Pi.single (i + 1) 1 : Fin 3 → ℕ) s) : ℝ) = _
  rw [prod_descFactorial_pair x i (i + 1) (add_one_ne i).symm]

theorem propensity_killedBySecond :
    propensity network κ (.killedBySecond i) x = κ (.killedBySecond i) * (x i * x (i + 2)) := by
  show κ (.killedBySecond i) * ∏ s, ((x s).descFactorial
    ((Pi.single i 1 + Pi.single (i + 2) 1 : Fin 3 → ℕ) s) : ℝ) = _
  rw [prod_descFactorial_pair x i (i + 2) (add_two_ne i).symm]

end Propensity

section Inflow

variable (κ : Reaction → ℝ) (p : (Fin 3 → ℕ) → ℝ) (x : Fin 3 → ℕ) (i : Fin 3)

theorem add_single_apply_self : (x + Pi.single i 1 : Fin 3 → ℕ) i = x i + 1 := by simp

theorem add_single_apply_add_one : (x + Pi.single i 1 : Fin 3 → ℕ) (i + 1) = x (i + 1) := by
  simp [Pi.single_apply, add_one_ne i]

theorem add_single_apply_add_two : (x + Pi.single i 1 : Fin 3 → ℕ) (i + 2) = x (i + 2) := by
  simp [Pi.single_apply, add_two_ne i]

theorem inflow_birth :
    (if network.prod (.birth i) ≤ x then
      p (unfire network (.birth i) x) * propensity network κ (.birth i)
        (unfire network (.birth i) x) else 0) =
      p (x - Pi.single i 1) * (κ (.birth i) * ((x i - 1 : ℕ) : ℝ)) := by
  by_cases h : 2 ≤ x i
  · have hle : network.prod (.birth i) ≤ x := (single_le_iff x i 2).2 h
    have hu : unfire network (.birth i) x = x - Pi.single i 1 := by
      funext s
      simp only [unfire, ReactionNetwork.unfire, network, Pi.sub_apply]
      by_cases hs : s = i
      · subst hs; simp; omega
      · simp [Pi.single_apply, hs]
    rw [ite_eq_left hle, hu, propensity_birth]
    simp
  · have hle : ¬ network.prod (.birth i) ≤ x := fun h' => h ((single_le_iff x i 2).1 h')
    rw [ite_eq_right hle, show x i - 1 = 0 by omega]
    simp

theorem inflow_death :
    (if network.prod (.death i) ≤ x then
      p (unfire network (.death i) x) * propensity network κ (.death i)
        (unfire network (.death i) x) else 0) =
      p (x + Pi.single i 1) * (κ (.death i) * ((x i : ℝ) + 1)) := by
  have hle : network.prod (.death i) ≤ x := fun s => by simp [network]
  have hu : unfire network (.death i) x = x + Pi.single i 1 := by
    funext s
    simp [unfire, ReactionNetwork.unfire, network]
  rw [ite_eq_left hle, hu, propensity_death, add_single_apply_self]
  push_cast
  ring

theorem inflow_homocidal :
    (if network.prod (.homocidal i) ≤ x then
      p (unfire network (.homocidal i) x) * propensity network κ (.homocidal i)
        (unfire network (.homocidal i) x) else 0) =
      p (x + Pi.single i 1) * (κ (.homocidal i) * (((x i : ℝ) + 1) * x i)) := by
  by_cases h : 1 ≤ x i
  · have hle : network.prod (.homocidal i) ≤ x := (single_le_iff x i 1).2 h
    have hu : unfire network (.homocidal i) x = x + Pi.single i 1 := by
      funext s
      simp only [unfire, ReactionNetwork.unfire, network, Pi.add_apply]
      by_cases hs : s = i
      · subst hs; simp; omega
      · simp [Pi.single_apply, hs]
    rw [ite_eq_left hle, hu, propensity_homocidal, add_single_apply_self]
    push_cast
    ring
  · have hle : ¬ network.prod (.homocidal i) ≤ x := fun h' => h ((single_le_iff x i 1).1 h')
    rw [ite_eq_right hle, show x i = 0 by omega]
    simp

theorem inflow_killedByNext :
    (if network.prod (.killedByNext i) ≤ x then
      p (unfire network (.killedByNext i) x) * propensity network κ (.killedByNext i)
        (unfire network (.killedByNext i) x) else 0) =
      p (x + Pi.single i 1) * (κ (.killedByNext i) * (((x i : ℝ) + 1) * x (i + 1))) := by
  by_cases h : 1 ≤ x (i + 1)
  · have hle : network.prod (.killedByNext i) ≤ x := (single_le_iff x (i + 1) 1).2 h
    have hu : unfire network (.killedByNext i) x = x + Pi.single i 1 := by
      funext s
      simp only [unfire, ReactionNetwork.unfire, network, Pi.add_apply]
      by_cases hs : s = i
      · subst hs; simp [Pi.single_apply, add_one_ne s]
      · by_cases hs' : s = i + 1
        · subst hs'; simp [Pi.single_apply, hs]; omega
        · simp [Pi.single_apply, hs, hs']
    rw [ite_eq_left hle, hu, propensity_killedByNext, add_single_apply_self,
      add_single_apply_add_one]
    push_cast
    ring
  · have hle : ¬ network.prod (.killedByNext i) ≤ x := fun h' =>
      h ((single_le_iff x (i + 1) 1).1 h')
    rw [ite_eq_right hle, show x (i + 1) = 0 by omega]
    simp

theorem inflow_killedBySecond :
    (if network.prod (.killedBySecond i) ≤ x then
      p (unfire network (.killedBySecond i) x) * propensity network κ (.killedBySecond i)
        (unfire network (.killedBySecond i) x) else 0) =
      p (x + Pi.single i 1) * (κ (.killedBySecond i) * (((x i : ℝ) + 1) * x (i + 2))) := by
  by_cases h : 1 ≤ x (i + 2)
  · have hle : network.prod (.killedBySecond i) ≤ x := (single_le_iff x (i + 2) 1).2 h
    have hu : unfire network (.killedBySecond i) x = x + Pi.single i 1 := by
      funext s
      simp only [unfire, ReactionNetwork.unfire, network, Pi.add_apply]
      by_cases hs : s = i
      · subst hs; simp [Pi.single_apply, add_two_ne s]
      · by_cases hs' : s = i + 2
        · subst hs'; simp [Pi.single_apply, hs]; omega
        · simp [Pi.single_apply, hs, hs']
    rw [ite_eq_left hle, hu, propensity_killedBySecond, add_single_apply_self,
      add_single_apply_add_two]
    push_cast
    ring
  · have hle : ¬ network.prod (.killedBySecond i) ≤ x := fun h' =>
      h ((single_le_iff x (i + 2) 1).1 h')
    rw [ite_eq_right hle, show x (i + 2) = 0 by omega]
    simp

end Inflow

-- The total death rate `N_i (d + (N_i - 1 + α N_{i+1} + β N_{i+2}) / Ω)` of species `i`.
noncomputable def deathRate (d α β Ω : ℝ) (x : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  x i * (d + ((x i : ℝ) - 1 + α * x (i + 1) + β * x (i + 2)) / Ω)

theorem sum_propensity (b d α β Ω : ℝ) (x : Fin 3 → ℕ) :
    ∑ r, propensity network (rateConstants b d α β Ω) r x =
      ∑ i, (b * x i + deathRate d α β Ω x i) := by
  rw [sum_reaction]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [propensity_birth, propensity_death, propensity_homocidal, propensity_killedByNext,
    propensity_killedBySecond]
  simp only [rateConstants, deathRate]
  ring

/-- The stationary master equation of the May–Leonard network, written out. -/
theorem isStationaryMasterSolution_iff (b d α β Ω : ℝ) (p : (Fin 3 → ℕ) → ℝ) :
    IsStationaryMasterSolution network (rateConstants b d α β Ω) p ↔
      ∀ x, p x * ∑ i, (b * x i + deathRate d α β Ω x i) =
        ∑ i, (p (x - Pi.single i 1) * (b * ((x i - 1 : ℕ) : ℝ)) +
          p (x + Pi.single i 1) * deathRate d α β Ω (x + Pi.single i 1) i) := by
  refine forall_congr' fun x => ?_
  rw [sum_propensity, Finset.sum_filter, sum_reaction]
  have key : ∀ i, (p (x - Pi.single i 1) * (b * ((x i - 1 : ℕ) : ℝ)) +
      p (x + Pi.single i 1) * deathRate d α β Ω (x + Pi.single i 1) i) =
      (if network.prod (.birth i) ≤ x then
        p (unfire network (.birth i) x) * propensity network (rateConstants b d α β Ω) (.birth i)
          (unfire network (.birth i) x) else 0) +
      (if network.prod (.death i) ≤ x then
        p (unfire network (.death i) x) * propensity network (rateConstants b d α β Ω) (.death i)
          (unfire network (.death i) x) else 0) +
      (if network.prod (.homocidal i) ≤ x then
        p (unfire network (.homocidal i) x) *
          propensity network (rateConstants b d α β Ω) (.homocidal i)
          (unfire network (.homocidal i) x) else 0) +
      (if network.prod (.killedByNext i) ≤ x then
        p (unfire network (.killedByNext i) x) *
          propensity network (rateConstants b d α β Ω) (.killedByNext i)
          (unfire network (.killedByNext i) x) else 0) +
      (if network.prod (.killedBySecond i) ≤ x then
        p (unfire network (.killedBySecond i) x) *
          propensity network (rateConstants b d α β Ω) (.killedBySecond i)
          (unfire network (.killedBySecond i) x) else 0) := fun i => by
    rw [inflow_birth, inflow_death, inflow_homocidal, inflow_killedByNext,
      inflow_killedBySecond]
    simp only [rateConstants, deathRate, add_single_apply_self, add_single_apply_add_one,
      add_single_apply_add_two]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ => key i]

theorem deathRate_nonneg {d α β Ω : ℝ} (hd : 0 ≤ d) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hΩ : 0 < Ω)
    (x : Fin 3 → ℕ) (i : Fin 3) : 0 ≤ deathRate d α β Ω x i := by
  unfold deathRate
  rcases Nat.eq_zero_or_pos (x i) with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ x i := by exact_mod_cast h
    have : 0 ≤ ((x i : ℝ) - 1 + α * x (i + 1) + β * x (i + 2)) / Ω := by positivity
    positivity

theorem deathRate_add_single (d α β Ω : ℝ) (x : Fin 3 → ℕ) (i : Fin 3) :
    deathRate d α β Ω (x + Pi.single i 1) i =
      ((x i : ℝ) + 1) * (d + ((x i : ℝ) + α * x (i + 1) + β * x (i + 2)) / Ω) := by
  simp only [deathRate, add_single_apply_self, add_single_apply_add_one, add_single_apply_add_two]
  push_cast
  ring

theorem total_add_single (x : Fin 3 → ℕ) (j : Fin 3) :
    ∑ s, (x + Pi.single j 1 : Fin 3 → ℕ) s = ∑ s, x s + 1 := by
  simp [Finset.sum_add_distrib]

theorem sub_single_add_single {x : Fin 3 → ℕ} {j : Fin 3} (h : 1 ≤ x j) :
    x - Pi.single j 1 + Pi.single j 1 = x := by
  funext s
  by_cases hs : s = j
  · subst hs; simp; omega
  · simp [Pi.single_apply, hs]

theorem exists_pos_of_ne_zero {x : Fin 3 → ℕ} (hx : x ≠ 0) : ∃ j, 1 ≤ x j := by
  by_contra h
  push_neg at h
  exact hx (funext fun s => by have := h s; rw [Pi.zero_apply]; omega)

/-- The stationary distributions. -/
def stationaryLaws (κ : Reaction → ℝ) : Set ((Fin 3 → ℕ) → ℝ) :=
  {p | (∀ x, 0 ≤ p x) ∧ HasSum p 1 ∧ IsStationaryMasterSolution network κ p}

/-- The point mass at the empty state. -/
noncomputable def extinctionLaw : (Fin 3 → ℕ) → ℝ := fun x => if x = 0 then 1 else 0

theorem extinctionLaw_mem_stationaryLaws (b d α β Ω : ℝ) :
    extinctionLaw ∈ stationaryLaws (rateConstants b d α β Ω) := by
  refine ⟨fun x => by unfold extinctionLaw; split_ifs <;> norm_num, ?_, ?_⟩
  · exact hasSum_ite_eq 0 1
  · rw [isStationaryMasterSolution_iff]
    intro x
    have hrhs : ∀ i, extinctionLaw (x - Pi.single i 1) * (b * ((x i - 1 : ℕ) : ℝ)) +
        extinctionLaw (x + Pi.single i 1) * deathRate d α β Ω (x + Pi.single i 1) i = 0 := by
      intro i
      have h1 : extinctionLaw (x + Pi.single i 1) = 0 := by
        unfold extinctionLaw
        rw [ite_eq_right]
        intro h
        have := congrFun h i
        simp at this
      have h2 : extinctionLaw (x - Pi.single i 1) * (b * ((x i - 1 : ℕ) : ℝ)) = 0 := by
        unfold extinctionLaw
        split_ifs with h
        · have hxi := congrFun h i
          simp only [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply] at hxi
          rw [show x i - 1 = 0 by omega]
          simp
        · simp
      rw [h1, h2]
      simp
    rw [Finset.sum_congr rfl fun i _ => hrhs i, Finset.sum_const_zero]
    unfold extinctionLaw
    split_ifs with h
    · subst h; simp [deathRate]
    · simp

/-- Zeros of a stationary law propagate up along deaths: if the outflow at `z` vanishes, a
death of species `j` cannot feed `z`, so the stationary law vanishes at `z + e_j`. -/
theorem eq_zero_of_outflow_eq_zero {b d α β Ω : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hΩ : 0 < Ω) {p : (Fin 3 → ℕ) → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hm : IsStationaryMasterSolution network (rateConstants b d α β Ω) p) {z : Fin 3 → ℕ}
    (hz : p z * ∑ i, (b * z i + deathRate d α β Ω z i) = 0) (j : Fin 3) :
    p (z + Pi.single j 1) * deathRate d α β Ω (z + Pi.single j 1) j = 0 := by
  rw [isStationaryMasterSolution_iff] at hm
  have h := (hm z).symm.trans hz
  have hnn : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ p (z - Pi.single i 1) * (b * ((z i - 1 : ℕ) : ℝ)) +
      p (z + Pi.single i 1) * deathRate d α β Ω (z + Pi.single i 1) i := fun i _ =>
    add_nonneg (mul_nonneg (hp0 _) (mul_nonneg hb (Nat.cast_nonneg _)))
      (mul_nonneg (hp0 _) (deathRate_nonneg hd hα hβ hΩ _ _))
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h j (Finset.mem_univ j)
  exact ((add_eq_zero_iff_of_nonneg (mul_nonneg (hp0 _) (mul_nonneg hb (Nat.cast_nonneg _)))
    (mul_nonneg (hp0 _) (deathRate_nonneg hd hα hβ hΩ _ _))).1 hj).2

theorem outflow_zero (b d α β Ω : ℝ) : ∑ i, (b * (0 : Fin 3 → ℕ) i + deathRate d α β Ω 0 i) = 0 := by
  simp [deathRate]

/-- **Proposition 1, uniqueness.** -/
theorem eq_zero_of_mem_stationaryLaws {b d α β Ω : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hΩ : 0 < Ω) {p : (Fin 3 → ℕ) → ℝ}
    (hp : p ∈ stationaryLaws (rateConstants b d α β Ω)) {y : Fin 3 → ℕ} (hy : y ≠ 0) :
    p y = 0 := by
  obtain ⟨hp0, -, hm⟩ := hp
  obtain ⟨n, hn⟩ : ∃ n, ∑ s, y s = n := ⟨_, rfl⟩
  induction n generalizing y with
  | zero =>
    exact absurd (funext fun s => by
      have := (Finset.sum_eq_zero_iff.1 hn) s (Finset.mem_univ s); simpa using this) hy
  | succ n ih =>
    obtain ⟨j, hj⟩ := exists_pos_of_ne_zero hy
    set z := y - Pi.single j 1 with hzdef
    have hyz : z + Pi.single j 1 = y := sub_single_add_single hj
    have hzn : ∑ s, z s = n := by
      have := total_add_single z j
      rw [hyz, hn] at this
      omega
    have hout : p z * ∑ i, (b * z i + deathRate d α β Ω z i) = 0 := by
      by_cases hz : z = 0
      · rw [hz, outflow_zero, mul_zero]
      · rw [ih hz hzn, zero_mul]
    have h := eq_zero_of_outflow_eq_zero hb hd.le hα hβ hΩ hp0 hm hout j
    rw [hyz] at h
    have hD : deathRate d α β Ω y j ≠ 0 := by
      rw [← hyz, deathRate_add_single]
      have : 0 < (d + ((z j : ℝ) + α * z (j + 1) + β * z (j + 2)) / Ω) := by positivity
      positivity
    exact (mul_eq_zero.1 h).resolve_right hD

theorem stationaryLaws_eq_singleton {b d α β Ω : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hΩ : 0 < Ω) : stationaryLaws (rateConstants b d α β Ω) = {extinctionLaw} := by
  ext p
  constructor
  · intro hp
    have hzero : ∀ y, y ≠ 0 → p y = 0 := fun y hy =>
      eq_zero_of_mem_stationaryLaws hb hd hα hβ hΩ hp hy
    have hsum := hp.2.1
    have hp_eq : p = fun x => if x = 0 then p 0 else 0 := funext fun x => by
      split_ifs with h
      · rw [h]
      · exact hzero x h
    have h1 : p 0 = 1 := by
      rw [hp_eq] at hsum
      exact (hasSum_ite_eq 0 (p 0)).unique hsum
    rw [Set.mem_singleton_iff, hp_eq, h1]
    rfl
  · rintro rfl
    exact extinctionLaw_mem_stationaryLaws b d α β Ω

/-! ### The minimal model -/

theorem add_one_add_one (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl

theorem add_one_add_two (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> rfl

theorem add_two_add_one (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl

theorem add_two_add_two (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl

theorem sum_rotate {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (i : Fin 3) :
    ∑ j, f j = f i + f (i + 1) + f (i + 2) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> abel

/-- The survivor law. -/
noncomputable def survivorLaw (r Ω : ℝ) (i : Fin 3) : (Fin 3 → ℕ) → ℝ := fun x =>
  if 1 ≤ x i ∧ x (i + 1) = 0 ∧ x (i + 2) = 0 then
    (r * Ω) ^ x i / ((x i).factorial * (Real.exp (r * Ω) - 1)) else 0

theorem survivorLaw_single (r Ω : ℝ) (i : Fin 3) (n : ℕ) :
    survivorLaw r Ω i (Pi.single i n) =
      if 1 ≤ n then (r * Ω) ^ n / (n.factorial * (Real.exp (r * Ω) - 1)) else 0 := by
  simp [survivorLaw, Pi.single_apply, add_one_ne i, add_two_ne i]

theorem survivorLaw_eq_zero {r Ω : ℝ} {i : Fin 3} {x : Fin 3 → ℕ}
    (h : 1 ≤ x (i + 1) ∨ 1 ≤ x (i + 2)) : survivorLaw r Ω i x = 0 := by
  unfold survivorLaw
  rw [ite_eq_right]
  intro h'
  omega

theorem survivorLaw_zero (r Ω : ℝ) (i : Fin 3) : survivorLaw r Ω i 0 = 0 := by
  simp [survivorLaw]

theorem survivorLaw_nonneg {r Ω : ℝ} (hc : 0 < r * Ω) (i : Fin 3) (x : Fin 3 → ℕ) :
    0 ≤ survivorLaw r Ω i x := by
  have hE : 0 < Real.exp (r * Ω) - 1 := by linarith [Real.add_one_lt_exp hc.ne']
  unfold survivorLaw
  split_ifs
  · positivity
  · exact le_rfl

theorem eq_single_of {x : Fin 3 → ℕ} {i : Fin 3} (h1 : x (i + 1) = 0) (h2 : x (i + 2) = 0) :
    x = Pi.single i (x i) := by
  funext s
  by_cases hs : s = i
  · subst hs; simp
  · have : s = i + 1 ∨ s = i + 2 := by fin_cases i <;> fin_cases s <;> simp_all
    rcases this with rfl | rfl
    · simp [Pi.single_apply, add_one_ne i, h1]
    · simp [Pi.single_apply, add_two_ne i, h2]

theorem hasSum_survivorLaw {r Ω : ℝ} (hc : 0 < r * Ω) (i : Fin 3) :
    HasSum (survivorLaw r Ω i) 1 := by
  have hE : Real.exp (r * Ω) - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hc.ne']
  have hinj : Function.Injective (fun n : ℕ => (Pi.single i n : Fin 3 → ℕ)) :=
    fun a b h => by simpa using congrFun h i
  rw [← hinj.hasSum_iff]
  · have hexp : HasSum (fun n : ℕ => (r * Ω) ^ n / n.factorial) (Real.exp (r * Ω)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (r * Ω)
    have h0 : HasSum (fun n : ℕ => if 1 ≤ n then (r * Ω) ^ n / n.factorial else 0)
        (Real.exp (r * Ω) - 1) := by
      have := hexp.update 0 0
      convert this using 1
      · funext n
        rcases n with _ | n
        · simp
        · simp [Function.update]
      · simp; ring
    have := h0.div_const (Real.exp (r * Ω) - 1)
    rw [div_self hE] at this
    refine this.congr_fun fun n => ?_
    simp only [Function.comp, survivorLaw_single]
    split_ifs
    · rw [div_div]
    · simp
  · intro x hx
    apply survivorLaw_eq_zero (i := i)
    by_contra h
    push_neg at h
    exact hx ⟨x i, (eq_single_of (by omega) (by omega)).symm⟩

theorem sub_single_apply_of_ne {x : Fin 3 → ℕ} {i j : Fin 3} (h : j ≠ i) :
    (x - Pi.single i 1 : Fin 3 → ℕ) j = x j := by
  simp [Pi.single_apply, h]

theorem add_single_apply_of_ne {x : Fin 3 → ℕ} {i j : Fin 3} (h : j ≠ i) :
    (x + Pi.single i 1 : Fin 3 → ℕ) j = x j := by
  simp [Pi.single_apply, h]

theorem single_sub_single (i : Fin 3) (n : ℕ) :
    (Pi.single i n - Pi.single i 1 : Fin 3 → ℕ) = Pi.single i (n - 1) := by
  funext s; by_cases hs : s = i
  · subst hs; simp
  · simp [Pi.single_apply, hs]

theorem single_add_single (i : Fin 3) (n : ℕ) :
    (Pi.single i n + Pi.single i 1 : Fin 3 → ℕ) = Pi.single i (n + 1) := by
  funext s; by_cases hs : s = i
  · subst hs; simp
  · simp [Pi.single_apply, hs]

/-- The stationary master equation of the minimal model at the state `n e_i`: the inflow from
the two-species states `n e_i + e_{i+1}` and `n e_i + e_{i+2}` is explicit. -/
theorem master_single {r α β Ω : ℝ} {p : (Fin 3 → ℕ) → ℝ}
    (hm : IsStationaryMasterSolution network (rateConstants r 0 α β Ω) p) (i : Fin 3) (n : ℕ) :
    p (Pi.single i n) * (r * n + n * ((n : ℝ) - 1) / Ω) =
      p (Pi.single i (n - 1)) * (r * ((n - 1 : ℕ) : ℝ)) +
        p (Pi.single i (n + 1)) * (((n : ℝ) + 1) * n / Ω) +
        p (Pi.single i n + Pi.single (i + 1) 1) * (β * n / Ω) +
        p (Pi.single i n + Pi.single (i + 2) 1) * (α * n / Ω) := by
  rw [isStationaryMasterSolution_iff] at hm
  have h := hm (Pi.single i n)
  rw [sum_rotate _ i, sum_rotate _ i] at h
  have e1 : (Pi.single i n : Fin 3 → ℕ) (i + 1) = 0 := by simp [Pi.single_apply, add_one_ne i]
  have e2 : (Pi.single i n : Fin 3 → ℕ) (i + 2) = 0 := by simp [Pi.single_apply, add_two_ne i]
  have e0 : (Pi.single i n : Fin 3 → ℕ) i = n := by simp
  have d0 : deathRate 0 α β Ω (Pi.single i n) i = n * ((n : ℝ) - 1) / Ω := by
    simp only [deathRate, e0, e1, e2]; push_cast; ring
  have d1 : deathRate 0 α β Ω (Pi.single i n) (i + 1) = 0 := by simp [deathRate, e1]
  have d2 : deathRate 0 α β Ω (Pi.single i n) (i + 2) = 0 := by simp [deathRate, e2]
  have r0 : deathRate 0 α β Ω (Pi.single i n + Pi.single i 1) i = ((n : ℝ) + 1) * n / Ω := by
    rw [deathRate_add_single, e0, e1, e2]; push_cast; ring
  have r1 : deathRate 0 α β Ω (Pi.single i n + Pi.single (i + 1) 1) (i + 1) = β * n / Ω := by
    rw [deathRate_add_single, e1, add_one_add_one, e2, add_one_add_two, e0]; push_cast; ring
  have r2 : deathRate 0 α β Ω (Pi.single i n + Pi.single (i + 2) 1) (i + 2) = α * n / Ω := by
    rw [deathRate_add_single, e2, add_two_add_one, e0, add_two_add_two, e1]; push_cast; ring
  rw [e0, e1, e2, d0, d1, d2, r0, r1, r2, single_sub_single, single_add_single] at h
  simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, add_zero, zero_add] at h
  linarith

/-- The survivor law of species `i` solves the stationary master equation of the minimal model:
on the axis of species `i` this is detailed balance, `r n π(n) = (n + 1) n π(n + 1) / Ω`, and off
it both sides vanish. -/
theorem isStationaryMasterSolution_survivorLaw {r α β Ω : ℝ} (hΩ : 0 < Ω) (i : Fin 3) :
    IsStationaryMasterSolution network (rateConstants r 0 α β Ω) (survivorLaw r Ω i) := by
  rw [isStationaryMasterSolution_iff]
  intro x
  by_cases hoff : 1 ≤ x (i + 1) ∨ 1 ≤ x (i + 2)
  · -- off the axis: every term vanishes
    rw [survivorLaw_eq_zero hoff, zero_mul]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : survivorLaw r Ω i (x + Pi.single j 1) = 0 := by
      apply survivorLaw_eq_zero
      rcases hoff with h | h
      · left; simp only [Pi.add_apply]; omega
      · right; simp only [Pi.add_apply]; omega
    have h2 : survivorLaw r Ω i (x - Pi.single j 1) * (r * ((x j - 1 : ℕ) : ℝ)) = 0 := by
      by_cases hj : x j - 1 = 0
      · rw [hj]; simp
      · rw [survivorLaw_eq_zero, zero_mul]
        rcases hoff with h | h
        · left
          by_cases hji : j = i + 1
          · subst hji; simp; omega
          · rw [sub_single_apply_of_ne (Ne.symm hji)]; exact h
        · right
          by_cases hji : j = i + 2
          · subst hji; simp; omega
          · rw [sub_single_apply_of_ne (Ne.symm hji)]; exact h
    rw [h1, h2]
    simp
  · -- on the axis: `x = n e_i`
    push_neg at hoff
    obtain ⟨n, hn⟩ : ∃ n, x i = n := ⟨_, rfl⟩
    have hx : x = Pi.single i n := hn ▸ eq_single_of (by omega) (by omega)
    subst hx
    rw [sum_rotate _ i, sum_rotate _ i]
    have e1 : ∀ m : ℕ, (Pi.single i m : Fin 3 → ℕ) (i + 1) = 0 := fun m => by
      simp [Pi.single_apply, add_one_ne i]
    have e2 : ∀ m : ℕ, (Pi.single i m : Fin 3 → ℕ) (i + 2) = 0 := fun m => by
      simp [Pi.single_apply, add_two_ne i]
    have e0 : ∀ m : ℕ, (Pi.single i m : Fin 3 → ℕ) i = m := fun m => by simp
    have q1 : survivorLaw r Ω i (Pi.single i n + Pi.single (i + 1) 1) = 0 :=
      survivorLaw_eq_zero (Or.inl (by simp [Pi.single_apply, add_one_ne i]))
    have q2 : survivorLaw r Ω i (Pi.single i n + Pi.single (i + 2) 1) = 0 :=
      survivorLaw_eq_zero (Or.inr (by simp [Pi.single_apply, add_two_ne i]))
    rw [e0, e1, e2, q1, q2, single_sub_single, single_add_single, survivorLaw_single,
      survivorLaw_single, survivorLaw_single]
    simp only [deathRate, e0, e1, e2, Nat.zero_sub, Nat.cast_zero, mul_zero, zero_mul,
      add_zero, zero_add]
    rcases Nat.lt_or_ge n 1 with h0 | h1
    · obtain rfl : n = 0 := by omega
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, show 1 ≤ m + 1 from by omega,
        show 1 ≤ m + 1 + 1 from by omega, ite_true]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp only [show ¬ (1 ≤ 0) from by omega, ite_false, zero_mul, zero_add]
        simp only [Nat.factorial, Nat.cast_one, Nat.cast_ofNat]
        push_cast
        field_simp
        ring
      · simp only [show 1 ≤ m from hm, ite_true]
        rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
        push_cast
        field_simp
        ring

theorem survivorLaw_mem_stationaryLaws {r α β Ω : ℝ} (hr : 0 < r) (hΩ : 0 < Ω) (i : Fin 3) :
    survivorLaw r Ω i ∈ stationaryLaws (rateConstants r 0 α β Ω) :=
  ⟨survivorLaw_nonneg (mul_pos hr hΩ) i, hasSum_survivorLaw (mul_pos hr hΩ) i,
    isStationaryMasterSolution_survivorLaw hΩ i⟩

/-- A birth–death balance with nonnegative injections `f`: if `a ≥ 0` is summable and, for
`n ≥ 1`, `a n (r n + n (n - 1) / Ω) = a (n - 1) r (n - 1) + a (n + 1) (n + 1) n / Ω + f n`, then
the injections vanish and `a` is in detailed balance. The net upward flux from `n` to `n + 1` is
`f 1 + ⋯ + f n`; were it positive, `a n ≥ f k / (r n)` would not be summable. -/
theorem injection_eq_zero {r Ω : ℝ} (hr : 0 < r) (hΩ : 0 < Ω) {a f : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hf : ∀ n, 0 ≤ f n) (hsum : Summable a)
    (hbal : ∀ n, 1 ≤ n → a n * (r * n + n * ((n : ℝ) - 1) / Ω) =
      a (n - 1) * (r * ((n - 1 : ℕ) : ℝ)) + a (n + 1) * (((n : ℝ) + 1) * n / Ω) + f n) :
    (∀ n, 1 ≤ n → f n = 0) ∧ ∀ n, a (n + 1) * (((n : ℝ) + 1) * n / Ω) = a n * (r * n) := by
  set G : ℕ → ℝ := fun n => a n * (r * n) - a (n + 1) * (((n : ℝ) + 1) * n / Ω) with hG
  have hG0 : G 0 = 0 := by simp [hG]
  have hGs : ∀ n, G (n + 1) = G n + f (n + 1) := fun n => by
    have h := hbal (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    simp only [hG]
    push_cast at h ⊢
    linear_combination h
  have hGmono : Monotone G := monotone_nat_of_le_succ fun n => by
    rw [hGs]; linarith [hf (n + 1)]
  have hfG : ∀ k n, 1 ≤ k → k ≤ n → f k ≤ G n := fun k n hk hkn => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := hGs j
    have h2 := hGmono (Nat.zero_le j)
    have h3 := hGmono hkn
    linarith
  have hf0 : ∀ n, 1 ≤ n → f n = 0 := by
    intro k hk
    by_contra hne
    have hpos : 0 < f k := lt_of_le_of_ne (hf k) (Ne.symm hne)
    -- `a (m + k) ≥ f k / (r (m + k))`
    have hlow : ∀ m : ℕ, f k / r * (1 / ((m + k : ℕ) : ℝ)) ≤ a (m + k) := fun m => by
      have hmk : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
      have hG' := hfG k (m + k) hk (by omega)
      have hnn : 0 ≤ a (m + k + 1) * ((((m + k : ℕ) : ℝ) + 1) * ((m + k : ℕ) : ℝ) / Ω) := by
        have := ha (m + k + 1); positivity
      have : f k ≤ a (m + k) * (r * ((m + k : ℕ) : ℝ)) := by
        simp only [hG] at hG'; linarith
      rw [mul_one_div, div_div, div_le_iff₀ (by positivity)]
      linarith
    have hs : Summable fun m : ℕ => f k / r * (1 / ((m + k : ℕ) : ℝ)) :=
      Summable.of_nonneg_of_le (fun m => by positivity) hlow
        ((summable_nat_add_iff k).2 hsum)
    have hs' : Summable fun m : ℕ => 1 / ((m + k : ℕ) : ℝ) := by
      have := hs.mul_left (r / f k)
      refine this.congr fun m => ?_
      field_simp
    have : Summable fun m : ℕ => 1 / (m : ℝ) :=
      (summable_nat_add_iff k).1 (by simpa [Nat.cast_add] using hs')
    exact Real.not_summable_one_div_natCast this
  refine ⟨hf0, fun n => ?_⟩
  have hGz : ∀ n, G n = 0 := fun n => by
    induction n with
    | zero => exact hG0
    | succ n ih => rw [hGs, ih, hf0 (n + 1) (by omega), add_zero]
  have := hGz n
  simp only [hG] at this
  linarith

/-- On the axis of species `i`, the stationary master equation of the minimal model has no
inflow from the two-species states and is in detailed balance. -/
theorem axis_balance {r α β Ω : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hΩ : 0 < Ω)
    {p : (Fin 3 → ℕ) → ℝ} (hp : p ∈ stationaryLaws (rateConstants r 0 α β Ω)) (i : Fin 3) :
    (∀ n, 1 ≤ n → p (Pi.single i n + Pi.single (i + 1) 1) * (β * n / Ω) +
      p (Pi.single i n + Pi.single (i + 2) 1) * (α * n / Ω) = 0) ∧
    ∀ n, p (Pi.single i (n + 1)) * (((n : ℝ) + 1) * n / Ω) = p (Pi.single i n) * (r * n) := by
  obtain ⟨hp0, hsum, hm⟩ := hp
  have hinj : Function.Injective (fun n : ℕ => (Pi.single i n : Fin 3 → ℕ)) :=
    fun a b h => by simpa using congrFun h i
  refine injection_eq_zero hr hΩ (a := fun n => p (Pi.single i n)) (fun n => hp0 _)
    (fun n => ?_) (hsum.summable.comp_injective hinj) fun n _ => ?_
  · have h1 := hp0 (Pi.single i n + Pi.single (i + 1) 1)
    have h2 := hp0 (Pi.single i n + Pi.single (i + 2) 1)
    positivity
  · have := master_single hm i n
    linarith

theorem fin3_cases (k s : Fin 3) : s = k ∨ s = k + 1 ∨ s = k + 2 := by
  fin_cases k <;> fin_cases s <;> decide

-- Two cyclically adjacent species are present (in `Fin 3`, any two species are adjacent).
def IsMixed (x : Fin 3 → ℕ) : Prop := ∃ k, 1 ≤ x k ∧ 1 ≤ x (k + 1)

theorem trichotomy (x : Fin 3 → ℕ) :
    x = 0 ∨ IsMixed x ∨ ∃ i, 1 ≤ x i ∧ x (i + 1) = 0 ∧ x (i + 2) = 0 := by
  rcases Nat.eq_zero_or_pos (x 0) with h0 | h0 <;> rcases Nat.eq_zero_or_pos (x 1) with h1 | h1 <;>
    rcases Nat.eq_zero_or_pos (x 2) with h2 | h2
  · left; funext s; fin_cases s <;> simp [h0, h1, h2]
  · right; right; exact ⟨2, h2, h0, h1⟩
  · right; right; exact ⟨1, h1, h2, h0⟩
  · right; left; exact ⟨1, h1, h2⟩
  · right; right; exact ⟨0, h0, h1, h2⟩
  · right; left; exact ⟨2, h2, h0⟩
  · right; left; exact ⟨0, h0, h1⟩
  · right; left; exact ⟨0, h0, h1⟩

theorem survivorLaw_eq_zero_of_isMixed {r Ω : ℝ} {x : Fin 3 → ℕ} (hx : IsMixed x) (j : Fin 3) :
    survivorLaw r Ω j x = 0 := by
  obtain ⟨k, hk, hk1⟩ := hx
  apply survivorLaw_eq_zero
  rcases fin3_cases k j with rfl | rfl | rfl
  · exact Or.inl hk1
  · right; rwa [add_one_add_two]
  · left; rwa [add_two_add_one]

theorem eq_single_add_single {x : Fin 3 → ℕ} {k : Fin 3} (h0 : x k = 1) (h1 : x (k + 1) = 1)
    (h2 : x (k + 2) = 0) : x = Pi.single k 1 + Pi.single (k + 1) 1 := by
  funext s
  rcases fin3_cases k s with rfl | rfl | rfl
  · simp [Pi.single_apply, (add_one_ne s).symm, h0]
  · simp [Pi.single_apply, add_one_ne k, h1]
  · simp [Pi.single_apply, add_two_ne k, add_two_ne_add_one k, h2]

/-- **No stationary mass on two or three species.** In the minimal model with `α + β > 0`, every
stationary distribution vanishes at every state with at least two species present. -/
theorem eq_zero_of_isMixed {r α β Ω : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β) (hΩ : 0 < Ω) {p : (Fin 3 → ℕ) → ℝ}
    (hp : p ∈ stationaryLaws (rateConstants r 0 α β Ω)) {x : Fin 3 → ℕ} (hx : IsMixed x) :
    p x = 0 := by
  have hbal := axis_balance hr hα hβ hΩ hp
  obtain ⟨hp0, -, hm⟩ := hp
  -- a positive death rate from a two-species state whose target carries no mass
  have key : ∀ z j, p z = 0 → deathRate 0 α β Ω (z + Pi.single j 1) j ≠ 0 →
      p (z + Pi.single j 1) = 0 := fun z j hz hD => by
    have h := eq_zero_of_outflow_eq_zero hr.le le_rfl hα hβ hΩ hp0 hm
      (by rw [hz, zero_mul]) j
    exact (mul_eq_zero.1 h).resolve_right hD
  obtain ⟨n, hn⟩ : ∃ n, ∑ s, x s = n := ⟨_, rfl⟩
  induction n generalizing x with
  | zero =>
    obtain ⟨k, hk, -⟩ := hx
    have := Finset.single_le_sum (f := x) (fun s _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  | succ n ih =>
    obtain ⟨k, hk, hk1⟩ := hx
    by_cases hbig : ∃ j, 2 ≤ x j
    · obtain ⟨j, hj⟩ := hbig
      set z := x - Pi.single j 1
      have hzx : z + Pi.single j 1 = x := sub_single_add_single (by omega)
      have hzmix : IsMixed z := by
        refine ⟨k, ?_, ?_⟩
        · by_cases hjk : k = j
          · subst hjk; simp [z]; omega
          · simp only [z, sub_single_apply_of_ne hjk]; exact hk
        · by_cases hjk : k + 1 = j
          · subst hjk; simp [z]; omega
          · simp only [z, sub_single_apply_of_ne hjk]; exact hk1
      have hzn : ∑ s, z s = n := by
        have := total_add_single z j
        rw [hzx, hn] at this
        omega
      rw [← hzx]
      refine key z j (ih hzmix hzn) ?_
      rw [deathRate_add_single]
      have : (1 : ℝ) ≤ z j := by
        have : 1 ≤ z j := by simp [z]; omega
        exact_mod_cast this
      have : 0 < 0 + ((z j : ℝ) + α * z (j + 1) + β * z (j + 2)) / Ω := by positivity
      positivity
    · push_neg at hbig
      have hk' : x k = 1 := by have := hbig k; omega
      have hk1' : x (k + 1) = 1 := by have := hbig (k + 1); omega
      rcases Nat.eq_zero_or_pos (x (k + 2)) with h2 | h2
      · -- `x = e_k + e_{k+1}`: no inflow into the axes of `k` and `k + 1`
        have hx' := eq_single_add_single hk' hk1' h2
        have hA := (hbal k).1 1 le_rfl
        have hB := (hbal (k + 1)).1 1 le_rfl
        rw [add_one_add_two, add_comm (Pi.single (k + 1) 1 : Fin 3 → ℕ) (Pi.single k 1)] at hB
        rw [← hx'] at hA hB
        have h1 := hp0 (Pi.single k 1 + Pi.single (k + 2) 1)
        have h2' := hp0 (Pi.single (k + 1) 1 + Pi.single (k + 1 + 1) 1)
        have hx0 := hp0 x
        simp only [Nat.cast_one, mul_one] at hA hB
        have hA' : p x * (β / Ω) = 0 := by
          have : 0 ≤ p (Pi.single k 1 + Pi.single (k + 2) 1) * (α / Ω) := by positivity
          have : 0 ≤ p x * (β / Ω) := by positivity
          linarith
        have hB' : p x * (α / Ω) = 0 := by
          have : 0 ≤ p (Pi.single (k + 1) 1 + Pi.single (k + 1 + 1) 1) * (β / Ω) := by
            positivity
          have : 0 ≤ p x * (α / Ω) := by positivity
          linarith
        have : p x * ((α + β) / Ω) = 0 := by rw [add_div, mul_add]; linarith
        exact (mul_eq_zero.1 this).resolve_right (by positivity)
      · -- all three species, one each: remove species `k`
        have hk2 : x (k + 2) = 1 := by have := hbig (k + 2); omega
        set z := x - Pi.single k 1
        have hzx : z + Pi.single k 1 = x := sub_single_add_single (by omega)
        have hzmix : IsMixed z := by
          refine ⟨k + 1, ?_, ?_⟩
          · simp only [z, sub_single_apply_of_ne (add_one_ne k)]; omega
          · rw [add_one_add_one]
            simp only [z, sub_single_apply_of_ne (add_two_ne k)]; omega
        have hzn : ∑ s, z s = n := by
          have := total_add_single z k
          rw [hzx, hn] at this
          omega
        rw [← hzx]
        refine key z k (ih hzmix hzn) ?_
        rw [deathRate_add_single]
        have hz0 : z k = 0 := by simp [z, hk']
        have hz1 : z (k + 1) = 1 := by simp only [z, sub_single_apply_of_ne (add_one_ne k)]; exact hk1'
        have hz2 : z (k + 2) = 1 := by simp only [z, sub_single_apply_of_ne (add_two_ne k)]; exact hk2
        rw [hz0, hz1, hz2]
        push_cast
        have : 0 < (α + β) / Ω := by positivity
        have : (0 + 1) * (0 + (0 + α * 1 + β * 1) / Ω) = (α + β) / Ω := by ring
        rw [this]
        positivity

end Domains.Biology.Dynamics.StochasticMayLeonard
