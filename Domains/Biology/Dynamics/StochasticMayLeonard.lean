/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNErgodicity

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

end Domains.Biology.Dynamics.StochasticMayLeonard
