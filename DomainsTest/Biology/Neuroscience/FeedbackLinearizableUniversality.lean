/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.FeedbackLinearizableUniversality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tests for feedback-linearizable universality

`DomainsTest.Biology.FeedbackLinearizableUniversality.constant_targets_emulated` applies
universality to two second-order chains with coupled target dynamics and nonzero constant
trajectories. It verifies initialization, exact tracking, a uniform feedback bound, and smooth
bounded compensation preserving the selected trajectory. Coordinate examples exercise both
successor and terminal coordinates of the chains.

`DomainsTest.Biology.FeedbackLinearizableUniversality.decaying_targets_emulated` applies
universality to a sheared circuit with nonzero drift cancellation and scaled inputs. Its coupled
exponential targets have time-varying jets and forcing and satisfy the uniform bound hypotheses.
-/

@[expose] public section

namespace DomainsTest.Biology.FeedbackLinearizableUniversality

open WantedExt.Biology.FeedbackLinearizableUniversalityWanted
open scoped ContDiff

private abbrev orders : Fin 2 → ℕ := fun _ => 2

private def fields (i : Fin 2) (_ : State 2 orders) : State 2 orders :=
  chainInput 2 orders (Pi.single i 1)

private def coupled (x : State 2 orders) : Fin 2 → ℝ :=
  fun _ => x 0 0 + x 1 0

private def target (i : Fin 2) : ℝ → ℝ := fun _ => 1 + (i.val : ℝ)

private def forcing (_ : ℝ) : Fin 2 → ℝ := fun _ => -3

private theorem drift_smooth : ContDiff ℝ ∞ (chainDrift 2 orders) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  dsimp [chainDrift]
  split_ifs with hj
  · exact contDiff_pi.1 (contDiff_pi.1
      (contDiff_id : ContDiff ℝ ∞ (id : State 2 orders → State 2 orders)) i)
      ⟨j.val + 1, hj⟩
  · exact contDiff_const

private theorem fields_sum (x : State 2 orders) (v : Fin 2 → ℝ) :
    (∑ i, v i • fields i x) = chainInput 2 orders v := by
  funext i j
  simp [fields, chainInput, Pi.single_apply]

private theorem chains_linearizable :
    IsFeedbackLinearizable 2 orders (chainDrift 2 orders) fields := by
  refine ⟨Equiv.refl _, fun _ => 0, fun _ => ContinuousLinearMap.id ℝ _,
    contDiff_id, contDiff_id, contDiff_const, contDiff_const, ?_, ?_, ?_⟩
  · intro x
    exact Function.bijective_id
  · intro x
    simp
  · intro x v
    simpa using fields_sum x v

private theorem coupled_smooth : ContDiff ℝ ∞ coupled := by
  apply contDiff_pi.2
  intro i
  exact (contDiff_pi.1 (contDiff_pi.1 contDiff_id 0) 0).add
    (contDiff_pi.1 (contDiff_pi.1 contDiff_id 1) 0)

private theorem target_solution : IsTargetSolution 2 orders coupled forcing target := by
  constructor
  · intro i j t ht
    change HasDerivWithinAt
      (iteratedDerivWithin j.val (fun _ : ℝ => 1 + (i.val : ℝ)) (Set.Ici 0))
      (iteratedDerivWithin (j.val + 1) (fun _ : ℝ => 1 + (i.val : ℝ)) (Set.Ici 0) t)
      (Set.Ici 0) t
    convert hasDerivWithinAt_const t (Set.Ici 0)
      (if j.val = 0 then 1 + (i.val : ℝ) else 0) using 1
    · funext s
      exact iteratedDerivWithin_const
    · simp [iteratedDerivWithin_const]
  · intro i t ht
    change iteratedDerivWithin 2 (fun _ : ℝ => 1 + (i.val : ℝ)) (Set.Ici 0) t =
      coupled (jet 2 orders target t) i + forcing t i
    norm_num [target, coupled, forcing, jet, iteratedDerivWithin_const]

private theorem target_bound (t : ℝ) (i : Fin 2) (j : Fin (orders i)) :
    |jet 2 orders target t i j| ≤ (3 : ℝ) := by
  change |iteratedDerivWithin j.val (fun _ : ℝ => 1 + (i.val : ℝ)) (Set.Ici 0) t| ≤ 3
  fin_cases i <;> fin_cases j <;> norm_num [iteratedDerivWithin_const]

example (x : State 2 orders) (i : Fin 2) : chainDrift 2 orders x i 0 = x i 1 := by
  simp [chainDrift, orders]

example (x : State 2 orders) (i : Fin 2) : chainDrift 2 orders x i 1 = 0 := by
  simp [chainDrift, orders]

example (v : Fin 2 → ℝ) (i : Fin 2) : chainInput 2 orders v i 0 = 0 := by
  simp [chainInput, orders]

example (v : Fin 2 → ℝ) (i : Fin 2) : chainInput 2 orders v i 1 = v i := by
  simp [chainInput, orders]

/-- `DomainsTest.Biology.FeedbackLinearizableUniversality.constant_targets_emulated` tests
emulation of the constant outputs one and two in a coupled system, including initialization,
uniform feedback bounds, and compensation that agrees along the entire selected trajectory. -/
theorem constant_targets_emulated :
    ∃ K : State 2 (fun _ => 2) × (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ∃ h : State 2 (fun _ => 2) → (Fin 2 → ℝ), ∃ b q : ℝ,
        ∃ P : State 2 (fun _ => 2) × (Fin 2 → ℝ) → (Fin 2 → ℝ),
          ∃ u₀ : ℝ → (Fin 2 → ℝ), ∃ x : ℝ → State 2 (fun _ => 2),
            ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ h ∧ 0 < b ∧ b < q ∧ ContDiff ℝ ∞ P ∧
            (∀ p i, |q * Real.tanh (P p i)| ≤ q) ∧
            (∀ p, (∀ i, |K p i| ≤ b) → ∀ i, q * Real.tanh (P p i) = K p i) ∧
            Emulates 2 (fun _ => 2) (chainDrift 2 (fun _ => 2))
              (fun i _ => chainInput 2 (fun _ => 2) (Pi.single i 1)) K h
              (fun _ _ => -3) u₀ (fun i _ => 1 + (i.val : ℝ)) x ∧
            (∀ t, 0 ≤ t → ∀ i, |K (x t, (fun _ => -3) + u₀ t) i| ≤ b) ∧
            (∀ t, 0 ≤ t → ∀ i,
              q * Real.tanh (P (x t, (fun _ => -3) + u₀ t) i) =
                K (x t, (fun _ => -3) + u₀ t) i) := by
  obtain ⟨K, h, hK, hh, B, hB, hcomp, htrack⟩ :=
    universality_of_feedback_linearizable_circuits 2 (by norm_num) orders
      (fun _ => by norm_num [orders]) (chainDrift 2 orders) fields drift_smooth
      (fun _ => contDiff_const) chains_linearizable coupled coupled_smooth
  obtain ⟨q, hq, P, hP, hPbound, hPexact⟩ := hcomp 3 (by norm_num)
  obtain ⟨u₀, x, hE, hbound⟩ := htrack forcing target target_solution
  have hfeedback : ∀ t, 0 ≤ t → ∀ i, |K (x t, forcing t + u₀ t) i| ≤ B 3 :=
    hbound 3 (by norm_num) (by intros; norm_num [forcing]) (by intros; exact target_bound _ _ _)
  exact ⟨K, h, B 3, q, P, u₀, x, hK, hh, hB 3 (by norm_num), hq, hP, hPbound,
    hPexact, hE, hfeedback, fun t ht => hPexact _ (hfeedback t ht)⟩

private noncomputable def shear (a : ℝ) : State 2 orders →L[ℝ] State 2 orders where
  toLinearMap :=
    { toFun := fun x i j => if j = 0 then x i 0 else x i 1 + a * x i 0
      map_add' := by
        intro x y
        funext i j
        fin_cases j <;> simp [Pi.add_apply]
        ring
      map_smul' := by
        intro c x
        funext i j
        fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul]
        ring }
  cont := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp <;> fun_prop

private noncomputable def coordinates : State 2 orders ≃ State 2 orders where
  toFun := shear 1
  invFun := shear (-1)
  left_inv x := by
    funext i j
    fin_cases j <;> simp [shear]
  right_inv x := by
    funext i j
    fin_cases j <;> simp [shear]

private def circuitDrift (x : State 2 orders) : State 2 orders :=
  fun i j => if j = 0 then x i 0 + x i 1 else 1 - x i 0 - x i 1

private def circuitFields (i : Fin 2) (_ : State 2 orders) : State 2 orders :=
  chainInput 2 orders (Pi.single i 2)

private theorem circuit_smooth : ContDiff ℝ ∞ circuitDrift := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  fin_cases j <;> dsimp [circuitDrift] <;> fun_prop

private theorem circuit_fields_sum (x : State 2 orders) (v : Fin 2 → ℝ) :
    (∑ i, v i • circuitFields i x) = chainInput 2 orders (2 • v) := by
  funext i j
  simp [circuitFields, chainInput, Pi.single_apply, mul_comm]

private theorem circuit_linearizable :
    IsFeedbackLinearizable 2 orders circuitDrift circuitFields := by
  refine ⟨coordinates, fun _ _ => -(1 / 2 : ℝ),
    fun _ => (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _,
    (shear 1).contDiff, (shear (-1)).contDiff, contDiff_const, contDiff_const,
    ?_, ?_, ?_⟩
  · intro x
    apply Function.bijective_iff_has_inverse.2
    refine ⟨fun v => 2 • v, ?_, ?_⟩ <;> intro v <;> funext i <;>
      norm_num [Pi.smul_apply, smul_eq_mul] <;> ring
  · intro x
    change fderiv ℝ (shear 1) x _ = _
    rw [(shear 1).fderiv, circuit_fields_sum]
    funext i j
    fin_cases j <;> simp [shear, circuitDrift, chainInput, chainDrift,
      orders, coordinates] <;> ring
  · intro x v
    change fderiv ℝ (shear 1) x _ = _
    rw [(shear 1).fderiv, circuit_fields_sum]
    funext i j
    fin_cases j <;> norm_num [shear, chainInput, orders, Pi.smul_apply, smul_eq_mul]
    ring

private noncomputable def decayTarget (i : Fin 2) (t : ℝ) : ℝ :=
  (1 + (i.val : ℝ)) * Real.exp (-t)

private noncomputable def decayForcing (t : ℝ) (i : Fin 2) : ℝ :=
  ((i.val : ℝ) - 2) * Real.exp (-t)

private theorem decay_derivative (a t : ℝ) :
    HasDerivAt (fun s => a * Real.exp (-s)) (-a * Real.exp (-t)) t := by
  simpa [Function.comp_def, mul_neg, neg_mul] using
    (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_mul a)

private theorem decay_jet (i : Fin 2) (r : ℕ) (hr : r ≤ 2) (t : ℝ) (ht : 0 ≤ t) :
    iteratedDerivWithin r (decayTarget i) (Set.Ici 0) t =
      (-1 : ℝ) ^ r * (1 + (i.val : ℝ)) * Real.exp (-t) := by
  have hs : ContDiff ℝ ∞ (decayTarget i) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_id.neg)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (hs.of_le (by simp)).contDiffAt ht]
  have hfirst : deriv (decayTarget i) =
      fun s => -(1 + (i.val : ℝ)) * Real.exp (-s) := by
    funext s
    exact (decay_derivative (1 + (i.val : ℝ)) s).deriv
  have hsecond : deriv (fun s => -(1 + (i.val : ℝ)) * Real.exp (-s)) =
      fun s => (1 + (i.val : ℝ)) * Real.exp (-s) := by
    funext s
    simpa using (decay_derivative (-(1 + (i.val : ℝ))) s).deriv
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with h | h | h
  · subst r
    simp [decayTarget]
  · subst r
    rw [iteratedDeriv_one, hfirst]
    norm_num
  · subst r
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst, hsecond]
    norm_num

private theorem decay_solution :
    IsTargetSolution 2 orders coupled decayForcing decayTarget := by
  constructor
  · intro i j t ht
    have hj : j.val ≤ 1 := by have := j.isLt; dsimp [orders] at this; omega
    have hd := (decay_derivative
      ((-1 : ℝ) ^ j.val * (1 + (i.val : ℝ))) t).hasDerivWithinAt (s := Set.Ici 0)
    have heq : Set.EqOn (iteratedDerivWithin j.val (decayTarget i) (Set.Ici 0))
        (fun s => (-1 : ℝ) ^ j.val * (1 + (i.val : ℝ)) * Real.exp (-s)) (Set.Ici 0) :=
      fun s hs => decay_jet i j.val (by omega) s hs
    convert hd.congr (fun s hs => heq hs) (heq ht) using 1
    rw [decay_jet i (j.val + 1) (by omega) t ht, pow_succ]
    ring
  · intro i t ht
    change iteratedDerivWithin 2 (decayTarget i) (Set.Ici 0) t = _
    simp [decay_jet i 2 (by omega) t ht, coupled, jet, decayForcing,
      iteratedDerivWithin_zero, decayTarget]
    ring

private theorem decay_bound (t : ℝ) (ht : 0 ≤ t) (i : Fin 2)
    (j : Fin (orders i)) : |jet 2 orders decayTarget t i j| ≤ (3 : ℝ) := by
  have hpos := (Real.exp_pos (-t)).le
  have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hj : j.val ≤ 2 := by have := j.isLt; dsimp [orders] at this; omega
  change |iteratedDerivWithin j.val (decayTarget i) (Set.Ici 0) t| ≤ 3
  rw [decay_jet i j.val hj t ht]
  fin_cases i <;> fin_cases j <;> norm_num [abs_mul, abs_of_nonneg hpos] <;> linarith

private theorem decay_forcing_bound (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    |decayForcing t i| ≤ (3 : ℝ) := by
  have hpos := (Real.exp_pos (-t)).le
  have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  fin_cases i <;> norm_num [decayForcing, abs_mul, abs_of_nonneg hpos] <;> linarith

example (x : State 2 orders) (i : Fin 2) : coordinates x i 1 = x i 1 + x i 0 := by
  simp [coordinates, shear]

example : coordinates (fun _ _ => 1) ≠ (fun _ _ => 1) := by
  intro h
  have := congrArg (fun x : State 2 orders => x 0 1) h
  norm_num [coordinates, shear] at this

example : (-(1 / 2 : ℝ)) ≠ 0 := by norm_num

example : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) ≠
    ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  intro h
  have := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L (fun _ => 1) 0) h
  norm_num at this

example : jet 2 orders decayTarget 0 0 1 = -1 := by
  norm_num [jet, decay_jet 0 1 (by omega) 0 (by norm_num)]

example : decayForcing 0 0 ≠ decayForcing 1 0 := by
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  norm_num [decayForcing]

/-- `DomainsTest.Biology.FeedbackLinearizableUniversality.decaying_targets_emulated` tests
coupled exponential targets on a sheared circuit with nonzero drift cancellation and scaled
inputs, including initialization, exact tracking, uniform feedback bounds, and smooth bounded
compensation agreeing along the selected trajectory. -/
theorem decaying_targets_emulated :
    ∃ K : State 2 (fun _ => 2) × (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ∃ h : State 2 (fun _ => 2) → (Fin 2 → ℝ), ∃ b q : ℝ,
        ∃ P : State 2 (fun _ => 2) × (Fin 2 → ℝ) → (Fin 2 → ℝ),
          ∃ u₀ : ℝ → (Fin 2 → ℝ), ∃ x : ℝ → State 2 (fun _ => 2),
            ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ h ∧ 0 < b ∧ b < q ∧ ContDiff ℝ ∞ P ∧
            (∀ p i, |q * Real.tanh (P p i)| ≤ q) ∧
            (∀ p, (∀ i, |K p i| ≤ b) → ∀ i, q * Real.tanh (P p i) = K p i) ∧
            Emulates 2 (fun _ => 2)
              (fun x i j => if j = 0 then x i 0 + x i 1 else 1 - x i 0 - x i 1)
              (fun i _ => chainInput 2 (fun _ => 2) (Pi.single i 2)) K h
              (fun t i => ((i.val : ℝ) - 2) * Real.exp (-t)) u₀
              (fun i t => (1 + (i.val : ℝ)) * Real.exp (-t)) x ∧
            (∀ t, 0 ≤ t → ∀ i,
              |K (x t, (fun i => ((i.val : ℝ) - 2) * Real.exp (-t)) + u₀ t) i| ≤ b) ∧
            (∀ t, 0 ≤ t → ∀ i,
              q * Real.tanh (P (x t, (fun i => ((i.val : ℝ) - 2) * Real.exp (-t)) + u₀ t) i) =
                K (x t, (fun i => ((i.val : ℝ) - 2) * Real.exp (-t)) + u₀ t) i) := by
  obtain ⟨K, h, hK, hh, B, hB, hcomp, htrack⟩ :=
    universality_of_feedback_linearizable_circuits 2 (by norm_num) orders
      (fun _ => by norm_num [orders]) circuitDrift circuitFields circuit_smooth
      (fun _ => contDiff_const) circuit_linearizable coupled coupled_smooth
  obtain ⟨q, hq, P, hP, hPbound, hPexact⟩ := hcomp 3 (by norm_num)
  obtain ⟨u₀, x, hE, hbound⟩ := htrack decayForcing decayTarget decay_solution
  have hfeedback : ∀ t, 0 ≤ t → ∀ i, |K (x t, decayForcing t + u₀ t) i| ≤ B 3 :=
    hbound 3 (by norm_num) decay_forcing_bound decay_bound
  exact ⟨K, h, B 3, q, P, u₀, x, hK, hh, hB 3 (by norm_num), hq, hP, hPbound,
    hPexact, hE, hfeedback, fun t ht => hPexact _ (hfeedback t ht)⟩

end DomainsTest.Biology.FeedbackLinearizableUniversality
