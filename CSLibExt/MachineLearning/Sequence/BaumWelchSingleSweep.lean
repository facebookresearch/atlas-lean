/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.BaumWelchForwardBackward
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Single-sweep expected counts for Baum-Welch

Draft.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Sequence.BaumWelch

open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.LatentVariable.ExpectationMaximization

variable {S O : Type*} [Fintype S] [DecidableEq S] [DecidableEq O]

/-! ## Weighted path sums and their forward recurrences -/

section PathSums

variable (h : HMM S O ℝ) (x : ℕ → O)

/-- **Weighted transition-count path sums of a hidden Markov model.** Draft. -/
def transPathSum (i j : S) (t : ℕ) (m : S) : ℝ :=
  ∑ z : Fin (t + 1) → S, if z (Fin.last t) = m then pathProb h x t z * pTrans t z i j else 0

/-- **Weighted emission-count path sums of a hidden Markov model.** Draft. -/
def emitPathSum (i : S) (γ : O) (t : ℕ) (m : S) : ℝ :=
  ∑ z : Fin (t + 1) → S, if z (Fin.last t) = m then pathProb h x t z * pEmit t x z i γ else 0

omit [Fintype S] [DecidableEq O] in
private theorem pTrans_snoc (t : ℕ) (z : Fin (t + 1) → S) (s i j : S) :
    pTrans (t + 1) (Fin.snoc z s : Fin (t + 2) → S) i j =
      pTrans t z i j + if z (Fin.last t) = i ∧ s = j then 1 else 0 := by
  rw [pTrans, pTrans, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

omit [Fintype S] in
private theorem pEmit_snoc (t : ℕ) (z : Fin (t + 1) → S) (s i : S) (γ : O) :
    pEmit (t + 1) x (Fin.snoc z s : Fin (t + 2) → S) i γ =
      pEmit t x z i γ + if s = i ∧ x (t + 1) = γ then 1 else 0 := by
  rw [pEmit, pEmit, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private theorem ind_and {α β : Type*} [DecidableEq α] [DecidableEq β] (a a' : α) (b b' : β) :
    (if a' = a ∧ b' = b then (1 : ℝ) else 0) =
      (if a = a' then 1 else 0) * (if b = b' then 1 else 0) := by
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb, eq_comm]

omit [DecidableEq O] in
theorem transPathSum_zero (i j m : S) : transPathSum h x i j 0 m = 0 := by
  simp [transPathSum, pTrans]

omit [DecidableEq O] in
theorem transPathSum_succ (i j : S) (t : ℕ) (m : S) :
    transPathSum h x i j (t + 1) m =
      forward h x t i * h.trans i m * h.emit m (x (t + 1)) * (if m = j then 1 else 0) +
        ∑ n, transPathSum h x i j t n * h.trans n m * h.emit m (x (t + 1)) := by
  have hL : transPathSum h x i j (t + 1) m = ∑ z : Fin (t + 1) → S,
      pathProb h x t z * h.trans (z (Fin.last t)) m * h.emit m (x (t + 1)) *
        (pTrans t z i j + if z (Fin.last t) = i ∧ m = j then 1 else 0) := by
    rw [transPathSum, sum_snoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Fin.snoc_last, pathProb_snoc, pTrans_snoc]
    rw [Finset.sum_ite_eq']
    simp
  have hR : ∑ n, transPathSum h x i j t n * h.trans n m * h.emit m (x (t + 1)) =
      ∑ z : Fin (t + 1) → S, pathProb h x t z * pTrans t z i j * h.trans (z (Fin.last t)) m *
        h.emit m (x (t + 1)) := by
    simp only [transPathSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hF : forward h x t i * h.trans i m * h.emit m (x (t + 1)) * (if m = j then 1 else 0) =
      ∑ z : Fin (t + 1) → S, if z (Fin.last t) = i then
        pathProb h x t z * h.trans i m * h.emit m (x (t + 1)) * (if m = j then 1 else 0) else 0 := by
    rw [forward_eq]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [hL, hR, hF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z (Fin.last t) = i <;> by_cases hm : m = j <;> simp [hz, hm] <;> ring

theorem emitPathSum_zero (i : S) (γ : O) (m : S) :
    emitPathSum h x i γ 0 m =
      forward h x 0 m * (if i = m then 1 else 0) * (if γ = x 0 then 1 else 0) := by
  rw [emitPathSum, ← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply, uniqueElim_const, pathProb, pEmit, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, Fin.val_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    forward]
  rw [ind_and]
  ring

theorem emitPathSum_succ (i : S) (γ : O) (t : ℕ) (m : S) :
    emitPathSum h x i γ (t + 1) m =
      forward h x (t + 1) m * (if i = m then 1 else 0) * (if γ = x (t + 1) then 1 else 0) +
        ∑ n, emitPathSum h x i γ t n * h.trans n m * h.emit m (x (t + 1)) := by
  have hL : emitPathSum h x i γ (t + 1) m = ∑ z : Fin (t + 1) → S,
      pathProb h x t z * h.trans (z (Fin.last t)) m * h.emit m (x (t + 1)) *
        (pEmit t x z i γ + if m = i ∧ x (t + 1) = γ then 1 else 0) := by
    rw [emitPathSum, sum_snoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Fin.snoc_last, pathProb_snoc, pEmit_snoc]
    rw [Finset.sum_ite_eq']
    simp
  have hR : ∑ n, emitPathSum h x i γ t n * h.trans n m * h.emit m (x (t + 1)) =
      ∑ z : Fin (t + 1) → S, pathProb h x t z * pEmit t x z i γ * h.trans (z (Fin.last t)) m *
        h.emit m (x (t + 1)) := by
    simp only [emitPathSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hF : forward h x (t + 1) m = ∑ z : Fin (t + 1) → S,
      pathProb h x t z * h.trans (z (Fin.last t)) m * h.emit m (x (t + 1)) := by
    rw [forward_eq, sum_snoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Fin.snoc_last, pathProb_snoc]
    rw [Finset.sum_ite_eq']
    simp
  rw [hL, hR, hF, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ind_and]
  ring

omit [DecidableEq O] in
theorem sum_transPathSum (i j : S) (T : ℕ) :
    ∑ m, transPathSum h x i j T m = ∑ z : Fin (T + 1) → S, pathProb h x T z * pTrans T z i j := by
  simp only [transPathSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem sum_emitPathSum (i : S) (γ : O) (T : ℕ) :
    ∑ m, emitPathSum h x i γ T m = ∑ z : Fin (T + 1) → S, pathProb h x T z * pEmit T x z i γ := by
  simp only [emitPathSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp

end PathSums

omit [DecidableEq O] in
theorem sum_transPathSum_eq_zero (h : HMM S O ℝ) (x : ℕ → O) (i j : S) (T : ℕ)
    (hij : h.trans i j = 0) : ∑ m, transPathSum h x i j T m = 0 := by
  rw [sum_transPathSum]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hc : pTrans T z i j = 0
  · rw [hc, mul_zero]
  · obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hk' : z k.castSucc = i ∧ z k.succ = j := by
      by_contra hn
      simp [hn] at hk
    rw [HiddenMarkov.pathProb_eq_prod,
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk'.1, hk'.2, hij])]
    ring

omit [DecidableEq O] in
theorem sum_filter_sum_transPathSum (h : HMM S O ℝ) (x : ℕ → O) (i : S) (T : ℕ) :
    ∑ j' ∈ Finset.univ.filter (h.trans i · ≠ 0), ∑ m, transPathSum h x i j' T m =
      ∑ j', ∑ m, transPathSum h x i j' T m :=
  Finset.sum_filter_of_ne fun j' _ hne h0 => hne (sum_transPathSum_eq_zero h x i j' T h0)

/-! ## The Baum-Welch update from the path sums -/

section Update

variable [Fintype O]

omit [DecidableEq O] in
theorem transCount_eq_sum_transPathSum (T : ℕ) {N : ℕ} (xs : Fin N → ℕ → O)
    (h : ValidHMM S O) (i j : S) :
    transCount T xs h i j =
      ∑ n, (∑ m, transPathSum h.1 (xs n) i j T m) / likelihood h.1 (xs n) T := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sum_transPathSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [post, posterior, marginal_joint, joint]
  ring

theorem emitCount_eq_sum_emitPathSum (T : ℕ) {N : ℕ} (xs : Fin N → ℕ → O)
    (h : ValidHMM S O) (i : S) (γ : O) :
    emitCount T xs h i γ =
      ∑ n, (∑ m, emitPathSum h.1 (xs n) i γ T m) / likelihood h.1 (xs n) T := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sum_emitPathSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [post, posterior, marginal_joint, joint]
  ring

omit [DecidableEq S] [DecidableEq O] in
private theorem likelihood_pos_of_valid (h : ValidHMM S O) (x : ℕ → O) (T : ℕ) :
    0 < likelihood h.1 x T := by
  have := nonempty_of_valid h
  exact Finset.sum_pos (fun z _ => joint_pos T h x z) Finset.univ_nonempty

omit [DecidableEq S] [DecidableEq O] in
private theorem backward_pos_of_valid (h : ValidHMM S O) (x : ℕ → O) :
    ∀ k t s, 0 < backward h.1 x k t s
  | 0, _, _ => one_pos
  | k + 1, t, s => by
      have := nonempty_of_valid h
      exact Finset.sum_pos (fun s' _ => mul_pos (mul_pos (h.2.trans_pos _ _) (h.2.emit_pos _ _))
        (backward_pos_of_valid h x k (t + 1) s')) Finset.univ_nonempty

theorem emStep_trans_eq (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i j : S) :
    (emStep T (fun _ => x) hx h).1.trans i j =
      (∑ m, transPathSum h.1 x i j T m) /
        ∑ j' ∈ Finset.univ.filter (h.1.trans i · ≠ 0), ∑ m, transPathSum h.1 x i j' T m := by
  have hL := (likelihood_pos_of_valid h x T).ne'
  rw [sum_filter_sum_transPathSum]
  change transCount T (fun _ => x) h i j / ∑ j', transCount T (fun _ => x) h i j' = _
  simp only [transCount_eq_sum_transPathSum, Fin.sum_univ_one]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hL]

theorem emStep_emit_eq (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i : S) (γ : O) :
    (emStep T (fun _ => x) hx h).1.emit i γ =
      (∑ m, emitPathSum h.1 x i γ T m) / ∑ γ', ∑ m, emitPathSum h.1 x i γ' T m := by
  have hL := (likelihood_pos_of_valid h x T).ne'
  change emitCount T (fun _ => x) h i γ / ∑ γ', emitCount T (fun _ => x) h i γ' = _
  simp only [emitCount_eq_sum_emitPathSum, Fin.sum_univ_one]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hL]

theorem emStep_init_eq (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i : S) :
    (emStep T (fun _ => x) hx h).1.init i =
      forward h.1 x 0 i * backward h.1 x T 0 i /
        ∑ i', forward h.1 x 0 i' * backward h.1 x T 0 i' := by
  change initCount T (fun _ => x) h i / ((1 : ℕ) : ℝ) = _
  rw [initCount_eq, Fin.sum_univ_one, Nat.cast_one, div_one]
  have := likelihood_eq_sum_forward_mul_backward h.1 x 0 T
  rw [zero_add] at this
  rw [this]

end Update

/-! ## The scaled backward sweep -/

section Backward

variable (h : HMM S O ℝ) (x : ℕ → O)

/-- **Scaled backward variables of a hidden Markov model.** Draft. -/
noncomputable def scaledBackward : ℕ → ℕ → S → ℝ
  | 0, _, _ => (Fintype.card S : ℝ)⁻¹
  | k + 1, t, m =>
      (∑ i, ∑ j, h.trans i j * h.emit j (x (t + 1)) * scaledBackward k (t + 1) j)⁻¹ *
        ∑ j, h.trans m j * h.emit j (x (t + 1)) * scaledBackward k (t + 1) j

/-- **Scaled backward transition counts of a hidden Markov model.** Draft. -/
noncomputable def scaledTransBack (i j : S) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | k + 1, t, m =>
      (∑ i', ∑ j', h.trans i' j' * h.emit j' (x (t + 1)) * scaledBackward h x k (t + 1) j')⁻¹ *
        (scaledBackward h x k (t + 1) j * h.trans m j * h.emit j (x (t + 1)) *
            (if i = m then 1 else 0) +
          ∑ n, h.trans m n * scaledTransBack i j k (t + 1) n * h.emit n (x (t + 1)))

/-- **Scaled backward emission counts of a hidden Markov model.** Draft. -/
noncomputable def scaledEmitBack (i : S) (γ : O) : ℕ → ℕ → S → ℝ
  | 0, t, m => scaledBackward h x 0 t m * (if i = m then 1 else 0) * (if γ = x t then 1 else 0)
  | k + 1, t, m =>
      (∑ i', ∑ j', h.trans i' j' * h.emit j' (x (t + 1)) * scaledBackward h x k (t + 1) j')⁻¹ *
        (∑ n, h.emit n (x (t + 1)) * h.trans m n * scaledEmitBack i γ k (t + 1) n +
          (∑ j', h.trans m j' * h.emit j' (x (t + 1)) * scaledBackward h x k (t + 1) j') *
            (if i = m then 1 else 0) * (if γ = x t then 1 else 0))

-- The unscaled backward counts: the same recursions with the backward variables and no scaling.
private def transBack (i j : S) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | k + 1, t, m =>
      backward h x k (t + 1) j * h.trans m j * h.emit j (x (t + 1)) * (if i = m then 1 else 0) +
        ∑ n, h.trans m n * transBack i j k (t + 1) n * h.emit n (x (t + 1))

private def emitBack (i : S) (γ : O) : ℕ → ℕ → S → ℝ
  | 0, t, _m => (if i = _m then 1 else 0) * (if γ = x t then 1 else 0)
  | k + 1, t, m =>
      ∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack i γ k (t + 1) n +
        backward h x (k + 1) t m * (if i = m then 1 else 0) * (if γ = x t then 1 else 0)

-- The part of `emitBack` that counts the emissions after the first time.
private def emitRest (i : S) (γ : O) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | k + 1, t, m => ∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack h x i γ k (t + 1) n

private theorem emitBack_eq_emitRest (i : S) (γ : O) : ∀ k t m,
    emitBack h x i γ k t m =
      emitRest h x i γ k t m + backward h x k t m * (if i = m then 1 else 0) *
        (if γ = x t then 1 else 0)
  | 0, t, m => by simp [emitBack, emitRest, backward]
  | k + 1, t, m => rfl

omit [DecidableEq O] in
private theorem transMix (i j : S) : ∀ k t,
    ∑ m, (transPathSum h x i j t m * backward h x k t m + forward h x t m * transBack h x i j k t m) =
      ∑ m, transPathSum h x i j (t + k) m
  | 0, t => by simp [backward, transBack]
  | k + 1, t => by
      rw [show t + (k + 1) = t + 1 + k by omega, ← transMix i j k (t + 1)]
      have p1 : ∑ m, transPathSum h x i j t m *
            ∑ n, h.trans m n * h.emit n (x (t + 1)) * backward h x k (t + 1) n =
          ∑ n, (∑ m, transPathSum h x i j t m * h.trans m n * h.emit n (x (t + 1))) *
            backward h x k (t + 1) n := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
      have p2 : ∑ m, forward h x t m * (backward h x k (t + 1) j * h.trans m j *
            h.emit j (x (t + 1)) * (if i = m then 1 else 0)) =
          ∑ n, forward h x t i * h.trans i n * h.emit n (x (t + 1)) * (if n = j then 1 else 0) *
            backward h x k (t + 1) n := by
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have p3 : ∑ m, forward h x t m *
            ∑ n, h.trans m n * transBack h x i j k (t + 1) n * h.emit n (x (t + 1)) =
          ∑ n, (∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
            transBack h x i j k (t + 1) n := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
      calc ∑ m, (transPathSum h x i j t m * backward h x (k + 1) t m +
              forward h x t m * transBack h x i j (k + 1) t m)
          = ∑ m, transPathSum h x i j t m *
                ∑ n, h.trans m n * h.emit n (x (t + 1)) * backward h x k (t + 1) n +
              (∑ m, forward h x t m * (backward h x k (t + 1) j * h.trans m j *
                h.emit j (x (t + 1)) * (if i = m then 1 else 0)) +
              ∑ m, forward h x t m *
                ∑ n, h.trans m n * transBack h x i j k (t + 1) n * h.emit n (x (t + 1))) := by
            simp only [backward, transBack, mul_add, Finset.sum_add_distrib]
        _ = ∑ n, (forward h x t i * h.trans i n * h.emit n (x (t + 1)) * (if n = j then 1 else 0) +
                ∑ m, transPathSum h x i j t m * h.trans m n * h.emit n (x (t + 1))) *
                backward h x k (t + 1) n +
              ∑ n, (∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
                transBack h x i j k (t + 1) n := by
            rw [p1, p2, p3, ← add_assoc, ← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun n _ => by ring
        _ = ∑ m, (transPathSum h x i j (t + 1) m * backward h x k (t + 1) m +
              forward h x (t + 1) m * transBack h x i j k (t + 1) m) := by
            simp only [transPathSum_succ, forward, Finset.sum_add_distrib]

private theorem emitMix (i : S) (γ : O) : ∀ k t,
    ∑ m, (emitPathSum h x i γ t m * backward h x k t m + forward h x t m * emitRest h x i γ k t m) =
      ∑ m, emitPathSum h x i γ (t + k) m
  | 0, t => by simp [backward, emitRest]
  | k + 1, t => by
      rw [show t + (k + 1) = t + 1 + k by omega, ← emitMix i γ k (t + 1)]
      have p1 : ∑ m, emitPathSum h x i γ t m *
            ∑ n, h.trans m n * h.emit n (x (t + 1)) * backward h x k (t + 1) n =
          ∑ n, (∑ m, emitPathSum h x i γ t m * h.trans m n * h.emit n (x (t + 1))) *
            backward h x k (t + 1) n := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
      have p2 : ∑ m, forward h x t m *
            ∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack h x i γ k (t + 1) n =
          ∑ n, (∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
            (if i = n then 1 else 0) * (if γ = x (t + 1) then 1 else 0) *
              backward h x k (t + 1) n +
            ∑ n, (∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
              emitRest h x i γ k (t + 1) n := by
        simp only [emitBack_eq_emitRest h x i γ k (t + 1), Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
      calc ∑ m, (emitPathSum h x i γ t m * backward h x (k + 1) t m +
              forward h x t m * emitRest h x i γ (k + 1) t m)
          = ∑ m, emitPathSum h x i γ t m *
                ∑ n, h.trans m n * h.emit n (x (t + 1)) * backward h x k (t + 1) n +
              ∑ m, forward h x t m *
                ∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack h x i γ k (t + 1) n := by
            simp only [backward, emitRest, Finset.sum_add_distrib]
        _ = ∑ n, ((∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
                (if i = n then 1 else 0) * (if γ = x (t + 1) then 1 else 0) +
                ∑ m, emitPathSum h x i γ t m * h.trans m n * h.emit n (x (t + 1))) *
                backward h x k (t + 1) n +
              ∑ n, (∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
                emitRest h x i γ k (t + 1) n := by
            rw [p1, p2, ← add_assoc]
            congr 1
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun n _ => by ring
        _ = ∑ m, (emitPathSum h x i γ (t + 1) m * backward h x k (t + 1) m +
              forward h x (t + 1) m * emitRest h x i γ k (t + 1) m) := by
            simp only [emitPathSum_succ, forward, Finset.sum_add_distrib]

omit [DecidableEq O] in
private theorem sum_transBack (i j : S) (T : ℕ) :
    ∑ m, transBack h x i j T 0 m * h.init m * h.emit m (x 0) =
      ∑ m, transPathSum h x i j T m := by
  have := transMix h x i j T 0
  rw [zero_add] at this
  rw [← this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [transPathSum_zero]
  simp only [forward]
  ring

private theorem sum_emitBack (i : S) (γ : O) (T : ℕ) :
    ∑ m, emitBack h x i γ T 0 m * h.init m * h.emit m (x 0) =
      ∑ m, emitPathSum h x i γ T m := by
  have := emitMix h x i γ T 0
  rw [zero_add] at this
  rw [← this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [emitBack_eq_emitRest, emitPathSum_zero]
  simp only [forward]
  ring

variable {h x}

omit [DecidableEq S] [DecidableEq O] in
theorem scaledBackward_eq (hβ : ∀ k t, ∑ i, backward h x k t i ≠ 0) :
    ∀ k t m, scaledBackward h x k t m = (∑ i, backward h x k t i)⁻¹ * backward h x k t m
  | 0, t, m => by simp [scaledBackward, backward]
  | k + 1, t, m => by
      have hbar : ∀ m', ∑ j, h.trans m' j * h.emit j (x (t + 1)) * scaledBackward h x k (t + 1) j =
          (∑ i, backward h x k (t + 1) i)⁻¹ * backward h x (k + 1) t m' := by
        intro m'
        simp only [scaledBackward_eq hβ k (t + 1), backward, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hD : (∑ i, backward h x k (t + 1) i)⁻¹ ≠ 0 := inv_ne_zero (hβ k (t + 1))
      rw [scaledBackward]
      simp only [hbar]
      rw [← Finset.mul_sum, mul_inv, inv_inv]
      calc (∑ i, backward h x k (t + 1) i) * (∑ i, backward h x (k + 1) t i)⁻¹ *
            ((∑ i, backward h x k (t + 1) i)⁻¹ * backward h x (k + 1) t m)
          = (∑ i, backward h x (k + 1) t i)⁻¹ * backward h x (k + 1) t m *
              ((∑ i, backward h x k (t + 1) i) * (∑ i, backward h x k (t + 1) i)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (hβ k (t + 1)), mul_one]

omit [DecidableEq S] [DecidableEq O] in
private theorem sum_trans_scaledBackward (hβ : ∀ k t, ∑ i, backward h x k t i ≠ 0)
    (k t : ℕ) (m : S) :
    ∑ j, h.trans m j * h.emit j (x (t + 1)) * scaledBackward h x k (t + 1) j =
      (∑ i, backward h x k (t + 1) i)⁻¹ * backward h x (k + 1) t m := by
  simp only [scaledBackward_eq hβ k (t + 1), backward, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq S] [DecidableEq O] in
theorem inv_sum_backward_succ (hβ : ∀ k t, ∑ i, backward h x k t i ≠ 0) (k t : ℕ) :
    (∑ i, backward h x (k + 1) t i)⁻¹ =
      (∑ i, ∑ j, h.trans i j * h.emit j (x (t + 1)) * scaledBackward h x k (t + 1) j)⁻¹ *
        (∑ i, backward h x k (t + 1) i)⁻¹ := by
  simp only [sum_trans_scaledBackward hβ]
  rw [← Finset.mul_sum, mul_inv, inv_inv]
  calc (∑ i, backward h x (k + 1) t i)⁻¹
      = (∑ i, backward h x (k + 1) t i)⁻¹ *
          ((∑ i, backward h x k (t + 1) i) * (∑ i, backward h x k (t + 1) i)⁻¹) := by
        rw [mul_inv_cancel₀ (hβ k (t + 1)), mul_one]
    _ = _ := by ring

omit [DecidableEq O] in
private theorem scaledTransBack_eq (hβ : ∀ k t, ∑ i, backward h x k t i ≠ 0) (i j : S) :
    ∀ k t m, scaledTransBack h x i j k t m =
      (∑ i', backward h x k t i')⁻¹ * transBack h x i j k t m
  | 0, t, m => by simp [scaledTransBack, transBack]
  | k + 1, t, m => by
      rw [scaledTransBack, transBack]
      simp only [sum_trans_scaledBackward hβ]
      simp only [scaledTransBack_eq hβ i j k (t + 1), scaledBackward_eq hβ k (t + 1)]
      have hs : ∑ n, h.trans m n * ((∑ i', backward h x k (t + 1) i')⁻¹ *
            transBack h x i j k (t + 1) n) * h.emit n (x (t + 1)) =
          (∑ i', backward h x k (t + 1) i')⁻¹ *
            ∑ n, h.trans m n * transBack h x i j k (t + 1) n * h.emit n (x (t + 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hs, ← Finset.mul_sum, mul_inv, inv_inv]
      have hc := mul_inv_cancel₀ (hβ k (t + 1))
      linear_combination ((∑ i', backward h x (k + 1) t i')⁻¹ *
        (backward h x k (t + 1) j * h.trans m j * h.emit j (x (t + 1)) * (if i = m then 1 else 0) +
          ∑ n, h.trans m n * transBack h x i j k (t + 1) n * h.emit n (x (t + 1)))) * hc

private theorem scaledEmitBack_eq (hβ : ∀ k t, ∑ i, backward h x k t i ≠ 0) (i : S) (γ : O) :
    ∀ k t m, scaledEmitBack h x i γ k t m =
      (∑ i', backward h x k t i')⁻¹ * emitBack h x i γ k t m
  | 0, t, m => by simp [scaledEmitBack, emitBack, scaledBackward, backward]
  | k + 1, t, m => by
      rw [scaledEmitBack, emitBack]
      simp only [sum_trans_scaledBackward hβ]
      simp only [scaledEmitBack_eq hβ i γ k (t + 1)]
      have hs : ∑ n, h.emit n (x (t + 1)) * h.trans m n * ((∑ i', backward h x k (t + 1) i')⁻¹ *
            emitBack h x i γ k (t + 1) n) =
          (∑ i', backward h x k (t + 1) i')⁻¹ *
            ∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack h x i γ k (t + 1) n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hs, ← Finset.mul_sum, mul_inv, inv_inv]
      have hc := mul_inv_cancel₀ (hβ k (t + 1))
      linear_combination ((∑ i', backward h x (k + 1) t i')⁻¹ *
        (∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack h x i γ k (t + 1) n +
          backward h x (k + 1) t m * (if i = m then 1 else 0) * (if γ = x t then 1 else 0))) * hc

omit [DecidableEq O] in
theorem sum_scaledTransBack (hβ : ∀ k t, ∑ i, backward h x k t i ≠ 0) (i j : S) (T : ℕ) :
    ∑ m, scaledTransBack h x i j T 0 m * h.init m * h.emit m (x 0) =
      (∑ i', backward h x T 0 i')⁻¹ * ∑ m, transPathSum h x i j T m := by
  rw [← sum_transBack, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [scaledTransBack_eq hβ]; ring

theorem sum_scaledEmitBack (hβ : ∀ k t, ∑ i, backward h x k t i ≠ 0) (i : S) (γ : O) (T : ℕ) :
    ∑ m, scaledEmitBack h x i γ T 0 m * h.init m * h.emit m (x 0) =
      (∑ i', backward h x T 0 i')⁻¹ * ∑ m, emitPathSum h x i γ T m := by
  rw [← sum_emitBack, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [scaledEmitBack_eq hβ]; ring

end Backward

section ScaledUpdate

variable [Fintype O]

omit [DecidableEq S] [DecidableEq O] in
private theorem sum_backward_ne_zero_of_valid (h : ValidHMM S O) (x : ℕ → O) (k t : ℕ) :
    ∑ i, backward h.1 x k t i ≠ 0 := by
  have := nonempty_of_valid h
  exact (Finset.sum_pos (fun i _ => backward_pos_of_valid h x k t i) Finset.univ_nonempty).ne'

theorem emStep_trans_eq_scaled (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i j : S) :
    (emStep T (fun _ => x) hx h).1.trans i j =
      (∑ m, scaledTransBack h.1 x i j T 0 m * h.1.init m * h.1.emit m (x 0)) /
        ∑ j' ∈ Finset.univ.filter (h.1.trans i · ≠ 0),
          ∑ m, scaledTransBack h.1 x i j' T 0 m * h.1.init m * h.1.emit m (x 0) := by
  have hβ := sum_backward_ne_zero_of_valid h x
  simp only [sum_scaledTransBack hβ]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (inv_ne_zero (hβ T 0)), emStep_trans_eq]

theorem emStep_emit_eq_scaled (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i : S) (γ : O) :
    (emStep T (fun _ => x) hx h).1.emit i γ =
      (∑ m, scaledEmitBack h.1 x i γ T 0 m * h.1.init m * h.1.emit m (x 0)) /
        ∑ γ', ∑ m, scaledEmitBack h.1 x i γ' T 0 m * h.1.init m * h.1.emit m (x 0) := by
  have hβ := sum_backward_ne_zero_of_valid h x
  simp only [sum_scaledEmitBack hβ]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (inv_ne_zero (hβ T 0)), emStep_emit_eq]

theorem emStep_init_eq_scaled (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i : S) :
    (emStep T (fun _ => x) hx h).1.init i =
      forward h.1 x 0 i * scaledBackward h.1 x T 0 i /
        ∑ i', forward h.1 x 0 i' * scaledBackward h.1 x T 0 i' := by
  have hβ := sum_backward_ne_zero_of_valid h x
  have e : ∀ i', forward h.1 x 0 i' * scaledBackward h.1 x T 0 i' =
      (∑ i'', backward h.1 x T 0 i'')⁻¹ * (forward h.1 x 0 i' * backward h.1 x T 0 i') := by
    intro i'
    rw [scaledBackward_eq hβ]
    ring
  simp only [e]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (inv_ne_zero (hβ T 0)), emStep_init_eq]

end ScaledUpdate

end Cslib.MachineLearning.Sequence.BaumWelch
