/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Finite input delays as discrete-time systems

An initialized delay of length `d` first delivers the `d` entries of a supplied
history, then the incoming stream. A shift register realizes the delay without
requiring a default input. The augmented trajectory simultaneously determines
the plant state and the contents of its register. When delays are put in series,
the downstream history is delivered before the upstream history.
-/

public section

namespace ControlTheory

variable {X U : Type*}

/-- Deliver the initial history, in order from oldest to newest, before the live input. -/
@[expose] def delayInput (d : ℕ) (history : Fin d → U) (input : ℕ → U) (k : ℕ) : U :=
  if h : k < d then history ⟨k, h⟩ else input (k - d)

theorem delayInput_before {d : ℕ} (history : Fin d → U) (input : ℕ → U) {k : ℕ}
    (hk : k < d) : delayInput d history input k = history ⟨k, hk⟩ := by
  simp [delayInput, hk]

theorem delayInput_after {d : ℕ} (history : Fin d → U) (input : ℕ → U) {k : ℕ}
    (hk : d ≤ k) : delayInput d history input k = input (k - d) := by
  simp [delayInput, Nat.not_lt.mpr hk]

@[simp] theorem delayInput_add {d : ℕ} (history : Fin d → U) (input : ℕ → U) (k : ℕ) :
    delayInput d history input (d + k) = input k := by
  rw [delayInput_after history input (Nat.le_add_right d k)]
  congr 1
  omega

/-- Augment the state with a length-`d` FIFO. Feed its oldest entry to the plant,
then append the current input; at delay zero the current input goes straight through. -/
@[expose] def inputDelaySystem (S : Cslib.FLTS X U) (d : ℕ) :
    Cslib.FLTS (X × (Fin d → U)) U :=
  ⟨fun q u ↦
    let window := delayInput d q.2 (fun _ ↦ u)
    (S.tr q.1 (window 0), fun i ↦ window (i.val + 1))⟩

private theorem delayInput_window {d : ℕ} (history : Fin d → U) (input : ℕ → U)
    (n k : ℕ) (hk : k ≤ d) :
    delayInput d (fun i ↦ delayInput d history input (n + i.val)) (fun _ ↦ input n) k =
      delayInput d history input (n + k) := by
  by_cases h : k < d
  · exact delayInput_before _ _ h
  · have he : k = d := by omega
    subst k
    rw [delayInput_after _ _ (Nat.le_refl d), Nat.add_comm n d, delayInput_add]

/-- The first projection is the plant driven by the delayed stream. Entry `i`
of the register at time `n` is the value that will be delivered at time `n + i`. -/
theorem trajectory_inputDelaySystem (S : Cslib.FLTS X U) {d : ℕ} (x₀ : X)
    (history : Fin d → U) (input : ℕ → U) (n : ℕ) :
    trajectory (inputDelaySystem S d) (x₀, history) input n =
      (trajectory S x₀ (delayInput d history input) n,
        fun i : Fin d ↦ delayInput d history input (n + i.val)) := by
  induction n with
  | zero =>
    simp only [trajectory_zero, Nat.zero_add]
    apply Prod.ext
    · rfl
    · exact funext fun i ↦ (delayInput_before history input i.isLt).symm
  | succ n ih =>
    rw [trajectory_succ, trajectory_succ, ih]
    apply Prod.ext
    · change S.tr _ (delayInput d _ _ 0) = S.tr _ (delayInput d history input n)
      rw [delayInput_window history input n 0 (Nat.zero_le d), Nat.add_zero]
    · apply funext
      intro i
      change delayInput d (fun j : Fin d ↦ delayInput d history input (n + j.val))
        (fun _ ↦ input n) (i.val + 1) = delayInput d history input (n + 1 + i.val)
      rw [delayInput_window history input n (i.val + 1) i.isLt]
      congr 1
      omega

/-- Join the initial histories of two serial delays in delivery order:
first the downstream buffer, then the upstream buffer. -/
@[expose] def serialDelayHistory {d e : ℕ} (upstream : Fin d → U) (downstream : Fin e → U)
    (i : Fin (e + d)) : U :=
  if h : i.val < e then downstream ⟨i.val, h⟩
  else upstream ⟨i.val - e, by have hi := i.isLt; omega⟩

/-- A delay of length `d` followed by length `e` is a delay of length `e + d`
with both initial histories, in downstream-first order. -/
theorem delayInput_serial {d e : ℕ} (upstream : Fin d → U) (downstream : Fin e → U)
    (input : ℕ → U) :
    delayInput e downstream (delayInput d upstream input) =
      delayInput (e + d) (serialDelayHistory upstream downstream) input := by
  funext k
  by_cases h : k < e
  · rw [delayInput_before downstream _ h, delayInput_before _ input (by omega)]
    simp [serialDelayHistory, h]
  · rw [delayInput_after downstream _ (Nat.le_of_not_gt h)]
    by_cases hk : k < e + d
    · rw [delayInput_before upstream input (by omega), delayInput_before _ input hk]
      simp [serialDelayHistory, h]
    · rw [delayInput_after upstream input (by omega),
        delayInput_after _ input (Nat.le_of_not_gt hk)]
      congr 1
      omega

end ControlTheory
