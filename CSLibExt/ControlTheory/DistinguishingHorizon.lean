/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Find

/-!
# Finite horizons for distinguishing deterministic systems

Deleting an input block that returns to the same state preserves the suffix of
that run, shifted earlier. For two finite-state systems sharing an input stream,
a shortest witness of unequal observations cannot revisit a paired state. This
gives a finite horizon for testing agreement over all common input streams;
the input and output types themselves need not be finite.
-/

public section

namespace ControlTheory

variable {X Y U O : Type*}

/-- Keep the prefix before `start`, then skip `length` inputs. -/
@[expose] def skipInputBlock (input : ℕ → U) (start length : ℕ) (k : ℕ) : U :=
  if k < start then input k else input (k + length)

/-- Skipping a block has no effect on the state reached before that block's first input. -/
theorem trajectory_skipInputBlock_before (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U)
    (start length : ℕ) {n : ℕ} (hn : n ≤ start) :
    trajectory S x₀ (skipInputBlock input start length) n = trajectory S x₀ input n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : n < start := by omega
    rw [trajectory_succ, trajectory_succ, ih (Nat.le_of_lt h), skipInputBlock, ite_eq_left h]

/-- If the skipped block returns to its starting state, the shortened run's
suffix is the original suffix after that block. -/
theorem trajectory_skipInputBlock_add (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U)
    (start length : ℕ)
    (loop : trajectory S x₀ input (start + length) = trajectory S x₀ input start) (k : ℕ) :
    trajectory S x₀ (skipInputBlock input start length) (start + k) =
      trajectory S x₀ input (start + length + k) := by
  induction k with
  | zero =>
    exact (trajectory_skipInputBlock_before S x₀ input start length le_rfl).trans loop.symm
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, trajectory_succ, trajectory_succ, ih]
    have h : ¬start + k < start := by omega
    rw [skipInputBlock, ite_eq_right h, show start + k + length = start + length + k by omega]

/-- If any common input stream distinguishes two finite-state systems by their
observations, some common stream distinguishes them at a time strictly below
the number of paired states. State time zero counts as an observation. -/
theorem shortDistinguishingTrajectory [Fintype X] [Fintype Y]
    (S : Cslib.FLTS X U) (T : Cslib.FLTS Y U) (seeS : X → O) (seeT : Y → O)
    (x₀ : X) (y₀ : Y)
    (witness : ∃ (n : ℕ) (input : ℕ → U),
      seeS (trajectory S x₀ input n) ≠ seeT (trajectory T y₀ input n)) :
    ∃ n < Fintype.card X * Fintype.card Y, ∃ input : ℕ → U,
      seeS (trajectory S x₀ input n) ≠ seeT (trajectory T y₀ input n) := by
  classical
  let P (n : ℕ) := ∃ input : ℕ → U,
    seeS (trajectory S x₀ input n) ≠ seeT (trajectory T y₀ input n)
  have hex : ∃ n, P n := witness
  let m := Nat.find hex
  obtain ⟨input, hm⟩ : P m := Nat.find_spec hex
  let f (i : Fin (m + 1)) : X × Y := (trajectory S x₀ input i.val, trajectory T y₀ input i.val)
  have noRepeat (i j : Fin (m + 1)) (hij : i.val < j.val) (he : f i = f j) : False := by
    have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
    let length := j.val - i.val
    have endBlock : i.val + length = j.val := by dsimp [length]; omega
    have endSuffix : i.val + length + (m - j.val) = m := by omega
    have loopS : trajectory S x₀ input (i.val + length) = trajectory S x₀ input i.val := by
      rw [endBlock]
      exact congrArg Prod.fst he.symm
    have loopT : trajectory T y₀ input (i.val + length) = trajectory T y₀ input i.val := by
      rw [endBlock]
      exact congrArg Prod.snd he.symm
    have earlier : P (i.val + (m - j.val)) := by
      refine ⟨skipInputBlock input i.val length, ?_⟩
      rw [trajectory_skipInputBlock_add S x₀ input i.val length loopS,
        trajectory_skipInputBlock_add T y₀ input i.val length loopT, endSuffix]
      exact hm
    have least : m ≤ i.val + (m - j.val) := Nat.find_min' hex earlier
    omega
  have inj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact (noRepeat i j h he).elim
    · exact h
    · exact (noRepeat j i h he.symm).elim
  have cardLe := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_prod] at cardLe
  exact ⟨m, by omega, input, hm⟩

/-- For finite state spaces, agreement before the paired-state bound for every
common stream is equivalent to agreement at every time for every common stream. -/
theorem observationAgreement_iff_bounded [Fintype X] [Fintype Y]
    (S : Cslib.FLTS X U) (T : Cslib.FLTS Y U) (seeS : X → O) (seeT : Y → O)
    (x₀ : X) (y₀ : Y) :
    (∀ (input : ℕ → U) (n : ℕ), seeS (trajectory S x₀ input n) = seeT (trajectory T y₀ input n)) ↔
      ∀ (input : ℕ → U) (n : ℕ), n < Fintype.card X * Fintype.card Y →
        seeS (trajectory S x₀ input n) = seeT (trajectory T y₀ input n) := by
  refine ⟨fun h input n _ ↦ h input n, ?_⟩
  intro h input n
  by_contra ne
  obtain ⟨k, hk, test, differs⟩ := shortDistinguishingTrajectory S T seeS seeT x₀ y₀ ⟨n, input, ne⟩
  exact differs (h test k hk)

end ControlTheory
