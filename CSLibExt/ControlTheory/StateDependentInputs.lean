/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# State-dependent input relabelling

At each state, an equivalence converts the new input labels to the original ones. To convert
an entire stream, apply the equivalence at the state reached before each input is used. For a
fixed initial state, the conversions are inverse and preserve the entire state trajectory.
-/

@[expose] public section

namespace ControlTheory

variable {X U V : Type*}

/-- Relabel inputs by an equivalence that may vary with the current state. -/
def relabelInputs (S : Cslib.FLTS X U) (labels : X → (V ≃ U)) : Cslib.FLTS X V :=
  ⟨fun x v => S.tr x (labels x v)⟩

@[simp] theorem relabelInputs_tr (S : Cslib.FLTS X U) (labels : X → (V ≃ U)) (x : X) (v : V) :
    (relabelInputs S labels).tr x v = S.tr x (labels x v) := rfl

/-- Decode a stream using the pre-update states of the relabelled run. -/
def decodeInputStream (S : Cslib.FLTS X U) (labels : X → (V ≃ U)) (x : X)
    (input : ℕ → V) : ℕ → U :=
  fun n => labels (trajectory (relabelInputs S labels) x input n) (input n)

/-- Encode a stream using the pre-update states of the original run. -/
def encodeInputStream (S : Cslib.FLTS X U) (labels : X → (V ≃ U)) (x : X)
    (input : ℕ → U) : ℕ → V :=
  fun n => (labels (trajectory S x input n)).symm (input n)

/-- The relabelled trajectory equals the original trajectory on the decoded stream. -/
theorem trajectory_decodeInputStream (S : Cslib.FLTS X U) (labels : X → (V ≃ U))
    (x : X) (input : ℕ → V) :
    trajectory (relabelInputs S labels) x input =
      trajectory S x (decodeInputStream S labels x input) := by
  apply eq_trajectory_of_recurrence
  · exact trajectory_zero _ _ _
  · intro n
    rw [trajectory_succ, relabelInputs_tr]
    rfl

/-- Encoding an original stream gives the same trajectory in the relabelled system. -/
theorem trajectory_encodeInputStream (S : Cslib.FLTS X U) (labels : X → (V ≃ U))
    (x : X) (input : ℕ → U) :
    trajectory (relabelInputs S labels) x (encodeInputStream S labels x input) =
      trajectory S x input := by
  symm
  apply eq_trajectory_of_recurrence
  · exact trajectory_zero _ _ _
  · intro n
    rw [trajectory_succ, relabelInputs_tr]
    simp only [encodeInputStream, Equiv.apply_symm_apply]

/-- The two stream conversions are inverse for the same initial state. -/
def inputStreamRelabelEquiv (S : Cslib.FLTS X U) (labels : X → (V ≃ U)) (x : X) :
    (ℕ → U) ≃ (ℕ → V) where
  toFun := encodeInputStream S labels x
  invFun := decodeInputStream S labels x
  left_inv input := by
    funext n
    simp only [decodeInputStream, encodeInputStream, trajectory_encodeInputStream,
      Equiv.apply_symm_apply]
  right_inv input := by
    funext n
    simp only [encodeInputStream, decodeInputStream, ← trajectory_decodeInputStream,
      Equiv.symm_apply_apply]

/-- Relabelling therefore preserves and reflects the existence of a trajectory with any
specified property of the state stream, including its endpoint at a fixed horizon. -/
theorem exists_trajectory_relabelInputs_iff (S : Cslib.FLTS X U) (labels : X → (V ≃ U))
    (x : X) (P : (ℕ → X) → Prop) :
    (∃ input : ℕ → V, P (trajectory (relabelInputs S labels) x input)) ↔
      ∃ input : ℕ → U, P (trajectory S x input) := by
  constructor
  · rintro ⟨input, h⟩
    exact ⟨decodeInputStream S labels x input, trajectory_decodeInputStream S labels x input ▸ h⟩
  · rintro ⟨input, h⟩
    exact ⟨encodeInputStream S labels x input,
      (trajectory_encodeInputStream S labels x input).symm ▸ h⟩

end ControlTheory
