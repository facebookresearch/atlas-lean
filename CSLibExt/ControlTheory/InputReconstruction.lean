/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Reconstructing inputs from a state trajectory

If the update distinguishes inputs at the visited states, successive states determine the
consumed input prefix. Conversely, a collision at any reachable state lets two distinct
streams give the same entire trajectory: change only the input at that step.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

private theorem stateEq_of_inputPrefix (S : Cslib.FLTS X U) (x : X) (u v : ℕ → U)
    (n : ℕ) (agree : ∀ j < n, u j = v j) : trajectory S x u n = trajectory S x v n := by
  induction n with
  | zero => simp only [trajectory_zero]
  | succ n ih =>
    rw [trajectory_succ S x u n, trajectory_succ S x v n,
      ih (fun j hj => agree j (Nat.lt_succ_of_lt hj)), agree n (Nat.lt_succ_self n)]

/-- With injective input updates along the reference run, equality of states through time
`n` is equivalent to equality of inputs strictly before `n`. -/
theorem trajectory_prefix_eq_iff_of_input_injective (S : Cslib.FLTS X U) (x : X)
    (u v : ℕ → U) (n : ℕ) (localInj : ∀ j < n, Function.Injective (S.tr (trajectory S x u j))) :
    (∀ j ≤ n, trajectory S x u j = trajectory S x v j) ↔ ∀ j < n, u j = v j := by
  constructor
  · intro same j hj
    have atJ := same j (Nat.le_of_lt hj)
    have afterJ := same (j + 1) (Nat.succ_le_of_lt hj)
    rw [trajectory_succ S x u j, trajectory_succ S x v j, ← atJ] at afterJ
    exact localInj j hj afterJ
  · intro agree j hj
    exact stateEq_of_inputPrefix S x u v j (fun k hk => agree k (lt_of_lt_of_le hk hj))

private def inputAt (u : ℕ → U) (n : ℕ) (a : U) : ℕ → U :=
  fun j => if j = n then a else u j

private theorem sameRun_of_inputCollision (S : Cslib.FLTS X U) (x : X) (u : ℕ → U)
    (n : ℕ) (a b : U) (collision : S.tr (trajectory S x u n) a = S.tr (trajectory S x u n) b) :
    trajectory S x (inputAt u n a) = trajectory S x (inputAt u n b) := by
  funext j
  induction j with
  | zero => simp only [trajectory_zero]
  | succ j ih =>
    rw [trajectory_succ, trajectory_succ]
    by_cases atStep : j = n
    · subst j
      have state (c : U) : trajectory S x (inputAt u n c) n = trajectory S x u n :=
        stateEq_of_inputPrefix S x _ u n
          (fun k hk => by simp only [inputAt, ite_eq_right (Nat.ne_of_lt hk)])
      simpa only [state, inputAt, ite_eq_left rfl, ite_true] using collision
    · rw [ih]
      simp only [inputAt, ite_eq_right atStep]

/-- From a fixed start, the complete state trajectory determines the input stream exactly
when the update is injective in its input at every state reachable by a total input stream. -/
theorem trajectory_input_injective_iff (S : Cslib.FLTS X U) (x : X) :
    Function.Injective (trajectory S x) ↔
      ∀ u : ℕ → U, ∀ n, Function.Injective (S.tr (trajectory S x u n)) := by
  constructor
  · intro injective u n a b collision
    have streams := injective (sameRun_of_inputCollision S x u n a b collision)
    simpa only [inputAt, ite_eq_left rfl, ite_true] using congrFun streams n
  · intro localInj u v same
    funext n
    refine (trajectory_prefix_eq_iff_of_input_injective S x u v (n + 1)
      (fun j _ => localInj u j)).mp (fun j _ => congrFun same j) n (Nat.lt_succ_self n)

end ControlTheory
