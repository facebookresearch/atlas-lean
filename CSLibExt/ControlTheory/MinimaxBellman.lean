/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

/-!
# Finite-horizon minimax Bellman values

The controller chooses a control and then the disturbance responder sees that
control before selecting a disturbance. Backward induction gives the value of
the resulting deterministic game with natural-number running and terminal
costs. One controller and one responder give simultaneous upper and lower
certificates for every initial time, state, and remaining horizon.
-/

public section

namespace ControlTheory

variable {X U W A : Type*}

private theorem actionCosts_nonempty [Fintype A] [Nonempty A] (f : A → ℕ) :
    (Finset.univ.image f).Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩

private def minActionCost [Fintype A] [Nonempty A] (f : A → ℕ) : ℕ :=
  (Finset.univ.image f).min' (actionCosts_nonempty f)

private def maxActionCost [Fintype A] [Nonempty A] (f : A → ℕ) : ℕ :=
  (Finset.univ.image f).max' (actionCosts_nonempty f)

private theorem minActionCost_le [Fintype A] [Nonempty A] (f : A → ℕ) (a : A) :
    minActionCost f ≤ f a :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)

private theorem le_maxActionCost [Fintype A] [Nonempty A] (f : A → ℕ) (a : A) :
    f a ≤ maxActionCost f :=
  Finset.le_max' _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)

private theorem minActionCost_attained [Fintype A] [Nonempty A] (f : A → ℕ) :
    ∃ a, f a = minActionCost f := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.min'_mem _ (actionCosts_nonempty f))
  exact ⟨a, ha⟩

private theorem maxActionCost_attained [Fintype A] [Nonempty A] (f : A → ℕ) :
    ∃ a, f a = maxActionCost f := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.max'_mem _ (actionCosts_nonempty f))
  exact ⟨a, ha⟩

/-- Combined running and terminal cost under two positional policies. Each
policy sees absolute time, the number of steps remaining, and the current
state; the responder also sees the chosen control. -/
@[expose] def positionalGameCost (S : Cslib.FLTS X (U × W))
    (stage : ℕ → X → U → W → ℕ) (terminal : X → ℕ)
    (controller : ℕ → ℕ → X → U) (response : ℕ → ℕ → X → U → W) :
    ℕ → X → ℕ → ℕ
  | _, x, 0 => terminal x
  | t, x, n + 1 =>
    let u := controller t (n + 1) x
    let w := response t (n + 1) x u
    stage t x u w + positionalGameCost S stage terminal controller response (t + 1)
      (S.tr x (u, w)) n

/-- With positive horizon, minimize over controls the maximum of running
cost plus the continuation value over disturbances. At horizon zero use the
terminal cost, with no actions. -/
def robustBellmanValue [Fintype U] [Nonempty U] [Fintype W] [Nonempty W]
    (S : Cslib.FLTS X (U × W)) (stage : ℕ → X → U → W → ℕ) (terminal : X → ℕ) :
    ℕ → X → ℕ → ℕ
  | _, x, 0 => terminal x
  | t, x, n + 1 =>
    minActionCost fun u ↦ maxActionCost fun w ↦
      stage t x u w + robustBellmanValue S stage terminal (t + 1) (S.tr x (u, w)) n

@[simp] theorem robustBellmanValue_zero [Fintype U] [Nonempty U] [Fintype W] [Nonempty W]
    (S : Cslib.FLTS X (U × W)) (stage : ℕ → X → U → W → ℕ) (terminal : X → ℕ)
    (t : ℕ) (x : X) : robustBellmanValue S stage terminal t x 0 = terminal x := by
  rw [robustBellmanValue]

/-- One positional controller forces cost at most the Bellman value against
any positional responder. One positional responder forces cost at least that
value against any positional controller. These policies are uniform in the
initial time, state, and horizon. -/
theorem exists_robustBellman_policies [Fintype U] [Nonempty U] [Fintype W] [Nonempty W]
    (S : Cslib.FLTS X (U × W)) (stage : ℕ → X → U → W → ℕ) (terminal : X → ℕ) :
    ∃ (c : ℕ → ℕ → X → U) (r : ℕ → ℕ → X → U → W),
      (∀ d t x n, positionalGameCost S stage terminal c d t x n ≤
        robustBellmanValue S stage terminal t x n) ∧
      (∀ p t x n, robustBellmanValue S stage terminal t x n ≤
        positionalGameCost S stage terminal p r t x n) := by
  classical
  let Q (t n : ℕ) (x : X) (u : U) (w : W) : ℕ :=
    stage t x u w + robustBellmanValue S stage terminal (t + 1) (S.tr x (u, w)) n
  let c (t n : ℕ) (x : X) : U :=
    Classical.choose (minActionCost_attained (fun u ↦ maxActionCost (Q t (n - 1) x u)))
  let r (t n : ℕ) (x : X) (u : U) : W :=
    Classical.choose (maxActionCost_attained (Q t (n - 1) x u))
  have hc (t n : ℕ) (x : X) :
      maxActionCost (Q t n x (c t (n + 1) x)) = robustBellmanValue S stage terminal t x (n + 1) :=
    Classical.choose_spec (minActionCost_attained (fun u ↦ maxActionCost (Q t n x u)))
  have hr (t n : ℕ) (x : X) (u : U) :
      Q t n x u (r t (n + 1) x u) = maxActionCost (Q t n x u) :=
    Classical.choose_spec (maxActionCost_attained (Q t n x u))
  refine ⟨c, r, ?_, ?_⟩
  · intro d t x n
    induction n generalizing t x with
    | zero => exact le_rfl
    | succ n ih =>
      let u := c t (n + 1) x
      let w := d t (n + 1) x u
      calc
        _ ≤ Q t n x u w := Nat.add_le_add_left (ih (t + 1) (S.tr x (u, w))) _
        _ ≤ maxActionCost (Q t n x u) := le_maxActionCost _ w
        _ = _ := hc t n x
  · intro p t x n
    induction n generalizing t x with
    | zero => exact le_rfl
    | succ n ih =>
      let u := p t (n + 1) x
      let w := r t (n + 1) x u
      calc
        _ ≤ maxActionCost (Q t n x u) := minActionCost_le _ u
        _ = Q t n x u w := (hr t n x u).symm
        _ ≤ _ := Nat.add_le_add_left (ih (t + 1) (S.tr x (u, w))) _

end ControlTheory
