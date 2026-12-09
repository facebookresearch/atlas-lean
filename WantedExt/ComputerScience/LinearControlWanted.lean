/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Networking.Aimd

/-!
# Linear increase/decrease controls

The Chiu–Jain model and its efficiency and fairness criteria, using the existing linear update.
-/

@[expose] public section

namespace Cslib.Algorithms.Networking.Aimd

open Filter Topology

/-- A linear congestion-control model for `n` users and a real goal load, specified using the
existing total load and update law:

* the overload bit `feedback x` is `1` exactly when `goal < total x` and `0` otherwise;
* each user's update `linearStep aI bI aD bD goal x i` is `aI + bI * x i` when the bit is `0`
  (increase) and `aD + bD * x i` when it is `1` (decrease);
* `isTrajectory aI bI aD bD x` holds exactly when every load `x t i` is nonnegative and
  `x (t + 1) = linearStep aI bI aD bD goal (x t)` at every slot `t`, with no clipping;
* `efficientWithin ε x` holds exactly when `0 < ε` and `|total x - goal| < ε`;
* `convergesToFairness x` holds exactly when Jain's index `fairness (x t)` tends to `1`. -/
structure LinearControlModel (n : ℕ) (goal : ℝ) where
  feedback : (Fin n → ℝ) → Fin 2
  feedback_eq : ∀ x, feedback x = if goal < total x then 1 else 0
  linearStep_eq : ∀ (aI bI aD bD : ℝ) (x : Fin n → ℝ) (i : Fin n),
    linearStep aI bI aD bD goal x i =
      if feedback x = 0 then aI + bI * x i else aD + bD * x i
  isTrajectory : ℝ → ℝ → ℝ → ℝ → (ℕ → Fin n → ℝ) → Prop
  isTrajectory_iff : ∀ (aI bI aD bD : ℝ) (x : ℕ → Fin n → ℝ),
    isTrajectory aI bI aD bD x ↔
      (∀ (t : ℕ) (i : Fin n), 0 ≤ x t i) ∧
        ∀ t : ℕ, x (t + 1) = linearStep aI bI aD bD goal (x t)
  efficientWithin : ℝ → (Fin n → ℝ) → Prop
  efficientWithin_iff : ∀ (ε : ℝ) (x : Fin n → ℝ),
    efficientWithin ε x ↔ 0 < ε ∧ |total x - goal| < ε
  convergesToFairness : (ℕ → Fin n → ℝ) → Prop
  convergesToFairness_iff : ∀ x : ℕ → Fin n → ℝ,
    convergesToFairness x ↔ Tendsto (fun t => fairness (x t)) atTop (𝓝 1)

/-- **Linear increase/decrease controls.** Assemble the discrete-time model for `n > 0`
users sharing one bottleneck with positive target load `goal`. Each state is a real load
vector, total load is `total`, and admissible trajectories have nonnegative loads in every
slot. Every user receives the same binary feedback: `0` requests increase and `1` decrease.
The update is `aI + bI * x i` on increase and `aD + bD * x i` on decrease, using only the
user's previous load and that feedback, as specified by the existing `linearStep`.

The four examples are AIMD (`aI > 0`, `bI = 1`, `aD = 0`, `0 < bD < 1`), multiplicative
increase/decrease (`aI = aD = 0`, `bI > 1`, `0 < bD < 1`), additive increase/decrease
(`bI = bD = 1`, `aI > 0`, `aD < 0`), and multiplicative increase/additive decrease
(`aI = 0`, `bI > 1`, `aD < 0`, `bD = 1`). These are instances of the raw linear law;
additive-decrease trajectories must remain nonnegative. The source's clipped additive
decrease is separately represented by `aiadStep`.

Efficiency means total load is close to the goal; `efficientWithin` makes this qualitative
criterion precise at any supplied positive tolerance, without choosing a fixed tolerance.
Fairness convergence means the existing Jain index `fairness` tends to `1`.

Source: D.-M. Chiu and R. Jain, "Analysis of the increase and decrease algorithms for
congestion avoidance in computer networks", Computer Networks and ISDN Systems 17(1)
(1989), 1–14, Sections 1.3–1.4. Nonemptiness and a positive goal are explicit model
conditions. Increasing at equality with the goal follows `linearStep`'s declared convention;
the source specifies strict underload and overload without assigning equality. -/
def_wanted linearControlModel (n : ℕ) (hn : 0 < n) (goal : ℝ) (hgoal : 0 < goal) :
    LinearControlModel n goal

end Cslib.Algorithms.Networking.Aimd
