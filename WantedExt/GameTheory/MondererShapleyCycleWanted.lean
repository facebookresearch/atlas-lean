/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.GameTheory.UnilateralPath

namespace MathlibExt.GameTheory

@[expose] public section

/-- **Monderer–Shapley cycle characterization.** For finitely many players with arbitrary
nonempty strategy sets, the following five conditions are equivalent: an exact potential
exists; every finite closed unilateral path has zero integral; every finite simple closed
unilateral path has zero integral; every four-step simple closed unilateral path has zero
integral; and every two-player rectangle has zero signed cost circulation.

Costs are `c i s = -G.payoff i s`. The existing path integral uses payoff changes, so its
negative is the cost integral and their zero conditions coincide. Strategy nonemptiness is
part of `StrategicGame`; strategy sets need not be finite. Four steps have five profiles,
with the repeated terminal profile excluded from simplicity. Rectangle choices may repeat.

Source: Dov Monderer and Lloyd S. Shapley, "Potential Games", Games and Economic Behavior
14 (1996), 124–143, §2, Theorem 2.8 and Corollary 2.9, doi:10.1006/game.1996.0044. -/
public theorem_wanted mondererShapley_cycle_characterization
    {ι : Type*} [Finite ι] [DecidableEq ι] {S : ι → Type*} (G : StrategicGame ι S) :
    let c : ι → (∀ i, S i) → ℝ := fun i s => -G.payoff i s
    let hasPotential : Prop := ∃ Φ : (∀ i, S i) → ℝ, PotentialGame.IsExactPotential c Φ
    (hasPotential ↔
      ∀ (m : ℕ) (γ : UnilateralPath S m), γ.IsClosed → γ.pathIntegral G = 0) ∧
    (hasPotential ↔
      ∀ (m : ℕ) (γ : UnilateralPath S m), γ.IsSimpleClosed → γ.pathIntegral G = 0) ∧
    (hasPotential ↔
      ∀ γ : UnilateralPath S 4, γ.IsSimpleClosed → γ.pathIntegral G = 0) ∧
    (hasPotential ↔
      ∀ (i j : ι), i ≠ j →
        ∀ (s : ∀ k, S k) (a a' : S i) (b b' : S j),
          let A := Function.update (Function.update s i a) j b
          let B := Function.update (Function.update s i a') j b
          let C := Function.update (Function.update s i a') j b'
          let D := Function.update (Function.update s i a) j b'
          c i B - c i A + c j C - c j B + c i D - c i C + c j A - c j D = 0)

end

end MathlibExt.GameTheory
