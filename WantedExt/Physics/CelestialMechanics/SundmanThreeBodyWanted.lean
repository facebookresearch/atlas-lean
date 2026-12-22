/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Sundman's global analyticity theorem for the three-body problem -/

namespace WantedExt.Physics.CelestialMechanics

open Real WantedExt.Physics.AstrophysicalFluids

/-- **Sundman's theorem.** Let `G > 0`, masses `m₁, m₂, m₃ > 0`, and let `q` solve the Newtonian
three-body problem in `ℝ³` (`cmNBodySolves`) on its maximal interval `J ∋ 0` of collision-free
existence (no solution on a strictly larger open interval agrees with it), with centre of mass
at rest at the origin and angular momentum `C = ∑ mᵢ qᵢ × q̇ᵢ ≠ 0`. Then:

* `inf_{t ∈ J} max_{i<j} |qᵢ - qⱼ| > 0`: there is no triple collision;
* there are a closed set `Z ⊆ ℝ` of isolated binary-collision instants and a continuous extension
  `Q` of `q` to all of `ℝ`, solving the problem and real-analytic on `ℝ \ Z`, with exactly two
  bodies coinciding at each `t ∈ Z`;
* there are `δ > 0` and a regularizing time `τ`, an increasing homeomorphism of `ℝ` whose inverse
  `t(τ)` has `dt/dτ` vanishing exactly at collision instants, such that with
  `σ = (e^(πτ/(2δ)) - 1)/(e^(πτ/(2δ)) + 1)` the positions and the time are given for all real `t`
  by power series in `σ` converging for `|σ| < 1`.

Source: K. F. Sundman, "Mémoire sur le problème des trois corps", Acta Mathematica 36 (1912),
105–179. -/
public theorem_wanted sundman_three_body (G : ℝ) (hG : 0 < G) (m : Fin 3 → ℝ)
    (hm : ∀ i, 0 < m i) (q : ℝ → Fin 3 → fluidE3) (J : Set ℝ) (hJ : IsOpen J)
    (hJc : IsPreconnected J) (h0 : (0 : ℝ) ∈ J) (hq : cmNBodySolves G m q J)
    (hmax : ∀ (J' : Set ℝ) (q' : ℝ → Fin 3 → fluidE3), IsOpen J' → IsPreconnected J' →
      J ⊆ J' → cmNBodySolves G m q' J' → (∀ t ∈ J, q' t = q t) → J' = J)
    (hcom : ∀ t ∈ J, ∑ i, m i • q t i = 0)
    (hC : cmAngularMomentum m (q 0) (fun i => deriv (fun s => q s i) 0) ≠ 0) :
    -- no triple collision
    (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ J, ε ≤ max ‖q t 0 - q t 1‖ (max ‖q t 1 - q t 2‖ ‖q t 0 - q t 2‖)) ∧
    -- global extension through regularized binary collisions
    ∃ (Z : Set ℝ) (Q : ℝ → Fin 3 → fluidE3),
      IsClosed Z ∧ (∀ z ∈ Z, ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ Z, |w - z| < ε → w = z) ∧
      Continuous Q ∧ (∀ t ∈ J, Q t = q t) ∧ cmNBodySolves G m Q Zᶜ ∧
      (∀ t ∉ Z, AnalyticAt ℝ Q t) ∧
      (∀ z ∈ Z, ∃ i j : Fin 3, i ≠ j ∧ Q z i = Q z j ∧
        ∀ k l : Fin 3, k ≠ l → Q z k = Q z l → ({k, l} : Finset (Fin 3)) = {i, j}) ∧
      ∃ (δ : ℝ) (τ : ℝ → ℝ) (tOf : ℝ → ℝ), 0 < δ ∧ StrictMono τ ∧ Continuous τ ∧
        Function.Surjective τ ∧ (∀ t, tOf (τ t) = t) ∧
        (∀ s : ℝ, ∃ d : ℝ, HasDerivAt tOf d s ∧ (d = 0 ↔ tOf s ∈ Z)) ∧
        ∃ (a : ℕ → Fin 3 → fluidE3) (b : ℕ → ℝ),
          (∀ σ : ℝ, |σ| < 1 → Summable (fun n => σ ^ n • a n) ∧
            Summable (fun n => σ ^ n * b n)) ∧
          ∀ t : ℝ,
            let σ := (Real.exp (π * τ t / (2 * δ)) - 1) / (Real.exp (π * τ t / (2 * δ)) + 1)
            Q t = ∑' n, σ ^ n • a n ∧ t = ∑' n, σ ^ n * b n

end WantedExt.Physics.CelestialMechanics
