/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.PCP.AnchoredGame
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.AnchoredNoisyRevealWanted

open Cslib.Complexity.PCP
open Cslib.Complexity.PCP.TwoProverGame (anchoredGame)

noncomputable def noisyRevealJoint {X Y : Type*} (D : PMF Bool) (MA : PMF (Option X))
    (XA : Option X → PMF (Option X)) (YA : Option X → PMF (Option Y))
    (MB : PMF (Option Y)) (XB : Option Y → PMF (Option X))
    (YB : Option Y → PMF (Option Y)) :
    PMF (Bool × (Option X ⊕ Option Y) × Option X × Option Y) :=
  D.bind fun d =>
    if d then
      MA.bind fun m =>
        (XA m).bind fun x =>
          (YA m).map fun y => (true, Sum.inl m, x, y)
    else
      MB.bind fun m =>
        (XB m).bind fun x =>
          (YB m).map fun y => (false, Sum.inr m, x, y)

/-- **Conditional independence of the noisy reveal in anchored repetition.** Let `μ` be the
question law of the `α`-anchored game of `G` with `0 < α < 1`, and let `0 ≤ η ≤ α`. Draw `D`
uniformly from `{A, B}` (modelled as `Bool` with `true = A`). If `D = A`, the side information
`M` takes each Alice question `x ≠ ⊥` with probability `μ_X(x)/(1 - η)` and `⊥` with probability
`(α - η)/(1 - η)`; the revealed `X` equals `M` with probability `1 - η` and is `⊥` otherwise
(so `X = ⊥` when `M = ⊥`); and `Y` is drawn from the conditional law `μ_{Y|X}(·|M)`. If `D = B`,
the same holds with the players exchanged. Then `X` and `Y` are independent given `(D, M)`:
the joint law of `(D, M, X, Y)` factorizes as `1/2` times the `M`, `X|M` and `Y|M` laws on each
side, with zero mass when the side of `M` mismatches `D`. Moreover, for each `d ∈ {A, B}`, the
law of `(X, Y)` given `D = d` (integrating out `M`) is `μ`. Question and answer types are finite,
as in the source. When a marginal vanishes, the corresponding conditional is the point mass at
`⊥` (`PMF.pure none`).

Source: M. Bavarian, T. Vidick and H. Yuen, *Anchored Parallel Repetition for Nonlocal Games*,
SIAM Journal on Computing 51(2), 2022, Section 4.1, Claims 4.1 and 4.2. -/
theorem_wanted anchored_noisy_reveal_wanted :
  ∀ {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    (G : TwoProverGame X Y A B) (α η : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hη0 : 0 ≤ η) (hηα : η ≤ α)
    (μ : PMF (Option X × Option Y))
    (hμ : μ = (anchoredGame G α ⟨hα0.le, hα1.le⟩).questionLaw)
    (D : PMF Bool)
    (hD : (D true).toReal = 1 / 2 ∧ (D false).toReal = 1 / 2)
    (MA : PMF (Option X))
    (hMA_some : ∀ x₀ : X, (MA (some x₀)).toReal = ((μ.map Prod.fst) (some x₀)).toReal / (1 - η))
    (hMA_none : (MA none).toReal = (α - η) / (1 - η))
    (XA : Option X → PMF (Option X))
    (hXA_some : ∀ x₀ : X, (XA (some x₀) (some x₀)).toReal = 1 - η ∧ (XA (some x₀) none).toReal = η ∧
      ∀ x₁ : X, x₁ ≠ x₀ → (XA (some x₀) (some x₁)).toReal = 0)
    (hXA_none : (XA none none).toReal = 1 ∧ ∀ x₀ : X, (XA none (some x₀)).toReal = 0)
    (YA : Option X → PMF (Option Y))
    (hYA_pos : ∀ m : Option X, (μ.map Prod.fst) m ≠ 0 → ∀ y : Option Y, (YA m y).toReal = (μ (m,
      y)).toReal / ((μ.map Prod.fst) m).toReal)
    (hYA_zero : ∀ m : Option X, (μ.map Prod.fst) m = 0 → YA m = PMF.pure none)
    (MB : PMF (Option Y))
    (hMB_some : ∀ y₀ : Y, (MB (some y₀)).toReal = ((μ.map Prod.snd) (some y₀)).toReal / (1 - η))
    (hMB_none : (MB none).toReal = (α - η) / (1 - η))
    (XB : Option Y → PMF (Option X))
    (hXB_pos : ∀ m : Option Y, (μ.map Prod.snd) m ≠ 0 → ∀ x : Option X, (XB m x).toReal = (μ (x,
      m)).toReal / ((μ.map Prod.snd) m).toReal)
    (hXB_zero : ∀ m : Option Y, (μ.map Prod.snd) m = 0 → XB m = PMF.pure none)
    (YB : Option Y → PMF (Option Y))
    (hYB_some : ∀ y₀ : Y, (YB (some y₀) (some y₀)).toReal = 1 - η ∧ (YB (some y₀) none).toReal = η ∧
      ∀ y₁ : Y, y₁ ≠ y₀ → (YB (some y₀) (some y₁)).toReal = 0)
    (hYB_none : (YB none none).toReal = 1 ∧ ∀ y₀ : Y, (YB none (some y₀)).toReal = 0),
    (∀ (m : Option X) (x : Option X) (y : Option Y),
      ((noisyRevealJoint D MA XA YA MB XB YB) (true, Sum.inl m, x, y)).toReal =
        1 / 2 * (MA m).toReal * (XA m x).toReal * (YA m y).toReal) ∧
    (∀ (m : Option Y) (x : Option X) (y : Option Y),
      ((noisyRevealJoint D MA XA YA MB XB YB) (false, Sum.inr m, x, y)).toReal =
        1 / 2 * (MB m).toReal * (XB m x).toReal * (YB m y).toReal) ∧
    (∀ (m : Option Y) (x : Option X) (y : Option Y),
      (noisyRevealJoint D MA XA YA MB XB YB) (true, Sum.inr m, x, y) = 0) ∧
    (∀ (m : Option X) (x : Option X) (y : Option Y),
      (noisyRevealJoint D MA XA YA MB XB YB) (false, Sum.inl m, x, y) = 0) ∧
    (MA.bind fun m => (XA m).bind fun x => (YA m).map fun y => (x, y)) = μ ∧
    (MB.bind fun m => (XB m).bind fun x => (YB m).map fun y => (x, y)) = μ

end Cslib.AnchoredNoisyRevealWanted
