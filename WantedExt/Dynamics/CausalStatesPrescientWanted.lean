/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.ComputationalMechanics
public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Causal states are prescient: wanted result

For a stationary finite-alphabet process with finitely many causal states, the causal state
is a sufficient statistic of the past for predicting the future: every finite past block and
finite future block are conditionally independent given the causal state.
-/

@[expose] public section

namespace WantedExt.Dynamics.CausalStatesPrescient

open MeasureTheory ProbabilityTheory InformationTheory
open MathlibExt.Dynamics.ComputationalMechanics

/-- **Causal states are prescient.** Let `μ` be the law of a stationary process over a finite
alphabet `S` (stationarity as invariance under the one-step shift), with predictive kernel `κ`
consistent with `μ` and finitely many causal states. The causal states are the states of the
epsilon-machine `epsilonMachine κ`. For any past window `L` and future window
`M`, the joint law `p` of the length-`L` past block, the length-`M` future block and the causal
state satisfies `I(past; future | state) = 0`: the past block and the future block are
conditionally independent given the causal state, i.e. the causal state is a sufficient
statistic of the past for predicting the future. The finite windows are the Lean surrogate for
the semi-infinite past and future; the vanishing of `finiteConditionalMutualInformation` is the
Lean surrogate for sufficiency, via `finiteConditionalMutualInformation_eq_zero_iff`.

Source: C. R. Shalizi and J. P. Crutchfield, "Computational mechanics: Pattern and prediction,
structure and simplicity", _Journal of Statistical Physics_ 104 (2001), no. 3–4, 817–879
(https://doi.org/10.1023/A:1010388907793), Theorem 1. -/
theorem_wanted causalStates_prescient {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure (ℤ → S)) [IsProbabilityMeasure μ]
    (hstat : MeasurePreserving (fun x : ℤ → S => fun i => x (i + 1)) μ μ)
    (κ : Kernel (Past S) (Future S)) (hcons : PredictiveConsistent S μ κ)
    [Fintype (CausalStates S κ)] (L M : ℕ)
    (p : PMF ((Fin L → S) × (Fin M → S) × CausalStates S κ))
    (hmeas : ∀ (u : Fin L → S) (v : Fin M → S) (q : CausalStates S κ), MeasurableSet
      {x : ℤ → S | (∀ i : Fin L, x (-1 - (i.val : ℤ)) = u i) ∧
        (∀ j : Fin M, x (j.val : ℤ) = v j) ∧
        Quotient.mk (causalSetoid S κ) (fun e : {t : ℤ // t < 0} => x e.val) = q})
    (hp : ∀ (u : Fin L → S) (v : Fin M → S) (q : CausalStates S κ), p (u, v, q) = μ
      {x : ℤ → S | (∀ i : Fin L, x (-1 - (i.val : ℤ)) = u i) ∧
        (∀ j : Fin M, x (j.val : ℤ) = v j) ∧
        Quotient.mk (causalSetoid S κ) (fun e : {t : ℤ // t < 0} => x e.val) = q}) :
    finiteConditionalMutualInformation p = 0

end WantedExt.Dynamics.CausalStatesPrescient
