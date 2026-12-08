/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace WantedExt.Biology.ConductanceBasedSynapseWanted

open scoped BigOperators

/-- The synaptic current through a conductance `g` at membrane potential `V` with reversal potential
`E`: `I = g (V - E)`, counted positive when outward. -/
def synapticCurrent (g V E : ℝ) : ℝ := g * (V - E)

/-- A synapse with reversal potential `E` is excitatory relative to the leak (passive resting)
potential `E_L` when `E_L < E`. -/
def Excitatory (E_L E : ℝ) : Prop := E_L < E

/-- A synapse with reversal potential `E` is hyperpolarizing inhibitory relative to the leak
(passive resting) potential `E_L` when `E < E_L`. -/
def HyperpolarizingInhibitory (E_L E : ℝ) : Prop := E < E_L

/-- A synapse with reversal potential `E` is shunting inhibitory relative to the leak (passive
resting) potential `E_L` when `E = E_L`. -/
def ShuntingInhibitory (E_L E : ℝ) : Prop := E = E_L

/-- The total membrane conductance at time `t`: the leak conductance `g_L` plus the sum of the
`M` synaptic conductances, `g_L + ∑_k g_k(t)`. -/
noncomputable def totalConductance (M : ℕ) (g_L : ℝ)
    (g : Fin M → ℝ → ℝ) (t : ℝ) : ℝ :=
  g_L + ∑ k, g k t

/-- The instantaneous effective membrane time constant at time `t`: the membrane capacitance `C_m`
divided by the total conductance, `C_m / (g_L + ∑_k g_k(t))` (taken to be `0` when the total
conductance is `0`). -/
noncomputable def effectiveTimeConstant (M : ℕ) (C_m g_L : ℝ)
    (g : Fin M → ℝ → ℝ) (t : ℝ) : ℝ :=
  C_m / totalConductance M g_L g t

/-- The right-hand side of the subthreshold membrane equation, `(-g_L (V - E_L) - ∑_k g_k(t) (V -
E_k) + I_app(t)) / C_m`, at time `t` and voltage `V`, with leak conductance `g_L`, leak reversal
potential `E_L`, synaptic conductances `g_k` with reversal potentials `E_k`, capacitance `C_m` and
applied current `I_app` counted positive inward. -/
noncomputable def membraneField (M : ℕ) (C_m g_L E_L : ℝ)
    (g : Fin M → ℝ → ℝ) (E : Fin M → ℝ) (I_app : ℝ → ℝ)
    (t V : ℝ) : ℝ :=
  (-g_L * (V - E_L) - ∑ k, synapticCurrent (g k t) V (E k) + I_app t) / C_m

/-- Closed interval from the least to the greatest leak or synaptic reversal potential. -/
noncomputable def reversalInterval (M : ℕ) (E_L : ℝ) (E : Fin M → ℝ) : Set ℝ := by
  classical
  let reversals := insert E_L (Finset.univ.image E)
  exact Set.Icc (reversals.min' (Finset.insert_nonempty E_L (Finset.univ.image E)))
    (reversals.max' (Finset.insert_nonempty E_L (Finset.univ.image E)))

/-- **Conductance-based synaptic current and effective membrane time constant.**
For a positive membrane capacitance and leak conductance, and a nonempty finite family
of nonnegative time-varying synaptic conductances, the outward-positive current is
`g_k(t) (V - E_k)` and the subthreshold voltage follows `membraneField`.
The passive resting potential is `E_L`; `Excitatory`, `HyperpolarizingInhibitory`, and
`ShuntingInhibitory` classify reversals above, below, and equal to this potential.
Total conductance is positive and the effective time constant is at most `C_m / g_L`.
The driving force reverses sign across each reversal potential; current can vanish
because conductance is zero. Zero synaptic conductances give the passive RC field
and time constant.

Integral curves have derivatives within the closed time interval, including one-sided
endpoint derivatives. Multiplying voltage by the constant capacitance expresses
`C_m V' = -g_L (V - E_L) - ∑ k, g_k(t) (V - E_k) + I_app(t)`.
With applied current zero on this interval, a solution initially in `reversalInterval`
stays there. No regularity of the conductances or global existence is assumed.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press (2001),
Ch. 5, §5.8, Eqs. (5.33)–(5.35).
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/
W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*,
Cambridge University Press (2014), Ch. 3, §3.1. https://doi.org/10.1017/CBO9781107447615
The sources do not prove the time-constant bound `C_m / (g_L + ∑_k g_k(t)) ≤ C_m / g_L` or the
forward invariance of `reversalInterval`. -/
theorem_wanted conductanceBasedSynapse (M : ℕ) (hM : 0 < M)
    (C_m g_L E_L : ℝ) (hC : 0 < C_m) (hL : 0 < g_L)
    (g : Fin M → ℝ → ℝ) (E : Fin M → ℝ) (hg : ∀ k t, 0 ≤ g k t) :
    (∀ k : Fin M,
      (Excitatory E_L (E k) ↔ E_L < E k) ∧
      (HyperpolarizingInhibitory E_L (E k) ↔ E k < E_L) ∧
      (ShuntingInhibitory E_L (E k) ↔ E k = E_L)) ∧
    (∀ t : ℝ,
      g_L ≤ totalConductance M g_L g t ∧
      0 < totalConductance M g_L g t ∧
      0 < effectiveTimeConstant M C_m g_L g t ∧
      effectiveTimeConstant M C_m g_L g t ≤ C_m / g_L) ∧
    (∀ (k : Fin M) (t V : ℝ),
      (V < E k → V - E k < 0 ∧ synapticCurrent (g k t) V (E k) ≤ 0) ∧
      (E k < V → 0 < V - E k ∧ 0 ≤ synapticCurrent (g k t) V (E k)) ∧
      (synapticCurrent (g k t) V (E k) = 0 ↔ g k t = 0 ∨ V = E k)) ∧
    (∀ (t : ℝ), (∀ k : Fin M, g k t = 0) →
      effectiveTimeConstant M C_m g_L g t = C_m / g_L ∧
      ∀ (V I : ℝ), membraneField M C_m g_L E_L g E (fun _ => I) t V =
        (-g_L * (V - E_L) + I) / C_m) ∧
    (∀ (a b : ℝ) (hab : a ≤ b) (I_app V : ℝ → ℝ),
      IsIntegralCurveOn V (membraneField M C_m g_L E_L g E I_app) (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (fun s => C_m * V s)
          (-g_L * (V t - E_L) - ∑ k, g k t * (V t - E k) + I_app t)
          (Set.Icc a b) t) ∧
      ((∀ t ∈ Set.Icc a b, I_app t = 0) →
        V a ∈ reversalInterval M E_L E →
        Set.MapsTo V (Set.Icc a b) (reversalInterval M E_L E)))

end WantedExt.Biology.ConductanceBasedSynapseWanted
