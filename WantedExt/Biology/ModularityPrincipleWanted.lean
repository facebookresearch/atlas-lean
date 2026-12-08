/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Modularity of energy functions in spiking networks -/

@[expose] public section

namespace WantedExt.Biology.ModularityPrincipleWanted

open MeasureTheory

/-- Energy of the binary principal network with biases `b` and weights `w`:
`E(x) = -∑ k, b k * x k - (1 / 2) * ∑ k, ∑ l, w k l * x k * x l` for `x ∈ {0, 1}^N`. -/
noncomputable def principalEnergy {N : ℕ} (b : Fin N → ℝ)
    (w : Fin N → Fin N → ℝ) (x : Fin N → Fin 2) : ℝ :=
  -(∑ k, b k * (x k : ℕ)) -
    (1 / 2 : ℝ) * ∑ k, ∑ l, w k l * (x k : ℕ) * (x l : ℕ)

/-- Principal energy plus the potentials of the selected auxiliary circuits. -/
noncomputable def modularEnergy {N L : ℕ} (b : Fin N → ℝ)
    (w : Fin N → Fin N → ℝ) (U : Fin L → (Fin N → Fin 2) → ℝ)
    (I : Finset (Fin L)) (x : Fin N → Fin 2) : ℝ :=
  principalEnergy b w x + ∑ i ∈ I, U i x

/-- Membrane potential of principal neuron `k` at time `t` on the joint sample path `ω` of the
network with the auxiliary circuits `I`: `b k + ∑ l, w k l * x_l + ∑ i ∈ I, u I i t ω k`, where
`x_l` is the state of principal neuron `l` at that time and `u I i t ω k` is the input from
circuit `i`. The random auxiliary inputs may depend on auxiliary activity and spike history,
rather than only on the principal state. -/
noncomputable def augmentedPotential {N L : ℕ} {Ω : Type*} (b : Fin N → ℝ)
    (w : Fin N → Fin N → ℝ)
    (x : Finset (Fin L) → ℝ → Ω → (Fin N → Fin 2))
    (u : Finset (Fin L) → Fin L → ℝ → Ω → Fin N → ℝ)
    (I : Finset (Fin L)) (t : ℝ) (ω : Ω) (k : Fin N) : ℝ :=
  b k + (∑ l, w k l * (x I t ω l : ℕ)) + ∑ i ∈ I, u I i t ω k

/-- Neural computability condition (NCC) for the energy `E`: `μ`-almost surely, for every time
`t` and principal neuron `k`, the potential `v t ω k` equals `E` at the state `x t ω` with
neuron `k` set to `0` minus `E` at that state with neuron `k` set to `1`. -/
def NeuralComputability {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : ℝ → Ω → (Fin N → Fin 2)) (v : ℝ → Ω → Fin N → ℝ)
    (E : (Fin N → Fin 2) → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t k,
    v t ω k = E (Function.update (x t ω) k 0) - E (Function.update (x t ω) k 1)

/-- **Modularity principle.** For symmetric, zero-diagonal principal weights, auxiliary
circuits supply coordinate differences of the same potentials `U i` for every selection
containing `i`, almost surely along the actual joint evolution. Then, for every circuit
subset, the stationary distribution of principal states is the Boltzmann law for
`principalEnergy b w + ∑ i ∈ I, U i` at inverse temperature one. Auxiliary connections
need not be symmetric.

This formulation takes the network's stationary law `p` as data: `hStationary` identifies
it with the time-independent principal-state marginals of the probability law `μ` on
joint network sample paths, the principal state at each time being measurable (`hMeasurable`).
Auxiliary activity and spike history can be included in `Ω`; no Markov assumption is made on binary
principal states alone.

The source's stochastic dynamics and NCC sampling theorem are supplied through
`hSampling`, a general sufficiency hypothesis for any energy and any canonical law.
It applies to the source's sufficiently noisy spiking model with positive refractory
duration `τ`, rectangular postsynaptic potentials recording spikes in `(t - τ, t]`,
and firing intensity `exp (u_k(t)) / τ` outside refractoriness (zero during it).
Construction of that process, convergence and NCC sufficiency are not proved here.
The imported `Chemistry.FiniteEnsembles.isCanonical_boltzmannProb` supplies the canonical
certificate used by this hypothesis; it does not itself establish sampling.

Source: Z. Jonke, S. Habenschuss and W. Maass, "Solving constraint satisfaction problems
with networks of spiking neurons", Frontiers in Neuroscience 10 (2016), 118,
Equations 1–9 and Theorem 1 (Modularity Principle), DOI: 10.3389/fnins.2016.00118. -/
public theorem_wanted modularity_principle (N L : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Fin N → ℝ)
    (w : Fin N → Fin N → ℝ) (U : Fin L → (Fin N → Fin 2) → ℝ)
    (x : Finset (Fin L) → ℝ → Ω → (Fin N → Fin 2))
    (u : Finset (Fin L) → Fin L → ℝ → Ω → Fin N → ℝ)
    (p : Finset (Fin L) → (Fin N → Fin 2) → ℝ)
    (hMeasurable : ∀ I t, Measurable (x I t))
    (hStationary : ∀ I t y, p I y = μ.real {ω | x I t ω = y})
    (hSampling : ∀ I E q, Chemistry.FiniteEnsembles.IsCanonical q E 1 →
      NeuralComputability μ (x I) (augmentedPotential b w x u I) E → p I = q)
    (hSymm : ∀ k l, w k l = w l k) (hDiag : ∀ k, w k k = 0)
    (hAux : ∀ I, ∀ᵐ ω ∂μ, ∀ i ∈ I, ∀ t k,
      u I i t ω k =
        U i (Function.update (x I t ω) k 0) - U i (Function.update (x I t ω) k 1)) :
    ∀ I : Finset (Fin L),
      p I = Chemistry.FiniteEnsembles.boltzmannProb (modularEnergy b w U I) 1

end WantedExt.Biology.ModularityPrincipleWanted
