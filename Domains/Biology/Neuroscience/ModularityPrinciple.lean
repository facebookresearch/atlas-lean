/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Modularity of energy functions in spiking networks

Assuming the NCC sampling property `hSampling` (any energy that the network's
potentials satisfy the NCC for gives a canonical stationary law), symmetric
zero-diagonal principal weights and auxiliary circuits that supply coordinate
differences of fixed potentials along the joint evolution give, for every circuit
selection, the Boltzmann law of the principal energy plus the selected potentials
at inverse temperature one. The sampling property itself, like the stationarity
data `hStationary` and `hMeasurable`, is taken as a hypothesis, not proved here.

It provides `principalEnergy`, `modularEnergy`, `augmentedPotential` and
`NeuralComputability`, and proves `modularity_principle`: the stationary distribution `p I`
equals `Chemistry.FiniteEnsembles.boltzmannProb (modularEnergy b w U I) 1` for every circuit
subset `I`, by combining the principal-energy coordinate difference with the auxiliary
potentials supplied through `hAux` and applying the sampling hypothesis `hSampling` to the
canonical certificate `Chemistry.FiniteEnsembles.isCanonical_boltzmannProb`.

## References

- Z. Jonke, S. Habenschuss and W. Maass, "Solving constraint satisfaction problems
with networks of spiking neurons", Frontiers in Neuroscience 10 (2016), 118,
Equations 1–9 and Theorem 1 (Modularity Principle), DOI: 10.3389/fnins.2016.00118.
-/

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

/-- Off the updated neuron, the coercion of an updated state equals the original coercion. -/
private lemma coe_update_of_ne {N : ℕ} (x : Fin N → Fin 2) (k j : Fin N) (v : Fin 2)
    (h : j ≠ k) : ((Function.update x k v j : ℕ) : ℝ) = ((x j : ℕ) : ℝ) := by
  rw [Function.update_of_ne h]

/-- At the updated neuron, the `0`-updated state coerces to `0`. -/
private lemma coe_update_zero_self {N : ℕ} (x : Fin N → Fin 2) (k : Fin N) :
    ((Function.update x k 0 k : ℕ) : ℝ) = 0 := by
  simp

/-- At the updated neuron, the `1`-updated state coerces to `1`. -/
private lemma coe_update_one_self {N : ℕ} (x : Fin N → Fin 2) (k : Fin N) :
    ((Function.update x k 1 k : ℕ) : ℝ) = 1 := by
  simp

/-- The bias sums of the two one-neuron updates differ by `b k`. -/
private lemma principalEnergy_bias_sub {N : ℕ} (b : Fin N → ℝ) (x : Fin N → Fin 2)
    (k : Fin N) :
    (∑ j, b j * ((Function.update x k 1 j : ℕ) : ℝ)) -
        (∑ j, b j * ((Function.update x k 0 j : ℕ) : ℝ)) = b k := by
  rw [← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun j _ hj => ?_)]
  · rw [coe_update_one_self, coe_update_zero_self]
    ring
  · rw [coe_update_of_ne x k j 1 hj, coe_update_of_ne x k j 0 hj]
    ring

/-- Off the updated neuron, a coupling row of the two updates differs by the symmetric
weight term. -/
private lemma coupling_row_of_ne {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hSymm : ∀ k l, w k l = w l k) (x : Fin N → Fin 2) (k j : Fin N) (hj : j ≠ k) :
    (∑ l, w j l * ((Function.update x k 0 j : ℕ) : ℝ) *
        ((Function.update x k 0 l : ℕ) : ℝ)) -
        (∑ l, w j l * ((Function.update x k 1 j : ℕ) : ℝ) *
          ((Function.update x k 1 l : ℕ) : ℝ)) = -(w k j * ((x j : ℕ) : ℝ)) := by
  rw [← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun l _ hl => ?_)]
  · rw [coe_update_of_ne x k j 0 hj, coe_update_of_ne x k j 1 hj, coe_update_zero_self,
      coe_update_one_self, hSymm j k]
    ring
  · rw [coe_update_of_ne x k j 0 hj, coe_update_of_ne x k j 1 hj,
      coe_update_of_ne x k l 0 hl, coe_update_of_ne x k l 1 hl]
    ring

/-- At the updated neuron, the coupling row of the two updates differs by the negated
potential sum. -/
private lemma coupling_row_self {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hDiag : ∀ k, w k k = 0) (x : Fin N → Fin 2) (k : Fin N) :
    (∑ l, w k l * ((Function.update x k 0 k : ℕ) : ℝ) *
        ((Function.update x k 0 l : ℕ) : ℝ)) -
        (∑ l, w k l * ((Function.update x k 1 k : ℕ) : ℝ) *
          ((Function.update x k 1 l : ℕ) : ℝ)) = -(∑ l, w k l * ((x l : ℕ) : ℝ)) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ l : Fin N, (w k l * ((Function.update x k 0 k : ℕ) : ℝ) *
      ((Function.update x k 0 l : ℕ) : ℝ) - w k l * ((Function.update x k 1 k : ℕ) : ℝ) *
      ((Function.update x k 1 l : ℕ) : ℝ)) =
      -(w k l * ((Function.update x k 1 l : ℕ) : ℝ)) := by
    intro l
    rw [coe_update_zero_self, coe_update_one_self]
    ring
  calc (∑ l, (w k l * ((Function.update x k 0 k : ℕ) : ℝ) *
          ((Function.update x k 0 l : ℕ) : ℝ) - w k l * ((Function.update x k 1 k : ℕ) : ℝ) *
          ((Function.update x k 1 l : ℕ) : ℝ))) =
          ∑ l, -(w k l * ((Function.update x k 1 l : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun l _ => hterm l
    _ = -(∑ l, w k l * ((Function.update x k 1 l : ℕ) : ℝ)) := Finset.sum_neg_distrib _
    _ = -(∑ l, w k l * ((x l : ℕ) : ℝ)) := by
        congr 1
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun l _ hl => ?_)]
        · rw [hDiag k]
          ring
        · rw [coe_update_of_ne x k l 1 hl]
          ring

/-- The coupling sums of the two one-neuron updates differ by twice the negated
potential sum. -/
private lemma principalEnergy_coupling_sub {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hSymm : ∀ k l, w k l = w l k) (hDiag : ∀ k, w k k = 0) (x : Fin N → Fin 2)
    (k : Fin N) :
    (∑ j, ∑ l, w j l * ((Function.update x k 0 j : ℕ) : ℝ) *
        ((Function.update x k 0 l : ℕ) : ℝ)) -
        (∑ j, ∑ l, w j l * ((Function.update x k 1 j : ℕ) : ℝ) *
          ((Function.update x k 1 l : ℕ) : ℝ)) =
      -2 * (∑ l, w k l * ((x l : ℕ) : ℝ)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    coupling_row_self w hDiag x k]
  have hErase : (∑ j ∈ Finset.univ.erase k, ((∑ l, w j l * ((Function.update x k 0 j : ℕ) : ℝ) *
      ((Function.update x k 0 l : ℕ) : ℝ)) - (∑ l, w j l * ((Function.update x k 1 j : ℕ) : ℝ) *
      ((Function.update x k 1 l : ℕ) : ℝ)))) = -(∑ l, w k l * ((x l : ℕ) : ℝ)) := by
    have hterm : ∀ j ∈ Finset.univ.erase k, ((∑ l, w j l * ((Function.update x k 0 j : ℕ) : ℝ) *
        ((Function.update x k 0 l : ℕ) : ℝ)) - (∑ l, w j l * ((Function.update x k 1 j : ℕ) : ℝ) *
        ((Function.update x k 1 l : ℕ) : ℝ))) = -(w k j * ((x j : ℕ) : ℝ)) := by
      intro j hj
      exact coupling_row_of_ne w hSymm x k j (Finset.ne_of_mem_erase hj)
    calc (∑ j ∈ Finset.univ.erase k, ((∑ l, w j l * ((Function.update x k 0 j : ℕ) : ℝ) *
            ((Function.update x k 0 l : ℕ) : ℝ)) - (∑ l, w j l *
            ((Function.update x k 1 j : ℕ) : ℝ) * ((Function.update x k 1 l : ℕ) : ℝ)))) =
            ∑ j ∈ Finset.univ.erase k, -(w k j * ((x j : ℕ) : ℝ)) :=
          Finset.sum_congr rfl hterm
      _ = -(∑ j ∈ Finset.univ.erase k, w k j * ((x j : ℕ) : ℝ)) := Finset.sum_neg_distrib _
      _ = -(∑ l, w k l * ((x l : ℕ) : ℝ)) := by
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hDiag k]
          simp
  rw [hErase]
  ring

/-- The principal energy differs by the membrane potential between the two one-neuron
updates. -/
private lemma principalEnergy_update_sub {N : ℕ} (b : Fin N → ℝ)
    (w : Fin N → Fin N → ℝ) (hSymm : ∀ k l, w k l = w l k) (hDiag : ∀ k, w k k = 0)
    (x : Fin N → Fin 2) (k : Fin N) :
    principalEnergy b w (Function.update x k 0) - principalEnergy b w (Function.update x k 1) =
      b k + ∑ l, w k l * ((x l : ℕ) : ℝ) := by
  have hBias := principalEnergy_bias_sub b x k
  have hCouple := principalEnergy_coupling_sub w hSymm hDiag x k
  simp only [principalEnergy]
  linear_combination hBias - (1 / 2) * hCouple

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
public theorem modularity_principle (N L : ℕ) (Ω : Type*) [MeasurableSpace Ω]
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
      p I = Chemistry.FiniteEnsembles.boltzmannProb (modularEnergy b w U I) 1 := by
  intro I
  have _ := hMeasurable
  have _ := hStationary
  refine hSampling I (modularEnergy b w U I) _
    (Chemistry.FiniteEnsembles.isCanonical_boltzmannProb _ _) ?_
  refine Filter.Eventually.mono (hAux I) fun ω hω t k => ?_
  have hP := principalEnergy_update_sub b w hSymm hDiag (x I t ω) k
  have hU : ∑ i ∈ I, u I i t ω k =
      ∑ i ∈ I, (U i (Function.update (x I t ω) k 0) - U i (Function.update (x I t ω) k 1)) :=
    Finset.sum_congr rfl fun i hi => hω i hi t k
  rw [Finset.sum_sub_distrib] at hU
  simp only [augmentedPotential, modularEnergy]
  linear_combination hU - hP

end WantedExt.Biology.ModularityPrincipleWanted
