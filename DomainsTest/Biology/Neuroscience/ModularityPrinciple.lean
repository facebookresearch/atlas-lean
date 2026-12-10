/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.ModularityPrinciple

/-!
# Tests for the modularity principle

Corollaries of `WantedExt.Biology.ModularityPrincipleWanted.modularity_principle` for the
empty and singleton circuit selections, the splitting of `modularEnergy` over disjoint
unions, and concrete two-neuron checks of the principal-energy coordinate difference and
of the neural computability condition for `modularEnergy` with one selected circuit.
-/

namespace DomainsTest.Biology.ModularityPrinciple

open MeasureTheory
open WantedExt.Biology.ModularityPrincipleWanted

/-- With no auxiliary circuits selected, the stationary law is the Boltzmann law of the
principal energy alone. -/
theorem stationary_empty (N L : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b : Fin N → ℝ) (w : Fin N → Fin N → ℝ)
    (U : Fin L → (Fin N → Fin 2) → ℝ)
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
    p ∅ = Chemistry.FiniteEnsembles.boltzmannProb (principalEnergy b w) 1 := by
  have h := modularity_principle N L Ω μ b w U x u p hMeasurable hStationary hSampling
    hSymm hDiag hAux ∅
  have hE : modularEnergy b w U ∅ = principalEnergy b w := by
    funext y
    simp [modularEnergy]
  rwa [hE] at h

/-- With a single auxiliary circuit selected, the stationary law is the Boltzmann law of the
principal energy plus that circuit's potential. -/
theorem stationary_singleton (N L : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b : Fin N → ℝ) (w : Fin N → Fin N → ℝ)
    (U : Fin L → (Fin N → Fin 2) → ℝ)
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
        U i (Function.update (x I t ω) k 0) - U i (Function.update (x I t ω) k 1))
    (i : Fin L) :
    p {i} = Chemistry.FiniteEnsembles.boltzmannProb
      (fun y => principalEnergy b w y + U i y) 1 := by
  have h := modularity_principle N L Ω μ b w U x u p hMeasurable hStationary hSampling
    hSymm hDiag hAux {i}
  have hE : modularEnergy b w U {i} = fun y => principalEnergy b w y + U i y := by
    funext y
    simp [modularEnergy]
  rwa [hE] at h

/-- The modular energy over a disjoint union of selections splits into the modular energy
over the first selection plus the potentials over the second. -/
theorem modularEnergy_union {N L : ℕ} (b : Fin N → ℝ) (w : Fin N → Fin N → ℝ)
    (U : Fin L → (Fin N → Fin 2) → ℝ) (I J : Finset (Fin L)) (hDisj : Disjoint I J) :
    modularEnergy b w U (I ∪ J) =
      fun y => modularEnergy b w U I y + ∑ i ∈ J, U i y := by
  funext y
  simp only [modularEnergy, Finset.sum_union hDisj]
  ring

/-- The concrete weights are symmetric with zero diagonal, hence inside the theorem's
hypotheses. -/
theorem weights_two_symmetric :
    (∀ k l : Fin 2, (fun k l => if k = l then (0:ℝ) else 3) k l =
      (fun k l => if k = l then (0:ℝ) else 3) l k) ∧
    (∀ k : Fin 2, (fun k l => if k = l then (0:ℝ) else 3) k k = 0) := by
  constructor
  · intro k l
    by_cases h : k = l
    · simp [h]
    · simp [h, Ne.symm h]
  · intro k
    simp

/-- On two neurons with symmetric zero-diagonal weights, the principal-energy difference
between the `0`- and `1`-updates of a neuron equals its membrane potential. -/
theorem principalEnergy_update_two :
    principalEnergy (fun _ => 1) (fun k l => if k = l then 0 else 3)
      (Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 0) -
    principalEnergy (fun _ => 1) (fun k l => if k = l then 0 else 3)
      (Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 1) =
    ((fun _ => (1:ℝ)) : Fin 2 → ℝ) 0 +
      ∑ l, (fun k l => if k = l then (0:ℝ) else 3) 0 l *
        (((((fun _ => 1) : Fin 2 → Fin 2) l : ℕ)) : ℝ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have u00 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 0 0 = 0 := by simp
  have u01 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 0 1 = 1 :=
    Function.update_of_ne h10 _ _
  have u10 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 1 0 = 1 := by simp
  have u11 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 1 1 = 1 :=
    Function.update_of_ne h10 _ _
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [principalEnergy, Fin.sum_univ_two, u00, u01, u10, u11, h01, h10,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, ite_true, ite_false]
  ring

/-- With one selected circuit whose input supplies coordinate differences of its potential,
the augmented potential satisfies the neural computability condition for `modularEnergy`. -/
theorem modularEnergy_ncc_two (t : ℝ) (ω : Unit) :
    augmentedPotential (fun _ => 1) (fun k l => if k = l then 0 else 3)
      (fun _ _ _ => ((fun _ => 1) : Fin 2 → Fin 2))
      (fun _ i _ _ k =>
        (fun _ y => 2 * ((y 0 : ℕ) : ℝ)) i
          (Function.update ((fun _ => 1) : Fin 2 → Fin 2) k 0) -
        (fun _ y => 2 * ((y 0 : ℕ) : ℝ)) i
          (Function.update ((fun _ => 1) : Fin 2 → Fin 2) k 1))
      ({0} : Finset (Fin 1)) t ω 0 =
    modularEnergy (fun _ => 1) (fun k l => if k = l then 0 else 3)
      (fun _ y => 2 * ((y 0 : ℕ) : ℝ))
      ({0} : Finset (Fin 1)) (Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 0) -
    modularEnergy (fun _ => 1) (fun k l => if k = l then 0 else 3)
      (fun _ y => 2 * ((y 0 : ℕ) : ℝ))
      ({0} : Finset (Fin 1)) (Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have u00 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 0 0 = 0 := by simp
  have u01 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 0 1 = 1 :=
    Function.update_of_ne h10 _ _
  have u10 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 1 0 = 1 := by simp
  have u11 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 0 1 1 = 1 :=
    Function.update_of_ne h10 _ _
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [augmentedPotential, modularEnergy, principalEnergy, Finset.sum_singleton,
    Fin.sum_univ_two, u00, u01, u10, u11, h01, h10, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, ite_true, ite_false]
  ring

/-- With the same selected circuit, the neural computability condition for `modularEnergy`
at the second neuron: the circuit's potential does not depend on that neuron's state, so
its input vanishes there and the equation agrees with the principal-energy difference. -/
theorem modularEnergy_ncc_two_neuron1 (t : ℝ) (ω : Unit) :
    augmentedPotential (fun _ => 1) (fun k l => if k = l then 0 else 3)
      (fun _ _ _ => ((fun _ => 1) : Fin 2 → Fin 2))
      (fun _ i _ _ k =>
        (fun _ y => 2 * ((y 0 : ℕ) : ℝ)) i
          (Function.update ((fun _ => 1) : Fin 2 → Fin 2) k 0) -
        (fun _ y => 2 * ((y 0 : ℕ) : ℝ)) i
          (Function.update ((fun _ => 1) : Fin 2 → Fin 2) k 1))
      ({0} : Finset (Fin 1)) t ω 1 =
    modularEnergy (fun _ => 1) (fun k l => if k = l then 0 else 3)
      (fun _ y => 2 * ((y 0 : ℕ) : ℝ))
      ({0} : Finset (Fin 1)) (Function.update ((fun _ => 1) : Fin 2 → Fin 2) 1 0) -
    modularEnergy (fun _ => 1) (fun k l => if k = l then 0 else 3)
      (fun _ y => 2 * ((y 0 : ℕ) : ℝ))
      ({0} : Finset (Fin 1)) (Function.update ((fun _ => 1) : Fin 2 → Fin 2) 1 1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have v00 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 1 0 0 = 1 :=
    Function.update_of_ne h01 _ _
  have v01 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 1 0 1 = 0 := by simp
  have v10 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 1 1 0 = 1 :=
    Function.update_of_ne h01 _ _
  have v11 : Function.update ((fun _ => 1) : Fin 2 → Fin 2) 1 1 1 = 1 := by simp
  simp only [augmentedPotential, modularEnergy, principalEnergy, Finset.sum_singleton,
    Fin.sum_univ_two, v00, v01, v10, v11, h01, h10, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, ite_true, ite_false]
  ring

end DomainsTest.Biology.ModularityPrinciple
