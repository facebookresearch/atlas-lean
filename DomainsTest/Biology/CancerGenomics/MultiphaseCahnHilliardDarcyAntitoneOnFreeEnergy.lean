/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyAntitoneOnFreeEnergy

/-!
# Tests for free-energy decay

On the two-dimensional unit ball, a source-free smooth solution with positive semidefinite
mobilities and vanishing integrated energy-flux divergence has its energy throughout $[0,3]$
between the energies at times $3$ and $0$, provided it solves the model on $(-1,4)$.

## Source

H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, *A multiphase Cahn–Hilliard–Darcy model for tumour
growth with necrosis*, Math. Models Methods Appl. Sci. 28 (2018) 525–577, arXiv:1701.06656.
Equation, theorem and section numbers follow arXiv:1701.06656v1.
-/

namespace DomainsTest.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyAntitoneOnFreeEnergy

open MeasureTheory
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyAntitoneOnFreeEnergy

example (P : Model 2 1 2) (X : State 2 1 2)
    (hX : IsSmoothSolution P X (Set.Ioo (-1) 4) (Metric.ball 0 1))
    (hC : ∀ u s (ξ : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, P.C u s i j * ξ j * ξ i)
    (hD : ∀ u s (η : Fin 1 → ℝ), 0 ≤ ∑ m, ∑ l, P.D u s m l * η l * η m)
    (hU : ∀ t ∈ Set.Ioo (-1) 4, ∀ x ∈ Metric.ball 0 1, P.U (X.φ t x) (X.σ t x) = 0)
    (hS : ∀ t ∈ Set.Ioo (-1) 4, ∀ x ∈ Metric.ball 0 1, P.S (X.φ t x) (X.σ t x) = 0)
    (hflux : ∀ t ∈ Set.Ioo (-1) 4,
      ∫ x in Metric.ball 0 1, spatialDiv (energyFlux P X t) x = 0) :
    Set.MapsTo (freeEnergy P X (Metric.ball 0 1)) (Set.Icc 0 3)
      (Set.Icc (freeEnergy P X (Metric.ball 0 1) 3) (freeEnergy P X (Metric.ball 0 1) 0)) := by
  have hm := antitoneOn_freeEnergy P X isOpen_Ioo (convex_Ioo (-1 : ℝ) 4)
    Metric.isOpen_ball Metric.isBounded_ball hX hC hD hU hS hflux
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1) 4 := by norm_num
  have h3 : (3 : ℝ) ∈ Set.Ioo (-1) 4 := by norm_num
  intro t ht
  have htI : t ∈ Set.Ioo (-1) 4 :=
    ⟨lt_of_lt_of_le h0.1 ht.1, lt_of_le_of_lt ht.2 h3.2⟩
  exact ⟨hm htI h3 ht.2, hm h0 htI ht.1⟩

end DomainsTest.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyAntitoneOnFreeEnergy
