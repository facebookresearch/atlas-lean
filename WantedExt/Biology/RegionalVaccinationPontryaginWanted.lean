/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.MultiRegionDiscreteSIRControl

@[expose] public noncomputable section

namespace WantedExt.Biology.RegionalVaccinationPontryaginWanted

open Domains.Biology.Epidemiology.MultiRegionDiscreteSIRControl
open scoped BigOperators

def objective {p : ℕ} (P : Params (Fin p)) (j : Fin p) (W : Weights)
    (e : ℕ → Fin p → ℝ) (x₀ : SIR) (T : ℕ) (u : ℕ → ℝ) : ℝ :=
  terminalCost W (regionalTrajectory P j e u x₀ T) +
    ∑ i ∈ Finset.Ico 1 T, runningCost W (regionalTrajectory P j e u x₀ i) (u i)

/-- **Discrete Pontryagin conditions for regional vaccination.** Fix a region `j` in a finite
multi-region SIR model, with nonnegative transmission coefficients and prescribed infectives
`e i k` for the other regions `k ≠ j`. Region `j`'s own infectives are its current state's `I`;
`e i j` is ignored. The population parameter is held fixed when differentiating the Hamiltonian.
Assume the initial compartment sum is `P.N j`, the control interval is nonempty and contained in
`(0, 1)`, and the three objective weights are positive. No additional state inequality constraints
are imposed.

For any natural-number horizon `T`, the objective is
`terminalCost W (regionalTrajectory P j e u x₀ T) +
∑ i ∈ Finset.Ico 1 T, runningCost W (regionalTrajectory P j e u x₀ i) (u i)`.
The regional population is conserved, this objective has an admissible minimizer, and every
admissible minimizer admits costates with terminal value `(0, W.αI, -W.αR)`, the three Hamiltonian
partial derivatives, and the clipped vaccination formula at `1 ≤ i < T`. Controls start at
`0`, while the running sum and necessary conditions start at `1`. For `T = 0` the running sum
and interior conditions are empty. `HasDerivAt` states the partial derivatives as equalities
with the current costate coordinates.

The costate equations are (9)–(11) with the sign that makes (12) the first-order condition of (7),
`ζ_i = ∂H_i/∂x_i`, where the source prints `ζ_i = −∂H_i/∂x_i`.

Source: O. Zakary, M. Rachik, I. Elmouki, "On the analysis of a multi-regions discrete SIR epidemic
model: an optimal control approach", International Journal of Dynamics and Control 5 (2017),
917–930, Section 2 (Equations (1)–(3)), Section 3.1 (Equations (4)–(6)), and Section 3.2
(Equations (7)–(12), Theorems 3.2.1 and 3.2.2), https://doi.org/10.1007/s40435-016-0233-2. -/
public theorem_wanted exists_optimal_and_pontryagin {p : ℕ} (P : Params (Fin p)) (j : Fin p)
    (W : Weights) (e : ℕ → Fin p → ℝ) (x₀ : SIR) (T : ℕ) (uMin uMax : ℝ)
    (hTransmission : ∀ k l, 0 ≤ P.β k l)
    (hTotal : x₀.S + x₀.I + x₀.R = P.N j)
    (hLower : 0 < uMin) (hBounds : uMin ≤ uMax) (hUpper : uMax < 1)
    (hInfectedWeight : 0 < W.αI) (hRemovedWeight : 0 < W.αR)
    (hControlWeight : 0 < W.A) :
    (∀ u ∈ admissible uMin uMax T, ∀ t ≤ T,
      (regionalTrajectory P j e u x₀ t).S + (regionalTrajectory P j e u x₀ t).I +
        (regionalTrajectory P j e u x₀ t).R = P.N j) ∧
    (∃ u ∈ admissible uMin uMax T,
      IsMinOn (objective P j W e x₀ T) (admissible uMin uMax T) u) ∧
    (∀ u ∈ admissible uMin uMax T,
      IsMinOn (objective P j W e x₀ T) (admissible uMin uMax T) u →
      ∃ ζ : ℕ → SIR, ζ T = ⟨0, W.αI, -W.αR⟩ ∧
        ∀ i, 1 ≤ i → i < T →
          let x := regionalTrajectory P j e u x₀ i
          HasDerivAt (fun s => hamiltonian P j W (e i) ⟨s, x.I, x.R⟩
            (u i) (ζ (i + 1))) (ζ i).S x.S ∧
          HasDerivAt (fun z => hamiltonian P j W (e i) ⟨x.S, z, x.R⟩
            (u i) (ζ (i + 1))) (ζ i).I x.I ∧
          HasDerivAt (fun r => hamiltonian P j W (e i) ⟨x.S, x.I, r⟩
            (u i) (ζ (i + 1))) (ζ i).R x.R ∧
          u i = min (max uMin (((ζ (i + 1)).S - (ζ (i + 1)).R) * x.S / W.A)) uMax)

end WantedExt.Biology.RegionalVaccinationPontryaginWanted
