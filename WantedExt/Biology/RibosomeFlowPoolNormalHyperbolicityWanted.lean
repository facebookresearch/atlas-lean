/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LinearizedStability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import WantedExt.Biology.RibosomeFlowWanted

@[expose] public section

namespace WantedExt.Biology.RibosomeFlowPoolNormalHyperbolicityWanted

open Filter Set Topology
open scoped BigOperators Matrix

open MathlibExt.Analysis.ODE (IsForwardSolution)

/-- The state `(R, x₁, …, xₙ)` of an `n`-site ribosome flow model with pool. -/
abbrev State (n : ℕ) := Fin (n + 1) → ℝ

/-- The site occupancies, dropping the pool coordinate. -/
def sites (n : ℕ) (x : State n) : Fin n → ℝ := fun i => x i.succ

/-- The ordinary RFM rates at a pool state: initiation is `λ R`, and every elongation and exit
rate is `λc`. -/
def rates (n : ℕ) (lam lamc : ℝ) (x : State n) : Fin (n + 1) → ℝ :=
  Fin.cases (lam * x 0) (fun _ => lamc)

/-- The RFM-with-pool vector field. The site coordinates reuse the ordinary RFM vector field;
the pool gains the exit flux and loses the initiation flux. -/
noncomputable def field (n : ℕ) (hn : 0 < n) (lam lamc : ℝ) (x : State n) : State n :=
  Fin.cases
    (-lam * x 0 * (1 - x ⟨1, Nat.succ_lt_succ hn⟩) + lamc * x (Fin.last n))
    (fun i => RibosomeFlowWanted.vectorField n (rates n lam lamc x) (sites n x) i)

/-- The physical state space `[0, ∞) × [0, 1]ⁿ`. -/
def physicalStates (n : ℕ) : Set (State n) :=
  {x | 0 ≤ x 0 ∧ ∀ i : Fin n, x i.succ ∈ Icc (0 : ℝ) 1}

/-- The interior `(0, ∞) × (0, 1)ⁿ` of the physical state space. -/
def interiorStates (n : ℕ) : Set (State n) :=
  {x | 0 < x 0 ∧ ∀ i : Fin n, x i.succ ∈ Ioo (0 : ℝ) 1}

/-- The continued fraction read backwards from the last-site occupancy `s`: `c₀(s) = s` and
`cₖ₊₁(s) = s / (1 - cₖ(s))`. -/
noncomputable def continuedOccupancy : ℕ → ℝ → ℝ
  | 0, s => s
  | k + 1, s => s / (1 - continuedOccupancy k s)

/-- The equilibrium curve. Coordinate `0` is the pool; coordinate `i + 1` is site `i + 1`. -/
noncomputable def equilibriumCurve (n : ℕ) (lam lamc s : ℝ) : State n :=
  Fin.cases
    (lamc * s / (lam * (1 - continuedOccupancy (n - 1) s)))
    (fun i => continuedOccupancy (n - 1 - i.val) s)

/-- The polynomial whose smallest positive root is the maximal admissible output parameter. -/
noncomputable def cutoffPolynomial (n : ℕ) (s : ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
    (-s) ^ (j + 1) * ((n - j).choose (j + 1) : ℝ)

/-- `sbar` is the smallest positive root of the cutoff polynomial. -/
def IsCutoff (n : ℕ) (sbar : ℝ) : Prop :=
  0 < sbar ∧ cutoffPolynomial n sbar = 0 ∧
    ∀ r : ℝ, 0 < r → cutoffPolynomial n r = 0 → sbar ≤ r

/-- Total number of free and bound ribosomes. -/
noncomputable def total (n : ℕ) (x : State n) : ℝ := ∑ i, x i

/-- The affine level set of states with total ribosome amount `p`. -/
def levelSet (n : ℕ) (p : ℝ) : Set (State n) := {x | total n x = p}

/-- The Jacobian in the standard coordinate basis. -/
noncomputable def jacobian (n : ℕ) (F : State n → State n) (x : State n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => (fderiv ℝ F x (Pi.single j 1)) i

/-- Velocity of a parametrized curve. -/
noncomputable def curveVelocity (n : ℕ) (gamma : ℝ → State n) (s : ℝ) : State n :=
  fun i => deriv (fun r => gamma r i) s

/-- A curve of equilibria is normally hyperbolic with stable normal bundle when it has a continuous
frame of normal directions which complements its tangent line, is invariant under the Jacobian,
and contracts exponentially under the linearized flow. The unstable normal bundle is empty.
Since the Jacobian kills the tangent vector, the exponential normal contraction strictly dominates
the neutral tangent dynamics. -/
def IsNormallyHyperbolicStableCurve (n : ℕ) (I : Set ℝ)
    (J : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : ℝ → State n) : Prop :=
  ∃ normalFrame : ℝ → Fin n → State n,
    (∀ j, ContinuousOn (fun s => normalFrame s j) I) ∧
    ∀ s ∈ I,
      v s ≠ 0 ∧ J s *ᵥ v s = 0 ∧
      LinearIndependent ℝ (normalFrame s) ∧
      IsCompl (Submodule.span ℝ {v s}) (Submodule.span ℝ (Set.range (normalFrame s))) ∧
      (∀ w ∈ Submodule.span ℝ (Set.range (normalFrame s)),
        J s *ᵥ w ∈ Submodule.span ℝ (Set.range (normalFrame s))) ∧
      ∃ M alpha : ℝ, 0 < M ∧ 0 < alpha ∧
        ∀ t : ℝ, 0 ≤ t → ∀ w ∈ Submodule.span ℝ (Set.range (normalFrame s)),
          ‖NormedSpace.exp (t • J s) *ᵥ w‖ ≤ M * Real.exp (-(alpha * t)) * ‖w‖

/-- Local asymptotic stability of an equilibrium relative to a set of admissible initial states.
Nearby admissible initial states have forward solutions staying in the set; every admissible forward
solution stays close under a small enough perturbation and converges to the equilibrium. -/
def IsAsymptoticallyStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (D : Set E) (e : E) : Prop :=
  e ∈ D ∧ F e = 0 ∧
    (∀ epsilon > 0, ∃ delta > 0, ∀ x : ℝ → E, IsForwardSolution F x → x 0 ∈ D →
      ‖x 0 - e‖ < delta → ∀ t : ℝ, 0 ≤ t → ‖x t - e‖ < epsilon) ∧
    ∃ delta > 0, ∀ a ∈ D, ‖a - e‖ < delta →
      (∃ x : ℝ → E, x 0 = a ∧ IsForwardSolution F x ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ D) ∧
      ∀ x : ℝ → E, x 0 = a → IsForwardSolution F x →
        (∀ t : ℝ, 0 ≤ t → x t ∈ D) → Tendsto x atTop (𝓝 e)

/-- Local asymptotic stability of an invariant set relative to an admissible state space. Distance
to the set is `Metric.infDist`. Nearby admissible initial states have forward solutions staying in
the state space; all such solutions stay close to the set and converge to it. -/
def IsAsymptoticallyStableSetOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (D K : Set E) : Prop :=
  K.Nonempty ∧ K ⊆ D ∧ (∀ e ∈ K, F e = 0) ∧
    (∀ epsilon > 0, ∃ delta > 0, ∀ x : ℝ → E, IsForwardSolution F x → x 0 ∈ D →
      Metric.infDist (x 0) K < delta →
        ∀ t : ℝ, 0 ≤ t → Metric.infDist (x t) K < epsilon) ∧
    ∃ delta > 0, ∀ a ∈ D, Metric.infDist a K < delta →
      (∃ x : ℝ → E, x 0 = a ∧ IsForwardSolution F x ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ D) ∧
      ∀ x : ℝ → E, x 0 = a → IsForwardSolution F x →
        (∀ t : ℝ, 0 ≤ t → x t ∈ D) →
          Tendsto (fun t => Metric.infDist (x t) K) atTop (𝓝 0)

/-- **Normally hyperbolic equilibrium curve of the ribosome flow model with pool.** For a nonempty
chain and positive initiation and elongation rates, the interior equilibria are exactly the
continued-fraction curve parametrized by the last-site occupancy below the smallest positive root
of the cutoff polynomial. Along the curve, zero is a simple eigenvalue of the Jacobian, its
eigendirection is the curve tangent, and every other eigenvalue has negative real part.

The total number of free and bound ribosomes is conserved. Every positive total level meets the
curve once and transversally. The curve has a continuous stable normal bundle whose linearized
flow contracts exponentially while the tangent dynamics is neutral, so it is normally hyperbolic
and asymptotically stable. Its unique equilibrium on every positive total level is asymptotically
stable relative to that level.

Sources: Wolfgang Halter, Jan Maximilian Montenbruck and Frank Allgöwer, "Geometric stability
considerations of the ribosome flow model with pool", Proceedings of MTNS 2016,
http://hdl.handle.net/11299/181518; arXiv:1610.03986, Section 3, Theorems 1–2, Lemmata 1–2,
Proposition 1, and the appendix, https://doi.org/10.48550/arXiv.1610.03986. -/
theorem_wanted normallyHyperbolic_equilibriumCurve (n : ℕ) (hn : 0 < n)
    (lam lamc : ℝ) (hlam : 0 < lam) (hlamc : 0 < lamc) :
    ∃ sbar : ℝ, IsCutoff n sbar ∧
      let gamma := equilibriumCurve n lam lamc
      let F := field n hn lam lamc
      let K := {x : State n | ∃ s ∈ Ioo (0 : ℝ) sbar, x = gamma s}
      (∀ s ∈ Ioo (0 : ℝ) sbar, gamma s ∈ interiorStates n) ∧
      (∀ s ∈ Ioo (0 : ℝ) sbar,
        RibosomeFlowWanted.translationRate n hn (rates n lam lamc (gamma s)) (sites n (gamma s)) =
          lamc * s ∧
        RibosomeFlowWanted.translationRate n hn (rates n lam lamc (gamma s)) (sites n (gamma s)) <
          lamc * sbar) ∧
      (∀ x ∈ interiorStates n, F x = 0 ↔ ∃ s ∈ Ioo (0 : ℝ) sbar, x = gamma s) ∧
      (∀ s ∈ Ioo (0 : ℝ) sbar,
        let J := jacobian n F (gamma s)
        let v := curveVelocity n gamma s
        J.charpoly.rootMultiplicity 0 = 1 ∧
          (∀ z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), z ≠ 0 → z.re < 0) ∧
          v ≠ 0 ∧ J *ᵥ v = 0) ∧
      (∀ x : State n, ∑ i, F x i = 0) ∧
      (∀ x : ℝ → State n, IsForwardSolution F x →
        ∀ t : ℝ, 0 ≤ t → total n (x t) = total n (x 0)) ∧
      (∀ p : ℝ, 0 < p →
        (∃! s : ℝ, s ∈ Ioo (0 : ℝ) sbar ∧ total n (gamma s) = p) ∧
        ∀ s ∈ Ioo (0 : ℝ) sbar, total n (gamma s) = p →
          ∑ i, curveVelocity n gamma s i ≠ 0) ∧
      IsNormallyHyperbolicStableCurve n (Ioo (0 : ℝ) sbar)
        (fun s => jacobian n F (gamma s)) (curveVelocity n gamma) ∧
      IsAsymptoticallyStableSetOn F (physicalStates n) K ∧
      ∀ p : ℝ, 0 < p → ∀ s ∈ Ioo (0 : ℝ) sbar, total n (gamma s) = p →
        IsAsymptoticallyStableOn F (physicalStates n ∩ levelSet n p) (gamma s)

end WantedExt.Biology.RibosomeFlowPoolNormalHyperbolicityWanted
