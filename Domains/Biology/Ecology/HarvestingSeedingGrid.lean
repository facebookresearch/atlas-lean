/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HarvestingSeedingControl
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.NormNum

/-! # The grid actions, diffusion row, and accumulated discount clock

The printed diffusion quotient is only defined where its denominator is positive.
At zero stock the assumptions make its numerators and denominator zero. We give
an explicit zero-row convention without asserting the printed quotient covers it.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, §2.1 and Appendix B.
-/

@[expose] public section

open Set Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Domains.Biology.Ecology.SingularHarvesting

/-- Mesh coordinates between zero and `N`, inclusive, before multiplication by `h`.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, §2.1 before Eq. (2.17). -/
abbrev GridPoint (d N : ℕ) := Species d → Fin (N + 1)

/-- The physical stock vector with upper bound `N*h` for a positive mesh `h`.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, §2.1 before Eq. (2.17). -/
noncomputable def gridStock {d N : ℕ} (h : ℝ) (q : GridPoint d N) : Stock d :=
  fun i => h * (q i).val

/-- One discrete intervention affects one species, or the process diffuses.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.17). -/
inductive GridAction (d : ℕ) where
  | diffuse
  | harvest (i : Species d)
  | seed (i : Species d)
  deriving DecidableEq

/-- If a coordinate is at the upper boundary, harvest the least such coordinate;
otherwise a harvest requires enough stock and any seed must remain on the grid.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.18) and admissibility (d).
-/
def GridAllowed {d N : ℕ} (q : GridPoint d N) (a : GridAction d) : Prop :=
  if (∃ i, (q i).val = N) then
    ∃ i, a = .harvest i ∧ (q i).val = N ∧ ∀ j, (q j).val = N → i ≤ j
  else match a with
    | .diffuse => True
    | .harvest i => 0 < (q i).val
    | .seed i => (q i).val < N

/-- The off-diagonal absolute row sum cannot exceed its diagonal entry.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Assumption B.1. -/
def DiagonallyDominant {d : ℕ} (m : Model d) : Prop :=
  ∀ x ∈ orthant d, ∀ i, (∑ j ∈ Finset.univ.erase i, |covariance m x i j|) ≤ covariance m x i i

/-- The common denominator of the printed diffusion probabilities. The off-diagonal
sum is over ordered distinct pairs and carries the factor `1/2`.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Appendix B.1 before Eq. (B.2). -/
noncomputable def rowDenom {d : ℕ} (m : Model d) (h : ℝ) (x : Stock d) : ℝ :=
  (∑ i, covariance m x i i) - (1 / 2 : ℝ) *
    (∑ i, ∑ j ∈ Finset.univ.erase i, |covariance m x i j|) + h * ∑ i, |m.drift x i|

/-- The printed origin row is `0/0`, independently of diagonal dominance.

Derived here by substituting the coefficients at the absorbing origin.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.1) and Appendix B.1.
-/
theorem rowDenom_origin {d : ℕ} (m : Model d) (h : ℝ) : rowDenom m h 0 = 0 := by
  simp [rowDenom, covariance, m.noise_zero, m.drift_zero]

/-- Axial mass toward coordinate increase or decrease, with drift split by sign.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (B.2), first two rows. -/
noncomputable def axialMass {d : ℕ} (m : Model d) (h : ℝ) (x : Stock d) (i : Species d)
    (up : Bool) : ℝ :=
  (covariance m x i i - ∑ j ∈ Finset.univ.erase i, |covariance m x i j|) / 2 +
    h * max (if up then m.drift x i else -m.drift x i) 0

/-- Diagonal mass uses positive covariance for equal signs and negative covariance
for opposite signs; opposite directions within either pair have equal mass.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (B.2), last two rows. -/
noncomputable def diagonalMass {d : ℕ} (m : Model d) (x : Stock d) (i j : Species d)
    (sameSigns : Bool) : ℝ :=
  max (if sameSigns then covariance m x i j else -covariance m x i j) 0 / 2

/-- Diagonal dominance ensures all *numerators* are nonnegative for a nonnegative mesh.
It does not ensure a positive denominator.

Derived here from the two signed step formulas.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Assumption B.1 and Eq. (B.2). -/
theorem masses_nonneg {d : ℕ} (m : Model d) (h : ℝ) (x : Stock d) (hx : x ∈ orthant d)
    (hh : 0 ≤ h) (hd : DiagonallyDominant m) (i j : Species d) (up same : Bool) :
    0 ≤ axialMass m h x i up ∧ 0 ≤ diagonalMass m x i j same := by
  exact ⟨add_nonneg (div_nonneg (sub_nonneg.mpr (hd x hx i)) (by norm_num))
    (mul_nonneg hh (le_max_right _ _)), div_nonneg (le_max_right _ _) (by norm_num)⟩

/-- The sum of the masses of directions whose destination is `y`. The mixed
steps are indexed by `i<j` so `(i,j)` and `(j,i)` are not counted twice.

Derived here as an unnormalized row of Eq. (B.2).

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (B.2). -/
noncomputable def diffusionMass {d : ℕ} (m : Model d) (h : ℝ) (x y : Stock d) : ℝ := by
  classical
  let e := fun i : Species d => h • (Pi.single i 1 : Stock d)
  let atDest := fun z w => if y = z then w else (0 : ℝ)
  exact (∑ i, (atDest (x + e i) (axialMass m h x i true) +
      atDest (x - e i) (axialMass m h x i false))) +
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      (atDest (x + e i + e j) (diagonalMass m x i j true) +
      atDest (x - e i - e j) (diagonalMass m x i j true) +
      atDest (x + e i - e j) (diagonalMass m x i j false) +
      atDest (x - e i + e j) (diagonalMass m x i j false))

/-- Physical one-step transition probabilities. An all-zero diffusion row is
completed by a self-loop. At nonzero denominator the formula is the printed row.
A controllable chain on the grid must implement these probabilities and stay in it.

Derived here: the zero-row completion is not supplied by Eq. (B.2).

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (B.2)–(B.3). -/
noncomputable def stepProbability {d : ℕ} (m : Model d) (h : ℝ) (x y : Stock d)
    (a : GridAction d) : ℝ := by
  classical
  exact match a with
  | .diffuse => if rowDenom m h x = 0 then (if y = x then 1 else 0)
      else diffusionMass m h x y / rowDenom m h x
  | .harvest i => if y = x - h • Pi.single i 1 then 1 else 0
  | .seed i => if y = x + h • Pi.single i 1 then 1 else 0

/-- Interpolation time: control steps are instantaneous; diffusion uses `h²/Q_h`.
A zero row uses a positive-time self-loop of duration `h²` for `h>0`.

Derived here for the zero row only; it then has zero conditional drift and variance.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Appendix B.2.
-/
noncomputable def stepTime {d : ℕ} (m : Model d) (h : ℝ) (x : Stock d) (a : GridAction d) : ℝ :=
  match a with
  | .diffuse => if rowDenom m h x = 0 then h ^ 2 else h ^ 2 / rowDenom m h x
  | .harvest _ | .seed _ => 0

/-- One step's cash gain, at the pre-step grid state.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.20). -/
noncomputable def stepCash {d : ℕ} (m : Model d) (h : ℝ) (x : Stock d) (a : GridAction d) : ℝ :=
  match a with
  | .diffuse => 0
  | .harvest i => h * m.harvestPrice x i
  | .seed i => -h * m.seedCost x i

/-- The physical time before action `n`, summing all preceding interpolation intervals.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.19). -/
noncomputable def gridClock {d : ℕ} (m : Model d) (h : ℝ) (X : ℕ → Stock d)
    (a : ℕ → GridAction d) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, stepTime m h (X j) (a j)

/-- The finite action type carries its discrete measurable structure.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, §2.1, admissibility (a)–(b). -/
instance (d : ℕ) : MeasurableSpace (GridAction d) := ⊤

/-- History just before choosing step `n`: stocks through `n`, actions strictly before `n`.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, §2.1, admissibility (a). -/
abbrev gridPast {d N : ℕ} {Ω : Type*} (X : ℕ → Ω → GridPoint d N)
    (a : ℕ → Ω → GridAction d) (n : ℕ) : MeasurableSpace Ω :=
  (⨆ j : Iic n, MeasurableSpace.comap (X j.val) inferInstance) ⊔
    ⨆ j : Iio n, MeasurableSpace.comap (a j.val) inferInstance

/-- A controlled grid trajectory has adapted choices and conditional transition
probabilities from the specified stencil. Its stock and action histories are
measurable and the state type itself enforces the box restriction.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, §2.1, admissibility (a)–(d). -/
def IsGridRun {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (m : Model d) (h : ℝ)
    (P : Measure Ω) (q : GridPoint d N) (X : ℕ → Ω → GridPoint d N)
    (a : ℕ → Ω → GridAction d) : Prop :=
  (∀ n, Measurable (X n) ∧ Measurable (a n) ∧ Measurable[gridPast X a n] (a n)) ∧
    (∀ᵐ ω ∂P, X 0 ω = q ∧ ∀ n, GridAllowed (X n ω) (a n ω)) ∧
    ∀ n (r : GridPoint d N),
      P[(fun ω => Set.indicator {r} (fun _ => (1 : ℝ)) (X (n + 1) ω)) |
        gridPast X a n ⊔ MeasurableSpace.comap (a n) inferInstance] =ᵐ[P]
        fun ω => stepProbability m h (gridStock h (X n ω)) (gridStock h r) (a n ω)

/-- Expected nonnegative cash inflow or outflow in the discounted grid objective.
The sum starts at step zero to include its time-zero action. Equation (2.20)
prints the first index as one, unlike the zero-based process in (2.19) and (B.4).

Derived here with separate gross parts to avoid taking an undefined `∞−∞`.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (2.19)–(2.20) and (B.4). -/
noncomputable def gridGross {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (m : Model d) (h : ℝ) (P : Measure Ω) (X : ℕ → Ω → GridPoint d N)
    (a : ℕ → Ω → GridAction d) (income : Bool) : ℝ≥0∞ :=
  ∫⁻ ω, (∑' n : ℕ, ENNReal.ofReal
    (Real.exp (-m.discount * gridClock m h (fun j => gridStock h (X j ω)) (fun j => a j ω) n) *
      (if income then stepCash m h (gridStock h (X n ω)) (a n ω)
        else -stepCash m h (gridStock h (X n ω)) (a n ω)))) ∂P

/-- The grid value is the supremum of discounted cash gains over actual
admissible steering policies implementing the per-action transition rows.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.21). -/
noncomputable def gridValue {d N : ℕ} (m : Model d) (h : ℝ) (q : GridPoint d N) : EReal :=
  sSup {v | ∃ (Ω : Type) (ms : MeasurableSpace Ω) (P : @Measure Ω ms)
      (X : ℕ → Ω → GridPoint d N) (a : ℕ → Ω → GridAction d),
    IsProbabilityMeasure P ∧ IsGridRun m h P q X a ∧
    let R := gridGross m h P X a true
    let C := gridGross m h P X a false
    (R < ∞ ∨ C < ∞) ∧ v = (R : EReal) - (C : EReal)}

/-- For a positive cap `U`, the fixed-cap convergence target along positive meshes
and initial mesh states converging to a stock in the box. For `U ≤ 0` this
predicate is not intended to describe a grid approximation. This is a target,
not a claim that the printed scheme establishes it for unrestricted mixed jumps.

Derived here using the mesh sequence `hₙ = U/(n+1)` to pin the upper boundary.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Theorem 2.14.
-/
def GridConvergence {d : ℕ} (m : Model d) (U : ℝ) (cappedValue : Stock d → EReal) : Prop :=
  ∀ x ∈ Icc 0 (fun _ => U), ∀ q : (n : ℕ) → GridPoint d (n + 1),
    let h := fun n : ℕ => U / ((n : ℝ) + 1)
    Filter.Tendsto (fun n => gridStock (h n) (q n)) Filter.atTop (𝓝 x) →
      Filter.Tendsto (fun n => gridValue m (h n) (q n)) Filter.atTop (𝓝 (cappedValue x))

end Domains.Biology.Ecology.SingularHarvesting
