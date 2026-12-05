/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DirectedConfiguration.Matching
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Meeting, coalescence and consensus on a fixed stub matching

The finite-state generators below use the graphical construction: each vertex rings at rate
one and chooses an out-stub uniformly. Two walkers at distinct vertices have independent
clocks and choices until they meet. Moving both on the same arrow thereafter makes the
diagonal absorbing without changing their first meeting time. Coalescence and consensus
are likewise first entrances into closed sets. Their CDFs are thus entries of the ordinary
finite-state transition semigroup, without a path-space convention for an infinite hit.

Source: Avena, Capannoli, Hazra and Quattropani, arXiv:2308.01832v2, §§2.1–2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace DirectedConfiguration

variable {n : ℕ}

/-- Move a walker along the ringing arrow only if it is at its tail. -/
def move (x y z : Fin n) : Fin n := if z = x then y else z

/-- Given the ringing arrow `x → y`, only coordinate `x` copies the old value at `y`. -/
def copyAlong (s : Fin n → Bool) (x y : Fin n) : Fin n → Bool := Function.update s x (s y)

namespace Degrees

variable (d : Degrees n) (w : d.Matching)

/-- The jump probability of a particular destination, not the reciprocal of the number of
*distinct* destinations. -/
noncomputable def jump (x y : Fin n) : ℝ := d.adjacency w x y / (d.outDeg x : ℝ)

theorem sum_jump (x : Fin n) : ∑ y, d.jump w x y = 1 := by
  simp only [jump, ← Finset.sum_div, ← Nat.cast_sum, sum_adjacency_out]
  exact div_self (Nat.cast_ne_zero.mpr (d.out_pos x).ne')

/-- A probability vector is invariant when one walk step preserves its mass at each vertex. -/
def Invariant (p : PMF (Fin n)) : Prop :=
  ∀ y, ∑ x, (p x).toReal * d.jump w x y = (p y).toReal

open scoped Classical in
/-- The unique stationary PMF of the realized graph when unique; uniform otherwise. This is
the convention of §3 and does not condition the matching law on ergodicity. -/
noncomputable def initialWalk [NeZero n] : PMF (Fin n) :=
  if h : ∃! p, d.Invariant w p then h.exists.choose else PMF.uniformFintype _

open scoped Classical in
/-- Any unique invariant probability vector is the starting law on that realization. -/
theorem initialWalk_eq [NeZero n] {p : PMF (Fin n)} (hp : d.Invariant w p)
    (hu : ∀ q, d.Invariant w q → q = p) : d.initialWalk w = p := by
  have h : ∃! q, d.Invariant w q := ⟨p, hp, hu⟩
  rw [initialWalk, dite_eq_left h]
  exact hu _ h.exists.choose_spec

/-- The generator on configurations updated by an arrow. An arrow has intensity `A(x,y)/d⁺(x)`;
when the update fixes `s`, its two contributions cancel, including for self-loops. -/
noncomputable def arrowGenerator {S : Type*} [DecidableEq S]
    (update : S → Fin n → Fin n → S) : Matrix S S ℝ := fun s t =>
  ∑ x, ∑ y, d.jump w x y *
    ((if update s x y = t then 1 else 0) - (if s = t then 1 else 0))

/-- Updating with directed arrows is a conservative finite-state rate matrix. -/
theorem isRateMatrix_arrowGenerator {S : Type*} [Fintype S] [DecidableEq S]
    (update : S → Fin n → Fin n → S) : IsRateMatrix (d.arrowGenerator w update) where
  nonneg_of_ne := by
    intro s t h
    apply Finset.sum_nonneg; intro x _
    apply Finset.sum_nonneg; intro y _
    simp only [h, ↓reduceIte, sub_zero]
    exact mul_nonneg (by unfold jump; positivity) (by split <;> norm_num)
  sum_row := by
    intro s
    unfold arrowGenerator
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro y _
    simp [← Finset.mul_sum, Finset.sum_sub_distrib]

end Degrees

/-- CDF specification for a first entrance into a closed set with indicator `hit`. At
nonnegative time `t` this is the probability of being in that set at `t * scale`, where the
scale is positive. A probability law on `ℝ` does not exist if there is positive mass at infinity. -/
def IsScaledAbsorptionLaw {S : Type*} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ)
    (start : S → ℝ) (hit : S → Bool) (scale : Set.Ioi (0 : ℝ))
    (law : ProbabilityMeasure ℝ) : Prop :=
  ∀ t : ℝ, cdf (law : Measure ℝ) t = if t < 0 then 0 else
    ∑ s, start s * ∑ z, if hit z then ctmcTransition Q (t * scale) s z else 0

/-- The atom at time zero is exactly the initial mass of the absorbing set. In particular,
two independent stationary starts need not be distinct. -/
theorem IsScaledAbsorptionLaw.at_zero {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} {start : S → ℝ} {hit : S → Bool} {scale : Set.Ioi (0 : ℝ)}
    {μ : ProbabilityMeasure ℝ} (h : IsScaledAbsorptionLaw Q start hit scale μ) :
    cdf (μ : Measure ℝ) 0 = ∑ s, if hit s then start s else 0 := by
  rw [h 0]; simp only [lt_irrefl, ↓reduceIte, zero_mul, ctmcTransition_zero]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.sum_eq_single s]
  · cases hit s <;> simp [*]
  · intro z _ hzs; simp [Ne.symm hzs]
  · simp

/-- At most one real law has the specified finite-time absorption probabilities. -/
theorem IsScaledAbsorptionLaw.unique {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} {start : S → ℝ} {hit : S → Bool} {scale : Set.Ioi (0 : ℝ)}
    {μ ν : ProbabilityMeasure ℝ} (hμ : IsScaledAbsorptionLaw Q start hit scale μ)
    (hν : IsScaledAbsorptionLaw Q start hit scale ν) : μ = ν := by
  apply Subtype.ext
  change (μ : Measure ℝ) = (ν : Measure ℝ)
  apply Measure.eq_of_cdf
  ext t
  exact (hμ t).trans (hν t).symm

namespace Degrees

variable (d : Degrees n) (w : d.Matching)

/-- The meeting time divided by `a`: stop a pair on the diagonal. Before the first
collision, the shared-arrow construction moves the two distinct sites independently. -/
noncomputable def MeetingLaw [NeZero n] (a : Set.Ioi (0 : ℝ)) : ProbabilityMeasure ℝ → Prop :=
  IsScaledAbsorptionLaw
    (d.arrowGenerator w fun (s : Fin n × Fin n) x y => (move x y s.1, move x y s.2))
    (fun s => (d.initialWalk w s.1).toReal * (d.initialWalk w s.2).toReal)
    (fun s => decide (s.1 = s.2)) a

/-- The coalescence time divided by `a`: one walker per vertex initially; all walkers at
an arrow's tail move together. The absorbing set consists of the constant position maps. -/
noncomputable def CoalescenceLaw (a : Set.Ioi (0 : ℝ)) : ProbabilityMeasure ℝ → Prop :=
  IsScaledAbsorptionLaw
    (d.arrowGenerator w fun (s : Fin n → Fin n) x y i => move x y (s i))
    (fun s => if s = id then 1 else 0) (fun s => decide (∀ i j, s i = s j)) a

/-- The consensus time divided by `a`: initial bits have the Bernoulli product law, and
an arrow copies the target bit to its tail. The absorbing set is the monochromatic states. -/
noncomputable def ConsensusLaw (u : unitInterval) (a : Set.Ioi (0 : ℝ)) :
    ProbabilityMeasure ℝ → Prop :=
  IsScaledAbsorptionLaw (d.arrowGenerator w copyAlong)
    (fun s => ∏ i, if s i then (u : ℝ) else 1 - (u : ℝ))
    (fun s => decide (∀ i j, s i = s j)) a

end Degrees
end DirectedConfiguration
