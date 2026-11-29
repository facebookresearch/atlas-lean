/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.Hydraulics.PipeNetwork
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
import Mathlib.Tactic.Ring

/-!
# Two-terminal parallel pipe-flow equations

## i. Overview

Orient a finite family of pipes from `false` to `true`. The terminal net
inflows are `-Q` and `Q`, and the node potentials are `d` and `0`, respectively.
The signed pipe equations reduce to a common branch drop and a signed flow
sum. Requiring all flows to have a common sign permits a two-terminal
reduction: for a nonempty family with positive resistances, the equivalent
resistance follows the reciprocal square-root law. If a branch has zero
resistance, the common drop vanishes and only zero-resistance branches can
carry flow. One such branch gives a unique split; two distinct such branches
give distinct splits whenever the total flow is nonzero.

## ii. Key results

- `FluidDynamics.Hydraulics.PipeNetwork.pipeFlowEquations_parallel_iff`:
  the drop and continuity equations for parallel pipes without sign restrictions.
- `FluidDynamics.Hydraulics.PipeNetwork.IsSameDirectionParallelFlow` and
  `FluidDynamics.Hydraulics.PipeNetwork.sameDirectionParallelFlow_iff`:
  the same-direction refinement and its scalar equations.
- `FluidDynamics.Hydraulics.PipeNetwork.parallel_equivalent_resistance`:
  the exact terminal law for positive resistances on a nonempty family.
- `FluidDynamics.Hydraulics.PipeNetwork.parallel_with_ideal_branch_iff`,
  `FluidDynamics.Hydraulics.PipeNetwork.parallel_ideal_split_exists`,
  `FluidDynamics.Hydraulics.PipeNetwork.parallel_ideal_split_unique`, and
  `FluidDynamics.Hydraulics.PipeNetwork.parallel_ideal_split_nonunique`:
  characterization, existence, uniqueness with one, and nonuniqueness with
  two ideal branches and nonzero total flow.

## iii. Table of contents

- A. Parallel pipe equations and same-direction flows
- B. Positive equivalent resistance
- C. Ideal branches

## iv. References

- `PhyslibExt.FluidDynamics.Hydraulics.PipeNetwork` for the signed square-law
  pipe equations.
- `MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian` for the transpose
  incidence-matrix action on a node potential.
-/

namespace FluidDynamics.Hydraulics.PipeNetwork

open Matrix MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian

/-! ## A. Parallel pipe equations and same-direction flows -/

/-- **Pipe-flow equations for parallel pipes.** For a finite family of arcs all
oriented from `false` to `true`, prescribe net inflows `-Q` and `Q` and node
potentials `d` and `0`, respectively. The pipe-flow equations hold exactly when
each signed square-law drop equals `d` and the signed flows sum to `Q`. This
also applies to an empty family (then `Q = 0` and there is no drop constraint).
No sign assumption is made on the resistances or flows. -/
public theorem pipeFlowEquations_parallel_iff {E : Type*} [Fintype E] [DecidableEq E]
    (R q : E → ℝ) (d Q : ℝ) :
    IsPipeFlowEquations (fun _ => false) (fun _ => true) R q
        (fun v => if v then Q else -Q) (fun v => if v then 0 else d) ↔
      (∀ e, d = R e * q e * |q e|) ∧ Q = ∑ e, q e := by
  constructor
  · intro h
    have hsum := congrFun h.1 true
    rw [incidence_mulVec] at hsum
    exact ⟨fun e => by simpa using pipeFlowEquations_head_drop h e, by simpa using hsum.symm⟩
  · rintro ⟨hdrop, hsum⟩
    unfold IsPipeFlowEquations
    constructor
    · funext v
      cases v <;> rw [incidence_mulVec] <;> simp [hsum]
    · funext e
      simpa [Pi.neg_apply, incidenceMatrix_transpose_mulVec_apply] using hdrop e

/-- **Same-direction parallel pipe flow.** For a finite family oriented from
`false` to `true`, the signed flows `q` satisfy the pipe-flow equations with
resistances `R`, net inflows `-Q` and `Q`, and node potentials `d` and `0`.
All branch flows are nonnegative or all are nonpositive; zero is allowed in
both cases. The predicate itself imposes no sign restriction on `R`. -/
@[expose] public def IsSameDirectionParallelFlow {E : Type*} [Fintype E] [DecidableEq E]
    (R : E → ℝ) (d Q : ℝ) (q : E → ℝ) : Prop :=
  IsPipeFlowEquations (fun _ => false) (fun _ => true) R q
      (fun v => if v then Q else -Q) (fun v => if v then 0 else d) ∧
    ((∀ e, 0 ≤ q e) ∨ (∀ e, q e ≤ 0))

/-- **Scalar equations for a same-direction split.** A same-direction parallel
flow on a finite family is exactly a split with common signed drop `d`, signed
flow sum `Q`, and all branches nonnegative or all nonpositive. No resistance
sign assumption is needed. -/
public theorem sameDirectionParallelFlow_iff {E : Type*} [Fintype E] [DecidableEq E]
    (R : E → ℝ) (d Q : ℝ) (q : E → ℝ) :
    IsSameDirectionParallelFlow R d Q q ↔
      (∀ e, d = R e * q e * |q e|) ∧ Q = ∑ e, q e ∧
        ((∀ e, 0 ≤ q e) ∨ (∀ e, q e ≤ 0)) := by
  simp only [IsSameDirectionParallelFlow, pipeFlowEquations_parallel_iff, and_assoc]

/-! ## B. Positive equivalent resistance -/

private lemma square_law_scale (r x c : ℝ) (hc : 0 ≤ c) :
    r * (x * c) * |x * c| = r * c ^ 2 * (x * |x|) := by
  rw [abs_mul, abs_of_nonneg hc]
  ring

/-- **Positive parallel equivalent resistance.** If a finite family is nonempty
and every branch resistance is positive, there is a positive `Rₑ` with
`1 / √Rₑ = ∑ e, 1 / √(R e)`. At any signed total flow `Q` and drop `d`, a
same-direction split exists exactly when `d = Rₑ * Q * |Q|`, including `Q = 0`. -/
public theorem parallel_equivalent_resistance {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] {R : E → ℝ} (hpos : ∀ e, 0 < R e) :
    ∃ Rₑ > 0, 1 / Real.sqrt Rₑ = ∑ e, 1 / Real.sqrt (R e) ∧
      ∀ d Q, (∃ q, IsSameDirectionParallelFlow R d Q q) ↔ d = Rₑ * Q * |Q| := by
  obtain ⟨a⟩ := ‹Nonempty E›
  let w (e : E) := (Real.sqrt (R e))⁻¹
  let s := ∑ e, w e
  have hw (e : E) : 0 < w e := inv_pos.mpr (Real.sqrt_pos.2 (hpos e))
  have hw_sq (e : E) : R e * w e ^ 2 = 1 := by
    dsimp only [w]
    rw [inv_pow, Real.sq_sqrt (hpos e).le, mul_inv_cancel₀ (hpos e).ne']
  have hs : 0 < s := Finset.sum_pos (fun e _ => hw e) ⟨a, Finset.mem_univ a⟩
  have hscale (Q : ℝ) : (s⁻¹) ^ 2 * Q * |Q| = (Q * s⁻¹) * |Q * s⁻¹| := by
    rw [abs_mul, abs_of_nonneg (inv_pos.mpr hs).le]
    ring
  refine ⟨(s⁻¹) ^ 2, pow_pos (inv_pos.mpr hs) _, ?_, ?_⟩
  · rw [Real.sqrt_sq (inv_pos.mpr hs).le, one_div, inv_inv]
    simp only [s, w, one_div]
  · intro d Q
    rw [hscale]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨hdrop, hsum, hdir⟩ := (sameDirectionParallelFlow_iff R d Q q).1 hq
      have hmag (e : E) : |q e| = Real.sqrt |d| * w e := by
        have hsq : |d| = R e * |q e| ^ 2 := by
          rw [hdrop e, abs_mul, abs_mul, abs_of_nonneg (hpos e).le, abs_abs, pow_two,
            mul_assoc]
        rw [hsq, Real.sqrt_mul (hpos e).le, Real.sqrt_sq (abs_nonneg _)]
        dsimp only [w]
        rw [mul_comm (Real.sqrt (R e)), mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.2 (hpos e)).ne', mul_one]
      obtain ⟨x, hx⟩ : ∃ x : ℝ, ∀ e, q e = x * w e := by
        rcases hdir with hdir | hdir
        · exact ⟨Real.sqrt |d|, fun e => by simpa [abs_of_nonneg (hdir e)] using hmag e⟩
        · refine ⟨-Real.sqrt |d|, fun e => ?_⟩
          simpa [abs_of_nonpos (hdir e), neg_mul] using congrArg Neg.neg (hmag e)
      have hQ : Q = x * s := by
        rw [hsum]
        dsimp only [s]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun e _ => hx e)
      have hxQ : x = Q * s⁻¹ := by
        rw [hQ, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
      rw [← hxQ, hdrop a, hx a, square_law_scale _ _ _ (hw a).le, hw_sq a, one_mul]
    · intro hd
      let x := Q * s⁻¹
      refine ⟨fun e => x * w e, (sameDirectionParallelFlow_iff R d Q _).2 ⟨?_, ?_, ?_⟩⟩
      · intro e
        rw [square_law_scale _ _ _ (hw e).le, hw_sq e, one_mul]
        exact hd
      · rw [← Finset.mul_sum]
        change Q = (Q * s⁻¹) * s
        rw [mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
      · exact (le_total 0 x).imp (fun hx e => mul_nonneg hx (hw e).le)
          (fun hx e => mul_nonpos_of_nonpos_of_nonneg hx (hw e).le)

/-! ## C. Ideal branches -/

/-- **Parallel flow with an ideal branch.** If at least one resistance is zero,
a same-direction split exists for the given branch flows exactly when the
common drop is zero, every nonzero-resistance branch is idle, and the flows
sum to `Q` with all flows nonnegative or all nonpositive. No sign assumption
is needed on the other resistances. -/
public theorem parallel_with_ideal_branch_iff {E : Type*} [Fintype E] [DecidableEq E]
    {R : E → ℝ} (hzero : ∃ e, R e = 0) (d Q : ℝ) (q : E → ℝ) :
    IsSameDirectionParallelFlow R d Q q ↔
      d = 0 ∧ (∀ e, R e ≠ 0 → q e = 0) ∧ Q = ∑ e, q e ∧
        ((∀ e, 0 ≤ q e) ∨ (∀ e, q e ≤ 0)) := by
  obtain ⟨a, ha⟩ := hzero
  rw [sameDirectionParallelFlow_iff]
  constructor
  · rintro ⟨hdrop, hsum, hdir⟩
    have hd : d = 0 := by simpa [ha] using hdrop a
    refine ⟨hd, fun e he => ?_, hsum, hdir⟩
    have hz : R e * q e * |q e| = 0 := (hdrop e).symm.trans hd
    simpa [mul_eq_zero, he] using hz
  · rintro ⟨rfl, hq, hsum, hdir⟩
    refine ⟨fun e => ?_, hsum, hdir⟩
    by_cases he : R e = 0
    · simp [he]
    · simp [hq e he]

private def singleFlow {E : Type*} [DecidableEq E] (a : E) (Q : ℝ) (e : E) : ℝ :=
  if e = a then Q else 0

private theorem singleFlow_parallel {E : Type*} [Fintype E] [DecidableEq E] {R : E → ℝ}
    {a : E} (ha : R a = 0) (Q : ℝ) : IsSameDirectionParallelFlow R 0 Q (singleFlow a Q) := by
  refine (parallel_with_ideal_branch_iff ⟨a, ha⟩ _ _ _).2 ⟨rfl, ?_, by simp [singleFlow], ?_⟩
  · intro e he
    have hne : e ≠ a := fun h => he (h ▸ ha)
    simp [singleFlow, hne]
  · rcases le_total 0 Q with hQ | hQ
    · exact Or.inl fun e => by
        dsimp only [singleFlow]
        split_ifs <;> first | exact hQ | exact le_rfl
    · exact Or.inr fun e => by
        dsimp only [singleFlow]
        split_ifs <;> first | exact hQ | exact le_rfl

/-- **Existence of an ideal-branch split.** If a finite parallel family has a
zero-resistance branch, any signed total `Q` has a same-direction split at
zero drop. No sign assumption is made on the other resistances. -/
public theorem parallel_ideal_split_exists {E : Type*} [Fintype E] [DecidableEq E]
    {R : E → ℝ} (hzero : ∃ e, R e = 0) (Q : ℝ) : ∃ q, IsSameDirectionParallelFlow R 0 Q q := by
  obtain ⟨a, ha⟩ := hzero
  exact ⟨singleFlow a Q, singleFlow_parallel ha Q⟩

/-- **Unique split with one ideal branch.** If exactly one branch in a finite
parallel family has zero resistance, for each signed total `Q` there is a
unique same-direction split at zero drop, with no sign assumption on the
nonzero resistances. -/
public theorem parallel_ideal_split_unique {E : Type*} [Fintype E] [DecidableEq E]
    {R : E → ℝ} (hzero : ∃! e, R e = 0) (Q : ℝ) : ∃! q, IsSameDirectionParallelFlow R 0 Q q := by
  obtain ⟨a, ha, huniq⟩ := hzero
  refine ⟨singleFlow a Q, singleFlow_parallel ha Q, fun q hq => ?_⟩
  obtain ⟨_, hzero, hsum, _⟩ := (parallel_with_ideal_branch_iff ⟨a, ha⟩ _ _ _).1 hq
  have hoff (e : E) (he : e ≠ a) : q e = 0 := hzero e (fun h => he (huniq e h))
  have hQa : Q = q a := hsum.trans (Finset.sum_eq_single a
    (fun e _ he => hoff e he) (fun h => (h (Finset.mem_univ a)).elim))
  funext e
  by_cases he : e = a
  · subst e
    simpa [singleFlow] using hQa.symm
  · simp [singleFlow, he, hoff e he]

/-- **Nonunique split with two ideal branches.** If two distinct branches in a
finite parallel family have zero resistance, any nonzero signed total `Q`
admits two distinct same-direction splits at zero drop. No sign assumption
is made on the other resistances. -/
public theorem parallel_ideal_split_nonunique {E : Type*} [Fintype E] [DecidableEq E]
    {R : E → ℝ} (hzero : ∃ e f, R e = 0 ∧ R f = 0 ∧ e ≠ f)
    {Q : ℝ} (hQ : Q ≠ 0) :
    ∃ q q', q ≠ q' ∧
      IsSameDirectionParallelFlow R 0 Q q ∧ IsSameDirectionParallelFlow R 0 Q q' := by
  obtain ⟨a, b, ha, hb, hab⟩ := hzero
  refine ⟨singleFlow a Q, singleFlow b Q, ?_, singleFlow_parallel ha Q, singleFlow_parallel hb Q⟩
  intro heq
  exact hQ (by simpa [singleFlow, hab] using congrFun heq a)

end FluidDynamics.Hydraulics.PipeNetwork
