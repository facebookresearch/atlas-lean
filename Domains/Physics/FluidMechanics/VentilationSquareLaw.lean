/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkParallel
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Square law for mine ventilation networks

For a finite family of branches with nonnegative actual-state resistance
coefficients, the signed quadratic law gives nonnegative branch dissipation
and adds the resistances in series at a common flow. For parallel branches
with a common drop and direction, the two-terminal pipe equations yield the
reciprocal square-root formula when the family is nonempty and all resistances
are positive. Ideal branches instead force zero drop and carry the entire
prescribed flow, uniquely if there is just one such branch. Two or more ideal
branches allow multiple splits at nonzero total flow. This is a local reduction,
not a general network solver or a regulatory criterion.

## References

- *Atkinson resistance*, Wikipedia, opening square-law equation and the
  definitions of the duct and standard air densities in “Système International”.
  <https://en.wikipedia.org/wiki/Atkinson_resistance>
  The coefficient absorbs the actual-to-reference density ratio. The signed
  extension and the series and parallel reductions follow from the stipulated model.
- `PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkParallel` for node continuity
  and the common drop in the parallel topology.
-/

namespace FluidDynamics.Hydraulics.PipeNetwork

open scoped BigOperators

private lemma square_law_scale (r x c : ℝ) (hc : 0 ≤ c) :
    r * (x * c) * |x * c| = r * c ^ 2 * (x * |x|) := by
  rw [abs_mul, abs_of_nonneg hc]
  ring

/-- **Square law for mine ventilation networks.** Let `R` assign a nonnegative
actual-state resistance to each branch in a finite family. For reference-density
Atkinson data, use `R = (ρactual / ρref) * Rref` on each branch with `ρref > 0`;
no further density factor multiplies the signed drop `R * q * |q|`.

The product of flow and signed drop is nonnegative on every branch. In series,
all branches carry the same signed flow `Q`, so the total drop follows the same
law with resistance `∑ e, R e` (zero for an empty series). In parallel, all arcs
are oriented between the same two terminals; the pipe equations impose signed
terminal inflows `-Q` and `Q` and a common drop `d`. The branch flows must either
all be nonnegative or all be nonpositive.

For a nonempty parallel family with strictly positive resistances, there is a
positive `Rₑ` with `1 / √Rₑ = ∑ e, 1 / √(R e)`. A same-direction split at drop `d`
and total `Q` exists exactly when `d = Rₑ * Q * |Q|`, including at `Q = 0`.
If any branch is ideal (`R e = 0`), the reciprocal formula is not used: a split
is admissible exactly when the drop is zero, every nonideal branch carries zero
flow, the flows sum to `Q`, and they have a common direction. Such a split exists
for every signed `Q`, is unique with one ideal branch, and is not unique with at
least two ideal branches and `Q ≠ 0`.

Source: *Atkinson resistance*, Wikipedia, opening square-law equation and
“Système International”, definitions of duct and standard air densities. The
signed law and local reductions use the stipulated finite-branch model. -/
public theorem ventilation_square_law {E : Type*} [Fintype E] [DecidableEq E]
    (R : E → ℝ) (hR : ∀ e, 0 ≤ R e) :
    let Parallel (d Q : ℝ) (q : E → ℝ) :=
      IsPipeFlowEquations (fun _ => false) (fun _ => true) R q
        (fun v => if v then Q else -Q) (fun v => if v then 0 else d) ∧
      ((∀ e, 0 ≤ q e) ∨ (∀ e, q e ≤ 0))
    (∀ e (q : ℝ), 0 ≤ q * (R e * q * |q|)) ∧
    (∀ Q : ℝ, (∑ e, R e * Q * |Q|) = (∑ e, R e) * Q * |Q|) ∧
    (Nonempty E → (∀ e, 0 < R e) →
      ∃ Rₑ > 0, 1 / Real.sqrt Rₑ = ∑ e, 1 / Real.sqrt (R e) ∧
        ∀ d Q, (∃ q, Parallel d Q q) ↔ d = Rₑ * Q * |Q|) ∧
    ((∃ e, R e = 0) → ∀ d Q q,
      Parallel d Q q ↔
        d = 0 ∧ (∀ e, R e ≠ 0 → q e = 0) ∧ Q = ∑ e, q e ∧
        ((∀ e, 0 ≤ q e) ∨ (∀ e, q e ≤ 0))) ∧
    ((∃ e, R e = 0) → ∀ Q, ∃ q, Parallel 0 Q q) ∧
    ((∃! e, R e = 0) → ∀ Q, ∃! q, Parallel 0 Q q) ∧
    ((∃ e f, R e = 0 ∧ R f = 0 ∧ e ≠ f) →
      ∀ Q ≠ 0, ∃ q q', q ≠ q' ∧ Parallel 0 Q q ∧ Parallel 0 Q q') := by
  intro Parallel
  have parallel_iff (d Q : ℝ) (q : E → ℝ) :
      Parallel d Q q ↔ (∀ e, d = R e * q e * |q e|) ∧ Q = ∑ e, q e ∧
        ((∀ e, 0 ≤ q e) ∨ (∀ e, q e ≤ 0)) := by
    simp only [Parallel, pipeFlowEquations_parallel_iff, and_assoc]
  have ideal_iff (a : E) (ha : R a = 0) (d Q : ℝ) (q : E → ℝ) :
      Parallel d Q q ↔ d = 0 ∧ (∀ e, R e ≠ 0 → q e = 0) ∧ Q = ∑ e, q e ∧
        ((∀ e, 0 ≤ q e) ∨ (∀ e, q e ≤ 0)) := by
    rw [parallel_iff]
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
  let single (a : E) (Q : ℝ) (e : E) := if e = a then Q else 0
  have single_parallel (a : E) (ha : R a = 0) (Q : ℝ) : Parallel 0 Q (single a Q) := by
    refine (ideal_iff a ha _ _ _).2 ⟨rfl, ?_, by simp [single], ?_⟩
    · intro e he
      have hne : e ≠ a := fun h => he (h ▸ ha)
      simp [single, hne]
    · rcases le_total 0 Q with hQ | hQ
      · exact Or.inl fun e => by
          dsimp only [single]
          split_ifs <;> first | exact hQ | exact le_rfl
      · exact Or.inr fun e => by
          dsimp only [single]
          split_ifs <;> first | exact hQ | exact le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e q
    rw [show q * (R e * q * |q|) = R e * q ^ 2 * |q| by ring]
    exact mul_nonneg (mul_nonneg (hR e) (sq_nonneg q)) (abs_nonneg q)
  · intro Q
    rw [Finset.sum_mul, Finset.sum_mul]
  · rintro ⟨a⟩ hpos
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
        obtain ⟨hdrop, hsum, hdir⟩ := (parallel_iff d Q q).1 hq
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
        refine ⟨fun e => x * w e, (parallel_iff _ _ _).2 ⟨?_, ?_, ?_⟩⟩
        · intro e
          rw [square_law_scale _ _ _ (hw e).le, hw_sq e, one_mul]
          exact hd
        · rw [← Finset.mul_sum]
          change Q = (Q * s⁻¹) * s
          rw [mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
        · exact (le_total 0 x).imp (fun hx e => mul_nonneg hx (hw e).le)
            (fun hx e => mul_nonpos_of_nonpos_of_nonneg hx (hw e).le)
  · rintro ⟨a, ha⟩
    exact ideal_iff a ha
  · rintro ⟨a, ha⟩ Q
    exact ⟨single a Q, single_parallel a ha Q⟩
  · rintro ⟨a, ha, huniq⟩ Q
    refine ⟨single a Q, single_parallel a ha Q, fun q hq => ?_⟩
    obtain ⟨_, hzero, hsum, _⟩ := (ideal_iff a ha _ _ _).1 hq
    have hoff (e : E) (he : e ≠ a) : q e = 0 := hzero e (fun h => he (huniq e h))
    have hQa : Q = q a := hsum.trans (Finset.sum_eq_single a
      (fun e _ he => hoff e he) (fun h => (h (Finset.mem_univ a)).elim))
    funext e
    by_cases he : e = a
    · subst e
      simpa [single] using hQa.symm
    · simp [single, he, hoff e he]
  · rintro ⟨a, b, ha, hb, hab⟩ Q hQ
    refine ⟨single a Q, single b Q, ?_, single_parallel a ha Q, single_parallel b hb Q⟩
    intro heq
    exact hQ (by simpa [single, hab] using congrFun heq a)

end FluidDynamics.Hydraulics.PipeNetwork
