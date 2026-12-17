/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.GaugeCovarianceSchrodinger
import all MathlibExt.Physics.ProbabilityCurrentContinuity

/-!
# A space- and time-dependent gauge in one dimension

With unit charge, mass and reduced Planck constant, the gauge `χ(t,x) = t x` changes constant
potentials `(V, 0)` to `(V - x, t)`. The unit wave becomes `exp(i t x)`. It solves the new
equation precisely when `V = 0`, and its current is still zero even though its phase varies.
-/

namespace DomainsTest.Physics.GaugeCovarianceSchrodinger

open WantedExt.Physics WantedExt.Physics.ProbabilityCurrentContinuity

private abbrev Point := ℝ × (Fin 1 → ℝ)

private def gauge (p : Point) : ℝ := p.1 * p.2 0

private lemma time_gauge (p : Point) : HasDerivAt (fun t => gauge (t, p.2)) (p.2 0) p.1 := by
  simpa [gauge] using (hasDerivAt_id' p.1).mul_const (p.2 0)

private lemma space_gauge (p : Point) (j : Fin 1) :
    HasLineDerivAt ℝ (fun x => gauge (p.1, x)) p.1 p.2 (Pi.single j 1) := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simpa [HasLineDerivAt, gauge, Pi.add_apply, Pi.smul_apply] using
    ((hasDerivAt_id' (0 : ℝ)).const_add (p.2 0)).const_mul p.1

private lemma dx_gauge (j : Fin 1) : spatialPartial gauge j = Prod.fst :=
  funext fun p => (space_gauge p j).lineDeriv

private lemma dt_gauge : timePartial gauge = fun p => p.2 0 :=
  funext fun p => (time_gauge p).deriv

private lemma dx_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (j : Fin 1) :
    spatialPartial (fun _ : Point => v) j = fun _ => 0 := by
  funext p
  simp [spatialPartial, lineDeriv]

private lemma dt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    timePartial (fun _ : Point => v) = fun _ => 0 := by
  funext p
  simp [timePartial]

private lemma dx_time (j : Fin 1) :
    spatialPartial (Prod.fst : Point → ℝ) j = fun _ => 0 := by
  funext p
  simp [spatialPartial, lineDeriv]

example (V : ℝ) :
    let wave : Point → ℂ := fun p => Complex.exp (Complex.I * (gauge p : ℂ))
    let A : Point → Fin 1 → ℝ := fun p _ => p.1
    ((∀ p, Complex.I * timePartial wave p = kineticOperator 1 1 A wave p / 2 +
      ((V - p.2 0 : ℝ) : ℂ) * wave p) ↔ V = 0) ∧
    ∀ p, density wave p = 1 ∧ current 1 1 1 A wave p 0 = 0 ∧
      -spatialPartial (fun r : Point => V - r.2 0) 0 p - timePartial A p 0 = 0 := by
  intro wave A
  have h := gauge_covariance_schrodinger Set.univ isOpen_univ Set.univ isOpen_univ
    Set.ordConnected_univ 1 1 1 zero_lt_one zero_lt_one (fun _ => V) (fun _ _ => 0)
    (fun _ => 1) gauge continuousOn_const continuousOn_const
    (by simp [dx_const, HasLineDerivAt, hasDerivAt_const]) (by simp [dx_const, continuous_const])
    (by simp [dt_const, hasDerivAt_const]) (by simp [dt_const, continuous_const])
    (by simp [dx_const, HasLineDerivAt, hasDerivAt_const]) (by simp [dx_const, continuous_const])
    (by simp [dx_const, HasLineDerivAt, hasDerivAt_const]) (by simp [dx_const, continuous_const])
    (fun p _ => dt_gauge ▸ time_gauge p) (by rw [dt_gauge]; fun_prop)
    (fun j p _ => dx_gauge j ▸ space_gauge p j) (by simp [dx_gauge, continuous_fst.continuousOn])
    (by simp [dx_gauge, dx_time, HasLineDerivAt, hasDerivAt_const])
    (by simp [dx_gauge, dx_time, continuous_const])
  have eqn := h.2.1
  have obs := h.2.2.1
  simp only [Set.univ_prod_univ, Set.mem_univ, forall_true_left, one_mul, div_one, mul_one,
    dt_gauge, dx_gauge, zero_add, Complex.ofReal_one, Complex.ofReal_ofNat] at eqn obs
  change (_ ↔ ∀ p, Complex.I * timePartial wave p = kineticOperator 1 1 A wave p / 2 +
    ((V - p.2 0 : ℝ) : ℂ) * wave p) at eqn
  refine ⟨eqn.symm.trans ?_, fun p => ?_⟩
  · simp [timePartial, kineticOperator, dx_const, eq_comm (a := (0 : ℂ))]
  · obtain ⟨hρ, hJ⟩ := obs p
    refine ⟨by simpa [density] using hρ, by simpa [current, dx_const] using hJ 0, ?_⟩
    have hE := h.2.2.2.2.2 (by simp [dx_const, HasLineDerivAt, hasDerivAt_const])
      (by simp [dx_const, continuous_const]) (by simp [dt_const, hasDerivAt_const])
      (by simp [dt_const, continuous_const]) (by unfold gauge; fun_prop) p (by simp) 0
    simpa [A, dt_gauge, dx_gauge, dx_const, dt_const] using hE

end DomainsTest.Physics.GaugeCovarianceSchrodinger
