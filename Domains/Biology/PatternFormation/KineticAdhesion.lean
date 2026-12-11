/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.KineticRelaxationMoments
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The parabolically scaled kinetic adhesion balance

The scaled force is of order `ε` when `(t̂, x̂, r̂) = (ε²t, εx, εr)`.
-/

@[expose] public section

open MeasureTheory Metric KineticRelaxation
open scoped Pointwise ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace KineticAdhesion

variable {d : ℕ}

/-- The adhesion velocity at `x` with radius `r` and radial force profile `F` is
`(r |Bᵣ|)⁻¹ ∫_{Bᵣ} u(x+ξ) F(|ξ|) ξ/|ξ| dξ`. The direction at the origin is taken as zero.
The model uses `r > 0`; the totalized expression also returns zero for `r ≤ 0`.

Sources: Zhigun and Rajendran, arXiv:2308.05676, (3.16)–(3.17). -/
noncomputable def adhesionVelocity (r : ℝ) (F : ℝ → ℝ) (u : E d → ℝ) (x : E d) : E d :=
  (r * volume.real (ball (0 : E d) r))⁻¹ •
    ∫ z in ball (0 : E d) r, (u (x + z) * F ‖z‖) • (‖z‖⁻¹ • z)

/-- If `ε > 0`, rescaling position and sensing radius by `ε` and pulling back the density
and radial profile gives `Aᵣ[u(ε·),F(ε·)](x) = ε A_{εr}[u,F](εx)`. The formula is algebraic
in the density and profile; it needs neither sign assumptions nor differentiability.

Sources: Zhigun and Rajendran, arXiv:2308.05676, (3.12), (3.16). -/
theorem adhesionVelocity_rescale {ε : ℝ} (hε : 0 < ε) (r : ℝ) (F : ℝ → ℝ)
    (u : E d → ℝ) (x : E d) :
    adhesionVelocity r (fun s => F (ε * s)) (fun y => u (ε • y)) x =
      ε • adhesionVelocity (ε * r) F u (ε • x) := by
  let g (z : E d) := (u (ε • x + z) * F ‖z‖) • (‖z‖⁻¹ • z)
  have hg (z : E d) : g (ε • z) = (u (ε • (x + z)) * F (ε * ‖z‖)) • (‖z‖⁻¹ • z) := by
    simp [g, smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos hε, smul_smul, hε.ne',
      mul_assoc, mul_left_comm, mul_comm]
  have hi := Measure.setIntegral_comp_smul_of_pos volume g (ball (0 : E d) r) hε
  rw [smul_ball hε.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hε] at hi
  simp_rw [hg] at hi
  have hb : volume.real (ball (0 : E d) (ε * r)) = ε ^ Module.finrank ℝ (E d) *
      volume.real (ball (0 : E d) r) := by
    simp [measureReal_def, Measure.addHaar_ball_mul_of_pos volume (0 : E d) hε r,
      ENNReal.toReal_ofReal (pow_nonneg hε.le _)]
  unfold adhesionVelocity
  rw [hi, hb, smul_smul, smul_smul]
  change _ • (∫ z in ball (0 : E d) (ε * r), g z) = _ • _
  congr 1
  simp [mul_inv_rev, hε.ne', mul_assoc, mul_comm, mul_left_comm]

/-- The spatial test `g` paired with the velocity moment `p` at a fixed time:
`∫ g(x) (∫ p(v)c(x,v) dv) dx`, with velocities in the closed unit ball.

Sources: Zhigun and Rajendran, arXiv:2308.05676v2, §§2 and 3.3, (3.13). -/
noncomputable def testedMoment (c : E d → E d → ℝ) (g p : E d → ℝ) :=
  ∫ x, g x * velocityMoment (c x) p

/-- Spatial transport tested against `g(x)p(v)` is `∑ⱼ ∫ (∂ⱼg) M(c,vⱼp) dx`.

Sources: Zhigun and Rajendran, arXiv:2308.05676v2, (3.13a). -/
noncomputable def streaming (c : E d → E d → ℝ) (g p : E d → ℝ) :=
  ∑ j, testedMoment c (partialDeriv j g) (fun v => v j * p v)

/-- The weak relaxation term is `∫ g(x) Rₐ(q(x),c(x),p) dx`, including turning and friction.

Sources: Zhigun and Rajendran, arXiv:2308.05676v2, (3.13a). -/
noncomputable def turning (a : ℝ) (q : E d → sphere (0 : E d) 1 → ℝ)
    (c : E d → E d → ℝ) (g p : E d → ℝ) := ∫ x, g x * relaxationMoment a (q x) (c x) p

/-- The weak force term is `∫ gχ M(c,Dp[Aᵣu]) dx`, with `u(x) = M(c(x),1)`.
Both the density in the velocity integral and the density in the adhesion field come from `c`.

Sources: Zhigun and Rajendran, arXiv:2308.05676v2, (3.13a,c) and (3.16). -/
noncomputable def adhesion (r : ℝ) (F : ℝ → ℝ) (χ : E d → ℝ)
    (c : E d → E d → ℝ) (g p : E d → ℝ) :=
  ∫ x, (g x * χ x) * velocityMoment (c x) (fun v =>
    fderiv ℝ p v (adhesionVelocity r F (fun y => velocityMoment (c y) 1) x))

/-- Analytic domain of the tested equation at `t`. For every time and every continuous
velocity test, the weighted velocity density is integrable on the closed unit ball and the
moment is locally integrable in space. Each angular density is surface-integrable. At `t`
the adhesion integral exists at every position; `Dᵢⱼ[q]u`, each `C¹` tested relaxation, and
each `C¹` tested force density are locally integrable in space. Thus multiplying any of these
fields by a smooth compactly supported spatial test gives a genuine finite integral.

Sources: Integrability conditions for the weak form of Zhigun and Rajendran,
arXiv:2308.05676v2, (3.13)–(3.18); made explicit here. -/
def HasFiniteMoments (a r t : ℝ) (F : ℝ → ℝ) (χ : E d → ℝ)
    (q : E d → sphere (0 : E d) 1 → ℝ) (c : ℝ → E d → E d → ℝ) : Prop :=
  (∀ s x (p : E d → ℝ), Continuous p →
    IntegrableOn (fun v => p v * c s x v) (closedBall 0 1)) ∧
  (∀ s (p : E d → ℝ), Continuous p → LocallyIntegrable (fun x => velocityMoment (c s x) p)) ∧
  (∀ x, Integrable (q x) (volume : Measure (E d)).toSphere) ∧
  (∀ x, IntegrableOn (fun z : E d => (velocityMoment (c t (x + z)) 1 * F ‖z‖) • (‖z‖⁻¹ • z))
    (ball 0 r)) ∧
  (∀ i j : Fin d, LocallyIntegrable (fun x =>
    angularMoment (q x) (fun v => v i * v j) * velocityMoment (c t x) 1)) ∧
  ∀ p : E d → ℝ, ContDiff ℝ 1 p →
    LocallyIntegrable (fun x => relaxationMoment a (q x) (c t x) p) ∧
    LocallyIntegrable (fun x => χ x * velocityMoment (c t x) (fun v =>
      fderiv ℝ p v (adhesionVelocity r F (fun y => velocityMoment (c t y) 1) x)))

/-- The parabolically scaled kinetic balance at time `t`, in the weak form with separated
space and velocity tests. The finite-moment and local integrability requirements are those of
`HasFiniteMoments`. The density vanishes for `‖v‖ = 1`. For every smooth compactly
supported spatial test `g` and every `C¹` velocity test `p`, the derivative of
`ε² ∫ g M(c,p)` is the sum of `ε ∑ⱼ ∫ (∂ⱼg) M(c,vⱼp)`, `∫ g R(c,p)`, and
`ε ∫ g χ M(c,Dp[Aᵣu])`, where `u = M(c,1)`. Here `χ` is evaluated at `t`.
The physical scaling uses `0 < ε ≤ 1`, `a,r > 0`, and nonnegative normalized densities;
the tested equation itself is defined independently of these admissibility conditions.

Sources: Zhigun and Rajendran, arXiv:2308.05676v2, §§3.2–3.3, (3.9), (3.11), (3.13), (3.17). -/
def IsScaledKineticBalanceAt (ε a r t : ℝ) (F : ℝ → ℝ) (χ : E d → ℝ)
    (q : E d → sphere (0 : E d) 1 → ℝ) (c : ℝ → E d → E d → ℝ) : Prop :=
  HasFiniteMoments a r t F χ q c ∧ (∀ x v, v ∈ sphere (0 : E d) 1 → c t x v = 0) ∧
  ∀ g : E d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ p : E d → ℝ, ContDiff ℝ 1 p →
    HasDerivAt (fun s => ε ^ 2 * testedMoment (c s) g p)
      (ε * streaming (c t) g p + turning a q (c t) g p + ε * adhesion r F χ (c t) g p) t

/-- For `d > 0`, if the scaled kinetic balance with boundary condition holds at `t`, and each
angular weight has surface integral one, then every smooth compactly supported spatial test
`g` satisfies `d/dt [ε² ∫ g u] = ε ∑ⱼ ∫ (∂ⱼg) M(c,vⱼ)` there. No division by `ε` is used.

Sources: Derived here by the constant velocity test in Zhigun and Rajendran, arXiv:2308.05676,
(3.13). -/
theorem scaledMassBalance {ε a r t : ℝ} {F : ℝ → ℝ} {χ : E d → ℝ}
    {q : E d → sphere (0 : E d) 1 → ℝ} {c : ℝ → E d → E d → ℝ} (hd : 0 < d)
    (hn : ∀ x, angularMoment (q x) 1 = 1) (h : IsScaledKineticBalanceAt ε a r t F χ q c)
    (g : E d → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    HasDerivAt (fun s => ε ^ 2 * ∫ x, g x * velocityMoment (c s x) 1)
      (ε * ∑ j, ∫ x, partialDeriv j g x * velocityMoment (c t x) (fun v => v j)) t := by
  have h0 (x : E d) := relaxationMoment_one hd a (hn x) (c t x)
  have hp := h.2.2 g hg hc 1 contDiff_const
  unfold turning at hp
  simp_rw [h0] at hp
  simpa [streaming, adhesion, testedMoment, velocityMoment, Pi.one_def] using hp

end KineticAdhesion
