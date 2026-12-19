/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import MathlibExt.Analysis.SobolevMorrey
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous velocity moments of radial relaxation

Speed integration on the unit ball and linear friction give the factors `d/(d+k)` and `1+ak`
for a degree-`k` velocity test. These identities do not depend on the spatial force law.
-/

@[expose] public section

open MeasureTheory Metric
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace KineticRelaxation

variable {d : ℕ}

/-- The velocity moment `M(c,p) = ∫_{‖v‖≤1} p(v)c(v) dv` for real functions on `ℝᵈ`.
Its constant test `p = 1` gives the spatial density at fixed time and position.

Sources: Zhigun and Rajendran, arXiv:2308.05676, §2 and §§3.1–3.3. -/
noncomputable def velocityMoment (c p : E d → ℝ) : ℝ :=
  ∫ v in closedBall 0 1, p v * c v

/-- The angular moment `∫_{S₁} p(θ) q(θ) dθ` with Euclidean surface measure, for real
functions `p` on `ℝᵈ` and `q` on its unit sphere. Linear and quadratic coordinate tests give
the entries of `E[q]` and `D[q]`, respectively. No normalization is imposed by the integral.

Sources: Zhigun and Rajendran, arXiv:2308.05676, §3.3, below (3.15). -/
noncomputable def angularMoment (q : sphere (0 : E d) 1 → ℝ) (p : E d → ℝ) : ℝ :=
  ∫ θ, p θ.val * q θ ∂(volume : Measure (E d)).toSphere

/-- The turning gain tested against `p` in polar coordinates:
`d ∫_{S₁} (∫₀¹ s^(d−1) p(sθ) ds) q(θ) dθ`. Here `q` depends only on direction. In positive
dimension this averages against a probability law when `q ≥ 0` has surface integral one.

Sources: Zhigun and Rajendran, arXiv:2308.05676, Assumptions 3.2 and (3.9), in polar coordinates. -/
noncomputable def turningAverage (q : sphere (0 : E d) 1 → ℝ) (p : E d → ℝ) : ℝ :=
  d * ∫ θ, (∫ s in (0 : ℝ)..1, s ^ (d - 1) * p (s • θ.val)) * q θ
    ∂(volume : Measure (E d)).toSphere

/-- In dimension `d > 0`, for any angular weight `q` and degree-`k` homogeneous test `p`
(`p(sv) = sᵏp(v)` for real `s` and `v ∈ ℝᵈ`), the turning gain equals `d/(d+k)` times the
angular moment of `p`. No positivity or normalization of the weight is needed for the identity.

Sources: Derived here by radial integration from Zhigun and Rajendran, arXiv:2308.05676,
Assumptions 3.2 and (3.13a)–(3.15). -/
theorem turningAverage_homogeneous (hd : 0 < d) (q : sphere (0 : E d) 1 → ℝ)
    (p : E d → ℝ) (k : ℕ) (hp : ∀ (s : ℝ) v, p (s • v) = s ^ k * p v) :
    turningAverage q p = (d / ((d : ℝ) + k)) * angularMoment q p := by
  have hexp : ((d - 1 + k : ℕ) : ℝ) + 1 = (d : ℝ) + k := by
    exact_mod_cast (show d - 1 + k + 1 = d + k by omega)
  have hr (v : E d) : (∫ s in (0 : ℝ)..1, s ^ (d - 1) * p (s • v)) =
      (1 / ((d : ℝ) + k)) * p v := by
    simp_rw [hp, ← mul_assoc, ← pow_add]
    rw [intervalIntegral.integral_mul_const, integral_pow, hexp]
    simp
  simp only [turningAverage, hr, mul_assoc, integral_const_mul, angularMoment]
  ring

/-- The velocity relaxation tested against `p` is the turning gain times the mass, minus the
moment of `p`, minus `a` times the moment of its radial derivative `d/ds p(sv)|_{s=1}`. For
smooth tests this last term is the weak action of friction `−av` with zero boundary density.

Sources: Zhigun and Rajendran, arXiv:2308.05676, (3.11) and (3.13a–b). -/
noncomputable def relaxationMoment (a : ℝ) (q : sphere (0 : E d) 1 → ℝ) (c p : E d → ℝ) : ℝ :=
  turningAverage q p * velocityMoment c 1 - velocityMoment c p -
    a * velocityMoment c (fun v => deriv (fun s : ℝ => p (s • v)) 1)

/-- For `d > 0`, real friction `a`, angular weight `q`, density `c`, and a test `p` with
`p(sv) = sᵏp(v)` for every real `s` and vector `v`, relaxation acts by the angular gain
`[d/(d+k)] M(c,1) ∫ p q` minus `(1+ak) M(c,p)`.

Sources: Derived here from Zhigun and Rajendran, arXiv:2308.05676, (3.13a) and §3.3. -/
theorem relaxationMoment_homogeneous (hd : 0 < d) (a : ℝ) (q : sphere (0 : E d) 1 → ℝ)
    (c p : E d → ℝ) (k : ℕ) (hp : ∀ (s : ℝ) v, p (s • v) = s ^ k * p v) :
    relaxationMoment a q c p = d / ((d : ℝ) + k) * angularMoment q p * velocityMoment c 1 -
      (1 + a * k) * velocityMoment c p := by
  have hrad (v : E d) : deriv (fun s : ℝ => p (s • v)) 1 = (k : ℝ) * p v := by
    simp_rw [hp]
    rw [deriv_mul_const_field, deriv_pow_field]
    simp
  unfold relaxationMoment
  rw [turningAverage_homogeneous hd q p k hp]
  simp only [hrad, velocityMoment, mul_assoc, integral_const_mul]
  ring

/-- In positive dimension, if the first angular moment in coordinate `i` vanishes, `a > 0`,
and the density `c` is in equilibrium for that coordinate test (its relaxation moment is zero),
then its velocity moment in coordinate `i` vanishes.

Sources: Zhigun and Rajendran, arXiv:2308.05676, (3.13a) and the centering condition of (3.14). -/
theorem firstMoment_eq_zero (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    {q : sphere (0 : E d) 1 → ℝ} {c : E d → ℝ} (i : Fin d)
    (hcenter : angularMoment q (fun v => v i) = 0)
    (heq : relaxationMoment a q c (fun v => v i) = 0) :
    velocityMoment c (fun v => v i) = 0 := by
  rw [relaxationMoment_homogeneous hd a q c _ 1 (by intros; simp), hcenter] at heq
  simp only [mul_zero, zero_mul, Nat.cast_one, mul_one, zero_sub, neg_eq_zero,
    mul_eq_zero] at heq
  exact heq.resolve_left (by linarith)

/-- For `d > 0` and `a > 0`, if the relaxation moment of `vᵢvⱼ` vanishes for `c` and angular
weight `q`, the corresponding entry of the equilibrium stress is
`(2a+1)⁻¹ [d/(d+2)] D[q]ᵢⱼ M(c,1)`, with `D[q]ᵢⱼ = ∫ θᵢθⱼ q(θ) dθ`.

Sources: Zhigun and Rajendran, arXiv:2308.05676, §3.3, (3.13a)–(3.14); the moment identity
is derived here. -/
theorem equilibrium_secondMoment (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    {q : sphere (0 : E d) 1 → ℝ} {c : E d → ℝ} (i j : Fin d)
    (heq : relaxationMoment a q c (fun v => v i * v j) = 0) :
    velocityMoment c (fun v => v i * v j) = (2 * a + 1)⁻¹ * (d / ((d : ℝ) + 2)) *
      (angularMoment q (fun v => v i * v j) * velocityMoment c 1) := by
  rw [relaxationMoment_homogeneous hd a q c _ 2 (by intros; simp; ring)] at heq
  push_cast at heq
  have h : 2 * a + 1 ≠ 0 := by linarith
  calc
    _ = (d / ((d : ℝ) + 2) * angularMoment q (fun v => v i * v j) * velocityMoment c 1) /
        (2 * a + 1) := (eq_div_iff h).2 (by nlinarith only [heq])
    _ = _ := by ring

/-- For `d > 0`, an angular weight with surface integral one gives zero relaxation against
`p = 1`, for arbitrary friction and velocity density. Thus the turning and friction terms
conserve mass in the tested equation.

Sources: Zhigun and Rajendran, arXiv:2308.05676, Assumptions 3.2 and (3.13a). -/
theorem relaxationMoment_one (hd : 0 < d) (a : ℝ) {q : sphere (0 : E d) 1 → ℝ}
    (hn : angularMoment q 1 = 1) (c : E d → ℝ) : relaxationMoment a q c 1 = 0 := by
  rw [relaxationMoment_homogeneous hd a q c 1 0 (by intros; simp), hn]
  simp [show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne']

end KineticRelaxation
