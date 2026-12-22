/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.KineticAdhesion
public import MathlibExt.Analysis.PDE.ParabolicScaling
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parabolic closure from positive-scale kinetic equations

The weak equation is used at strictly positive `ε`, not postulated at three separate orders.
Finite right limits of its tested terms are the analytic content required of the formal
expansion. No compactness theorem producing such a family is assumed to have been proved.
-/

@[expose] public section

open MeasureTheory Metric Filter Topology KineticRelaxation
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace KineticAdhesion

variable {d : ℕ}

/-- A regular tested moment limit at time `t`: the zero-scale profile has finite velocity and
locally integrable spatial moments (`HasFiniteMoments`). For every smooth compactly supported
spatial test `g` and `C¹` velocity test `p`, the tested densities at `t` converge as `ε → 0⁺`
to the tested zero-scale profile. This profile's tested moment is differentiable in time at
`t`. Its time derivative, relaxation, and combined streaming and nonlinear force terms are the
respective finite right limits of the same quantities at positive scales. No value of the
limiting relaxation or rescaled current is prescribed.

Sources: Analytic hypotheses for coefficient comparison in Zhigun and Rajendran,
arXiv:2308.05676v2, §3.3, (3.13)–(3.18); the source's derivation is formal (Remark 3.7). -/
def HasRegularMomentLimit (a r t : ℝ) (F : ℝ → ℝ) (χ : E d → ℝ)
    (q : E d → sphere (0 : E d) 1 → ℝ) (c : ℝ → ℝ → E d → E d → ℝ) : Prop :=
  HasFiniteMoments a r t F χ q (c 0) ∧
  ∀ g : E d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ p : E d → ℝ, ContDiff ℝ 1 p →
    let L := fun e => deriv (fun s => testedMoment (c e s) g p) t
    let R := fun e => turning a q (c e t) g p
    let W := fun e => streaming (c e t) g p + adhesion r F χ (c e t) g p
    Tendsto (fun e => testedMoment (c e t) g p) (𝓝[>] 0) (𝓝 (testedMoment (c 0 t) g p)) ∧
      DifferentiableAt ℝ (fun s => testedMoment (c 0 s) g p) t ∧
      Tendsto L (𝓝[>] 0) (𝓝 (L 0)) ∧ Tendsto R (𝓝[>] 0) (𝓝 (R 0)) ∧
      Tendsto W (𝓝[>] 0) (𝓝 (W 0))

private theorem small_scale : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with e he he1
  exact ⟨he, le_of_lt he1⟩

/-- For a family satisfying the scaled kinetic balance at `t` for `0 < ε ≤ 1` and having a
regular tested moment limit, let `Rε` be its relaxation against a smooth compactly supported
spatial test `g` and a `C¹` velocity test `p`. Then `R₀ = 0`, and `−Rε/ε` converges to the
sum of the zero-scale streaming and adhesion pairings as `ε → 0⁺`.

Sources: Derived here from Zhigun and Rajendran, arXiv:2308.05676v2, (3.13a), by testing and
comparing the terms of orders zero and one. -/
theorem relaxationCoefficients {a r t : ℝ} {F : ℝ → ℝ} {χ : E d → ℝ}
    {q : E d → sphere (0 : E d) 1 → ℝ} {c : ℝ → ℝ → E d → E d → ℝ}
    (h : ∀ e, 0 < e → e ≤ 1 → IsScaledKineticBalanceAt e a r t F χ q (c e))
    (hreg : HasRegularMomentLimit a r t F χ q c) (g : E d → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (p : E d → ℝ) (hp : ContDiff ℝ 1 p) :
    turning a q (c 0 t) g p = 0 ∧
      Tendsto (fun e => -turning a q (c e t) g p / e) (𝓝[>] 0)
        (𝓝 (streaming (c 0 t) g p + adhesion r F χ (c 0 t) g p)) := by
  obtain ⟨_, _, hL, hR, hW⟩ := hreg.2 g hg hgc p hp
  apply ParabolicScaling.balanceCoefficients _ _ _ hL hR hW
  filter_upwards [small_scale] with e he
  have hb := ((h e he.1 he.2).2.2 g hg hgc p hp).deriv
  rw [deriv_const_mul_field] at hb
  linarith only [hb, mul_add e (streaming (c e t) g p) (adhesion r F χ (c e t) g p)]

private theorem weighted_const (k : ℝ) (g f : E d → ℝ) :
    (∫ x, g x * (k * f x)) = k * ∫ x, g x * f x := by
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem neg_turning_coord {a : ℝ} {q : E d → sphere (0 : E d) 1 → ℝ}
    (hd : 0 < d) (hc : ∀ x (i : Fin d), angularMoment (q x) (fun v => v i) = 0)
    (c : E d → E d → ℝ) (g : E d → ℝ) (i : Fin d) :
    -turning a q c g (fun v => v i) = (a + 1) * testedMoment c g (fun v => v i) := by
  have hJ (x : E d) : relaxationMoment a (q x) (c x) (fun v => v i) =
      (-(a + 1)) * velocityMoment (c x) (fun v => v i) := by
    rw [relaxationMoment_homogeneous hd a (q x) (c x) _ 1 (by intros; simp), hc]
    simp only [Nat.cast_one, mul_one, mul_zero, zero_mul, zero_sub]
    ring
  unfold turning testedMoment
  simp_rw [hJ, weighted_const]
  ring

private theorem tested_stress {a r t : ℝ} {F : ℝ → ℝ} {χ : E d → ℝ}
    {q : E d → sphere (0 : E d) 1 → ℝ} {c : ℝ → ℝ → E d → E d → ℝ}
    (hd : 0 < d) (ha : 0 < a)
    (h : ∀ e, 0 < e → e ≤ 1 → IsScaledKineticBalanceAt e a r t F χ q (c e))
    (hreg : HasRegularMomentLimit a r t F χ q c) (g : E d → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (i j : Fin d) :
    testedMoment (c 0 t) g (fun v => v i * v j) = (2 * a + 1)⁻¹ * (d / ((d : ℝ) + 2)) *
      ∫ x, g x * (angularMoment (q x) (fun v => v i * v j) * velocityMoment (c 0 t x) 1) := by
  let p : E d → ℝ := fun v => v i * v j
  have hp : ContDiff ℝ 1 p := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  let D := fun x => angularMoment (q x) p * velocityMoment (c 0 t x) 1
  let P := fun x => velocityMoment (c 0 t x) p
  let k : ℝ := d / ((d : ℝ) + 2)
  have hD : Integrable (fun x => g x * D x) :=
    (hreg.1.2.2.2.2.1 i j).integrable_smul_left_of_hasCompactSupport hg.continuous hgc
  have hP : Integrable (fun x => g x * P x) :=
    (hreg.1.2.1 t p hp.continuous).integrable_smul_left_of_hasCompactSupport hg.continuous hgc
  have hr := (relaxationCoefficients h hreg g hg hgc p hp).1
  have he (x : E d) : g x * relaxationMoment a (q x) (c 0 t x) p =
      k * (g x * D x) - (2 * a + 1) * (g x * P x) := by
    rw [relaxationMoment_homogeneous hd a (q x) (c 0 t x) p 2 (by intros; simp [p]; ring)]
    dsimp [k, D, P]
    ring
  unfold turning at hr
  simp_rw [he] at hr
  rw [integral_sub (hD.const_mul _) (hP.const_mul _), integral_const_mul, integral_const_mul] at hr
  change (∫ x, g x * P x) = (2 * a + 1)⁻¹ * k * ∫ x, g x * D x
  have hne : 2 * a + 1 ≠ 0 := by linarith
  rw [mul_assoc, ← div_eq_inv_mul, eq_div_iff hne]
  nlinarith only [hr]

private theorem adhesion_coord (r : ℝ) (F : ℝ → ℝ) (χ : E d → ℝ) (c : E d → E d → ℝ)
    (g : E d → ℝ) (i : Fin d) : adhesion r F χ c g (fun v => v i) =
      ∫ x, g x * (velocityMoment (c x) 1 * χ x * adhesionVelocity r F
        (fun y => velocityMoment (c y) 1) x i) := by
  have hder (v : E d) : fderiv ℝ (fun w : E d => w i) v = EuclideanSpace.proj i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv
  unfold adhesion
  simp only [hder, EuclideanSpace.coe_proj, velocityMoment, integral_const_mul, Pi.one_apply,
    one_mul]
  congr 1
  funext x
  ring

/-- **Parabolic limit of kinetic adhesion with myopic diffusion, in weak form.**
Let `d > 0`, `a > 0` and `t` be fixed. Let `c(ε,s,x,v)` satisfy the scaled kinetic balance at
`t` for `0 < ε ≤ 1` with radius `r`, profile `F`, strength `χ`, and angular density `q`. Assume
a regular moment limit (`HasRegularMomentLimit`): the velocity and spatial integrals exist,
the tested positive-scale densities at `t` converge weakly to the tested zero-scale density,
and the tested time derivative, relaxation, and combined streaming and adhesion terms have
the specified finite right limits. Assume `∫q(x,θ)dθ = 1` and `∫θᵢq(x,θ)dθ = 0` for each `x,i`.
Then for every smooth compactly supported `ψ`, writing `u(s,x) = ∫ c(0,s,x,v) dv` and
`Dᵢⱼ(x) = ∫ θᵢθⱼ q(x,θ) dθ`, the tested positive-scale macroscopic mass tends to `∫ψu(t)`.
For this same `u`, the derivative of `(a+1)∫ψu` at `t` is
`[d/((2a+1)(d+2))] ∑ᵢⱼ ∫ (∂ⱼ∂ᵢψ) Dᵢⱼ u + ∑ᵢ ∫ (∂ᵢψ) u χ (Aᵣu)ᵢ`.
These hypotheses do not assume the equilibrium stress, any current coefficient, or the
macroscopic density equation. They do not assert existence of a regular kinetic limit.

Sources: A. Zhigun and M. L. Rajendran, *Modelling non-local cell-cell adhesion: a multiscale
approach*, arXiv:2308.05676v2, §3.3, (3.13)–(3.18) and Remark 3.7; weak derivation here. -/
theorem parabolicLimit {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a) {r t : ℝ}
    {F : ℝ → ℝ} {χ : E d → ℝ} {q : E d → sphere (0 : E d) 1 → ℝ}
    {c : ℝ → ℝ → E d → E d → ℝ}
    (h : ∀ e, 0 < e → e ≤ 1 → IsScaledKineticBalanceAt e a r t F χ q (c e))
    (hreg : HasRegularMomentLimit a r t F χ q c) (hn : ∀ x, angularMoment (q x) 1 = 1)
    (hc : ∀ x (i : Fin d), angularMoment (q x) (fun v => v i) = 0)
    (ψ : E d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    let u := fun s x => velocityMoment (c 0 s x) 1
    let D := fun (i j : Fin d) x => angularMoment (q x) (fun v => v i * v j)
    Tendsto (fun e => ∫ x, ψ x * velocityMoment (c e t x) 1) (𝓝[>] 0) (𝓝 (∫ x, ψ x * u t x)) ∧
      HasDerivAt (fun s => (a + 1) * ∫ x, ψ x * u s x)
        ((2 * a + 1)⁻¹ * (d / ((d : ℝ) + 2)) *
          (∑ i, ∑ j, ∫ x, partialDeriv j (partialDeriv i ψ) x * (D i j x * u t x)) +
          ∑ i, ∫ x, partialDeriv i ψ x * (u t x * χ x * adhesionVelocity r F (u t) x i)) t := by
  intro u D
  let G (i : Fin d) := partialDeriv i ψ
  have smooth' {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
      ContDiff ℝ ∞ (partialDeriv i f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hg (i : Fin d) : ContDiff ℝ ∞ (G i) := smooth' hψ i
  have hgc (i : Fin d) : HasCompactSupport (G i) := hψc.fderiv_apply ℝ _
  let L (e : ℝ) := deriv (fun s => testedMoment (c e s) ψ 1) t
  obtain ⟨hweak, hdt, hL, _, _⟩ := hreg.2 ψ hψ hψc 1 contDiff_const
  refine ⟨hweak, ?_⟩
  have hlim : Tendsto (fun e => (a + 1) * L e) (𝓝[>] 0) (𝓝 ((a + 1) * L 0)) :=
    tendsto_const_nhds.mul hL
  have hrow (i : Fin d) := (relaxationCoefficients h hreg (G i) (hg i) (hgc i)
    (fun v => v i) (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).2
  have hex : (fun e => (a + 1) * L e) =ᶠ[𝓝[>] 0]
      fun e => ∑ i, -turning a q (c e t) (G i) (fun v => v i) / e := by
    filter_upwards [small_scale] with e he
    have hm := (scaledMassBalance hd hn (h e he.1 he.2) ψ hψ hψc).deriv
    rw [deriv_const_mul_field] at hm
    change e ^ 2 * L e = e * ∑ i, testedMoment (c e t) (G i) (fun v => v i) at hm
    have hm' : e * L e = ∑ i, testedMoment (c e t) (G i) (fun v => v i) := by
      apply mul_left_cancel₀ he.1.ne'
      simpa only [sq, mul_assoc] using hm
    simp_rw [neg_turning_coord hd hc]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← hm']
    apply (eq_div_iff he.1.ne').2
    ring
  have heq := tendsto_nhds_unique (hlim.congr' hex) (tendsto_finsetSum _ fun i _ => hrow i)
  have hS (i : Fin d) : streaming (c 0 t) (G i) (fun v => v i) =
      (2 * a + 1)⁻¹ * (d / ((d : ℝ) + 2)) *
        ∑ j, ∫ x, partialDeriv j (G i) x * (D i j x * u t x) := by
    unfold streaming
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (fun v : E d => v j * v i) = (fun v => v i * v j) by funext v; ring]
    exact tested_stress hd ha h hreg _ (smooth' (hg i) j) ((hgc i).fderiv_apply ℝ _) i j
  simp_rw [hS, adhesion_coord] at heq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at heq
  exact heq ▸ hdt.hasDerivAt.const_mul (a + 1)

end KineticAdhesion
