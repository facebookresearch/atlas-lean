/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.PlanarFloquet
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

/-!
# Generalized predator–prey cycles

We order scale functions as `(βs, β₁, β₂, βm)` and elasticities as `(sx, gx, gy, my)`.
The normalized image of a cycle is constant, but its phase variation is not its zero velocity:
the phase variation is the original velocity divided componentwise by the orbit densities.
-/

@[expose] public section

namespace GeneralizedPredatorPrey

open Matrix Polynomial

/-- The three real rate laws `S(X)`, `G(X,Y)` and `M(Y)` are prey production, transfer from
prey to predators, and predator mortality. The vector field is `(S - G, G - M)`.

Sources: C. Kuehn and T. Gross, *Nonlocal Generalized Models of Predator-Prey Systems*,
arXiv:1105.3662, (17). -/
structure Rates where
  production : ℝ → ℝ
  predation : ℝ × ℝ → ℝ
  mortality : ℝ → ℝ

/-- At reference densities `(u,v)`, the four scales are `S(u)/u, G(u,v)/u, G(u,v)/v, M(v)/v`.
The model uses positive densities; Lean's division is total even at zero.

Sources: Kuehn and Gross, arXiv:1105.3662, (20). -/
noncomputable def Rates.scale (r : Rates) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  ![r.production p.1 / p.1, r.predation p / p.1, r.predation p / p.2, r.mortality p.2 / p.2]

/-- At `(u,v)`, the elasticities are `u S'/S, u G_X/G, v G_Y/G, v M'/M`, with the
rates and derivatives evaluated at their reference arguments. The model uses nonzero reference
rates and differentiability there; `deriv`, `fderiv` and division are totalized in Lean.

Sources: Kuehn and Gross, arXiv:1105.3662, §3 following (21). -/
noncomputable def Rates.elasticity (r : Rates) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  ![p.1 * deriv r.production p.1 / r.production p.1,
    p.1 * fderiv ℝ r.predation p (1, 0) / r.predation p,
    p.2 * fderiv ℝ r.predation p (0, 1) / r.predation p,
    p.2 * deriv r.mortality p.2 / r.mortality p.2]

/-- A reference state has positive densities and nonzero values of each of the three rates.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, denominators in (18)–(20). -/
structure Rates.Admissible (r : Rates) (p : ℝ × ℝ) : Prop where
  prey_pos : 0 < p.1
  predator_pos : 0 < p.2
  production_ne : r.production p.1 ≠ 0
  predation_ne : r.predation p ≠ 0
  mortality_ne : r.mortality p.2 ≠ 0

/-- The rates `S`, `G`, `M` are differentiable at `u`, `(u,v)`, `v`, respectively.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, linearization of (21). -/
structure Rates.Regular (r : Rates) (p : ℝ × ℝ) : Prop where
  production_diff : DifferentiableAt ℝ r.production p.1
  predation_diff : DifferentiableAt ℝ r.predation p
  mortality_diff : DifferentiableAt ℝ r.mortality p.2

/-- A path `(u(t),v(t))` solves the predator–prey equations when
`u' = S(u) - G(u,v)` and `v' = G(u,v) - M(v)` at every time.

Sources: Kuehn and Gross, arXiv:1105.3662, (17). -/
def Rates.IsOrbit (r : Rates) (p : ℝ → ℝ × ℝ) : Prop := ∀ t,
  HasDerivAt (fun τ ↦ (p τ).1) (r.production (p t).1 - r.predation (p t)) t ∧
  HasDerivAt (fun τ ↦ (p τ).2) (r.predation (p t) - r.mortality (p t).2) t

/-- At reference `p=(u,v)` and relative densities `z=(x,y)`, put `s=S(xu)/S(u)`,
`g=G(xu,yv)/G(u,v)`, `m=M(yv)/M(v)`. The relative vector field is
`(βs(s-x)-β₁(g-x), β₂(g-y)-βm(m-y))`; division at zero is totalized.

Sources: Kuehn and Gross, arXiv:1105.3662, (19)–(21). -/
noncomputable def Rates.normalizedField (r : Rates) (p z : ℝ × ℝ) : Fin 2 → ℝ :=
  let b := r.scale p
  let s := r.production (z.1 * p.1) / r.production p.1
  let g := r.predation (z.1 * p.1, z.2 * p.2) / r.predation p
  let m := r.mortality (z.2 * p.2) / r.mortality p.2
  ![b 0 * (s - z.1) - b 1 * (g - z.1), b 2 * (g - z.2) - b 3 * (m - z.2)]

/-- Let `p,q` solve (17) and let `p(t)` have positive densities and nonzero reference rates.
The derivative of their componentwise ratio at `t` is the normalized vector field at that ratio.
In particular the reference orbit has both relative densities one.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, (18)–(21). -/
theorem normalized_orbit {r : Rates} {p q : ℝ → ℝ × ℝ} (hp : r.IsOrbit p) (hq : r.IsOrbit q)
    (t : ℝ) (ha : r.Admissible (p t)) :
    HasDerivAt (fun τ ↦ ![(q τ).1 / (p τ).1, (q τ).2 / (p τ).2])
      (r.normalizedField (p t) ((q t).1 / (p t).1, (q t).2 / (p t).2)) t ∧
    ((p t).1 / (p t).1, (p t).2 / (p t).2) = ((1, 1) : ℝ × ℝ) := by
  obtain ⟨hx, hy, hs, hg, hm⟩ := ha
  have hu := hx.ne'
  have hv := hy.ne'
  refine ⟨hasDerivAt_pi.mpr (fun i ↦ ?_), by simp [hu, hv]⟩
  fin_cases i
  · apply ((hq t).1.fun_div (hp t).1 hu).congr_deriv
    simp [Rates.normalizedField, Rates.scale, hu, hv]
    field_simp
    ring
  · apply ((hq t).2.fun_div (hp t).2 hv).congr_deriv
    simp [Rates.normalizedField, Rates.scale, hu, hv]
    field_simp
    ring

/-- For scales `b=(βs,β₁,β₂,βm)`, elasticities `e=(sx,gx,gy,my)`, and relative velocities
`a=βs-β₁, c=β₂-βm`, the moduli derivatives in scale order are
`βs a(sx-1), β₁(a gx-a+c gy), β₂(c gy-c+a gx), βm c(my-1)`.

Sources: Kuehn and Gross, arXiv:1105.3662, Theorem 4.2, (24). -/
def moduliField (b e : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let a := b 0 - b 1
  let c := b 2 - b 3
  ![b 0 * a * (e 0 - 1), b 1 * (a * e 1 - a + c * e 2),
    b 2 * (c * e 2 - c + a * e 1), b 3 * c * (e 3 - 1)]

private theorem linear_pair (L : ℝ × ℝ →L[ℝ] ℝ) (x y : ℝ) :
    L (x, y) = x * L (1, 0) + y * L (0, 1) := by
  rw [show (x, y) = x • ((1, 0) : ℝ × ℝ) + y • (0, 1) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul]

/-- Along an orbit `p` of (17), suppose the reference densities are positive, the rates are
nonzero and differentiable at `p(t)`. The derivatives of the four scale ratios at `t` are the
four components of the moduli field with elasticities calculated from those same rates.

Sources: Kuehn and Gross, arXiv:1105.3662, Theorem 4.2, (24). -/
theorem scale_hasDerivAt {r : Rates} {p : ℝ → ℝ × ℝ} (hp : r.IsOrbit p) (t : ℝ)
    (ha : r.Admissible (p t)) (hd : r.Regular (p t)) :
    HasDerivAt (fun τ ↦ r.scale (p τ)) (moduliField (r.scale (p t)) (r.elasticity (p t))) t := by
  obtain ⟨hx, hy, hs, hg, hm⟩ := ha
  have hu := hx.ne'
  have hv := hy.ne'
  obtain ⟨du, dv⟩ := hp t
  have dS := hd.production_diff.hasDerivAt.comp t du
  have dM := hd.mortality_diff.hasDerivAt.comp t dv
  have dG := hd.predation_diff.hasFDerivAt.comp_hasDerivAt t (du.prodMk dv)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (dS.fun_div du hu).congr_deriv
    dsimp [moduliField, Rates.scale, Rates.elasticity, Function.comp_def]
    field_simp
  · apply (dG.fun_div du hu).congr_deriv
    dsimp [moduliField, Rates.scale, Rates.elasticity, Function.comp_def]
    rw [linear_pair]
    field_simp
    ring
  · apply (dG.fun_div dv hv).congr_deriv
    dsimp [moduliField, Rates.scale, Rates.elasticity, Function.comp_def]
    rw [linear_pair]
    field_simp
    ring
  · apply (dM.fun_div dv hv).congr_deriv
    dsimp [moduliField, Rates.scale, Rates.elasticity, Function.comp_def]
    field_simp

/-- If the moduli flow for `e` has no `T`-periodic solution with a prey or predator gain–loss
imbalance at some time, no nonconstant `T`-periodic orbit realizes `e` with positive densities and
nonzero differentiable rates everywhere. Excluding only these solutions suffices: balanced constant
scales solve the moduli equations for any elasticities but yield no cycling population.

Sources: Kuehn and Gross, arXiv:1105.3662, Corollary 4.3; the imbalance refinement is derived here. -/
theorem no_orbit_of_no_periodic_scales {T : ℝ} {e : ℝ → Fin 4 → ℝ}
    (h : ¬ ∃ b : ℝ → Fin 4 → ℝ, Function.Periodic b T ∧
      (∀ t, HasDerivAt b (moduliField (b t) (e t)) t) ∧
      ∃ t, b t 0 ≠ b t 1 ∨ b t 2 ≠ b t 3) :
    ¬ ∃ (r : Rates) (p : ℝ → ℝ × ℝ), r.IsOrbit p ∧ Function.Periodic p T ∧
      (∃ t, p t ≠ p 0) ∧ ∀ t, r.Admissible (p t) ∧ r.Regular (p t) ∧ r.elasticity (p t) = e t := by
  rintro ⟨r, p, hp, hT, ⟨s, hs⟩, hr⟩
  apply h
  refine ⟨fun t ↦ r.scale (p t), fun t ↦ congrArg r.scale (hT t), fun t ↦ ?_, ?_⟩
  · rw [← (hr t).2.2]
    exact scale_hasDerivAt hp t (hr t).1 (hr t).2.1
  · by_contra! hall
    have hz (t : ℝ) : HasDerivAt p 0 t := by
      obtain ⟨hx, hy⟩ := hall t
      have hu := (hr t).1.prey_pos.ne'
      have hv := (hr t).1.predator_pos.ne'
      simp [Rates.scale, hu, hv] at hx hy
      change HasDerivAt p ((0, 0) : ℝ × ℝ) t
      simpa [hx, hy] using (hp t).1.prodMk (hp t).2
    exact hs (is_const_of_deriv_eq_zero (fun t ↦ (hz t).differentiableAt)
      (fun t ↦ (hz t).deriv) s 0)

/-- The linearization of the normalized field at unit densities has diagonal entries
`βs(sx-1)-β₁(gx-1), β₂(gy-1)-βm(my-1)` and off-diagonal entries `-β₁ gy, β₂ gx`.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, derived by differentiating (21). -/
def jacobian (b e : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b 0 * (e 0 - 1) - b 1 * (e 1 - 1), -b 1 * e 2;
    b 2 * e 1, b 2 * (e 2 - 1) - b 3 * (e 3 - 1)]

/-- At a reference state `p` with differentiable rates, vary the relative densities through `(1,1)`
at velocity `(a,c)`. The derivative of the normalized field on this line is `J (a,c)`. For model
interpretation the denominators are nonzero; the formula also holds with Lean's totalized division.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, derivative of (21). -/
theorem normalizedField_direction {r : Rates} {p : ℝ × ℝ}
    (hd : r.Regular p) (a c : ℝ) :
    HasDerivAt (fun h : ℝ ↦ r.normalizedField p (1 + h * a, 1 + h * c))
      ((jacobian (r.scale p) (r.elasticity p)).mulVec ![a, c]) 0 := by
  have dx := ((hasDerivAt_id' (𝕜 := ℝ) 0).mul_const a).const_add 1
  have dy := ((hasDerivAt_id' (𝕜 := ℝ) 0).mul_const c).const_add 1
  simp only [one_mul] at dx dy
  have hS := hd.production_diff.hasDerivAt.comp_of_eq 0 (dx.mul_const p.1) (by simp)
  have hM := hd.mortality_diff.hasDerivAt.comp_of_eq 0 (dy.mul_const p.2) (by simp)
  have hG := hd.predation_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((dx.mul_const p.1).prodMk (dy.mul_const p.2)) (by simp)
  let b := r.scale p
  have ds := hS.div_const (r.production p.1)
  have dg := hG.div_const (r.predation p)
  have dm := hM.div_const (r.mortality p.2)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (((ds.sub dx).const_mul (b 0)).sub ((dg.sub dx).const_mul (b 1))).congr_deriv
    rw [linear_pair _ (a * p.1) (c * p.2)]
    simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, Rates.scale, Rates.elasticity,
      div_eq_mul_inv]
    ring
  · apply (((dg.sub dy).const_mul (b 2)).sub ((dm.sub dy).const_mul (b 3))).congr_deriv
    rw [linear_pair _ (a * p.1) (c * p.2)]
    simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, Rates.scale, Rates.elasticity,
      div_eq_mul_inv]
    ring

/-- For positive-density orbits the relative phase velocity is `(βs-β₁, β₂-βm)`, namely
`(u'/u,v'/v)` by (17). This definition takes the four scales in the model's order.

Sources: Kuehn and Gross, arXiv:1105.3662, §2.2 and (17)–(20); phase coordinates derived here. -/
def phaseVelocity (b : Fin 4 → ℝ) : Fin 2 → ℝ := ![b 0 - b 1, b 2 - b 3]

/-- Let a positive reference orbit solve (17), have differentiable and nonzero rates along it,
and return after period `T`, with nonzero relative velocity at time zero. Suppose its normalized
Jacobian depends continuously on time. There exists a principal fundamental matrix of that
linearization whose characteristic polynomial after one period is `(X-1)(X-exp(∫₀ᵀ H(t) dt))`,
where `H=βs(sx-1)-β₁(gx-1)+β₂(gy-1)-βm(my-1)`, also when the second root equals one.

Sources: Kuehn and Gross, arXiv:1105.3662, §2.2 and §3, (21)–(22). -/
theorem floquet_charpoly {r : Rates} {p : ℝ → ℝ × ℝ} {T : ℝ} (hp : r.IsOrbit p)
    (hper : Function.Periodic p T) (ha : ∀ t, r.Admissible (p t)) (hd : ∀ t, r.Regular (p t))
    (hn : phaseVelocity (r.scale (p 0)) ≠ 0)
    (hA : Continuous (fun t ↦ jacobian (r.scale (p t)) (r.elasticity (p t)))) :
    let b := fun t ↦ r.scale (p t)
    let e := fun t ↦ r.elasticity (p t)
    ∃ Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Φ 0 = 1 ∧
      (∀ t, HasDerivAt Φ (jacobian (b t) (e t) * Φ t) t) ∧
      (Φ T).charpoly = (X - 1) * (X - C (Real.exp (∫ t in 0..T,
        b t 0 * (e t 0 - 1) - b t 1 * (e t 1 - 1) + b t 2 * (e t 2 - 1)
          - b t 3 * (e t 3 - 1)))) := by
  intro b e
  let v := fun t ↦ phaseVelocity (b t)
  have hv (t : ℝ) : HasDerivAt v ((jacobian (b t) (e t)).mulVec (v t)) t := by
    have hb := hasDerivAt_pi.mp (scale_hasDerivAt hp t (ha t) (hd t))
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · apply ((hb 0).sub (hb 1)).congr_deriv
      simp [v, phaseVelocity, moduliField, jacobian, b, e, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
    · apply ((hb 2).sub (hb 3)).congr_deriv
      simp [v, phaseVelocity, moduliField, jacobian, b, e, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
  have hr : p T = p 0 := by simpa using hper 0
  obtain ⟨Φ, h0, hΦ, hc⟩ := PlanarFloquet.exists_fundamental_charpoly hA hn
    (congrArg (fun z ↦ phaseVelocity (r.scale z)) hr) hv
  refine ⟨Φ, h0, hΦ, hc.trans ?_⟩
  congr 4
  apply intervalIntegral.integral_congr
  intro t _
  simp [jacobian, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

end GeneralizedPredatorPrey
