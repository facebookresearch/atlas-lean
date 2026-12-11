/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
import Domains.Biology.Dynamics.Logistic
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import MathlibExt.Analysis.ODE.BackwardCoordinateBarriers
import MathlibExt.Analysis.ODE.PlanarLinearization
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strong-competition Lotka–Volterra system

Equilibria, their linear types, exponential stability of the exclusion equilibria, and
backward trapping of the open rectangles on either side of the coexistence equilibrium.
The derivative of the logarithmic orbit ratio fixes the signs in the separatrix equation.
-/

@[expose] public section

noncomputable section

open Set Matrix MathlibExt.Biology.Dynamics.PlanarStability
open MathlibExt.Analysis.ODE

namespace PopulationDynamics.StrongCompetition

/-- With real coefficients `α, β, δ`, the nondimensional field at `(x,y)` is
`(x(1-x-αy), δy(1-y-βx))`. Its ecological state space is the closed nonnegative quadrant.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, equation (2). -/
def field (α β δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 - z.1 - α * z.2), δ * z.2 * (1 - z.2 - β * z.1))

/-- The coordinates `((α-1)/(αβ-1), (β-1)/(αβ-1))` of the coexistence equilibrium when
`α,β > 1` and `δ > 0`. The formula is defined for all real `α,β` using Lean's division.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, Proposition 1. -/
def coexistence (α β : ℝ) : ℝ × ℝ := ((α - 1) / (α * β - 1), (β - 1) / (α * β - 1))

private theorem denom_pos {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) : 0 < α * β - 1 := by
  nlinarith [mul_pos (sub_pos.mpr hα) (sub_pos.mpr hβ)]

private theorem nullclines {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    (coexistence α β).1 + α * (coexistence α β).2 = 1 ∧
    (coexistence α β).2 + β * (coexistence α β).1 = 1 := by
  dsimp [coexistence]
  have hd := (denom_pos hα hβ).ne'
  constructor <;> rw [← mul_div_assoc, ← add_div, div_eq_iff hd] <;> ring

private theorem coexistence_pos {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    0 < (coexistence α β).1 ∧ 0 < (coexistence α β).2 :=
  ⟨div_pos (sub_pos.mpr hα) (denom_pos hα hβ), div_pos (sub_pos.mpr hβ) (denom_pos hα hβ)⟩

/-- For `α,β > 1` and `δ > 0`, a point of the real plane is a zero of the field exactly when
it is `(0,0)`, `(1,0)`, `(0,1)` or `((α-1)/(αβ-1),(β-1)/(αβ-1))`.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, Proposition 1. -/
theorem field_eq_zero_iff {α β δ : ℝ} (hα : 1 < α) (hβ : 1 < β) (hδ : 0 < δ)
    (z : ℝ × ℝ) : field α β δ z = 0 ↔
    z = (0, 0) ∨ z = (1, 0) ∨ z = (0, 1) ∨ z = coexistence α β := by
  obtain ⟨x, y⟩ := z
  obtain ⟨hA, hB⟩ := nullclines hα hβ
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    change x * (1 - x - α * y) = 0 at hx
    change δ * y * (1 - y - β * x) = 0 at hy
    rcases mul_eq_zero.mp hx with hx | hx <;> rcases mul_eq_zero.mp hy with hy | hy
    · exact Or.inl (Prod.ext hx ((mul_eq_zero.mp hy).resolve_left hδ.ne'))
    · have he : y = 1 := by simpa [hx] using (show y = 1 - β * x by linarith)
      exact Or.inr (Or.inr (Or.inl (Prod.ext hx he)))
    · have hy0 := (mul_eq_zero.mp hy).resolve_left hδ.ne'
      exact Or.inr (Or.inl (Prod.ext (by simpa [hy0] using (show x = 1 - α * y by linarith)) hy0))
    · refine Or.inr (Or.inr (Or.inr (Prod.ext ((eq_div_iff (denom_pos hα hβ).ne').2 ?_)
        ((eq_div_iff (denom_pos hα hβ).ne').2 ?_))))
      · linear_combination hx - α * hy
      · linear_combination hy - β * hx
  · rintro (h | h | h | h) <;> rw [h]
    · simp [field]
    · simp [field]
    · simp [field]
    · have h₁ : 1 - (coexistence α β).1 - α * (coexistence α β).2 = 0 := by linarith
      have h₂ : 1 - (coexistence α β).2 - β * (coexistence α β).1 = 0 := by linarith
      simp [field, h₁, h₂]

/-- The Jacobian matrix of the real planar field with coefficients `α,β,δ` at `(x,y)` is
`[[1-2x-αy,-αx],[-δβy,δ(1-2y-βx)]]` in the coordinate basis.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, equation (2) and proof of Proposition 1; entries derived here. -/
def jacobian (α β δ : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - 2 * z.1 - α * z.2, -α * z.1; -δ * β * z.2, δ * (1 - 2 * z.2 - β * z.1)]

/-- For all real `α, β, δ` and states `z,w`, the Fréchet derivative of the field at `z`
applied to `w` is the product of its coordinate Jacobian with `w`.

Sources: derived here from Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, equation (2). -/
theorem fderiv_field_apply (α β δ : ℝ) (z w : ℝ × ℝ) :
    fderiv ℝ (field α β δ) z w =
      ((jacobian α β δ z) 0 0 * w.1 + (jacobian α β δ z) 0 1 * w.2,
       (jacobian α β δ z) 1 0 * w.1 + (jacobian α β δ z) 1 1 * w.2) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have h := (hx.mul ((hx.const_sub 1).sub (hy.const_mul α))).prodMk
    ((hy.const_mul δ).mul ((hy.const_sub 1).sub (hx.const_mul β)))
  change fderiv ℝ _ z w = _
  rw [show fderiv ℝ (field α β δ) z = _ from h.fderiv]
  apply Prod.ext <;> simp [jacobian] <;> ring

/-- For `α,β > 1`, `δ > 0`, the Jacobian has unstable-node type at the origin, stable-node
type at both exclusion equilibria, and saddle type at the coexistence point. These are the
trace–determinant types, allowing repeated real eigenvalues at a node.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, Proposition 1 and Lemma 1. -/
theorem equilibrium_linear_types {α β δ : ℝ} (hα : 1 < α) (hβ : 1 < β) (hδ : 0 < δ) :
    let kind := fun z => linearType (jacobian α β δ z).trace (jacobian α β δ z).det
    kind (0, 0) = .unstableNode ∧ kind (1, 0) = .stableNode ∧ kind (0, 1) = .stableNode ∧
      kind (coexistence α β) = .saddle := by
  dsimp only
  refine ⟨(linearType_of_triangular (M := jacobian α β δ (0, 0)) (Or.inl (by simp [jacobian]))).2.1
    (by simp [jacobian]) (by simpa [jacobian] using hδ),
    (linearType_of_triangular (M := jacobian α β δ (1, 0)) (Or.inr (by simp [jacobian]))).1
      (by norm_num [jacobian])
      (by simpa [jacobian] using mul_neg_of_pos_of_neg hδ (sub_neg.mpr hβ)),
    (linearType_of_triangular (M := jacobian α β δ (0, 1)) (Or.inl (by simp [jacobian]))).1
      (by simpa [jacobian] using sub_neg.mpr hα) (by norm_num [jacobian]; exact hδ), ?_⟩
  obtain ⟨ha, hb⟩ := coexistence_pos hα hβ
  obtain ⟨hA, hB⟩ := nullclines hα hβ
  let A := (coexistence α β).1
  let B := (coexistence α β).2
  change A + α * B = 1 at hA
  change B + β * A = 1 at hB
  change 0 < A at ha
  change 0 < B at hb
  have h₀ : 1 - 2 * A - α * B = -A := by linarith
  have h₁ : 1 - 2 * B - β * A = -B := by linarith
  apply linearType_eq_saddle_iff.mpr
  rw [Matrix.det_fin_two]
  change (1 - 2 * A - α * B) * (δ * (1 - 2 * B - β * A)) - (-α * A) * (-δ * β * B) < 0
  rw [h₀, h₁]
  nlinarith only [mul_pos (mul_pos (mul_pos hδ ha) hb) (denom_pos hα hβ)]

/-- For `α,β > 1` and `δ > 0` both exclusion equilibria are locally exponentially stable:
near either one all forward solutions decay towards it at a uniform exponential rate.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, Proposition 1; the exponential estimate follows by linearization. -/
theorem exclusion_stability {α β δ : ℝ} (hα : 1 < α) (hβ : 1 < β) (hδ : 0 < δ) :
    IsLocallyExponentiallyStable (field α β δ) (1, 0) ∧
      IsLocallyExponentiallyStable (field α β δ) (0, 1) := by
  have stable (z : ℝ × ℝ) (hz : field α β δ z = 0)
      (hn : linearType (jacobian α β δ z).trace (jacobian α β δ z).det = .stableNode) :
      IsLocallyExponentiallyStable (field α β δ) z := by
    have hdiff : DifferentiableAt ℝ (field α β δ) z := by unfold field; fun_prop
    apply PlanarLinearization.isLocallyExponentiallyStable_of_hasFDerivAt hz hdiff.hasFDerivAt
      (fun u v => fderiv_field_apply α β δ z (u,v))
    have hH := (isHurwitz_iff_isLinearlyStable (jacobian α β δ z)).2
      (isLinearlyStable_iff_linearType.2 (Or.inl hn))
    exact hH
  obtain ⟨-, hN, hI, -⟩ := equilibrium_linear_types hα hβ hδ
  exact ⟨stable _ (by simp [field]) hN, stable _ (by simp [field]) hI⟩

/-- If `α,β > 1` and `δ > 0`, put `(A,B)` equal to the coexistence equilibrium. Both
components of the field are positive in `(0,A) × (0,B)` and negative in `(A,∞) × (B,∞)`.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, Lemma 2(2). -/
theorem wedge_signs {α β δ : ℝ} (hα : 1 < α) (hβ : 1 < β) (hδ : 0 < δ) (z : ℝ × ℝ) :
    let c := coexistence α β
    (z ∈ Ioo 0 c.1 ×ˢ Ioo 0 c.2 → 0 < (field α β δ z).1 ∧ 0 < (field α β δ z).2) ∧
    (z ∈ Ioi c.1 ×ˢ Ioi c.2 → (field α β δ z).1 < 0 ∧ (field α β δ z).2 < 0) := by
  obtain ⟨hA, hB⟩ := nullclines hα hβ
  obtain ⟨hA₀, hB₀⟩ := coexistence_pos hα hβ
  have ha := zero_lt_one.trans hα
  have hb := zero_lt_one.trans hβ
  constructor
  · rintro ⟨⟨hx, hxA⟩, hy, hyB⟩
    exact ⟨mul_pos hx (by linarith [mul_lt_mul_of_pos_left hyB ha]),
      mul_pos (mul_pos hδ hy) (by linarith [mul_lt_mul_of_pos_left hxA hb])⟩
  · rintro ⟨hx, hy⟩
    change (coexistence α β).1 < z.1 at hx
    change (coexistence α β).2 < z.2 at hy
    exact ⟨mul_neg_of_pos_of_neg (hA₀.trans hx) (by linarith [mul_lt_mul_of_pos_left hy ha]),
      mul_neg_of_pos_of_neg (mul_pos hδ (hB₀.trans hy))
        (by linarith [mul_lt_mul_of_pos_left hx hb])⟩

private theorem coord_derivatives {z : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt z v t) :
    HasDerivAt (fun r => (z r).1) v.1 t ∧ HasDerivAt (fun r => (z r).2) v.2 t :=
  ⟨(hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h,
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h⟩

private theorem positive_on_interval {f g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t * f t) t) (hb : 0 < f b) :
    ∀ t ∈ Icc a b, 0 < f t := by
  intro t ht
  by_contra! hn
  have hcont : ContinuousOn f (Icc t b) := fun u hu =>
    (hd u ⟨ht.1.trans hu.1, hu.2⟩).continuousAt.continuousWithinAt
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.2 hcont
    (show 0 ∈ Icc (f t) (f b) from ⟨hn, hb.le⟩)
  exact hb.ne' (MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Icc hg hd
    ⟨ht.1.trans hs.1, hs.2⟩ he b (right_mem_Icc.mpr (ht.1.trans ht.2)))

/-- Assume `α,β > 1`, `δ > 0`, and `z` solves the competition ODE at each point of `[a,b]`
(with two-sided derivatives). If `z(b)` is in either open rectangle of Lemma 2, then every
`z(t)` for `a ≤ t ≤ b` is in that same rectangle. The upper-right assertion requires no
global existence in backward time.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, Lemma 2(1). -/
theorem backward_invariant_wedges {α β δ a b : ℝ} (hα : 1 < α) (hβ : 1 < β) (hδ : 0 < δ)
    {z : ℝ → ℝ × ℝ} (hz : ∀ t ∈ Icc a b, HasDerivAt z (field α β δ (z t)) t) :
    let c := coexistence α β
    (z b ∈ Ioo 0 c.1 ×ˢ Ioo 0 c.2 → MapsTo z (Icc a b) (Ioo 0 c.1 ×ˢ Ioo 0 c.2)) ∧
    (z b ∈ Ioi c.1 ×ˢ Ioi c.2 → MapsTo z (Icc a b) (Ioi c.1 ×ˢ Ioi c.2)) := by
  have hc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  constructor
  · rintro ⟨⟨hx, hxA⟩, hy, hyB⟩
    have hxp := positive_on_interval (f := fun t => (z t).1)
      (g := fun t => 1 - (z t).1 - α * (z t).2)
      ((continuousOn_const.sub hc.fst).sub (continuousOn_const.mul hc.snd))
      (fun t ht => by simpa [field, mul_comm] using (coord_derivatives (hz t ht)).1) hx
    have hyp := positive_on_interval (f := fun t => (z t).2)
      (g := fun t => δ * (1 - (z t).2 - β * (z t).1))
      (continuousOn_const.mul ((continuousOn_const.sub hc.snd).sub (continuousOn_const.mul hc.fst)))
      (fun t ht => by
        simpa [field, mul_assoc, mul_left_comm, mul_comm] using (coord_derivatives (hz t ht)).2) hy
    have bound := le_endpoint_of_positive_left_derivatives hc.fst hc.snd (by
      intro t ht leX leY
      have hI := Ioc_subset_Icc_self ht
      obtain ⟨hp, hq⟩ := (wedge_signs hα hβ hδ (z t)).1
        ⟨⟨hxp t hI, leX.trans_lt hxA⟩, hyp t hI, leY.trans_lt hyB⟩
      obtain ⟨fx, fy⟩ := coord_derivatives (hz t hI)
      exact ⟨_, _, hp, hq, fx.hasDerivWithinAt, fy.hasDerivWithinAt⟩)
    intro t ht
    exact ⟨⟨hxp t ht, (bound t ht).1.trans_lt hxA⟩, hyp t ht, (bound t ht).2.trans_lt hyB⟩
  · rintro ⟨hx, hy⟩
    have bound := le_endpoint_of_positive_left_derivatives hc.fst.neg hc.snd.neg (by
      intro t ht leX leY
      have hI := Ioc_subset_Icc_self ht
      obtain ⟨hp, hq⟩ := (wedge_signs hα hβ hδ (z t)).2
        ⟨hx.trans_le (neg_le_neg_iff.mp leX), hy.trans_le (neg_le_neg_iff.mp leY)⟩
      obtain ⟨fx, fy⟩ := coord_derivatives (hz t hI)
      exact ⟨_, _, neg_pos.mpr hp, neg_pos.mpr hq, fx.neg.hasDerivWithinAt,
        fy.neg.hasDerivWithinAt⟩)
    intro t ht
    exact ⟨hx.trans_le (neg_le_neg_iff.mp (bound t ht).1),
      hy.trans_le (neg_le_neg_iff.mp (bound t ht).2)⟩

/-- At a time `t` with `x(t),y(t)>0`, if `(x,y)` solves the competition equation with
real coefficients `α,β,δ`, then `log y-δ log x` has derivative `δ((α-1)y-(β-1)x)`.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, §3.2, time derivative preceding the integral formula. -/
theorem hasDerivAt_log_ratio {α β δ t : ℝ} {z : ℝ → ℝ × ℝ}
    (hz : HasDerivAt z (field α β δ (z t)) t) (hx : 0 < (z t).1) (hy : 0 < (z t).2) :
    HasDerivAt (fun r => Real.log (z r).2 - δ * Real.log (z r).1)
      (δ * ((α - 1) * (z t).2 - (β - 1) * (z t).1)) t := by
  obtain ⟨hx', hy'⟩ := coord_derivatives hz
  apply ((hy'.log hy.ne').sub ((hx'.log hx.ne').const_mul δ)).congr_deriv
  dsimp [field]
  field_simp
  ring

open Filter Topology MathlibExt.Biology.Dynamics.Logistic

/-- When `α,β > 1` and `δ = 1`, let `(A,B)` be the coexistence equilibrium. For every `x > 0`
and real `y`, there is a forward solution from `(x,y)` tending to `(A,B)` if and only if
`y = (B/A)x`. A forward solution here has a two-sided derivative also at time zero. Thus
the positive ray, not either of the open regions on its sides, is the stable set in `x > 0`.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, Theorem 1(2) and §3.2. The scalar difference argument is derived here. -/
theorem equal_growth_stable_set {α β x y : ℝ} (hα : 1 < α) (hβ : 1 < β) (hx : 0 < x) :
    (∃ z : ℝ → ℝ × ℝ, z 0 = (x,y) ∧ IsForwardSolution (field α β 1) z ∧
      Tendsto z atTop (𝓝 (coexistence α β))) ↔
      y = (coexistence α β).2 / (coexistence α β).1 * x := by
  let A := (coexistence α β).1
  let B := (coexistence α β).2
  obtain ⟨hA, hB⟩ := nullclines hα hβ
  obtain ⟨hAp, hBp⟩ := coexistence_pos hα hβ
  change A + α * B = 1 at hA
  change B + β * A = 1 at hB
  change 0 < A at hAp
  change 0 < B at hBp
  have hprop : A * (β - 1) = B * (α - 1) := by linarith
  constructor
  · rintro ⟨z, hz₀, hz, hlim⟩
    let D := fun t : ℝ => A * (z t).2 - B * (z t).1
    let g := fun t : ℝ => 1 - (z t).1 - (z t).2
    have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt D (g t * D t) t := by
      obtain ⟨ux, uy⟩ := coord_derivatives (hz t ht)
      apply ((uy.const_mul A).sub (ux.const_mul B)).congr_deriv
      dsimp only [D, g, field, Prod.fst, Prod.snd]
      linear_combination -(z t).1 * (z t).2 * hprop
    have hxlim : Tendsto (fun t => (z t).1) atTop (𝓝 A) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hylim : Tendsto (fun t => (z t).2) atTop (𝓝 B) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    have hDlim : Tendsto D atTop (𝓝 0) := by
      have h := (hylim.const_mul A).sub (hxlim.const_mul B)
      simpa only [D, show A * B - B * A = 0 by ring] using h
    have hglim : Tendsto g atTop (𝓝 (1 - A - B)) :=
      (tendsto_const_nhds.sub hxlim).sub hylim
    have hgap : 0 < 1 - A - B := by nlinarith [mul_pos (sub_pos.mpr hα) hBp]
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hglim.eventually_const_lt hgap)
    let t₀ := max T 0
    have hder (t : ℝ) (ht : t₀ ≤ t) := (hd t ((le_max_right T 0).trans ht)).pow 2
    have hmon : MonotoneOn (fun t => D t ^ 2) (Ici t₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hs : t₀ ≤ t := interior_subset ht
        change 0 ≤ deriv (D ^ 2) t
        rw [(hder t hs).deriv]
        norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
        have hg := hT t ((le_max_left T 0).trans hs)
        nlinarith only [mul_nonneg (sq_nonneg (D t)) hg.le]
    have hzero : D t₀ = 0 := by
      have hle : D t₀ ^ 2 ≤ 0 := ge_of_tendsto (by simpa using hDlim.pow 2)
        (Filter.eventually_atTop.2 ⟨t₀, fun t ht => hmon le_rfl ht ht⟩)
      nlinarith [sq_nonneg (D t₀)]
    have hcont : ContinuousOn z (Ici 0) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
    have he := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Ici
      (g := g) ((continuousOn_const.sub hcont.fst).sub hcont.snd) hd
      (le_max_right T 0) hzero 0 (by exact le_rfl)
    change A * (z 0).2 - B * (z 0).1 = 0 at he
    rw [hz₀] at he
    change y = B / A * x
    field_simp [hAp.ne']
    linarith
  · intro he
    let u := logistic 1 1 (x / A)
    have hu : 0 < x / A := div_pos hx hAp
    have hU : Tendsto u atTop (𝓝 1) := tendsto_logistic_atTop one_pos hu
    refine ⟨fun t => (A * u t, B * u t), ?_, ?_, ?_⟩
    · simp only [u, logistic_zero _ one_ne_zero, Prod.mk.injEq]
      change y = B / A * x at he
      rw [he]
      constructor <;> field_simp [hAp.ne']
    · intro t ht
      have hd := hasDerivAt_logistic one_ne_zero
        (logistic_denom_pos one_pos hu (Or.inl (show 0 ≤ 1 * t by simpa using ht))).ne'
      apply ((hd.const_mul A).prodMk (hd.const_mul B)).congr_deriv
      change (A * (1 * u t * (1 - u t / 1)), B * (1 * u t * (1 - u t / 1))) = _
      apply Prod.ext <;> dsimp [field]
      · linear_combination A * (u t)^2 * hA
      · linear_combination B * (u t)^2 * hB
    · simpa only [mul_one] using (hU.const_mul A).prodMk_nhds (hU.const_mul B)

/-- If `δ < 1`, an entire strictly positive solution with backward limit `(0,0)` cannot lie
on the graph of a function `s` with `s(0)=0` that is right-differentiable at zero. This
holds for all real interaction coefficients `α,β`. It distinguishes the added endpoint from
the smooth part of the positive separatrix: `d(log y-log x)/dt` tends to `δ-1 < 0` in
backward time, so `y/x` cannot remain bounded there.

Sources: derived here from equation (2) in Fassoni and Braga, *Resilience Analysis for
Competing Populations*, arXiv:1903.06291v3. -/
theorem not_differentiableWithinAt_zero_of_orbit {α β δ : ℝ} (hδ : δ < 1)
    {z : ℝ → ℝ × ℝ} (hz : IsIntegralCurve z (fun _ => field α β δ))
    (hp : ∀ t, 0 < (z t).1 ∧ 0 < (z t).2) (hlim : Tendsto z atBot (𝓝 0))
    {s : ℝ → ℝ} (hs : s 0 = 0) (hgraph : ∀ t, s (z t).1 = (z t).2) :
    ¬ DifferentiableWithinAt ℝ s (Ici 0) 0 := by
  intro hdiff
  let K := derivWithin s (Ici 0) 0
  let L := fun t : ℝ => Real.log (z t).2 - Real.log (z t).1
  let v := fun t : ℝ => δ - 1 + (1 - δ * β) * (z t).1 + (α - δ) * (z t).2
  have hx : Tendsto (fun t => (z t).1) atBot (𝓝 0) :=
    (continuous_fst.continuousAt (x := (0 : ℝ × ℝ))).tendsto.comp hlim
  have hy : Tendsto (fun t => (z t).2) atBot (𝓝 0) :=
    (continuous_snd.continuousAt (x := (0 : ℝ × ℝ))).tendsto.comp hlim
  have hx' : Tendsto (fun t => (z t).1) atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx, .of_forall fun t => (hp t).1⟩
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (lt_irrefl _)).1
    (hdiff.hasDerivWithinAt.mono Ioi_subset_Ici_self)
  have hq : Tendsto (fun t => (z t).2 / (z t).1) atBot (𝓝 K) := by
    apply (hsl.comp hx').congr
    intro t
    simp only [Function.comp_apply, slope_def_field, hgraph, hs, sub_zero]
  have hv : Tendsto v atBot (𝓝 (δ - 1)) := by
    simpa only [v, mul_zero, add_zero] using
      ((tendsto_const_nhds (x := δ - 1)).add (hx.const_mul (1 - δ * β))).add
        (hy.const_mul (α - δ))
  have hd (t : ℝ) : HasDerivAt L (v t) t := by
    obtain ⟨dx, dy⟩ := coord_derivatives (hz t)
    apply ((dy.log (hp t).2.ne').sub (dx.log (hp t).1.ne')).congr_deriv
    dsimp [field, v]
    field_simp [(hp t).1.ne', (hp t).2.ne']
    ring
  let c := (1 - δ) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨b, hb⟩ := eventually_atBot.1 ((hv.eventually_lt_const (show δ - 1 < -c by
    dsimp [c]; linarith)).and (hq.eventually_lt_const (show K < K + 1 by linarith)))
  let M := max (K - L b) 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right (K - L b) 0]
  let a := b - M / c
  have ha : a < b := sub_lt_self b (div_pos hM hc)
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope L v ha
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hdiff' := (div_lt_iff₀ (sub_pos.mpr ha)).mp (he ▸ (hb r hr.2.le).1)
  have hdist : -c * (b - a) = -M := by dsimp [a]; field_simp; ring
  rw [hdist] at hdiff'
  have hlog : L a ≤ (z a).2 / (z a).1 - 1 := by
    dsimp only [L]
    rw [← Real.log_div (hp a).2.ne' (hp a).1.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hp a).2 (hp a).1)
  have hlarge : K - L b < M := by dsimp [M]; linarith [le_max_left (K - L b) 0]
  linarith [(hb a ha.le).2]

end PopulationDynamics.StrongCompetition
