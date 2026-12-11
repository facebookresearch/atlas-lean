/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Finite-time PIN divergence on a ring of cells

In the slow auxin model (St0), a cell's state is `(a, p⁺, p⁻)`: auxin and the PIN
concentrations facing its successor and predecessor. A uniform state can carry a nonzero
circulating flux. The flux cancels out of the auxin equation, but not the PIN equations.
Above the threshold in Supplement §S.3, the clockwise PIN concentration has a finite pole.
-/

@[expose] public section

namespace Domains.Biology.AuxinRing

open Filter Real Set
open scoped Topology

/-- For real diffusion and transport coefficients `D,T`, auxin levels `a,b` and facing PIN
levels `p,q`, the outward flux is `D (a − b) + T (a p − b q)`. This follows the Fick-law
sign in the text before (1a), not the reversed diffusion difference printed in (3a).
Sources: Feller, Farcot & Mazza, PLoS ONE 10:e0118238 (2015), “The flux model”,
https://doi.org/10.1371/journal.pone.0118238. -/
def membraneFlux (D T a b p q : ℝ) : ℝ := D * (a - b) + T * (a * p - b * q)

/-- On a ring of `n + 3` cells with states `(aᵢ,pᵢ⁺,pᵢ⁻)`, put `Jᵢ = aᵢ pᵢ⁺ − aᵢ₊₁ pᵢ₊₁⁻`.
For real uniform production `α`, degradation `β`, insertion `k` and removal `μ`, the slow rates
are `α − β aᵢ + Jᵢ₋₁ − Jᵢ`, `k max(Jᵢ,0)² − μ pᵢ⁺`, and `k max(−Jᵢ₋₁,0)² − μ pᵢ⁻`.
Indices are cyclic; diffusion is zero and active transport has coefficient one.
Sources: Feller, Farcot & Mazza, PLoS ONE 10:e0118238 (2015), (St0) and Supplement §S.3,
https://doi.org/10.1371/journal.pone.0118238.s001. -/
noncomputable def ringField {n : ℕ} (α β k μ : ℝ) (x : Fin (n + 3) → ℝ × ℝ × ℝ)
    (i : Fin (n + 3)) : ℝ × ℝ × ℝ :=
  let J (j : Fin (n + 3)) := membraneFlux 0 1 (x j).1 (x (j + 1)).1 (x j).2.1 (x (j + 1)).2.2
  (α - β * (x i).1 + (J (i - 1) - J i),
    k * max (J i) 0 ^ 2 - μ * (x i).2.1, k * max (-J (i - 1)) 0 ^ 2 - μ * (x i).2.2)

/-- For every real state on a ring of `n + 3` cells and all real rates, intercellular transport
contributes zero to the total auxin rate; only production and degradation remain.
Sources: Feller, Farcot & Mazza, PLoS ONE 10:e0118238 (2015), Supplement §S.2 (sum of (2)),
https://doi.org/10.1371/journal.pone.0118238.s001. -/
theorem sum_auxin_rate {n : ℕ} (α β k μ : ℝ) (x : Fin (n + 3) → ℝ × ℝ × ℝ) :
    ∑ i, (ringField α β k μ x i).1 = ∑ i, (α - β * (x i).1) := by
  let J (j : Fin (n + 3)) := membraneFlux 0 1 (x j).1 (x (j + 1)).1 (x j).2.1 (x (j + 1)).2.2
  change ∑ i, ((α - β * (x i).1) + (J (i - 1) - J i)) = _
  have hsum : ∑ i, J (i - 1) = ∑ i, J i := (Equiv.subRight (1 : Fin (n + 3))).sum_comp J
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, sub_self, add_zero]

private theorem response_smooth : ContDiff ℝ 1 (fun s : ℝ => max s 0 ^ 2) := by
  have hd (s : ℝ) : HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max s 0) s := by
    have hsq (y : ℝ) : HasDerivAt (fun w : ℝ => w ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [max_eq_right hs.le, mul_zero]
      apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hs] with y hy
      simp [max_eq_right hy.le]
    · simp only [max_self, mul_zero]
      have hl : HasDerivWithinAt (fun y : ℝ => max y 0 ^ 2) 0 (Iic 0) 0 := by
        apply (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr_of_mem _ le_rfl
        intro y hy
        simp [max_eq_right (show y ≤ 0 from hy)]
      have hr : HasDerivWithinAt (fun y : ℝ => max y 0 ^ 2) 0 (Ici 0) 0 := by
        apply (show HasDerivWithinAt (fun y : ℝ => y ^ 2) 0 (Ici 0) 0 by
          simpa using (hsq 0).hasDerivWithinAt).congr_of_mem _ le_rfl
        intro y hy
        rw [max_eq_left (show 0 ≤ y from hy)]
      simpa [Iic_union_Ici] using hl.union hr
    · rw [max_eq_left hs.le]
      apply (hsq s).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hs] with y hy
      rw [max_eq_left hy.le]
  refine contDiff_one_iff_deriv.mpr ⟨fun y => (hd y).differentiableAt, ?_⟩
  rw [show deriv (fun y : ℝ => max y 0 ^ 2) = (fun y => 2 * max y 0) from
    funext fun y => (hd y).deriv]
  fun_prop

private theorem field_smooth {n : ℕ} (α β k μ : ℝ) :
    ContDiff ℝ 1 (ringField (n := n) α β k μ) := by
  let J (i : Fin (n + 3)) (x : Fin (n + 3) → ℝ × ℝ × ℝ) :=
    membraneFlux 0 1 (x i).1 (x (i + 1)).1 (x i).2.1 (x (i + 1)).2.2
  have hJ (i : Fin (n + 3)) : ContDiff ℝ 1 (J i) := by dsimp [J, membraneFlux]; fun_prop
  apply contDiff_pi.mpr
  intro i
  have hR := response_smooth.comp (hJ i)
  have hL := response_smooth.comp (hJ (i - 1)).neg
  change ContDiff ℝ 1 (fun x => (α - β * (x i).1 + (J (i - 1) x - J i x),
    k * (max (J i x) 0) ^ 2 - μ * (x i).2.1, k * (max (-J (i - 1) x) 0) ^ 2 - μ * (x i).2.2))
  dsimp only [Function.comp_def] at hR hL
  fun_prop (disch := assumption)

/-- For arbitrary real rates on a ring of `n + 3` cells, two solutions of the quadratic slow
system on `[0,T]` with equal states at zero coincide there. No symmetry or sign assumption is
needed. In particular a uniform solution cannot lose symmetry to another solution.
Sources: Feller, Farcot & Mazza, PLoS ONE 10:e0118238 (2015), Supplement §S.2, uniqueness for
(St0); the unrestricted real-state ring version is derived here,
https://doi.org/10.1371/journal.pone.0118238.s001. -/
theorem ring_solution_unique {n : ℕ} {α β k μ T : ℝ} {x y : ℝ → Fin (n + 3) → ℝ × ℝ × ℝ}
    (hx : IsIntegralCurveOn x (fun _ => ringField α β k μ) (Icc 0 T))
    (hy : IsIntegralCurveOn y (fun _ => ringField α β k μ) (Icc 0 T)) (h₀ : x 0 = y 0) :
    EqOn x y (Icc 0 T) := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hx.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hy.continuousOn))
    (field_smooth (n := n) α β k μ).locallyLipschitz.locallyLipschitzOn
  have right {t : ℝ} (ht : t ∈ Ico 0 T) : Icc 0 T ∈ 𝓝[≥] t :=
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hK) hx.continuousOn
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (right ht))
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hy.continuousOn
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (right ht))
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h₀

/-- The homogeneous ring profile with auxin `a`, removal `μ`, initial clockwise and reverse PIN
`u,v`, and dimensionless gain `m` is `(a,b,b')` with `b' = v exp(−μt)` and
`b = b' + (u − v)/(m − (m − 1) exp(μt))`. The expression is total in Lean (division by zero
is zero); only times strictly before its first pole are used for the supercritical solution.
Sources: Feller, Farcot & Mazza, PLoS ONE 10:e0118238 (2015), Supplement §S.3, closed form,
https://doi.org/10.1371/journal.pone.0118238.s001. -/
noncomputable def ringProfile (a μ u v m t : ℝ) : ℝ × ℝ × ℝ :=
  let b := v * exp (-μ * t)
  (a, b + (u - v) / (m - (m - 1) * exp (μ * t)), b)

private theorem pole_facts {μ m : ℝ} (hμ : 0 < μ) (hm : 1 < m) :
    let δ := log (m / (m - 1)) / μ
    0 < δ ∧ m - (m - 1) * exp (μ * δ) = 0 ∧
      ∀ t < δ, 0 < m - (m - 1) * exp (μ * t) := by
  dsimp only
  have h₁ : 0 < m - 1 := sub_pos.mpr hm
  have hr : 1 < m / (m - 1) := (lt_div_iff₀ h₁).2 (by linarith)
  have he : exp (μ * (log (m / (m - 1)) / μ)) = m / (m - 1) := by
    rw [show μ * (log (m / (m - 1)) / μ) = log (m / (m - 1)) by field_simp, exp_log (by linarith)]
  have cancel : (m - 1) * (m / (m - 1)) = m := by field_simp
  refine ⟨div_pos (log_pos hr) hμ, ?_, fun t ht => ?_⟩
  · rw [he, cancel, sub_self]
  · have h := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht hμ)) h₁
    rw [he, cancel] at h
    linarith

private theorem gap_deriv {μ k a q m t : ℝ} (hq : 0 < q) (hgain : k * a ^ 2 * q = μ * m)
    (hd : 0 < m - (m - 1) * exp (μ * t)) :
    let g := fun s => q / (m - (m - 1) * exp (μ * s))
    HasDerivAt g (k * a ^ 2 * (g t) ^ 2 - μ * g t) t := by
  have he : HasDerivAt (fun s => exp (μ * s)) (exp (μ * t) * μ) t := by
    simpa using ((hasDerivAt_id t).const_mul μ).exp
  have h := (hasDerivAt_const t q).div ((he.const_mul (m - 1)).const_sub m) hd.ne'
  apply h.congr_deriv
  rw [show k * a ^ 2 = μ * m / q from (eq_div_iff hq.ne').2 hgain]
  dsimp
  field_simp [hd.ne', hq.ne']
  ring

/-- **Finite-time PIN divergence on a ring.** For `n + 3` cells, take positive uniform auxin
production `α` and degradation `β`, PIN insertion `λ`, removal `μ` and production/degradation
ratio `αp / βp > 0`. Start each cell with `a = α/β` and PIN levels `u,v` with `v ≥ 0` and
`u − v > 1/(a² c)`, where `k = λ (αp/βp)` and `c = k/μ`. Set `m = a² c (u − v)`.
The explicitly homogeneous profile starts at `(a,u,v)` and solves the full quadratic slow ring
system on `[0,δ)`, where `δ = log(m/(m−1))/μ > 0`. At every cell its clockwise PIN tends to
positive infinity from the left at `δ`, precluding a continuous extension across `δ`.
Sources: Feller, Farcot & Mazza, PLoS ONE 10:e0118238 (2015), Supplement §S.3,
https://doi.org/10.1371/journal.pone.0118238.s001. -/
theorem quadratic_ring_blowup (n : ℕ) {α β lambda αp βp μ u v : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lambda) (hr : 0 < αp / βp) (hμ : 0 < μ) (hv : 0 ≤ v)
    (hgap : 1 / ((α / β) ^ 2 * (lambda * (αp / βp) / μ)) < u - v) :
    let a := α / β
    let k := lambda * (αp / βp)
    let m := a ^ 2 * (k / μ) * (u - v)
    let δ := log (m / (m - 1)) / μ
    let x : ℝ → Fin (n + 3) → ℝ × ℝ × ℝ := fun t _ => ringProfile a μ u v m t
    0 < δ ∧ x 0 = (fun _ => (a, u, v)) ∧
      IsIntegralCurveOn x (fun _ => ringField α β k μ) (Ico 0 δ) ∧
      ∀ i, Tendsto (fun t => (x t i).2.1) (𝓝[<] δ) atTop := by
  let a := α / β
  let k := lambda * (αp / βp)
  let m := a ^ 2 * (k / μ) * (u - v)
  let δ := log (m / (m - 1)) / μ
  let d := fun t => m - (m - 1) * exp (μ * t)
  let g := fun t => (u - v) / d t
  let b := fun t => v * exp (-μ * t)
  have ha : 0 < a := div_pos hα hβ
  have hk : 0 < k := mul_pos hlam hr
  have hac : 0 < a ^ 2 * (k / μ) := by positivity
  have hq : 0 < u - v := lt_trans (one_div_pos.mpr hac) hgap
  have hm : 1 < m := by simpa only [m, mul_comm (u - v)] using (div_lt_iff₀ hac).1 hgap
  have hgain : k * a ^ 2 * (u - v) = μ * m := by dsimp [m]; field_simp
  obtain ⟨hδ, hzero, hpos⟩ := pole_facts hμ hm
  refine ⟨hδ, ?_, ?_, ?_⟩
  · funext i
    simp [ringProfile]
  · intro t ht
    have hd : 0 < d t := hpos t ht.2
    have hg : 0 < g t := div_pos hq hd
    have hg' : HasDerivAt g (k * a ^ 2 * (g t) ^ 2 - μ * g t) t := gap_deriv hq hgain hd
    have hb : HasDerivAt b (-μ * b t) t := by
      have he := (((hasDerivAt_id t).const_mul (-μ)).exp).const_mul v
      apply he.congr_deriv
      dsimp [b]; ring
    have hJ : membraneFlux 0 1 a a (b t + g t) (b t) = a * g t := by dsimp [membraneFlux]; ring
    have hprod : β * a = α := by dsimp [a]; field_simp
    apply HasDerivAt.hasDerivWithinAt
    apply hasDerivAt_pi.mpr
    intro i
    apply ((hasDerivAt_const t a).prodMk ((hb.add hg').prodMk hb)).congr_deriv
    change (_, _, _) = ringField α β k μ (fun _ => (a, b t + g t, b t)) i
    simp only [ringField, hJ, sub_self, add_zero, hprod,
      max_eq_left (mul_pos ha hg).le, max_eq_right (neg_nonpos.mpr (mul_pos ha hg).le)]
    congr 1 <;> congr 1 <;> ring
  · intro i
    have hz : Tendsto d (𝓝[<] δ) (𝓝 (d δ)) := by
      apply ContinuousWithinAt.tendsto
      exact (by fun_prop : Continuous d).continuousWithinAt
    have hz' : Tendsto d (𝓝[<] δ) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [show d δ = 0 from hzero] using hz
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hpos t ht
    have hg : Tendsto g (𝓝[<] δ) atTop := by
      simpa only [g, div_eq_mul_inv, Function.comp_def] using
        tendsto_const_nhds.pos_mul_atTop hq (tendsto_inv_nhdsGT_zero.comp hz')
    apply tendsto_atTop_mono (g := fun t => b t + g t) _ hg
    intro t
    exact le_add_of_nonneg_left (mul_nonneg hv (exp_pos _).le)

end Domains.Biology.AuxinRing
