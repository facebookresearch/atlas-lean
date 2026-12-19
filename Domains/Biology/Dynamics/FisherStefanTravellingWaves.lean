/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.PlanarShooting.LogisticProfile
public import Domains.Biology.Dynamics.FisherKPP
public import Domains.Biology.Dynamics.FisherKPPClassification
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.PlanarShooting.Lemma

/-! # Invading and receding Fisher–Stefan travelling waves

A Fisher–Stefan wave of speed `c` is a solution of `U'' + c U' + U (1 - U) = 0` on `z < 0` whose
phase-plane orbit `(U, U')` leaves the saddle `(1, 0)` at `-∞`, stays in the strip
`{0 < U < 1, U' < 0}`, and reaches the edge `U = 0` at `z = 0` with negative slope; the Stefan
condition `c = -κ U'(0)` then fixes the parameter `κ`.

## Main result

* `exists_fisherStefanWave_iff`: a wave of speed `c` exists, for some `κ`, exactly when `c < 2`,
  and `κ = -c / U'(0)` has the sign of `c`.

## Proof

* **No wave for `c ≥ 2`.** With `μ = c / 2`, the quantity `g = U' + μ U` tends to `μ > 0` at
  `-∞` and is negative at the edge. At the first point where `g ≤ 0`, the profile equation gives
  `g' = -μ g + U (c² / 4 - 1 + U) > 0`, which is impossible for a function that has just come
  down to a nonpositive value. This is the trapping-triangle argument for Fisher–KPP fronts
  (`MathlibExt.Analysis.ODE.PlanarShooting.mapsTo_trappingTriangle_Icc`) read backwards from the
  edge.
* **A wave for every `c < 2`.** The unstable branch of `(1, 0)`
  (`MathlibExt.Analysis.ODE.PlanarShooting.exists_unstableBranch`) is continued by the maximal
  solution of the planar system (`ode_maximal_solution_exit_compact`). Let `τ` be the supremum
  of the times up to which the orbit stays in `{0 < U, U' < 0}`. The energy `U' + c U + z / 4`
  is nondecreasing, so the orbit stays in a compact box up to any finite time and `τ` lies in the
  domain of the maximal solution, if it is finite. It is finite: otherwise `U` decreases to a
  limit, the energy `U' + c U` forces that limit to be `0`, and the glued global profile is a
  front from `1` to `0`, which `MathlibExt.Biology.Dynamics.FisherKPP.not_tendsto_of_nonpos`
  (for `c ≤ 0`) and `not_eventually_pos_of_sq_lt` (for `0 < c < 2`) exclude. At `τ` the orbit
  cannot leave through `U' = 0` with `U > 0`, where `U'' = -U (1 - U) < 0`; and it cannot reach
  the equilibrium `(0, 0)` in finite time, because `(U² + U'²) e^{(2|c| + 1) z}` is
  nondecreasing. So `U(τ) = 0 < -U'(τ)`, and the translate by `τ` is the wave.
* **The Stefan parameter.** `c = -κ U'(0)` with `U'(0) < 0`.

## References

* M. El-Hachem, S. W. McCue and M. J. Simpson, "Invading and receding sharp-fronted travelling
  waves", Bulletin of Mathematical Biology (2021), doi:10.1007/s11538-021-00862-y: the source of
  the statement, with the locators given in the theorem's docstring. The proof above is derived
  here from the repository's phase-plane results.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.FisherStefanTravellingWavesWanted

open Filter Topology Set

/-- A nondimensional Fisher–Stefan wave on `z ≤ 0`, with speed `c` and Stefan
parameter `κ`. The derivative equations are those of
`MathlibExt.Biology.Dynamics.FisherKPP.IsWaveProfile` with `D = r = 1`,
restricted to `z < 0`, and `0 < U z < 1` and `V z < 0` for every `z < 0`.
The orbit approaches the saddle `(1, 0)` at `-∞` and reaches `U 0 = 0`,
where `V 0 < 0` is the left derivative of `U` and `V` is continuous from the left.
The Stefan condition is `c = -κ * V 0`.
Values of `U` and `V` on `z > 0` are unrestricted. -/
def IsFisherStefanWave (c κ : ℝ) (U V : ℝ → ℝ) : Prop :=
  (∀ z < 0, HasDerivAt U (V z) z ∧
    HasDerivAt V (-(c * V z) - U z * (1 - U z)) z) ∧
  (∀ z < 0, 0 < U z ∧ U z < 1 ∧ V z < 0) ∧
  Tendsto U atBot (𝓝 1) ∧ Tendsto V atBot (𝓝 0) ∧
  U 0 = 0 ∧ HasDerivWithinAt U (V 0) (Set.Iic 0) 0 ∧
  ContinuousWithinAt V (Set.Iic 0) 0 ∧ V 0 < 0 ∧ c = -κ * V 0

/-- A function with nonnegative derivative at every point of a convex set is monotone on it. -/
private lemma monotoneOn_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (h : ∀ t ∈ s, 0 ≤ f' t) : MonotoneOn f s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => h t (interior_subset ht)

/-- A function with nonpositive derivative at every point of a convex set is antitone on it. -/
private lemma antitoneOn_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (h : ∀ t ∈ s, f' t ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_hasDerivWithinAt_nonpos hs
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => h t (interior_subset ht)

/-- If `f t < f a` just to the left of `a`, then `f'(a) ≥ 0`. -/
private lemma deriv_nonneg_of_left {f : ℝ → ℝ} {f' a : ℝ} (hd : HasDerivAt f f' a)
    (h : ∀ᶠ t in 𝓝[<] a, f t < f a) : 0 ≤ f' := by
  by_contra hneg
  replace hneg := not_le.1 hneg
  have hs : Tendsto (slope f a) (𝓝[<] a) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun t ht => ne_of_lt ht)
  obtain ⟨t, ht, hft, hlt⟩ :=
    ((hs.eventually (gt_mem_nhds hneg)).and (h.and self_mem_nhdsWithin)).exists
  rw [slope_def_field] at ht
  have : 0 < (f t - f a) / (t - a) :=
    div_pos_of_neg_of_neg (by linarith) (by have : t < a := hlt; linarith)
  linarith

/-- If `f a < f t` just to the left of `a`, then `f'(a) ≤ 0`. -/
private lemma deriv_nonpos_of_left {f : ℝ → ℝ} {f' a : ℝ} (hd : HasDerivAt f f' a)
    (h : ∀ᶠ t in 𝓝[<] a, f a < f t) : f' ≤ 0 := by
  have := deriv_nonneg_of_left hd.neg (h.mono fun t ht => neg_lt_neg ht)
  linarith

private lemma hasDerivAt_fst_comp {x : ℝ → ℝ × ℝ} {x' : ℝ × ℝ} {z : ℝ} (h : HasDerivAt x x' z) :
    HasDerivAt (fun t => (x t).1) x'.1 z :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z h

private lemma hasDerivAt_snd_comp {x : ℝ → ℝ × ℝ} {x' : ℝ × ℝ} {z : ℝ} (h : HasDerivAt x x' z) :
    HasDerivAt (fun t => (x t).2) x'.2 z :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z h

/-- `-(c u) ≤ |c|` for `0 ≤ u ≤ 1`. -/
private lemma neg_mul_le_abs {c u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : -(c * u) ≤ |c| := by
  nlinarith [mul_nonneg (by linarith [neg_abs_le c] : 0 ≤ |c| + c) h0,
    mul_nonneg (abs_nonneg c) (by linarith : 0 ≤ 1 - u)]

/-- **No Fisher–Stefan wave at speeds `c ≥ 2`.** -/
private theorem not_isFisherStefanWave_of_two_le {c κ : ℝ} {U V : ℝ → ℝ} (hc : 2 ≤ c)
    (h : IsFisherStefanWave c κ U V) : False := by
  obtain ⟨hode, hq, hU, hV, hU0, hUd0, hV0c, hV0, -⟩ := h
  have hμpos : 0 < c / 2 := by linarith
  set g : ℝ → ℝ := fun z => V z + c / 2 * U z with hg
  have hglim : Tendsto g atBot (𝓝 (c / 2)) := by
    have := hV.add (hU.const_mul (c / 2))
    simpa [hg] using this
  have hg0 : g 0 < 0 := by simp only [hg, hU0, mul_zero, add_zero]; exact hV0
  have hgcontOn : ContinuousOn g (Iic 0) := fun z hz => by
    rcases (mem_Iic.1 hz).lt_or_eq with h | rfl
    · exact ((hode z h).2.continuousAt.add
        ((hode z h).1.continuousAt.const_mul (c / 2))).continuousWithinAt
    · exact hV0c.add (hUd0.continuousWithinAt.const_mul (c / 2))
  obtain ⟨Z, hZ⟩ := eventually_atBot.1 (hglim.eventually (lt_mem_nhds hμpos))
  set S : Set ℝ := Iic 0 ∩ g ⁻¹' Iic 0 with hS
  have h0S : (0 : ℝ) ∈ S := by
    rw [hS]; exact ⟨mem_Iic.2 le_rfl, mem_preimage.2 (mem_Iic.2 hg0.le)⟩
  have hSbdd : BddBelow S := ⟨Z, fun z hz => le_of_not_gt fun h => (hZ z h.le).not_ge hz.2⟩
  have hSclosed : IsClosed S := hgcontOn.preimage_isClosed_of_isClosed isClosed_Iic isClosed_Iic
  set z₁ := sInf S with hz₁
  have hz₁S : z₁ ∈ S := hSclosed.csInf_mem ⟨0, h0S⟩ hSbdd
  have hz₁le : z₁ ≤ 0 := hz₁S.1
  have hpos : ∀ z < z₁, 0 < g z := fun z hz => by
    by_contra hneg
    exact (not_le.2 hz) (csInf_le hSbdd ⟨hz.le.trans hz₁le, not_lt.1 hneg⟩)
  have hz₁neg : z₁ < 0 := by
    rcases hz₁le.lt_or_eq with h | h
    · exact h
    exfalso
    have hlim : Tendsto g (𝓝[<] 0) (𝓝 (g 0)) :=
      ((hgcontOn 0 (mem_Iic.2 le_rfl)).mono Iio_subset_Iic_self).tendsto
    have : 0 ≤ g 0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun z hz =>
      (hpos z (by rw [h]; exact hz)).le)
    linarith
  obtain ⟨hu1, hu2, -⟩ := hq z₁ hz₁neg
  have hgd : HasDerivAt g (-(c * V z₁) - U z₁ * (1 - U z₁) + c / 2 * V z₁) z₁ :=
    (hode z₁ hz₁neg).2.add ((hode z₁ hz₁neg).1.const_mul (c / 2))
  have hle : -(c * V z₁) - U z₁ * (1 - U z₁) + c / 2 * V z₁ ≤ 0 :=
    deriv_nonpos_of_left hgd (eventually_nhdsWithin_of_forall fun z hz =>
      lt_of_le_of_lt hz₁S.2 (hpos z hz))
  have hgz : V z₁ + c / 2 * U z₁ ≤ 0 := hz₁S.2
  have hc4 : 4 ≤ c ^ 2 := by nlinarith
  nlinarith [mul_nonneg hμpos.le (by linarith : 0 ≤ -(V z₁ + c / 2 * U z₁)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ c ^ 2 / 4 - 1) hu1.le, mul_pos hu1 hu1]

/-- **A Fisher–Stefan wave at every speed `c < 2`.** -/
private theorem exists_isFisherStefanWave_of_lt_two {c : ℝ} (hc : c < 2) :
    ∃ (κ : ℝ) (U V : ℝ → ℝ), IsFisherStefanWave c κ U V := by
  obtain ⟨U₀, V₀, hode₀', hq₀, hU₀, hV₀, -⟩ :=
    MathlibExt.Analysis.ODE.PlanarShooting.exists_unstableBranch (D := 1) (r := 1)
      one_pos one_pos c
  have hode₀ : ∀ z < 0, HasDerivAt U₀ (V₀ z) z ∧
      HasDerivAt V₀ (-(c * V₀ z) - U₀ z * (1 - U₀ z)) z := fun z hz =>
    ⟨(hode₀' z hz).1, (hode₀' z hz).2.congr_deriv (by ring)⟩
  -- the maximal solution through the branch at `z₀ = -1`
  set z₀ : ℝ := -1 with hz₀def
  have hz₀ : z₀ < 0 := by norm_num [hz₀def]
  set G : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, -(c * p.2) - p.1 * (1 - p.1)) with hG
  have hGC : ContDiff ℝ 1 G := by rw [hG]; fun_prop
  obtain ⟨I, x, hx0, hIo, hz₀I, hIcc, hxd, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (fun p => G p.2) z₀ (U₀ z₀, V₀ z₀) isOpen_univ trivial
      (hGC.continuous.comp continuous_snd).continuousOn fun p _ => by
        obtain ⟨K, s, hs, hK⟩ := hGC.locallyLipschitz p.2
        exact ⟨K, univ ×ˢ s, prod_mem_nhds univ_mem hs,
          fun t x y hx hy => hK.dist_le_mul x hx.1.2 y hy.1.2⟩
  set u : ℝ → ℝ := fun t => (x t).1 with hu
  set v : ℝ → ℝ := fun t => (x t).2 with hv
  have hodex : ∀ t ∈ I, HasDerivAt u (v t) t ∧
      HasDerivAt v (-(c * v t) - u t * (1 - u t)) t :=
    fun t ht => ⟨hasDerivAt_fst_comp (hxd t ht).2, hasDerivAt_snd_comp (hxd t ht).2⟩
  have hu0 : u z₀ = U₀ z₀ := by simp [hu, hx0]
  have hv0 : v z₀ = V₀ z₀ := by simp [hv, hx0]
  obtain ⟨hU₀pos, hU₀lt, hV₀neg⟩ := hq₀ z₀ hz₀
  have huz₀ : 0 < u z₀ := by rw [hu0]; exact hU₀pos
  have hvz₀ : v z₀ < 0 := by rw [hv0]; exact hV₀neg
  have hu1 : u z₀ < 1 := by rw [hu0]; exact hU₀lt
  have hIge : ∀ t ∈ I, z₀ ≤ t → Icc z₀ t ⊆ I := fun t ht _ => hIcc z₀ hz₀I t ht
  -- the energy `v + c u + z / 4` is nondecreasing
  have hF : ∀ t ∈ I, z₀ ≤ t → v z₀ + c * u z₀ + z₀ / 4 ≤ v t + c * u t + t / 4 := by
    intro t ht hzt
    have hmono : MonotoneOn (fun s => v s + c * u s + s / 4) (Icc z₀ t) :=
      monotoneOn_of_hasDerivAt (convex_Icc _ _)
        (fun s hs => ((hodex s (hIge t ht hzt hs)).2.add
          ((hodex s (hIge t ht hzt hs)).1.const_mul c)).add ((hasDerivAt_id' s).div_const 4))
        (fun s _ => by nlinarith [sq_nonneg (u s - 1 / 2)])
    exact hmono ⟨le_rfl, hzt⟩ ⟨hzt, le_rfl⟩ hzt
  -- where `v ≤ 0`, `u` is antitone, hence below `u z₀ < 1`
  have hanti : ∀ t ∈ I, z₀ ≤ t → (∀ s ∈ Icc z₀ t, v s ≤ 0) → AntitoneOn u (Icc z₀ t) :=
    fun t ht hzt hvs => antitoneOn_of_hasDerivAt (convex_Icc _ _)
      (fun s hs => (hodex s (hIge t ht hzt hs)).1) hvs
  have hulow : ∀ t ∈ I, z₀ ≤ t → (∀ s ∈ Icc z₀ t, v s ≤ 0) → u t < 1 := fun t ht hzt hvs =>
    lt_of_le_of_lt (hanti t ht hzt hvs ⟨le_rfl, hzt⟩ ⟨hzt, le_rfl⟩ hzt) hu1
  -- the times up to which the orbit stays in `{0 < u, v < 0}`
  set A : Set ℝ := {t | z₀ ≤ t ∧ t ∈ I ∧ ∀ s ∈ Icc z₀ t, 0 < u s ∧ v s < 0} with hA
  have hz₀A : z₀ ∈ A := ⟨le_rfl, hz₀I, fun s hs => by
    rw [show s = z₀ from le_antisymm hs.2 hs.1]; exact ⟨huz₀, hvz₀⟩⟩
  have hgood : ∀ t, z₀ ≤ t → (∃ a ∈ A, t ≤ a) → t ∈ I ∧ 0 < u t ∧ v t < 0 :=
    fun t hzt ⟨a, ha, hta⟩ => ⟨hIcc z₀ hz₀I a ha.2.1 ⟨hzt, hta⟩, ha.2.2 t ⟨hzt, hta⟩⟩
  -- the glued profile: the branch before `z₀`, the maximal solution after
  set Ug : ℝ → ℝ := fun t => if t < z₀ then U₀ t else u t with hUg
  set Vg : ℝ → ℝ := fun t => if t < z₀ then V₀ t else v t with hVg
  have hglue : ∀ t, (t < z₀ ∨ t ∈ I) → HasDerivAt Ug (Vg t) t ∧
      HasDerivAt Vg (-(c * Vg t) - Ug t * (1 - Ug t)) t := by
    intro t ht
    rcases lt_trichotomy t z₀ with h | h | h
    · have hev : ∀ᶠ s in 𝓝 t, s < z₀ := eventually_lt_nhds h
      have hUe : Ug =ᶠ[𝓝 t] U₀ := hev.mono fun s hs => by simp only [hUg, ite_eq_left hs]
      have hVe : Vg =ᶠ[𝓝 t] V₀ := hev.mono fun s hs => by simp only [hVg, ite_eq_left hs]
      obtain ⟨h1, h2⟩ := hode₀ t (h.trans hz₀)
      rw [hUe.eq_of_nhds, hVe.eq_of_nhds]
      exact ⟨h1.congr_of_eventuallyEq hUe, h2.congr_of_eventuallyEq hVe⟩
    · rw [h]
      have hvz : Vg z₀ = v z₀ := by simp only [hVg, lt_irrefl, ite_false]
      have huz : Ug z₀ = u z₀ := by simp only [hUg, lt_irrefl, ite_false]
      obtain ⟨h1, h2⟩ := hode₀ z₀ hz₀
      obtain ⟨k1, k2⟩ := hodex z₀ hz₀I
      rw [hvz, huz]
      constructor
      · have hl : HasDerivWithinAt Ug (v z₀) (Iic z₀) z₀ := by
          have h1' : HasDerivWithinAt U₀ (v z₀) (Iic z₀) z₀ := by
            rw [hv0]; exact h1.hasDerivWithinAt
          refine h1'.congr (fun s hs => ?_) (by rw [huz, hu0])
          rcases (mem_Iic.1 hs).lt_or_eq with h' | h'
          · simp only [hUg, ite_eq_left h']
          · rw [h', huz, hu0]
        have hr : HasDerivWithinAt Ug (v z₀) (Ici z₀) z₀ :=
          k1.hasDerivWithinAt.congr
            (fun s hs => by simp only [hUg, ite_eq_right (not_lt.2 (mem_Ici.1 hs))]) huz
        have := hl.union hr
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
      · have hl : HasDerivWithinAt Vg (-(c * v z₀) - u z₀ * (1 - u z₀)) (Iic z₀) z₀ := by
          have h2' : HasDerivWithinAt V₀ (-(c * v z₀) - u z₀ * (1 - u z₀)) (Iic z₀) z₀ := by
            rw [hv0, hu0]; exact h2.hasDerivWithinAt
          refine h2'.congr (fun s hs => ?_) (by rw [hvz, hv0])
          rcases (mem_Iic.1 hs).lt_or_eq with h' | h'
          · simp only [hVg, ite_eq_left h']
          · rw [h', hvz, hv0]
        have hr : HasDerivWithinAt Vg (-(c * v z₀) - u z₀ * (1 - u z₀)) (Ici z₀) z₀ :=
          k2.hasDerivWithinAt.congr
            (fun s hs => by simp only [hVg, ite_eq_right (not_lt.2 (mem_Ici.1 hs))]) hvz
        have := hl.union hr
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · have htI : t ∈ I := ht.resolve_left (not_lt.2 h.le)
      have hev : ∀ᶠ s in 𝓝 t, z₀ < s := eventually_gt_nhds h
      have hUe : Ug =ᶠ[𝓝 t] u :=
        hev.mono fun s hs => by simp only [hUg, ite_eq_right (not_lt.2 hs.le)]
      have hVe : Vg =ᶠ[𝓝 t] v :=
        hev.mono fun s hs => by simp only [hVg, ite_eq_right (not_lt.2 hs.le)]
      obtain ⟨k1, k2⟩ := hodex t htI
      rw [hUe.eq_of_nhds, hVe.eq_of_nhds]
      exact ⟨k1.congr_of_eventuallyEq hUe, k2.congr_of_eventuallyEq hVe⟩
  have hUgbot : Tendsto Ug atBot (𝓝 1) :=
    hU₀.congr' ((eventually_lt_atBot z₀).mono fun t ht => by simp only [hUg, ite_eq_left ht])
  -- the orbit leaves `{0 < u, v < 0}` in finite time
  have hbdd : BddAbove A := by
    by_contra hnb
    rw [not_bddAbove_iff] at hnb
    have hall : ∀ t, z₀ ≤ t → t ∈ I ∧ 0 < u t ∧ v t < 0 := fun t hzt => by
      obtain ⟨a, ha, hta⟩ := hnb t
      exact hgood t hzt ⟨a, ha, hta.le⟩
    have hantiI : AntitoneOn u (Ici z₀) := antitoneOn_of_hasDerivAt (convex_Ici _)
      (fun s hs => (hodex s (hall s hs).1).1) fun s hs => (hall s hs).2.2.le
    have huI1 : ∀ s, z₀ ≤ s → u s ≤ u z₀ := fun s hs =>
      hantiI (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    have hutop : Tendsto u atTop (𝓝 0) := by
      set ũ : ℝ → ℝ := fun t => u (max t z₀) with hũ
      have hũa : Antitone ũ := fun a b hab =>
        hantiI (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _))
          (max_le_max hab le_rfl)
      have hũb : BddBelow (range ũ) :=
        ⟨0, by rintro _ ⟨t, rfl⟩; exact (hall _ (le_max_right _ _)).2.1.le⟩
      have hlim := tendsto_atTop_ciInf hũa hũb
      set L := ⨅ t, ũ t with hL
      have hLle : ∀ s, z₀ ≤ s → L ≤ u s := fun s hs => by
        have := ciInf_le hũb s
        simp only [hũ, max_eq_left hs] at this
        exact this
      have hL0 : 0 ≤ L := le_ciInf fun t => (hall _ (le_max_right _ _)).2.1.le
      have hLeq : L = 0 := by
        by_contra hne
        have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
        set m := L * (1 - u z₀) with hm
        have hmpos : 0 < m := mul_pos hLpos (by linarith)
        -- `v + c u + m z` is antitone on `[z₀, ∞)`
        have hEanti : AntitoneOn (fun s => v s + c * u s + m * s) (Ici z₀) :=
          antitoneOn_of_hasDerivAt (convex_Ici _)
            (fun s hs => ((hodex s (hall s hs).1).2.add
              ((hodex s (hall s hs).1).1.const_mul c)).add ((hasDerivAt_id' s).const_mul m))
            (fun s hs => by
              have h1 := hLle s hs
              have h2 := huI1 s hs
              nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ 1 - u s),
                mul_nonneg hL0 (by linarith : 0 ≤ u z₀ - u s)])
        set B := v z₀ + c * u z₀ + m * z₀ + |c| with hB
        set T := max z₀ ((B + 1) / m) with hT
        have hT0 : z₀ ≤ T := le_max_left _ _
        have hvT : ∀ s, T ≤ s → v s ≤ -1 := fun s hs => by
          have hzs : z₀ ≤ s := hT0.trans hs
          have h1 : v s + c * u s + m * s ≤ v z₀ + c * u z₀ + m * z₀ :=
            hEanti (mem_Ici.2 le_rfl) (mem_Ici.2 hzs) hzs
          have hcu := neg_mul_le_abs (c := c) (hall s hzs).2.1.le ((huI1 s hzs).trans hu1.le)
          have hms : (B + 1) / m ≤ s := (le_max_right _ _).trans hs
          have : B + 1 ≤ s * m := (div_le_iff₀ hmpos).1 hms
          linarith
        have hanti2 : AntitoneOn (fun s => u s + s) (Ici T) := antitoneOn_of_hasDerivAt
          (convex_Ici _) (fun s hs => (hodex s (hall s (hT0.trans hs)).1).1.add (hasDerivAt_id' s))
          (fun s hs => by linarith [hvT s hs])
        have h3 : u (T + 2) + (T + 2) ≤ u T + T :=
          hanti2 (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith)) (by linarith)
        have h4 : u T ≤ 1 := (huI1 T hT0).trans hu1.le
        have h5 : 0 < u (T + 2) := (hall _ (by linarith)).2.1
        linarith
      rw [hLeq] at hlim
      exact hlim.congr' ((eventually_ge_atTop z₀).mono fun t ht => by
        simp only [hũ, max_eq_left ht])
    have hW : MathlibExt.Biology.Dynamics.FisherKPP.IsWaveProfile 1 1 c Ug Vg := fun t => by
      have ht : t < z₀ ∨ t ∈ I := by
        rcases lt_or_ge t z₀ with h | h
        · exact Or.inl h
        · exact Or.inr (hall t h).1
      obtain ⟨h1, h2⟩ := hglue t ht
      exact ⟨h1, h2.congr_deriv (by ring)⟩
    have hUgtop : Tendsto Ug atTop (𝓝 0) := hutop.congr'
      ((eventually_ge_atTop z₀).mono fun t ht => by simp only [hUg, ite_eq_right (not_lt.2 ht)])
    rcases le_or_gt c 0 with hc0 | hc0
    · exact MathlibExt.Biology.Dynamics.FisherKPP.not_tendsto_of_nonpos one_pos one_pos hc0 hW
        hUgbot hUgtop
    · exact MathlibExt.Biology.Dynamics.FisherKPP.not_eventually_pos_of_sq_lt one_pos one_pos
        (by nlinarith) hW hUgtop ((eventually_ge_atTop z₀).mono fun t ht => by
          simp only [hUg, ite_eq_right (not_lt.2 ht)]; exact (hall t ht).2.1)
  -- the exit time `τ`
  set τ := sSup A with hτ
  have hz₀τ : z₀ ≤ τ := le_csSup hbdd hz₀A
  have hbelow : ∀ t, z₀ ≤ t → t < τ → t ∈ I ∧ 0 < u t ∧ v t < 0 := fun t hzt htτ => by
    obtain ⟨a, ha, hta⟩ := exists_lt_of_lt_csSup ⟨z₀, hz₀A⟩ htτ
    exact hgood t hzt ⟨a, ha, hta.le⟩
  -- `τ` lies in the domain of the maximal solution
  have hτI : τ ∈ I := by
    by_contra hτI
    set B := v z₀ + c * u z₀ + z₀ / 4 - |c| - τ / 4 with hB
    obtain ⟨⟨c', hc'I, hc'⟩, -⟩ := hexit (Icc z₀ τ ×ˢ (Icc 0 1 ×ˢ Icc B 0))
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (subset_univ _)
    set t := max c' z₀ with ht
    have htI : t ∈ I := by
      rcases max_cases c' z₀ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [ht, h]
      · exact hc'I
      · exact hz₀I
    have hzt : z₀ ≤ t := le_max_right _ _
    have htτ : t < τ := by
      by_contra h
      exact hτI (hIcc z₀ hz₀I t htI ⟨hz₀τ, not_lt.1 h⟩)
    obtain ⟨-, hQt1, hQt2⟩ := hbelow t hzt htτ
    have hvle : ∀ s ∈ Icc z₀ t, v s ≤ 0 := fun s hs =>
      (hbelow s hs.1 (lt_of_le_of_lt hs.2 htτ)).2.2.le
    have hut := hulow t htI hzt hvle
    have hFt := hF t htI hzt
    have hcu := neg_mul_le_abs (c := -c) hQt1.le hut.le
    rw [abs_neg] at hcu
    exact hc' t htI (le_max_left _ _)
      ⟨⟨hzt, htτ.le⟩, ⟨hQt1.le, hut.le⟩, ⟨show B ≤ v t by linarith, hQt2.le⟩⟩
  -- at `τ` the orbit is no longer in `{0 < u, v < 0}`
  have hnotQ : ¬ (0 < u τ ∧ v τ < 0) := by
    intro hQτ
    have hev : ∀ᶠ s in 𝓝 τ, s ∈ I ∧ 0 < u s ∧ v s < 0 :=
      Filter.Eventually.and (hIo.mem_nhds hτI : ∀ᶠ s in 𝓝 τ, s ∈ I)
        (((hodex τ hτI).1.continuousAt.eventually (lt_mem_nhds hQτ.1)).and
          ((hodex τ hτI).2.continuousAt.eventually (gt_mem_nhds hQτ.2)))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hdist : ∀ s, τ ≤ s → s ≤ τ + ε / 2 → dist s τ < ε := fun s h1 h2 => by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hmem : τ + ε / 2 ∈ A := by
      refine ⟨by linarith, (hball (hdist _ (by linarith) le_rfl)).1, fun s hs => ?_⟩
      rcases lt_or_ge s τ with h | h
      · exact (hbelow s hs.1 h).2
      · exact (hball (hdist s h hs.2)).2
    have := le_csSup hbdd hmem
    linarith
  have hz₀lt : z₀ < τ := lt_of_le_of_ne hz₀τ fun h => hnotQ (by rw [← h]; exact ⟨huz₀, hvz₀⟩)
  have hleft : ∀ᶠ s in 𝓝[<] τ, z₀ ≤ s ∧ s < τ :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT hz₀lt : ∀ᶠ s in 𝓝[<] τ, s ∈ Ioo z₀ τ)
      fun s hs => ⟨hs.1.le, hs.2⟩
  have huτ0 : 0 ≤ u τ :=
    ge_of_tendsto ((hodex τ hτI).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hleft.mono fun s hs => (hbelow s hs.1 hs.2).2.1.le)
  have hvτ0 : v τ ≤ 0 :=
    le_of_tendsto ((hodex τ hτI).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hleft.mono fun s hs => (hbelow s hs.1 hs.2).2.2.le)
  have hvleτ : ∀ s ∈ Icc z₀ τ, v s ≤ 0 := fun s hs => by
    rcases hs.2.lt_or_eq with h | h
    · exact (hbelow s hs.1 h).2.2.le
    · rw [h]; exact hvτ0
  have hvτne : v τ ≠ 0 := by
    intro hv0'
    rcases huτ0.lt_or_eq with hpos | hzero
    · -- the orbit cannot leave through `v = 0` with `u > 0`
      have hτ1 : u τ < 1 := hulow τ hτI hz₀τ hvleτ
      have := deriv_nonneg_of_left (hodex τ hτI).2
        (hleft.mono fun s hs => by rw [hv0']; exact (hbelow s hs.1 hs.2).2.2)
      rw [hv0'] at this
      nlinarith [mul_pos hpos (sub_pos.2 hτ1)]
    · -- the orbit cannot reach the equilibrium `(0, 0)` in finite time
      set K : ℝ := 2 * |c| + 1 with hK
      have hmono : MonotoneOn (fun s => (u s * u s + v s * v s) * Real.exp (K * s))
          (Icc z₀ τ) :=
        monotoneOn_of_hasDerivAt (convex_Icc _ _)
          (f' := fun s => (2 * u s * v s + 2 * v s * (-(c * v s) - u s * (1 - u s)) +
            K * (u s * u s + v s * v s)) * Real.exp (K * s))
          (fun s hs => by
            obtain ⟨h1, h2⟩ := hodex s (hIcc z₀ hz₀I τ hτI hs)
            exact (((h1.mul h1).add (h2.mul h2)).mul
              ((hasDerivAt_id' s).const_mul K).exp).congr_deriv
                (by simp only [Pi.add_apply, Pi.mul_apply]; ring))
          (fun s hs => by
            have hu0' : 0 ≤ u s := by
              rcases hs.2.lt_or_eq with h | h
              · exact (hbelow s hs.1 h).2.1.le
              · rw [h]; exact huτ0
            have hu1' : u s ≤ 1 :=
              (hanti τ hτI hz₀τ hvleτ ⟨le_rfl, hz₀τ⟩ hs hs.1).trans hu1.le
            have hv' := hvleτ s hs
            have key : 0 ≤ 2 * u s * v s + 2 * v s * (-(c * v s) - u s * (1 - u s)) +
                K * (u s * u s + v s * v s) := by
              rw [hK]
              nlinarith [mul_nonneg (by linarith [le_abs_self c] : 0 ≤ |c| - c)
                  (mul_self_nonneg (v s)), sq_nonneg (v s + u s * u s),
                mul_nonneg (mul_self_nonneg (u s))
                  (by nlinarith : 0 ≤ 1 - u s * u s),
                mul_nonneg (abs_nonneg c) (mul_self_nonneg (u s))]
            exact mul_nonneg key (Real.exp_pos _).le)
      have h := hmono ⟨le_rfl, hz₀τ⟩ ⟨hz₀τ, le_rfl⟩ hz₀τ
      simp only [← hzero, hv0', mul_zero, add_zero, zero_mul] at h
      have : 0 < (u z₀ * u z₀ + v z₀ * v z₀) * Real.exp (K * z₀) :=
        mul_pos (by nlinarith) (Real.exp_pos _)
      linarith
  have hvτneg : v τ < 0 := lt_of_le_of_ne hvτ0 hvτne
  have huτ : u τ = 0 := le_antisymm (not_lt.1 fun h => hnotQ ⟨h, hvτneg⟩) huτ0
  -- the translate by `τ` is the wave
  have hUgτ : Ug (0 + τ) = u τ := by simp only [zero_add, hUg, ite_eq_right (not_lt.2 hz₀τ)]
  have hVgτ : Vg (0 + τ) = v τ := by simp only [zero_add, hVg, ite_eq_right (not_lt.2 hz₀τ)]
  have hdτ : HasDerivAt Ug (Vg (0 + τ)) (0 + τ) ∧
      HasDerivAt Vg (-(c * Vg (0 + τ)) - Ug (0 + τ) * (1 - Ug (0 + τ))) (0 + τ) := by
    rw [zero_add]; exact hglue τ (Or.inr hτI)
  have hshift : Tendsto (fun z : ℝ => z + τ) atBot atBot :=
    tendsto_atBot_atBot.2 fun b => ⟨b - τ, fun a ha => by linarith⟩
  refine ⟨-c / v τ, fun z => Ug (z + τ), fun z => Vg (z + τ), ?_⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : z + τ < z₀ ∨ z + τ ∈ I := by
      rcases lt_or_ge (z + τ) z₀ with h | h
      · exact Or.inl h
      · exact Or.inr (hbelow _ h (by linarith)).1
    obtain ⟨h1, h2⟩ := hglue (z + τ) ht
    exact ⟨h1.comp_add_const z τ, h2.comp_add_const z τ⟩
  · change 0 < Ug (z + τ) ∧ Ug (z + τ) < 1 ∧ Vg (z + τ) < 0
    rcases lt_or_ge (z + τ) z₀ with h | h
    · simp only [hUg, hVg, ite_eq_left h]; exact hq₀ _ (h.trans hz₀)
    · simp only [hUg, hVg, ite_eq_right (not_lt.2 h)]
      obtain ⟨hI, hQ1, hQ2⟩ := hbelow _ h (by linarith)
      exact ⟨hQ1, hulow _ hI h fun s hs =>
        (hbelow s hs.1 (lt_of_le_of_lt hs.2 (by linarith))).2.2.le, hQ2⟩
  · refine (hU₀.comp hshift).congr' ?_
    filter_upwards [eventually_lt_atBot (z₀ - τ)] with z hz
    simp only [Function.comp_apply, hUg, ite_eq_left (show z + τ < z₀ by linarith)]
  · refine (hV₀.comp hshift).congr' ?_
    filter_upwards [eventually_lt_atBot (z₀ - τ)] with z hz
    simp only [Function.comp_apply, hVg, ite_eq_left (show z + τ < z₀ by linarith)]
  · change Ug (0 + τ) = 0
    rw [hUgτ, huτ]
  · exact (hdτ.1.comp_add_const 0 τ).hasDerivWithinAt
  · exact (hdτ.2.comp_add_const 0 τ).continuousAt.continuousWithinAt
  · change Vg (0 + τ) < 0
    rw [hVgτ]; exact hvτneg
  · change c = -(-c / v τ) * Vg (0 + τ)
    rw [hVgτ]
    field_simp

/-- The nondimensional half-line Fisher–Stefan problem has a wave of speed
`c`, for some real Stefan parameter `κ`, exactly when `c < 2`.
Thus every invading speed `0 < c < 2`, every receding speed `c < 0`,
and the stationary speed `c = 0` occur, while speeds `c ≥ 2` do not.
For each wave, its edge slope `V 0 < 0` determines `κ = -c / V 0`;
invasion, recession and stationarity correspond respectively to positive,
negative and zero `κ`. The profile has a left derivative at the edge,
and its interior derivative extends continuously to that edge.
Existence is quantified over speeds, with a corresponding `κ`.

Source: M. El-Hachem, S. W. McCue and M. J. Simpson,
"Invading and receding sharp-fronted travelling waves",
Bulletin of Mathematical Biology (2021),
doi:10.1007/s11538-021-00862-y;
arXiv:2008.00662v3,
Sections 2–2.1, Equations (1)–(7); Sections 3.1–3.2,
Equations (8)–(12), Figures 3–4; Appendix B. -/
public theorem exists_fisherStefanWave_iff (c : ℝ) :
    ((∃ (κ : ℝ) (U V : ℝ → ℝ), IsFisherStefanWave c κ U V) ↔ c < 2) ∧
    (∀ (κ : ℝ) (U V : ℝ → ℝ), IsFisherStefanWave c κ U V →
      κ = -c / V 0 ∧
      (0 < c ↔ 0 < κ) ∧ (c < 0 ↔ κ < 0) ∧ (c = 0 ↔ κ = 0)) := by
  refine ⟨⟨fun ⟨κ, U, V, h⟩ => ?_, exists_isFisherStefanWave_of_lt_two⟩, fun κ U V h => ?_⟩
  · by_contra hc
    exact not_isFisherStefanWave_of_two_le (not_lt.1 hc) h
  · obtain ⟨-, -, -, -, -, -, -, hV0, hcκ⟩ := h
    have hne : V 0 ≠ 0 := hV0.ne
    refine ⟨by rw [hcκ, neg_mul, neg_neg, mul_div_assoc, div_self hne, mul_one], ?_, ?_, ?_⟩
    · rw [hcκ]
      constructor
      · intro h
        by_contra hk
        replace hk := not_lt.1 hk
        nlinarith
      · intro h
        nlinarith [mul_pos h (neg_pos.2 hV0)]
    · rw [hcκ]
      constructor
      · intro h
        by_contra hk
        replace hk := not_lt.1 hk
        nlinarith
      · intro h
        nlinarith [mul_pos (neg_pos.2 h) (neg_pos.2 hV0)]
    · rw [hcκ]
      simp [hne]

end WantedExt.Biology.FisherStefanTravellingWavesWanted
