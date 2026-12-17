/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.NonlinearControl
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.ODE.SmoothDependence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Rashevskii–Chow controllability theorem

We follow Coron's maximal-rank argument (*Control and Nonlinearity*, Theorem 3.18).
A smooth change of time makes each local flow segment stationary near its endpoints, so the
controls of successive segments concatenate continuously. To show a saturated set is open,
consider its points that are not interior. Local flow segments preserve this set too. In it,
choose a parametrized slice of maximal dimension. A transverse field would enlarge the slice,
so every generator is tangent and hence so are all Lie brackets. Full rank forces the slice
to contain a neighborhood, contradicting the choice of noninterior points.
-/

open Set Filter Metric Topology
open scoped ContDiff

namespace MathlibExt.Analysis.Control.NonlinearControlWanted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

private theorem localFlow [FiniteDimensional ℝ E] {Ω : Set E} {f : E → E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) {y : E} (hy : y ∈ Ω) :
    ∃ (J : Set ℝ) (U : Set E) (F : ℝ × E → E), IsOpen J ∧ J.OrdConnected ∧ 0 ∈ J ∧
      IsOpen U ∧ y ∈ U ∧ MapsTo F (J ×ˢ U) Ω ∧ ContDiffOn ℝ ∞ F (J ×ˢ U) ∧
      (∀ z ∈ U, F (0, z) = z) ∧
      ∀ z ∈ U, ∀ t ∈ J, HasDerivAt (fun s ↦ F (s, z)) (f (F (t, z))) t := by
  have := FiniteDimensional.completeSpace ℝ E
  have h1 : ContDiffAt ℝ 1 f y := ((hf y hy).contDiffAt (hΩ.mem_nhds hy)).of_le (by simp)
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one h1
  obtain ⟨α, hα, hc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have h0 : α (y, 0) = y := (hα y (mem_closedBall_self r.2)).1
  have hD : closedBall y (r : ℝ) ×ˢ Icc (0 - ε) (0 + ε) ∈ 𝓝 (y, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ hr) (Icc_mem_nhds (by linarith) (by linarith))
  have hpre : α ⁻¹' Ω ∈ 𝓝 (y, (0 : ℝ)) :=
    ((hc _ (mem_of_mem_nhds hD)).continuousAt hD) (hΩ.mem_nhds (by rwa [h0]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hD hpre)
  let d := min δ ε
  have hd : 0 < d := lt_min hδ hε
  let J := ball (0 : ℝ) d
  let U := ball y δ
  let F : ℝ × E → E := fun p ↦ α p.swap
  have hmem {z : E} (hz : z ∈ U) {t : ℝ} (ht : t ∈ J) :
      (z ∈ closedBall y (r : ℝ) ∧ t ∈ Icc (0 - ε) (0 + ε)) ∧ F (t, z) ∈ Ω := by
    apply hball (a := (z, t))
    rw [mem_ball, Prod.dist_eq]
    exact max_lt hz (lt_of_lt_of_le ht (min_le_left _ _))
  have h0J : (0 : ℝ) ∈ J := mem_ball_self hd
  have hmaps : MapsTo F (J ×ˢ U) Ω := fun p hp ↦ (hmem hp.2 hp.1).2
  have hstart : ∀ z ∈ U, F (0,z) = z := fun z hz ↦ (hα z (hmem hz h0J).1.1).1
  have hder : ∀ z ∈ U, ∀ t ∈ J, HasDerivAt (fun s ↦ F (s,z)) (f (F (t,z))) t := by
    intro z hz t ht
    have ht' : |t - 0| < ε := lt_of_lt_of_le ht (min_le_right _ _)
    obtain ⟨hlo, hhi⟩ := abs_lt.mp ht'
    exact ((hα z (hmem hz ht).1.1).2 t (hmem hz ht).1.2).hasDerivAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hJc : J.OrdConnected := (convex_ball (0 : ℝ) d).ordConnected
  exact ⟨J, U, F, isOpen_ball, hJc, h0J, isOpen_ball, mem_ball_self hδ, hmaps,
    ODE.contDiffOn_solutions le_top hΩ isOpen_ball isOpen_ball hJc hf hmaps hstart
      (fun z hz t ht ↦ (hder z hz t ht).hasDerivWithinAt) h0J, hstart, hder⟩

-- Controls and trajectories extend constantly beyond each end of a prescribed time interval.
private def Reaches (f : Fin m → E → E) (Ω : Set E) (p q : E) : Prop :=
  ∀ a b : ℝ, a < b → ∃ (u : ℝ → Fin m → ℝ) (x : ℝ → E), Continuous u ∧
    (∀ t, HasDerivAt x (∑ i, u t i • f i (x t)) t) ∧ (∀ t, x t ∈ Ω) ∧
    (∀ t ≤ a, u t = 0 ∧ x t = p) ∧ ∀ t ≥ b, u t = 0 ∧ x t = q

private theorem reaches_refl (f : Fin m → E → E) {Ω : Set E} {p : E} (hp : p ∈ Ω) :
    Reaches f Ω p p := by
  intro a b _
  exact ⟨fun _ ↦ 0, fun _ ↦ p, continuous_const, fun t ↦ by simpa using hasDerivAt_const t p,
    fun _ ↦ hp, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

private theorem reaches_trans {f : Fin m → E → E} {Ω : Set E} {p q r : E}
    (h₁ : Reaches f Ω p q) (h₂ : Reaches f Ω q r) : Reaches f Ω p r := by
  intro a b hab
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨u, x, hu, dx, hx, hx₀, hx₁⟩ := h₁ a c hac
  obtain ⟨v, y, hv, dy, hy, hy₀, hy₁⟩ := h₂ c b hcb
  let z t := x t + (y t - q)
  have hleft {t} (ht : t ≤ c) : z t = x t := by simp [z, (hy₀ t ht).2]
  have hright {t} (ht : c ≤ t) : z t = y t := by simp [z, (hx₁ t ht).2, add_comm q]
  refine ⟨fun t ↦ u t + v t, z, hu.add hv, ?_, ?_, ?_, ?_⟩
  · intro t
    have hd : HasDerivAt z ((∑ i, u t i • f i (x t)) + ∑ i, v t i • f i (y t)) t :=
      (dx t).add ((dy t).sub_const q)
    rcases le_total t c with h | h
    · simpa [hleft h, (hy₀ t h).1] using hd
    · simpa [hright h, (hx₁ t h).1] using hd
  · intro t
    rcases le_total t c with h | h
    · simpa only [hleft h] using hx t
    · simpa only [hright h] using hy t
  · intro t ht
    have h := ht.trans hac.le
    simp [hleft h, (hx₀ t ht).1, (hx₀ t ht).2, (hy₀ t h).1]
  · intro t ht
    have h := hcb.le.trans ht
    simp [hright h, (hy₁ t ht).1, (hy₁ t ht).2, (hx₁ t h).1]

private theorem reaches_on_curve {Ω : Set E} {f : Fin m → E → E} (i : Fin m)
    {γ : ℝ → E} {J : Set ℝ} (hJ : Convex ℝ J) (hγ : MapsTo γ J Ω)
    (dγ : ∀ t ∈ J, HasDerivAt γ (f i (γ t)) t) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    Reaches f Ω (γ s) (γ t) := by
  classical
  intro a b hab
  let l (r : ℝ) := ((r - a) / (b - a)) * 3 - 1
  let σ (r : ℝ) := Real.smoothTransition (l r)
  let τ (r : ℝ) := (1 - σ r) * s + σ r * t
  have hl : Continuous l := by dsimp [l]; fun_prop
  have hτ : ContDiff ℝ 2 τ := by
    dsimp [τ, σ, l]
    fun_prop
  have hmem (r) : τ r ∈ J := hJ hs ht (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)
  have hstart {r} (hr : r ≤ a) : τ =ᶠ[𝓝 r] fun _ ↦ s := by
    have hlt : l r < 0 := by
      dsimp [l]
      have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_nonneg.mpr hab.le)
      linarith
    filter_upwards [hl.continuousAt (Iio_mem_nhds hlt)] with z hz
    simp [τ, σ, Real.smoothTransition.zero_of_nonpos (le_of_lt (show l z < 0 from hz))]
  have hend {r} (hr : b ≤ r) : τ =ᶠ[𝓝 r] fun _ ↦ t := by
    have hgt : 1 < l r := by
      dsimp [l]
      have h : 1 ≤ (r - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).2 (by linarith)
      linarith
    filter_upwards [hl.continuousAt (Ioi_mem_nhds hgt)] with z hz
    simp [τ, σ, Real.smoothTransition.one_of_one_le (le_of_lt (show 1 < l z from hz))]
  let u (r : ℝ) (j : Fin m) := if i = j then deriv τ r else 0
  have hdu : Continuous (deriv τ) := hτ.continuous_deriv (by norm_num)
  refine ⟨u, γ ∘ τ, continuous_pi fun j ↦ ?_, ?_, fun r ↦ hγ (hmem r), ?_, ?_⟩
  · by_cases h : i = j <;> simp [u, h, hdu, continuous_const]
  · intro r
    simpa [u, Function.comp_apply] using (dγ _ (hmem r)).scomp r
      ((hτ.differentiable (by norm_num) r).hasDerivAt)
  · intro r hr
    have h := hstart hr
    have hz : deriv τ r = 0 := by rw [h.deriv_eq]; simp
    exact ⟨by ext j; simp [u, hz], congrArg γ h.self_of_nhds⟩
  · intro r hr
    have h := hend hr
    have hz : deriv τ r = 0 := by rw [h.deriv_eq]; simp
    exact ⟨by ext j; simp [u, hz], congrArg γ h.self_of_nhds⟩

private theorem reaches_witness [FiniteDimensional ℝ E] {f : Fin m → E → E} {Ω : Set E}
    (hf : ∀ i, ContinuousOn (f i) Ω) {p q : E} (hpq : Reaches f Ω p q) {T : ℝ} (hT : 0 < T) :
    ∃ u : ℝ → Fin m → ℝ, Measurable u ∧ (∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) ∧
      ∃ x : ℝ → E, ContinuousOn x (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, x t ∈ Ω) ∧ x 0 = p ∧
        x T = q ∧ ∀ t ∈ Icc 0 T, x t = p + ∫ s in (0 : ℝ)..t, ∑ i, u s i • f i (x s) := by
  obtain ⟨u, x, hu, dx, hx, h₀, h₁⟩ := hpq 0 T hT
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (dx t).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hu.norm).bddAbove (α := ℝ)
  have hd : Continuous (fun t ↦ ∑ i, u t i • f i (x t)) := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp hu).smul (continuousOn_univ.mp <|
      (hf i).comp hc.continuousOn fun t _ ↦ hx t)
  refine ⟨u, hu.measurable, ⟨C, fun t ht ↦ hC ⟨t, ht, rfl⟩⟩, x, hc.continuousOn,
    fun t _ ↦ hx t, (h₀ _ le_rfl).2, (h₁ _ le_rfl).2, ?_⟩
  intro t _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ dx s)
    (hd.intervalIntegrable 0 t), (h₀ _ le_rfl).2]
  abel

private abbrev Velocity (v : E) : ℝ × E →L[ℝ] E :=
  ((1 : ℝ →L[ℝ] ℝ).smulRight v).coprod (ContinuousLinearMap.id ℝ E)

-- The local flow preserves the part of a saturated set not in its interior. Indeed, the
-- preimage of an interior neighborhood by any small fixed-time map is a neighborhood.
private theorem motion_on_boundary [FiniteDimensional ℝ E] {f : Fin m → E → E} {Ω S : Set E}
    (hΩ : IsOpen Ω) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω)
    (hsat : ∀ p q, Reaches f Ω p q → Reaches f Ω q p → (p ∈ S ↔ q ∈ S))
    (i : Fin m) {y : E} (hy : y ∈ Ω ∩ (S \ interior S)) :
    ∃ F : ℝ × E → E, ContDiffAt ℝ 2 F (0, y) ∧ HasFDerivAt F (Velocity (f i y)) (0, y) ∧
      F (0, y) = y ∧ ∀ᶠ q in 𝓝 ((0 : ℝ), y), q.2 ∈ Ω ∩ (S \ interior S) →
        F q ∈ Ω ∩ (S \ interior S) := by
  obtain ⟨J, U, F, hJ, hJc, ht, hU, hyU, hmap, hF, h₀, dF⟩ := localFlow hΩ (hf i) hy.1
  have hbox := hJ.prod hU
  have hc : ∀ p ∈ J ×ˢ U, ContinuousAt F p := fun p hp ↦ hF.continuousOn.continuousAt
    (hbox.mem_nhds hp)
  have hcurve : ∀ z ∈ U, IsIntegralCurveOn (fun s ↦ F (s, z)) (fun _ ↦ f i) J :=
    fun z hz s hs ↦ (dF z hz s hs).hasDerivWithinAt
  have h1 : ContDiffOn ℝ 1 (f i) Ω := (hf i).of_le (by simp)
  have hDy := ODE.hasFDerivAt_solutions_initial hΩ hU hJ hJc h1 hmap h₀ hcurve ht ht hyU
  have hD := ODE.hasFDerivAt_solutions hΩ hU hJ hJc h1 hmap h₀ hcurve ht ht hyU
  have heq : id =ᶠ[𝓝 y] fun z ↦ F (0, z) := by
    filter_upwards [hU.mem_nhds hyU] with z hz using (h₀ z hz).symm
  have hI := (hDy.congr_of_eventuallyEq heq).unique (hasFDerivAt_id y)
  refine ⟨F, ((hF (0, y) ⟨ht, hyU⟩).contDiffAt (hbox.mem_nhds ⟨ht, hyU⟩)).of_le (by simp),
    ?_, h₀ y hyU, ?_⟩
  · simpa only [Velocity, h₀ y hyU, hI] using hD
  have hinv (z : E) (hz : z ∈ U) (s : ℝ) (hs : s ∈ J) : z ∈ S ↔ F (s, z) ∈ S := by
    have hr {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : Reaches f Ω (F (s, z)) (F (t, z)) :=
      reaches_on_curve (f := f) i hJc.convex (fun t ht ↦ hmap ⟨ht, hz⟩) (dF z hz) hs ht
    have hforward := hr ht hs
    have hbackward := hr hs ht
    rw [h₀ z hz] at hforward hbackward
    exact hsat _ _ hforward hbackward
  filter_upwards [hbox.mem_nhds (show (0, y) ∈ J ×ˢ U from ⟨ht, hyU⟩)] with q hq
  rintro ⟨-, hS, hn⟩
  refine ⟨hmap hq, (hinv _ hq.2 _ hq.1).mp hS, fun hi ↦ hn (mem_interior_iff_mem_nhds.mpr ?_)⟩
  have hfix : ContinuousAt (fun z ↦ F (q.1, z)) q.2 :=
    (hc q hq).comp (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [hU.mem_nhds hq.2, hfix (mem_interior_iff_mem_nhds.mp hi)] with z hz hzS
  exact (hinv z hz _ hq.1).mpr hzS

private def IsSlice (B : Set E) (V : Submodule ℝ E) : Prop :=
  ∃ (a : E) (G : E → E) (e : E ≃L[ℝ] E), a ∈ V ∧ ContDiffAt ℝ 2 G a ∧
    HasFDerivAt G (e : E →L[ℝ] E) a ∧ ∀ᶠ z in 𝓝 a, z ∈ V → G z ∈ B

-- A transverse local motion enlarges a slice. Its time is the transverse coordinate `L z`;
-- subtracting `(L z) • b` first ensures that the derivative of the new chart is still `e`.
private theorem enlarge_slice [FiniteDimensional ℝ E] {B : Set E} {V : Submodule ℝ E}
    {a : E} (ha : a ∈ V) {G : E → E} (hg : ContDiffAt ℝ 2 G a) {e : E ≃L[ℝ] E}
    (dg : HasFDerivAt G (e : E →L[ℝ] E) a) (hgB : ∀ᶠ z in 𝓝 a, z ∈ V → G z ∈ B)
    {v : E} (hb : e.symm v ∉ V) {F : ℝ × E → E} (hF : ContDiffAt ℝ 2 F (0, G a))
    (dF : HasFDerivAt F (Velocity v) (0, G a))
    (hFB : ∀ᶠ q in 𝓝 ((0 : ℝ), G a), q.2 ∈ B → F q ∈ B) :
    ∃ W, V < W ∧ IsSlice B W := by
  classical
  let b := e.symm v
  have hn : V.mkQ b ≠ 0 := fun h ↦ hb ((Submodule.Quotient.mk_eq_zero V).mp h)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  let L := (l.comp V.mkQ).toContinuousLinearMap
  have hLb : L b = 1 := hl
  have hLV {z : E} (hz : z ∈ V) : L z = 0 := by
    change l (V.mkQ z) = 0
    rw [show V.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero V).mpr hz, map_zero]
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - L.smulRight b
  have hP (z : E) : P z = z - L z • b := rfl
  have hPa : P a = a := by simp [hP, hLV ha]
  let W := V ⊔ Submodule.span ℝ {b}
  have hleft : V ≤ W := le_sup_left
  have hright : Submodule.span ℝ {b} ≤ W := le_sup_right
  have hVW : V < W := lt_of_le_of_ne hleft fun he ↦ hb (he.symm ▸
    hright (Submodule.subset_span (show b ∈ ({b} : Set E) from rfl)))
  have hPW {z : E} (hz : z ∈ W) : P z ∈ V := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simpa [hP, map_add, hLV hx, hLb] using hx
  let H (z : E) := (L z, G (P z))
  have hHa : H a = (0, G a) := by simp [H, hLV ha, hPa]
  have dGP : HasFDerivAt G (e : E →L[ℝ] E) (P a) := by simpa only [hPa] using dg
  have hDH : HasFDerivAt H (L.prod ((e : E →L[ℝ] E).comp P)) a :=
    L.hasFDerivAt.prodMk (dGP.comp a P.hasFDerivAt)
  have dFH : HasFDerivAt F (Velocity v) (H a) := by simpa only [hHa] using dF
  have hDFH := dFH.comp a hDH
  have hcalc : (Velocity v).comp (L.prod ((e : E →L[ℝ] E).comp P)) = (e : E →L[ℝ] E) := by
    ext z
    change L z • v + e (P z) = e z
    rw [hP, map_sub, map_smul, show e b = v from e.apply_symm_apply v]
    abel
  refine ⟨W, hVW, a, F ∘ H, e, hleft ha, ?_, ?_, ?_⟩
  · have hfH : ContDiffAt ℝ 2 F (H a) := by simpa only [hHa] using hF
    have hgP : ContDiffAt ℝ 2 G (P a) := by simpa only [hPa] using hg
    exact hfH.comp a (L.contDiff.contDiffAt.prodMk (hgP.comp a P.contDiff.contDiffAt))
  · simpa only [hcalc] using hDFH
  · have hnP : Tendsto P (𝓝 a) (𝓝 a) := by
      simpa only [hPa] using (P.continuous.continuousAt (x := a)).tendsto
    have hnH : Tendsto H (𝓝 a) (𝓝 (0, G a)) := by
      simpa only [hHa] using hDH.continuousAt.tendsto
    filter_upwards [hnP hgB, hnH hFB] with z hz hFz hw
    exact hFz (hz (hPW hw))

-- Test tangency on the line `a + t • v` against a linear functional vanishing on the slice.
private theorem tangent_derivative [FiniteDimensional ℝ E] (V : Submodule ℝ E) {Y : E → E}
    {a v : E} (ha : a ∈ V) (hv : v ∈ V) (h : ∀ᶠ z in 𝓝 a, z ∈ V → Y z ∈ V) :
    fderiv ℝ Y a v ∈ V := by
  by_cases hY : DifferentiableAt ℝ Y a
  · by_contra hbad
    obtain ⟨q, hn, hker⟩ := Submodule.exists_le_ker_of_notMem hbad
    let π := q.toContinuousLinearMap
    let l (t : ℝ) := a + t • v
    have h₀ : l 0 = a := by simp [l]
    have dl : HasDerivAt l v 0 := by
      simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    have dd : HasFDerivAt (π ∘ Y) (π.comp (fderiv ℝ Y a)) (l 0) := by
      rw [h₀]; exact π.hasFDerivAt.comp a hY.hasFDerivAt
    have dh := dd.comp_hasDerivAt 0 dl
    have hl : Tendsto l (𝓝 0) (𝓝 a) := by simpa only [h₀] using dl.continuousAt.tendsto
    have heq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 0] (π ∘ Y) ∘ l := by
      filter_upwards [hl h] with t ht
      exact (show q (Y (l t)) = 0 from hker (ht (V.add_mem ha (V.smul_mem t hv)))).symm
    exact hn ((dh.congr_of_eventuallyEq heq).unique (hasDerivAt_const 0 _))
  · simp [fderiv_zero_of_not_differentiableAt hY]

private theorem bracket_tangent [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {f : Fin m → E → E} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω) {G : E → E} {a : E}
    (hg : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ 2 G z) (hmap : ∀ᶠ z in 𝓝 a, G z ∈ Ω)
    (V : Submodule ℝ E) (hbase : ∀ i, ∀ᶠ z in 𝓝 a,
      z ∈ V → VectorField.pullback ℝ G (f i) z ∈ V) {X : E → E} (hX : IsIteratedLieBracket f X) :
    ContDiffOn ℝ ∞ X Ω ∧ ∀ᶠ z in 𝓝 a, z ∈ V → VectorField.pullback ℝ G X z ∈ V := by
  have := FiniteDimensional.completeSpace ℝ E
  induction hX with
  | base i => exact ⟨hf i, hbase i⟩
  | @bracket X Y _ _ ihX ihY =>
    refine ⟨?_, ?_⟩
    · have hDX : ContDiffOn ℝ ∞ (fderiv ℝ X) Ω := ihX.1.fderiv_of_isOpen hΩ (by simp)
      have hDY : ContDiffOn ℝ ∞ (fderiv ℝ Y) Ω := ihY.1.fderiv_of_isOpen hΩ (by simp)
      exact (hDY.clm_apply ihX.1).sub (hDX.clm_apply ihY.1)
    · filter_upwards [hg, hmap, eventually_eventually_nhds.mpr ihX.2,
        eventually_eventually_nhds.mpr ihY.2] with z hz hzΩ hX hY hzV
      rw [VectorField.pullback_lieBracket (n := 2) (by simp) hz
        ((ihX.1 (G z) hzΩ).contDiffAt (hΩ.mem_nhds hzΩ) |>.differentiableAt (by simp))
        ((ihY.1 (G z) hzΩ).contDiffAt (hΩ.mem_nhds hzΩ) |>.differentiableAt (by simp)),
        VectorField.lieBracket]
      exact V.sub_mem (tangent_derivative V hzV (hX.self_of_nhds hzV) hY)
        (tangent_derivative V hzV (hY.self_of_nhds hzV) hX)

private theorem open_saturated [FiniteDimensional ℝ E] {Ω S : Set E} (hΩ : IsOpen Ω)
    {f : Fin m → E → E} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω)
    (hLie : ∀ x ∈ Ω, accessibilitySpace f x = ⊤)
    (hsat : ∀ p q, Reaches f Ω p q → Reaches f Ω q p → (p ∈ S ↔ q ∈ S)) : IsOpen (Ω ∩ S) := by
  classical
  have := FiniteDimensional.completeSpace ℝ E
  rw [isOpen_iff_mem_nhds]
  intro p hp
  apply inter_mem (hΩ.mem_nhds hp.1)
  by_contra hn
  let B := Ω ∩ (S \ interior S)
  have hpB : p ∈ B := ⟨hp.1, hp.2, fun h ↦ hn (mem_interior_iff_mem_nhds.mp h)⟩
  let ranks := {n : ℕ | ∃ V : Submodule ℝ E, IsSlice B V ∧ Module.finrank ℝ V = n}
  have hfinite : ranks.Finite := (Set.finite_Iic (Module.finrank ℝ E)).subset (by
    rintro _ ⟨V, -, rfl⟩; exact V.finrank_le)
  have hne : ranks.Nonempty := by
    refine ⟨_, ⊥, ⟨0, fun z ↦ z + p, ContinuousLinearEquiv.refl ℝ E, Submodule.zero_mem _,
      contDiffAt_id.add contDiffAt_const, (hasFDerivAt_id _).add_const p, ?_⟩, rfl⟩
    exact Eventually.of_forall fun z hz ↦ by simpa [show z = 0 from hz] using hpB
  obtain ⟨_, ⟨V, ⟨a, G, e, ha, hg, dg, hgB⟩, rfl⟩, hmax⟩ := ranks.exists_max_image id hfinite hne
  have hB : G a ∈ B := hgB.self_of_nhds ha
  have hnear := hg.eventually (by norm_num)
  have hmap : ∀ᶠ z in 𝓝 a, G z ∈ Ω := hg.continuousAt (hΩ.mem_nhds hB.1)
  have hbase (i : Fin m) : ∀ᶠ z in 𝓝 a, z ∈ V → VectorField.pullback ℝ G (f i) z ∈ V := by
    filter_upwards [hnear, eventually_eventually_nhds.mpr hgB] with z hz hBz hzV
    by_cases hinv : (fderiv ℝ G z).IsInvertible
    · obtain ⟨M, hMe⟩ := hinv
      rw [VectorField.pullback_eq_of_fderiv_eq hMe]
      by_contra hb
      obtain ⟨F, hF, dF, -, hFB⟩ := motion_on_boundary hΩ hf hsat i (hBz.self_of_nhds hzV)
      have dG : HasFDerivAt G (M : E →L[ℝ] E) z :=
        hMe ▸ (hz.differentiableAt (by norm_num)).hasFDerivAt
      obtain ⟨W, hlt, hW⟩ := enlarge_slice hzV hz dG hBz hb hF dF hFB
      exact (not_lt_of_ge (hmax _ ⟨W, hW, rfl⟩)) (Submodule.finrank_lt_finrank_of_lt hlt)
    · rw [VectorField.pullback_eq_of_not_isInvertible hinv]; exact V.zero_mem
  have hsub : accessibilitySpace f (G a) ≤ V.map e.toLinearEquiv.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro w ⟨X, hX, rfl⟩
    have ht := ((bracket_tangent hΩ hf hnear hmap V hbase hX).2.self_of_nhds ha)
    rw [VectorField.pullback_eq_of_fderiv_eq dg.fderiv.symm] at ht
    exact ⟨_, ht, e.apply_symm_apply _⟩
  rw [hLie _ hB.1] at hsub
  have ht : V = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨v, hv, he⟩ := hsub (show e w ∈ (⊤ : Submodule ℝ E) from Submodule.mem_top)
    exact (show v = w from e.injective he) ▸ hv
  have him : B ∈ 𝓝 (G a) := by
    rw [← (hg.hasStrictFDerivAt dg (by norm_num)).map_nhds_eq_of_equiv]
    change ∀ᶠ z in 𝓝 a, G z ∈ B
    filter_upwards [hgB] with z hz using hz (by rw [ht]; exact Submodule.mem_top)
  exact hB.2.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset him fun _ hh ↦ hh.2.1))

@[expose] public section

/-- **Rashevskii–Chow theorem** (Rashevskii 1938, Chow 1939; Coron, *Control and Nonlinearity*,
AMS 2007, Theorem 3.18). Let `Ω` be a connected nonempty open subset of a finite-dimensional real
space `E` and let `f_1, …, f_m` be vector fields of class `C^∞` on `Ω` such that the Lie algebra
rank condition holds at every point of `Ω`. Then for all `x₀, x₁ ∈ Ω` and every `T > 0` there is a
bounded measurable control `u` whose trajectory of the driftless system `ẋ = ∑ u_i f_i(x)`
starting at `x₀` stays in `Ω` on `[0, T]` and ends at `x₁`. Trajectories are taken in the
Carathéodory sense: `x(t) = x₀ + ∫₀ᵗ ∑ u_i(s) f_i(x(s)) ds`. -/
theorem rashevskii_chow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (f : Fin m → E → E) {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsConnected Ω) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω)
    (hLie : ∀ x ∈ Ω, accessibilitySpace f x = ⊤) {x₀ x₁ : E} (hx₀ : x₀ ∈ Ω) (hx₁ : x₁ ∈ Ω)
    {T : ℝ} (hT : 0 < T) :
    ∃ u : ℝ → Fin m → ℝ, Measurable u ∧ (∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) ∧
      ∃ x : ℝ → E, ContinuousOn x (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, x t ∈ Ω) ∧ x 0 = x₀ ∧
        x T = x₁ ∧ ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, ∑ i, u s i • f i (x s) := by
  rcases subsingleton_or_nontrivial E with h | h
  · have heq := Subsingleton.elim x₁ x₀
    subst x₁
    exact reaches_witness (fun i ↦ (hf i).continuousOn) (reaches_refl f hx₀) hT
  let S := {q | Reaches f Ω x₀ q}
  have hsat (p q : E) (hpq : Reaches f Ω p q) (hqp : Reaches f Ω q p) : p ∈ S ↔ q ∈ S :=
    ⟨fun h ↦ reaches_trans h hpq, fun h ↦ reaches_trans h hqp⟩
  have h₀ : x₀ ∈ S := reaches_refl f hx₀
  have h₁ : x₁ ∈ S := by
    by_contra hn
    have hcover : Ω ⊆ (Ω ∩ S) ∪ (Ω ∩ Sᶜ) := fun z hz ↦ by
      by_cases h : z ∈ S
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    have hA := open_saturated hΩ hf hLie hsat
    have hB := open_saturated (S := Sᶜ) hΩ hf hLie fun p q h₁ h₂ ↦ (hsat p q h₁ h₂).not
    obtain ⟨z, -, ⟨-, hz⟩, -, hnz⟩ := hconn.isPreconnected _ _ hA hB hcover
      ⟨x₀, hx₀, hx₀, h₀⟩ ⟨x₁, hx₁, hx₁, hn⟩
    exact hnz hz
  exact reaches_witness (fun i ↦ (hf i).continuousOn) h₁ hT

end

end MathlibExt.Analysis.Control.NonlinearControlWanted
