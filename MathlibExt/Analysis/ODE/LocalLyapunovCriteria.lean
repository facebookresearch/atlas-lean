/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.ODE.ExistUnique
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.FiniteIntervalSublevel
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.LaSalle

/-!
# Local Lyapunov criteria for ODE equilibria

For an autonomous field locally Lipschitz on an open domain, the sign of the orbital derivative
of a local Lyapunov function gives stability, attraction, or finite-time escape. The forward
solutions in the stability conclusions are constructed, not assumed. All state-space hypotheses
are local: the ambient representatives of the field and the function may be arbitrary elsewhere.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998, §5.7, Definition 5.7.1, Theorem 17 and Lemmas 5.7.4 and 5.7.8;
§5.8, Definition 5.8.6 and Theorem 20; Appendix C.3, Proposition C.3.6.
-/

public section

open Filter Metric Set
open scoped Topology

namespace MathlibExt.Analysis.ODE.LocalLyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve $\gamma$ starts at $\gamma(0)=y$ and solves the autonomous equation
$\gamma'(t)=f(\gamma(t))$ for every $t\geq 0$, with the right derivative at zero. It stays in
$D$ for all such times. For every $T\geq 0$, any curve $\eta$ with $\eta(0)=y$ that solves the
same equation on $[0,T]$ (with derivatives taken within the interval) and stays in $D$ throughout
$[0,T]$ agrees with $\gamma$ at every time in $[0,T]$. -/
@[expose] def IsForwardExtension (D : Set E) (f : E → E) (y : E) (γ : ℝ → E) : Prop :=
  γ 0 = y ∧ IsIntegralCurveOn γ (fun _ => f) (Ici 0) ∧ MapsTo γ (Ici 0) D ∧
  ∀ T ≥ 0, ∀ η : ℝ → E, η 0 = y → IsIntegralCurveOn η (fun _ => f) (Icc 0 T) →
    MapsTo η (Icc 0 T) D → EqOn η γ (Icc 0 T)

private theorem agreeOn_segment {D : Set E} {f : E → E} (hf : LocallyLipschitzOn D f)
    {T : ℝ} {γ η : ℝ → E} (hγ : IsIntegralCurveOn γ (fun _ => f) (Icc 0 T))
    (hη : IsIntegralCurveOn η (fun _ => f) (Icc 0 T)) (hγD : MapsTo γ (Icc 0 T) D)
    (hηD : MapsTo η (Icc 0 T) D) (h₀ : η 0 = γ 0) : EqOn η γ (Icc 0 T) := by
  let S := η '' Icc 0 T ∪ γ '' Icc 0 T
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hη.continuousOn).union
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn)
  obtain ⟨L, hL⟩ :=
    (hf.mono (union_subset hηD.image_subset hγD.image_subset)).exists_lipschitzOnWith_of_compact hS
  have right {ξ : ℝ → E} (hξ : IsIntegralCurveOn ξ (fun _ => f) (Icc 0 T))
      (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt ξ (f (ξ t)) (Ici t) t :=
    (hξ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hL) hη.continuousOn (right hη)
    (fun _ ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht)))
    hγ.continuousOn (right hγ)
    (fun _ ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))) h₀

private theorem continue_or_exit [FiniteDimensional ℝ E] {D : Set E} {f : E → E} (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) {K : Set E} (hK : IsCompact K) (hKD : K ⊆ D)
    {y : E} (hy : y ∈ D) :
    (∃ γ, IsForwardExtension D f y γ ∧ MapsTo γ (Ici 0) K) ∨
      ∃ T ≥ 0, ∃ γ : ℝ → E, γ 0 = y ∧ IsIntegralCurveOn γ (fun _ => f) (Icc 0 T) ∧
        MapsTo γ (Icc 0 T) D ∧ γ T ∉ K := by
  let U : Set (ℝ × E) := univ ×ˢ D
  obtain ⟨I, γ, h₀, -, hI₀, hI, hγ, exitK⟩ :=
    MaximalSolutionWanted.ode_maximal_solution_exit_compact U (fun p => f p.2) 0 y
      (isOpen_univ.prod hD) ⟨trivial, hy⟩
      (hf.continuousOn.comp continuous_snd.continuousOn fun _ h => h.2) fun p hp => by
        obtain ⟨L, s, hs, hL⟩ := hf hp.2
        rw [hD.nhdsWithin_eq hp.2] at hs
        exact ⟨L, univ ×ˢ s, prod_mem_nhds univ_mem hs,
          fun _ x z hx hz => hL.dist_le_mul x hx.1.2 z hz.1.2⟩
  by_cases hstay : ∀ t ∈ I, 0 ≤ t → γ t ∈ K
  · left
    have hglobal : Ici 0 ⊆ I := by
      intro b hb
      by_contra hbI
      obtain ⟨⟨a, ha, hexit⟩, -⟩ := exitK (Icc 0 b ×ˢ K) (isCompact_Icc.prod hK)
        (fun _ hp => ⟨trivial, hKD hp.2⟩)
      have hm : max a 0 ∈ I := by rcases max_cases a 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rwa [h]
      have hmb : max a 0 ≤ b := le_of_not_gt fun h => hbI (hI 0 hI₀ _ hm ⟨hb, h.le⟩)
      exact hexit _ hm (le_max_left ..) ⟨⟨le_max_right .., hmb⟩, hstay _ hm (le_max_right ..)⟩
    have hsol : IsIntegralCurveOn γ (fun _ => f) (Ici 0) :=
      fun t ht => (hγ t (hglobal ht)).2.hasDerivWithinAt
    have hdom : MapsTo γ (Ici 0) D := fun t ht => (hγ t (hglobal ht)).1.2
    refine ⟨γ, ⟨h₀, hsol, hdom, ?_⟩, fun t ht => hstay _ (hglobal ht) ht⟩
    intro T _ η hη₀ hη hηD
    exact agreeOn_segment hf (hsol.mono Icc_subset_Ici_self) hη
      (hdom.mono_left Icc_subset_Ici_self) hηD (hη₀.trans h₀.symm)
  · right
    push Not at hstay
    obtain ⟨T, hT, ht, hnot⟩ := hstay
    exact ⟨T, ht, γ, h₀, fun t h => (hγ t (hI _ hI₀ _ hT h)).2.hasDerivWithinAt,
      fun t h => (hγ t (hI _ hI₀ _ hT h)).1.2, hnot⟩

private theorem energy_le_on_segment {f : E → E} {V : E → ℝ} {z : E} {R b : ℝ}
    (hV : ContDiffOn ℝ 1 V (ball z R))
    (hdec : ∀ x ∈ ball z R, fderiv ℝ V x (f x) ≤ 0) (hb : 0 ≤ b)
    {γ : ℝ → E} (hγ : IsIntegralCurveOn γ (fun _ => f) (Icc 0 b))
    (hB : MapsTo γ (Icc 0 b) (ball z R)) : V (γ b) ≤ V (γ 0) := by
  apply finite_interval_mapsTo_sublevel (f := fun _ => f) hb
    (hV.continuousOn.comp hγ.continuousOn hB) _ _ _ le_rfl (right_mem_Icc.mpr hb)
  · intro t ht
    exact (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro t ht
    exact (hV.differentiableOn one_ne_zero _ (hB (Ioo_subset_Icc_self ht))).differentiableAt
      (isOpen_ball.mem_nhds (hB (Ioo_subset_Icc_self ht)))
  · exact fun t ht => hdec _ (hB (Ioo_subset_Icc_self ht))

private theorem trapped_segment {f : E → E} {V : E → ℝ} {z : E} {r R T m : ℝ}
    (hrR : r < R) (hV : ContDiffOn ℝ 1 V (ball z R))
    (hdec : ∀ x ∈ ball z R, fderiv ℝ V x (f x) ≤ 0)
    (hbar : ∀ x ∈ sphere z r, m < V x) (hT : 0 ≤ T) {γ : ℝ → E}
    (hγ : IsIntegralCurveOn γ (fun _ => f) (Icc 0 T))
    (hstart : γ 0 ∈ closedBall z r ∩ V ⁻¹' Iic m) :
    γ T ∈ closedBall z r ∩ V ⁻¹' Iic m := by
  have sub (t : ℝ) (ht : t ∈ Icc 0 T) (hh : MapsTo γ (Icc 0 t) (closedBall z r)) :
      V (γ t) ≤ m := (energy_le_on_segment hV hdec ht.1
        (hγ.mono (Icc_subset_Icc_right ht.2)) (hh.mono_right (closedBall_subset_ball hrR))).trans
          hstart.2
  have hclosed := hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_closedBall (x := z) (ε := r))
  have hstay : MapsTo γ (Icc 0 T) (closedBall z r) := by
    change Icc 0 T ⊆ γ ⁻¹' closedBall z r
    rw [inter_comm] at hclosed
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hstart.1
    intro t ht hh
    have he := sub t (Ico_subset_Icc_self ht) hh
    have hle := hh (right_mem_Icc.mpr ht.1)
    have hint : γ t ∈ ball z r := lt_of_le_of_ne (mem_closedBall.mp hle)
      (fun h => (hbar _ (mem_sphere.mpr h)).not_ge he)
    have hn := (hγ.continuousOn t (Ico_subset_Icc_self ht)).preimage_mem_nhdsWithin
      (isOpen_ball.mem_nhds hint)
    have hright : Icc 0 T ∈ 𝓝[>] t := mem_of_superset (Ioc_mem_nhdsGT ht.2)
      (fun s hs => ⟨ht.1.trans hs.1.le, hs.2⟩)
    have hle' : 𝓝[>] t ≤ 𝓝[Icc 0 T] t :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hright)
    exact mem_of_superset (hle' hn) (preimage_mono ball_subset_closedBall)
  exact ⟨hstay (right_mem_Icc.mpr hT), sub T (right_mem_Icc.mpr hT) hstay⟩

variable [FiniteDimensional ℝ E]

private theorem compact_neighborhood {D : Set E} {f : E → E} {V : E → ℝ} {z : E} {R ε : ℝ}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hR : 0 < R) (hBD : ball z R ⊆ D)
    (hV : ContDiffOn ℝ 1 V (ball z R)) (hzero : V z = 0)
    (hpos : ∀ x ∈ ball z R, x ≠ z → 0 < V x)
    (hdec : ∀ x ∈ ball z R, fderiv ℝ V x (f x) ≤ 0) (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ K ∈ 𝓝 z ∧ K ⊆ ball z R ∧ K ⊆ ball z ε ∧
      ∀ y ∈ K, ∃ γ, IsForwardExtension D f y γ ∧ MapsTo γ (Ici 0) K := by
  let r := min R ε / 2
  have hr : 0 < r := half_pos (lt_min hR hε)
  have hsmall : r < min R ε := half_lt_self (lt_min hR hε)
  have hrR := hsmall.trans_le (min_le_left ..)
  have hrε := hsmall.trans_le (min_le_right ..)
  have hsub : sphere z r ⊆ ball z R := sphere_subset_closedBall.trans (closedBall_subset_ball hrR)
  obtain ⟨m, hm, hbar⟩ := (isCompact_sphere z r).exists_forall_le'
    (hV.continuousOn.mono hsub) fun x hx => hpos x (hsub hx) fun h => by
      subst x
      exact hr.ne (by simpa using mem_sphere.mp hx)
  let K := closedBall z r ∩ V ⁻¹' Iic (m / 2)
  have hKR : K ⊆ ball z R := inter_subset_left.trans (closedBall_subset_ball hrR)
  have hK : IsCompact K := (isCompact_closedBall z r).of_isClosed_subset
    ((hV.continuousOn.mono (closedBall_subset_ball hrR)).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_Iic) inter_subset_left
  have hVz := (hV.continuousOn z (mem_ball_self hR)).continuousAt (ball_mem_nhds z hR)
  refine ⟨K, hK, inter_mem (closedBall_mem_nhds z hr) (hVz ?_), hKR,
    inter_subset_left.trans (closedBall_subset_ball hrε), ?_⟩
  · exact Iic_mem_nhds (hzero ▸ half_pos hm)
  · intro y hy
    rcases continue_or_exit hD hf hK (hKR.trans hBD) (hBD (hKR hy)) with hg | hex
    · exact hg
    · obtain ⟨T, hT, γ, h₀, hγ, -, hout⟩ := hex
      exact (hout (trapped_segment hrR hV hdec (fun x hx => (half_lt_self hm).trans_le (hbar x hx))
        hT hγ (h₀ ▸ hy))).elim

private theorem escape_of_growth {D : Set E} {f : E → E} {V : E → ℝ} {z : E} {R c : ℝ}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hR : 0 < R) (hBD : ball z R ⊆ D)
    (hV : ContDiffOn ℝ 1 V (ball z R)) (hc : 0 < c)
    (hg : ∀ x ∈ ball z R, c * V x ≤ fderiv ℝ V x (f x))
    (hnear : z ∈ closure (ball z R ∩ V ⁻¹' Ioi 0)) :
    ∃ ε > 0, ∀ δ > 0, ∃ y ∈ ball z δ, ∃ T ≥ 0, ∃ γ : ℝ → E, γ 0 = y ∧
      IsIntegralCurveOn γ (fun _ => f) (Icc 0 T) ∧ MapsTo γ (Icc 0 T) D ∧ ε ≤ dist (γ T) z := by
  let K := closedBall z (R / 2)
  have hKB : K ⊆ ball z R := closedBall_subset_ball (half_lt_self hR)
  have hK : IsCompact K := isCompact_closedBall ..
  obtain ⟨β, hβ⟩ := hK.bddAbove_image (hV.continuousOn.mono hKB)
  refine ⟨R / 2, half_pos hR, fun δ hδ => ?_⟩
  obtain ⟨y, ⟨hyB, hyV⟩, hyd⟩ := Metric.mem_closure_iff.mp hnear δ hδ
  refine ⟨y, mem_ball.mpr ((dist_comm z y) ▸ hyd), ?_⟩
  rcases continue_or_exit hD hf hK (hKB.trans hBD) (hBD hyB) with ⟨γ, hfp, hstay⟩ | hexit
  · exfalso
    have hbound (t : ℝ) (ht : 0 ≤ t) : Real.exp (c * t) * V y ≤ V (γ t) := by
      have hd (s : ℝ) (hs : 0 ≤ s) := hfp.2.1.hasDerivWithinAt_comp hs
        (((hV.differentiableOn one_ne_zero _ (hKB (hstay hs))).differentiableAt
          (isOpen_ball.mem_nhds (hKB (hstay hs)))).hasFDerivAt)
      have h := le_exp_mul_of_hasDerivWithinAt_Ici (a := -c)
        (fun s hs => (hd s hs).neg) (fun s hs => by
          dsimp
          linarith [hg _ (hKB (hstay hs))]) ht
      simpa [Function.comp_def, hfp.1] using neg_le_neg h
    have hlim : Tendsto (fun t : ℝ => Real.exp (c * t) * V y) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const hyV
    obtain ⟨t, ht, hgt⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim (eventually_gt_atTop β))).exists
    exact (hgt.trans_le (hbound t ht)).not_ge (hβ (mem_image_of_mem _ (hstay ht)))
  · obtain ⟨T, hT, γ, h₀, hsol, hdom, hex⟩ := hexit
    exact ⟨T, hT, γ, h₀, hsol, hdom, (lt_of_not_ge hex).le⟩

/-- **Lyapunov's direct method and instability theorem.** Let $E$ be a finite-dimensional real
normed space and $D\subseteq E$ a fixed open domain. Let the autonomous field $f$ be locally
Lipschitz on $D$, and let $z$ be an equilibrium: $f(z)=0$. Suppose that the open ball
$B=B(z,R)$ has radius $R>0$ and is contained in $D$. The real-valued function $V$ need only be
$C^1$ on $B$. Write $L_f V(x)=DV(x)[f(x)]$ for its orbital derivative.

* **Stability and attraction.** Suppose $V(z)=0$ and $V(x)>0$ for every other point of $B$.
  If $L_f V\leq 0$ on $B$, then for every $\varepsilon>0$ there is a $\delta>0$ such that each
  start in $B(z,\delta)$ has a forward extension in $D$ staying in $B(z,\varepsilon)$ for all
  nonnegative times. If $L_f V(x)<0$ at every point of $B$ other than $z$, then in addition
  every start in some ball of positive radius about $z$ has a forward extension converging to $z$.
* **Instability.** Independently of positive definiteness, suppose that $L_f V\geq cV$ on $B$
  for some $c>0$, and that $z$ lies in the closure of the points of $B$ where $V>0$. Then there
  is an $\varepsilon>0$ such that for every $\delta>0$ some start in $B(z,\delta)$ has a
  solution segment on $[0,T]$, for some $T\geq 0$, that stays in $D$ throughout, including at
  $T$, and ends at distance at least $\varepsilon$ from $z$. This conclusion requires no solution
  beyond $T$.

See Sontag, §§5.7–5.8. -/
theorem lyapunov_criteria {D : Set E} {f : E → E} {z : E} {R : ℝ} {V : E → ℝ}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (heq : f z = 0) (hR : 0 < R)
    (hBD : ball z R ⊆ D) (hV : ContDiffOn ℝ 1 V (ball z R)) :
    ((V z = 0 ∧ ∀ x ∈ ball z R, x ≠ z → 0 < V x) →
      ((∀ x ∈ ball z R, fderiv ℝ V x (f x) ≤ 0) →
        ∀ ε > 0, ∃ δ > 0, ∀ y ∈ ball z δ, ∃ γ, IsForwardExtension D f y γ ∧
          MapsTo γ (Ici 0) (ball z ε)) ∧
      ((∀ x ∈ ball z R, x ≠ z → fderiv ℝ V x (f x) < 0) →
        ∃ δ > 0, ∀ y ∈ ball z δ, ∃ γ, IsForwardExtension D f y γ ∧ Tendsto γ atTop (𝓝 z))) ∧
    (∀ c > 0, (∀ x ∈ ball z R, c * V x ≤ fderiv ℝ V x (f x)) →
      z ∈ closure (ball z R ∩ V ⁻¹' Ioi 0) →
      ∃ ε > 0, ∀ δ > 0, ∃ y ∈ ball z δ, ∃ T ≥ 0, ∃ γ : ℝ → E, γ 0 = y ∧
        IsIntegralCurveOn γ (fun _ => f) (Icc 0 T) ∧ MapsTo γ (Icc 0 T) D ∧
          ε ≤ dist (γ T) z) := by
  refine ⟨?_, fun _ hc hg => escape_of_growth hD hf hR hBD hV hc hg⟩
  rintro ⟨hzero, hpos⟩
  constructor
  · intro hdec ε hε
    obtain ⟨K, -, hn, -, hKε, hpath⟩ := compact_neighborhood hD hf hR hBD hV hzero hpos hdec hε
    obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp hn
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨γ, hγ, hstay⟩ := hpath y (hδK hy)
    exact ⟨γ, hγ, hstay.mono_right hKε⟩
  · intro hneg
    have hdec (x : E) (hx : x ∈ ball z R) : fderiv ℝ V x (f x) ≤ 0 := by
      by_cases h : x = z
      · simp [h, heq]
      · exact (hneg x hx h).le
    obtain ⟨K, hK, hn, hKB, -, hpath⟩ := compact_neighborhood hD hf hR hBD hV hzero hpos hdec hR
    obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp hn
    obtain ⟨L, hL⟩ := (hf.mono (hKB.trans hBD)).exists_lipschitzOnWith_of_compact hK
    have hinv : IsForwardInvariant f K := by
      intro y hy
      obtain ⟨γ, hγ, hstay⟩ := hpath y hy
      exact ⟨γ, hγ.2.1, hγ.1, fun _ ht => hstay ht⟩
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨γ, hγ, hstay⟩ := hpath y (hδK hy)
    refine ⟨γ, hγ, tendsto_of_lasalle hK hL hinv hγ.2.1 (fun _ ht => hstay ht)
      (fun x hx => ((hV.differentiableOn one_ne_zero x (hKB hx)).differentiableAt
        (isOpen_ball.mem_nhds (hKB hx))).hasFDerivAt) (fun x hx => hdec x (hKB hx)) ?_⟩
    intro x hx
    obtain ⟨hxK, he⟩ := largestForwardInvariantSubset_subset hx
    by_contra hxz
    exact (hneg x (hKB hxK) hxz).ne he

end MathlibExt.Analysis.ODE.LocalLyapunov
