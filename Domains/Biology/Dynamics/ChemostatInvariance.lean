/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Chemostat
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.Nagumo

/-!
# Forward invariance and global existence for the chemostat

For positive dilution, yield and Monod parameters, nonnegative feed and nonnegative initial
biomass and substrate, the chemostat has a solution for all forward times. The closed quadrant
is invariant, and the substrate equivalent `Z = S + X / y` is bounded by `max (Z 0) Sf` there.
The model has no death or maintenance terms. The invariance statement for an already given
integral curve takes its values in the natural domain `S > -Ks`.

The coordinate derivatives on the zero faces point into the quadrant. To apply Nagumo's
criterion on a compact time interval, extend the vector field by clamping the substrate below
a level that lies above the pole and below the segment's minimum substrate and zero. The
substrate-equivalent identity then bounds the forward trajectory in a compact box away from
the pole; the compact-exit theorem excludes a finite right endpoint.

## References

* James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd ed., paperback, seventh printing, Nob Hill Publishing, 2026, §10.5, Eq. (10.18), p. 596
  (the balances).
* Hal L. Smith and Paul Waltman, *The Theory of the Chemostat: Dynamics of Microbial Competition*,
  Cambridge University Press, 1995, Chapter 1, "The Simple Chemostat", pp. 1–27.
* Mitio Nagumo, "Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen",
  Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (forward invariance).
* Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §2.6, "Extensibility of solutions"
  (compact exit).
-/

public section

open Filter Real Set
open scoped NNReal Topology
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)
open MathlibExt.Analysis.ODE.MaximalSolutionWanted (ode_maximal_solution_exit_compact)

namespace Domains.Biology.Dynamics.Chemostat

private lemma monodField_locallyLipschitzOn (μm Ks D Sf y : ℝ) :
    LocallyLipschitzOn {z : Fin 2 → ℝ | -Ks < z 1} (vectorField (mmRate μm Ks) D Sf y) := by
  let substrate : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  have hconv : Convex ℝ {z : Fin 2 → ℝ | -Ks < z 1} :=
    (convex_Ioi (-Ks)).linear_preimage substrate
  refine ContDiffOn.locallyLipschitzOn hconv ?_
  have hS : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 1) := by fun_prop
  have hX : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 0) := by fun_prop
  have hμ : ContDiffOn ℝ 1 (fun z : Fin 2 → ℝ ↦ mmRate μm Ks (z 1))
      {z | -Ks < z 1} := by
    unfold mmRate
    exact (contDiff_const.mul hS).contDiffOn.div (contDiff_const.add hS).contDiffOn
      (fun z hz ↦ show Ks + z 1 ≠ 0 from ne_of_gt (by linarith [show -Ks < z 1 from hz]))
  refine contDiffOn_pi.2 fun i ↦ ?_
  fin_cases i
  · change ContDiffOn ℝ 1 (fun z ↦ vectorField (mmRate μm Ks) D Sf y z 0) _
    simpa only [vectorField_apply_zero] using (hμ.sub contDiffOn_const).mul hX.contDiffOn
  · change ContDiffOn ℝ 1 (fun z ↦ vectorField (mmRate μm Ks) D Sf y z 1) _
    simpa only [vectorField_apply_one] using
      (contDiff_const.mul (contDiff_const.sub hS)).contDiffOn.sub
        ((hμ.mul hX.contDiffOn).div_const y)

private lemma monodField_boundary_nonneg {μm Ks D Sf y : ℝ} (hD : 0 < D) (hSf : 0 ≤ Sf)
    {z : Fin 2 → ℝ} (i : Fin 2) (hi : z i = 0) :
    0 ≤ vectorField (mmRate μm Ks) D Sf y z i := by
  fin_cases i
  · change z 0 = 0 at hi
    change 0 ≤ vectorField (mmRate μm Ks) D Sf y z 0
    simp [hi]
  · change z 1 = 0 at hi
    change 0 ≤ vectorField (mmRate μm Ks) D Sf y z 1
    simpa [hi, mmRate] using mul_nonneg hD.le hSf

private lemma nonneg_on_Icc {μm Ks D Sf y T : ℝ} (hKs : 0 < Ks) (hD : 0 < D)
    (hSf : 0 ≤ Sf) (hT : 0 ≤ T) {x : ℝ → Fin 2 → ℝ} (h₀ : 0 ≤ x 0)
    (hx : IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate μm Ks) D Sf y) (Icc 0 T))
    (hpole : ∀ t ∈ Icc 0 T, -Ks < x t 1) : MapsTo x (Icc 0 T) (Ici 0) := by
  let U : Set (Fin 2 → ℝ) := {z | -Ks < z 1}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply 1)
  obtain ⟨tmin, htmin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT⟩
    ((continuous_apply 1).comp_continuousOn hx.continuousOn)
  let c := min 0 (x tmin 1)
  have hc : -Ks < c := lt_min (neg_lt_zero.mpr hKs) (hpole tmin htmin)
  let clip (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![z 0, max c (z 1)]
  have hclip (z : Fin 2 → ℝ) : clip z ∈ U := hc.trans_le (le_max_left _ _)
  have hclip_eq {z : Fin 2 → ℝ} (hz : c ≤ z 1) : clip z = z := by
    ext i
    fin_cases i <;> simp [clip, max_eq_right hz]
  have hclipLip : LipschitzWith 1 clip := LipschitzWith.mk_one fun z w ↦ by
    refine (dist_pi_le_iff dist_nonneg).2 fun i ↦ ?_
    fin_cases i
    · simpa [clip] using dist_le_pi_dist z w 0
    · calc
        dist (clip z 1) (clip w 1) ≤ dist (z 1) (w 1) := by
          simpa [clip] using (LipschitzWith.id.const_max c).dist_le_mul (z 1) (w 1)
        _ ≤ dist z w := dist_le_pi_dist z w 1
  let F := vectorField (mmRate μm Ks) D Sf y ∘ clip
  have hF : LocallyLipschitz F := by
    intro z
    obtain ⟨L, N, hN, hL⟩ := monodField_locallyLipschitzOn μm Ks D Sf y (hclip z)
    rw [hU.nhdsWithin_eq (hclip z)] at hN
    exact ⟨L, clip ⁻¹' N, hclipLip.continuous.continuousAt hN,
      by simpa only [mul_one] using hL.comp hclipLip.lipschitzOnWith (mapsTo_preimage clip N)⟩
  apply Nagumo.mapsTo_of_mem_posTangentConeAt hF isClosed_Ici ?_ ?_ h₀
  · intro z hz
    rw [Nagumo.mem_posTangentConeAt_iff]
    intro ε hε δ hδ
    have hRay (i : Fin 2) : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (z + r • F z) i := by
      change ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ z i + r * F z i
      by_cases hi : z i = 0
      · have hv : 0 ≤ F z i := by
          change 0 ≤ vectorField (mmRate μm Ks) D Sf y (clip z) i
          rw [hclip_eq ((min_le_left _ _).trans (hz 1))]
          exact monodField_boundary_nonneg hD hSf i hi
        filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
        simpa only [hi, zero_add] using mul_nonneg (mem_Ioi.mp hr).le hv
      · have hz' : 0 < z i := lt_of_le_of_ne (hz i) (Ne.symm hi)
        have hcont : ContinuousAt (fun r : ℝ ↦ z i + r * F z i) 0 := by fun_prop
        have hpos : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), 0 < z i + r * F z i :=
          hcont (Ioi_mem_nhds (by simpa using hz'))
        exact (hpos.filter_mono nhdsWithin_le_nhds).mono fun _ hr ↦ hr.le
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
    obtain ⟨r, hr, hray⟩ := (hsmall.and (eventually_all.2 hRay)).exists
    refine ⟨r, hr.1, hr.2, z + r • F z, hray, ?_⟩
    simpa only [add_sub_cancel_left, sub_self, norm_zero] using mul_nonneg hε.le hr.1.le
  · intro t ht
    have hct : c ≤ x t 1 := (min_le_right _ _).trans (hmin ht)
    simpa only [F, Function.comp_apply, hclip_eq hct] using hx t ht

private lemma bounds_on_forward_segment {μm Ks D Sf y : ℝ} (hKs : 0 < Ks) (hD : 0 < D)
    (hSf : 0 ≤ Sf) {I : Set ℝ} (hI : I.OrdConnected) (h0 : 0 ∈ I)
    {x : ℝ → Fin 2 → ℝ} (h₀ : 0 ≤ x 0)
    (hx : IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate μm Ks) D Sf y) I)
    (hpole : ∀ t ∈ I, 0 ≤ t → -Ks < x t 1) {t : ℝ} (ht : t ∈ I) (ht₀ : 0 ≤ t) :
    0 ≤ x t ∧ substrateEquivalent y (x t) ≤ max (substrateEquivalent y (x 0)) Sf := by
  have hseg := hI.out h0 ht
  refine ⟨nonneg_on_Icc hKs hD hSf ht₀ h₀ (hx.mono hseg)
    (fun s hs ↦ hpole s (hseg hs) hs.1) (right_mem_Icc.mpr ht₀), ?_⟩
  rw [(substrateEquivalent_relaxation hI h0 hx).2.1 t ht]
  let e := exp (-(D * t))
  let Z₀ := substrateEquivalent y (x 0)
  let M := max Z₀ Sf
  have he : 0 ≤ e := (exp_pos _).le
  have he₁ : e ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hD.le ht₀))
  calc
    Sf + (Z₀ - Sf) * e = (1 - e) * Sf + e * Z₀ := by ring
    _ ≤ (1 - e) * M + e * M :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr he₁))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) he)
    _ = M := by ring

/-- **Forward invariance and global existence for the chemostat.** Let the dilution rate `D`,
biomass yield `y`, maximum growth rate `μm` and half-saturation constant `Ks` be positive, and
let the feed substrate concentration `Sf` be nonnegative. Use the Monod rate
`μ(S) = μm S / (Ks + S)` and the chemostat balances `X' = (μ(S) - D) X` and
`S' = D (Sf - S) - μ(S) X / y`, without death or maintenance. A state is indexed by `Fin 2`,
with biomass at `0` and substrate at `1`.

For every componentwise nonnegative initial state `x₀`, there is an integral curve on
`[0, ∞)` with `x(0) = x₀`, with the derivative at `0` taken within the half-line. For all
`t ≥ 0` its state is nonnegative and the substrate equivalent `Z(t) = S(t) + X(t) / y`
satisfies `Z(t) ≤ max (Z(0)) Sf`. In addition, these same bounds hold for every integral curve
on an interval containing `0`, at every nonnegative time of that interval, provided its
initial state is `x₀` and it lies in the natural domain `S > -Ks` at the nonnegative times
of the interval. Both denominators are positive on the resulting forward trajectories.

See James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd ed., §10.5, Eq. (10.18), p. 596 (the model), and Hal L. Smith and Paul Waltman,
*The Theory of the Chemostat: Dynamics of Microbial Competition*, Chapter 1, pp. 1–27. -/
theorem exists_forward_monod_solution {D y μm Ks Sf : ℝ} (hD : 0 < D) (hy : 0 < y)
    (_hμm : 0 < μm) (hKs : 0 < Ks) (hSf : 0 ≤ Sf) {x₀ : Fin 2 → ℝ} (h₀ : 0 ≤ x₀) :
    (∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
      IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate μm Ks) D Sf y) (Ici 0) ∧
      ∀ t ≥ 0, 0 ≤ x t ∧ substrateEquivalent y (x t) ≤ max (substrateEquivalent y x₀) Sf) ∧
    (∀ {I : Set ℝ}, I.OrdConnected → 0 ∈ I → ∀ {x : ℝ → Fin 2 → ℝ}, x 0 = x₀ →
      IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate μm Ks) D Sf y) I →
      (∀ t ∈ I, 0 ≤ t → -Ks < x t 1) →
      ∀ t ∈ I, 0 ≤ t → 0 ≤ x t ∧
        substrateEquivalent y (x t) ≤ max (substrateEquivalent y x₀) Sf) := by
  have hbounds {I : Set ℝ} (hI : I.OrdConnected) (h0I : 0 ∈ I)
      {x : ℝ → Fin 2 → ℝ} (hx₀ : x 0 = x₀)
      (hx : IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate μm Ks) D Sf y) I)
      (hpole : ∀ t ∈ I, 0 ≤ t → -Ks < x t 1) (t : ℝ) (ht : t ∈ I) (ht₀ : 0 ≤ t) :
      0 ≤ x t ∧ substrateEquivalent y (x t) ≤ max (substrateEquivalent y x₀) Sf := by
    simpa only [hx₀] using bounds_on_forward_segment hKs hD hSf hI h0I
      (hx₀.symm ▸ h₀) hx hpole ht ht₀
  refine ⟨?_, hbounds⟩
  let U : Set (Fin 2 → ℝ) := {z | -Ks < z 1}
  let F := vectorField (mmRate μm Ks) D Sf y
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply 1)
  have hFU : LocallyLipschitzOn U F := monodField_locallyLipschitzOn μm Ks D Sf y
  let V : Set (ℝ × (Fin 2 → ℝ)) := univ ×ˢ U
  have hV : IsOpen V := isOpen_univ.prod hU
  have hx₀V : ((0 : ℝ), x₀) ∈ V := ⟨mem_univ _, (neg_lt_zero.mpr hKs).trans_le (h₀ 1)⟩
  obtain ⟨I, x, hx₀, -, h0I, hIcc, hx, hexit⟩ := ode_maximal_solution_exit_compact
    V (fun p ↦ F p.2) 0 x₀ hV hx₀V
    (hFU.continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)) (by
      intro p hp
      obtain ⟨L, N, hN, hL⟩ := hFU hp.2
      rw [hU.nhdsWithin_eq hp.2] at hN
      exact ⟨L, univ ×ˢ N, prod_mem_nhds univ_mem hN,
        fun _ u v hu hv ↦ hL.dist_le_mul u hu.1.2 v hv.1.2⟩)
  have hxCurve : IsIntegralCurveOn x (fun _ ↦ F) I := fun t ht ↦ (hx t ht).2.hasDerivWithinAt
  have hbound := hbounds ⟨hIcc⟩ h0I hx₀ hxCurve (fun t ht _ ↦ (hx t ht).1.2)
  have hUnbounded : ¬ BddAbove I := by
    rintro ⟨b, hb⟩
    let M := max (substrateEquivalent y x₀) Sf
    let B : Set (Fin 2 → ℝ) := Icc 0 ![y * M, M]
    let K : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 b ×ˢ B
    have hKV : K ⊆ V := fun p hp ↦ ⟨mem_univ _, (neg_lt_zero.mpr hKs).trans_le (hp.2.1 1)⟩
    obtain ⟨c, hc, hcExit⟩ := (hexit K (isCompact_Icc.prod isCompact_Icc) hKV).1
    let t := max c 0
    have ht : t ∈ I := by
      rcases le_total c 0 with h | h
      · simpa only [t, max_eq_right h] using h0I
      · simpa only [t, max_eq_left h] using hc
    obtain ⟨hnonneg, hZ⟩ := hbound t ht (le_max_right _ _)
    change x t 1 + x t 0 / y ≤ M at hZ
    have hB : x t ∈ B := by
      refine ⟨hnonneg, ?_⟩
      intro i
      fin_cases i
      · have hX : x t 0 / y ≤ M := (le_add_of_nonneg_left (hnonneg 1)).trans hZ
        simpa [mul_comm] using (div_le_iff₀ hy).mp hX
      · have hS : x t 1 ≤ M := by linarith [div_nonneg (hnonneg 0) hy.le]
        simpa using hS
    exact hcExit t ht (le_max_left _ _) ⟨⟨le_max_right _ _, hb ht⟩, hB⟩
  have hsub : Ici 0 ⊆ I := by
    rw [not_bddAbove_iff] at hUnbounded
    intro t ht
    obtain ⟨s, hs, hts⟩ := hUnbounded t
    exact hIcc 0 h0I s hs ⟨ht, hts.le⟩
  exact ⟨x, hx₀, hxCurve.mono hsub, fun t ht ↦ hbound t (hsub ht) ht⟩

end Domains.Biology.Dynamics.Chemostat
