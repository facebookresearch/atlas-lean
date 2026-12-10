/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Tactic.Module

/-!
# Existence of a minimum-area convex cover of the unit arcs

A bent unit arc forces every convex cover to contain a disk of a fixed positive radius. Centering
this disk makes covers of bounded area uniformly bounded. In the Hausdorff limit, each arc still
fits by a direct rigid motion. Contraction towards the common disk gives the area inequality in
the direction needed for a minimum.

Source: *Optimization Problems*, constant 13a, revision
`2c1968cd520b60f1cf3cf50749f7285e800e4e15` (minimal convex covers and Blaschke selection).
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal Pointwise

namespace MoserConvexWormCoverConstant

/-- **The minimal-convex-cover claim.** Call a nonempty convex set $\Omega \subseteq \mathbb{C}$ a
convex universal cover if every continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of length
exactly $1$ can be moved into $\Omega$ by some rotation followed by a translation, and let the
convex worm cover constant be the infimum of the areas (Lebesgue measures) of all convex
universal covers, which is a finite real number. This is the proposition that some convex
universal cover has area equal to the convex worm cover constant.

Attainment of the minimum is a claim to be proved; it is not built into the definition of the
constant.

Source:
Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc adaptation.
-/
def minimalConvexCoverExists : Prop :=
  ∃ Ω : Set ℂ, IsConvexUniversalCover Ω ∧
    volume Ω = ENNReal.ofReal convexWormCoverConstant

private def bend (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then ((1 / 2 - t : ℝ) : ℂ) else ((t - 1 / 2 : ℝ) : ℂ) * Complex.I

private lemma bend_lipschitz : LipschitzWith 1 bend := by
  apply LipschitzWith.mk_one
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y x (le_of_not_ge hxy)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), dist_eq_norm]
  by_cases hy : y ≤ 1 / 2
  · simp only [bend, ite_eq_left hy, ite_eq_left (hxy.trans hy), ← Complex.ofReal_sub,
      Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]; linarith
  by_cases hx : x ≤ 1 / 2
  · simp only [bend, ite_eq_left hx, ite_eq_right hy]
    calc _ ≤ ‖((1 / 2 - x : ℝ) : ℂ)‖ + ‖((y - 1 / 2 : ℝ) : ℂ) * Complex.I‖ := norm_sub_le ..
      _ = _ := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx),
          abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy))]
        ring
  · simp only [bend, ite_eq_right hx, ite_eq_right hy, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonpos (by linarith)]; linarith

private def bentPath : C(ArcParameter, ℂ) :=
  ⟨fun t ↦ bend t, bend_lipschitz.continuous.comp continuous_subtype_val⟩

private def mid : ArcParameter := ⟨1 / 2, by constructor <;> norm_num⟩

private lemma bend_zero : bentPath 0 = ((1 / 2 : ℝ) : ℂ) := by
  norm_num [bentPath, bend]

private lemma bend_mid : bentPath mid = 0 := by simp [bentPath, mid, bend]

private lemma bend_one : bentPath 1 = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
  norm_num [bentPath, bend]

private lemma bent_length : eVariationOn bentPath univ = 1 := by
  apply le_antisymm
  · change eVariationOn (bend ∘ (Subtype.val : ArcParameter → ℝ)) univ ≤ 1
    simpa [parameter_variation] using bend_lipschitz.lipschitzOnWith.comp_eVariationOn_le
      (g := (Subtype.val : ArcParameter → ℝ)) (s := univ) (Set.mapsTo_univ _ _)
  · have h0 : (0 : ArcParameter) ≤ mid := by change (0 : ℝ) ≤ 1 / 2; norm_num
    have h1 : mid ≤ (1 : ArcParameter) := by change (1 / 2 : ℝ) ≤ 1; norm_num
    have h := eVariationOn.Icc_add_Icc (s := (univ : Set ArcParameter)) bentPath h0 h1 (mem_univ _)
    have h₁ := eVariationOn.edist_le bentPath (s := univ ∩ Icc 0 mid)
      (x := 0) (y := mid) (by simp [h0]) (by simp [h0])
    have h₂ := eVariationOn.edist_le bentPath (s := univ ∩ Icc mid 1)
      (x := mid) (y := 1) (by simp [h1]) (by simp [h1])
    have hle := ((add_le_add h₁ h₂).trans_eq h).trans (eVariationOn.mono _ (subset_univ _))
    rw [bend_zero, bend_mid, bend_one, edist_dist, edist_dist, dist_zero_right, dist_zero_left,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hle
    norm_num at hle ⊢
    exact hle

private def center : ℂ := ⟨1 / 8, 1 / 8⟩

-- A small disk fits in the triangle with vertices 0, 1/2 and i/2.
private lemma bent_disk {C : Set ℂ} (hC : Convex ℝ C) (h0 : 0 ∈ C)
    (h1 : ((1 / 2 : ℝ) : ℂ) ∈ C) (hI : ((1 / 2 : ℝ) : ℂ) * Complex.I ∈ C) :
    closedBall center (1 / 16) ⊆ C := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hx := abs_le.mp ((Complex.abs_re_le_norm (z - center)).trans hz)
  have hy := abs_le.mp ((Complex.abs_im_le_norm (z - center)).trans hz)
  simp only [Complex.sub_re, Complex.sub_im, center] at hx hy
  have h := hC.add_smul_sub_mem h0 h1 (t := 4 * z.re) ⟨by linarith, by linarith⟩
  have k := hC.add_smul_sub_mem h0 hI (t := 4 * z.im) ⟨by linarith, by linarith⟩
  have m := hC h k (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  convert m using 1
  apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

private lemma cover_inball {Ω : Set ℂ} (hΩ : IsConvexUniversalCover Ω) :
    ∃ c, closedBall c (1 / 16) ⊆ Ω := by
  obtain ⟨θ, b, hb⟩ := hΩ.2.2 ⟨bentPath, bent_length⟩
  change ∀ t, move θ b (bentPath t) ∈ Ω at hb
  let C := move θ b ⁻¹' Ω
  have hc : Convex ℝ C := by
    intro x hx y hy a e ha he hae
    have h := hΩ.2.1 hx hy ha he hae
    change move θ b (a • x + e • y) ∈ Ω
    convert h using 1
    simp only [move, Complex.real_smul, mul_add]
    have hw : (a : ℂ) + (e : ℂ) = 1 := by exact_mod_cast hae
    linear_combination -b * hw
  have h0 : 0 ∈ C := bend_mid ▸ hb mid
  have h1 : ((1 / 2 : ℝ) : ℂ) ∈ C := bend_zero ▸ hb 0
  have hI : ((1 / 2 : ℝ) : ℂ) * Complex.I ∈ C := bend_one ▸ hb 1
  refine ⟨move θ b center, fun z hz ↦ ?_⟩
  let u := Complex.exp (θ * Complex.I)
  let y := (z - b) / u
  have hne : u ≠ 0 := Complex.exp_ne_zero _
  have hmy : move θ b y = z := by dsimp [move, y, u]; field_simp; ring
  have hy : y ∈ closedBall center (1 / 16) := by
    rw [mem_closedBall, ← (move_isometry θ b).dist_eq y center, hmy]
    exact hz
  exact hmy ▸ (bent_disk hc h0 h1 hI hy : move θ b y ∈ Ω)

-- The two coordinate radii of the inball give triangles controlling both coordinates of z.
private lemma outer_bound {C : Set ℂ} (hc : Convex ℝ C) (hclosed : IsClosed C)
    (hb : closedBall 0 (1 / 16) ⊆ C) (hfin : volume C ≠ ⊤) :
    C ⊆ closedBall 0 (64 * (volume C).toReal) := by
  let e := Complex.orthonormalBasisOneI.repr
  let S := e.symm ⁻¹' C
  have he : volume S = volume C :=
    e.symm.measurePreserving.measure_preimage hclosed.measurableSet.nullMeasurableSet
  have hcv : Convex ℝ S := hc.linear_preimage e.symm.toLinearEquiv.toLinearMap
  have coord (z : ℂ) : (e z).ofLp = ![z.re, z.im] := Complex.orthonormalBasisOneI_repr_apply z
  intro z hz
  let r : ℝ := 1 / 16
  have tri (v : ℂ) (hv : ‖v‖ ≤ r) : |v.re * z.im - v.im * z.re| / 2 ≤ (volume C).toReal := by
    let T := convexHull ℝ ({0, e v, e z} : Set (EuclideanSpace ℝ (Fin 2)))
    have hT : T ⊆ S := by
      apply convexHull_min _ hcv
      rintro y (rfl | rfl | rfl)
      · change e.symm 0 ∈ C
        simpa using hb (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 16))
      · change e.symm (e v) ∈ C
        simpa using hb (show v ∈ closedBall 0 (1 / 16) by simpa [r] using hv)
      · change e.symm (e z) ∈ C
        simpa using hz
    have h := ENNReal.toReal_mono hfin ((measure_mono hT).trans_eq he)
    rw [show volume T = _ from rfl, toReal_volume_convexHull_triangle] at h
    simpa only [sub_zero, coord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using h
  have hi := tri (r : ℂ) (by simp [r])
  have hr := tri ((r : ℂ) * Complex.I) (by simp [r])
  norm_num [r, Complex.mul_re, Complex.mul_im, abs_mul, abs_div] at hi hr
  rw [mem_closedBall, dist_zero_right]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

private abbrev Bodies := NonemptyCompacts ℂ

-- Close and translate a cover. Convex boundaries are null, and translation preserves area.
private lemma normalize {Ω : Set ℂ} (hΩ : IsConvexUniversalCover Ω) (hfin : volume Ω ≠ ⊤) :
    ∃ K : Bodies, IsConvexUniversalCover (K : Set ℂ) ∧ closedBall 0 (1 / 16) ⊆ (K : Set ℂ) ∧
      volume (K : Set ℂ) = volume Ω ∧ (K : Set ℂ) ⊆ closedBall 0 (64 * (volume Ω).toReal) := by
  obtain ⟨c, hc⟩ := cover_inball hΩ
  let S := (fun x : ℂ ↦ c + x) ⁻¹' closure Ω
  have hcl : IsClosed S := isClosed_closure.preimage (continuous_const.add continuous_id)
  have hvol : volume S = volume Ω :=
    (measure_preimage_add volume c _).trans
      (measure_congr (closure_ae_eq_of_null_frontier (hΩ.2.1.addHaar_frontier volume)))
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change c + (a • x + b • y) ∈ closure Ω
    convert hΩ.2.1.closure hx hy ha hb hab using 1
    match_scalars <;> linarith
  have hin : closedBall 0 (1 / 16) ⊆ S := by
    intro z hz
    apply subset_closure
    apply hc
    simpa [mem_closedBall, dist_eq_norm] using hz
  have hcov : CoversEveryUnitArc S := by
    intro arc
    obtain ⟨θ, v, hv⟩ := hΩ.2.2 arc
    refine ⟨θ, v - c, fun t ↦ ?_⟩
    change c + move θ (v - c) (arc.path t) ∈ closure Ω
    convert subset_closure (hv t) using 1
    simp only [move]; abel
  have hbound := outer_bound hconv hcl hin (hvol.trans_ne hfin)
  rw [hvol] at hbound
  have hcompact := (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset hcl hbound
  exact ⟨⟨⟨S, hcompact⟩, hcov.nonempty⟩, ⟨hcov.nonempty, hconv, hcov⟩, hin, hvol, hbound⟩

private lemma mem_limit {K : ℕ → Bodies} {C : Bodies} (hK : Tendsto K atTop (𝓝 C))
    {x : ℕ → ℂ} {p : ℂ} (hx : Tendsto x atTop (𝓝 p)) (hm : ∀ n, x n ∈ K n) : p ∈ C :=
  NonemptyCompacts.isClosed_setOfPred_mem.mem_of_tendsto (hx.prodMk_nhds hK) (.of_forall hm)

private lemma approximate {K : ℕ → Bodies} {C : Bodies} (hK : Tendsto K atTop (𝓝 C))
    {p : ℂ} (hp : p ∈ C) : ∃ x : ℕ → ℂ, (∀ n, x n ∈ K n) ∧ Tendsto x atTop (𝓝 p) := by
  choose x hx hd using fun n ↦ (K n).isCompact.exists_infDist_eq_dist (K n).nonempty p
  refine ⟨x, hx, ?_⟩
  have hcont := (TopologicalSpace.NonemptyCompacts.lipschitz_infDist_const p).continuous
  have h := (hcont.tendsto C).comp hK
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := (Metric.tendsto_nhds.mp h) ε hε
  filter_upwards [he] with n hn
  simpa [Function.comp_def, infDist_zero_of_mem hp, hd n, dist_comm] using hn

private lemma convex_limit {K : ℕ → Bodies} {C : Bodies} (hK : Tendsto K atTop (𝓝 C))
    (hc : ∀ n, Convex ℝ (K n : Set ℂ)) : Convex ℝ (C : Set ℂ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨u, hu, tu⟩ := approximate hK hx
  obtain ⟨v, hv, tv⟩ := approximate hK hy
  exact mem_limit hK ((tu.const_smul a).add (tv.const_smul b))
    (fun n ↦ hc n (hu n) (hv n) ha hb hab)

-- Anchor the translation at the initial point. For each fixed arc the rotations and anchors
-- range over a compact product; one subsequence works for all parameters of that arc.
private lemma covers_limit {K : ℕ → Bodies} {C : Bodies} (hK : Tendsto K atTop (𝓝 C))
    {R : ℝ} (hbound : ∀ n, (K n : Set ℂ) ⊆ closedBall 0 R)
    (hc : ∀ n, CoversEveryUnitArc (K n : Set ℂ)) : CoversEveryUnitArc (C : Set ℂ) := by
  intro arc
  choose θ b hb using fun n ↦ hc n arc
  let u (n : ℕ) := Complex.exp (θ n * Complex.I)
  let a (n : ℕ) := move (θ n) (b n) (arc.path 0)
  have hm (n : ℕ) : (u n, a n) ∈ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) R :=
    ⟨by simpa only [mem_sphere, dist_zero_right] using Complex.norm_exp_ofReal_mul_I (θ n),
      hbound n (hb n 0)⟩
  obtain ⟨⟨v, c⟩, hvc, φ, hφ, hlim⟩ :=
    ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) R)).tendsto_subseq hm
  have hv : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hvc.1
  have harg : Complex.exp (v.arg * Complex.I) = v := by
    simpa only [hv, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I v
  refine ⟨v.arg, c - v * arc.path 0, fun t ↦ ?_⟩
  have hx : v * (arc.path t - arc.path 0) + c ∈ C := by
    apply mem_limit (hK.comp hφ.tendsto_atTop)
      (((continuous_fst.tendsto (v, c)).comp hlim).mul_const
        (arc.path t - arc.path 0) |>.add ((continuous_snd.tendsto (v, c)).comp hlim))
    intro n
    change u (φ n) * (arc.path t - arc.path 0) + a (φ n) ∈ K (φ n)
    have eqn : u (φ n) * (arc.path t - arc.path 0) + a (φ n) =
        move (θ (φ n)) (b (φ n)) (arc.path t) := by dsimp [a, u, move]; ring
    rw [eqn]
    exact hb (φ n) t
  change Complex.exp (v.arg * Complex.I) * arc.path t + (c - v * arc.path 0) ∈ C
  rw [harg]
  convert hx using 1
  ring

-- If two compact sets are close, contracting the first towards the common inball puts it
-- inside the second. The slack (1-λ)r absorbs the Hausdorff error uniformly over all points.
private lemma contraction_subset {C K : Bodies} (hc : Convex ℝ (K : Set ℂ))
    (hb : closedBall 0 (1 / 16) ⊆ (K : Set ℂ)) {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    (hd : dist C K < (1 - q) / (16 * q)) : q • (C : Set ℂ) ⊆ (K : Set ℂ) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hd
    (hausdorffEDist_ne_top_of_nonempty_of_bounded C.nonempty K.nonempty
      C.isCompact.isBounded K.isCompact.isBounded)
  let w := (q / (1 - q)) • (x - y)
  have hw : w ∈ K := by
    apply hb
    rw [mem_closedBall, dist_zero_right, show ‖w‖ = _ from norm_smul _ _,
      Real.norm_of_nonneg (div_nonneg hq.le (sub_nonneg.mpr h1.le)), ← dist_eq_norm]
    calc q / (1 - q) * dist x y ≤ q / (1 - q) * ((1 - q) / (16 * q)) := by gcongr
      _ = _ := by field_simp
  have h := hc hy hw hq.le (sub_nonneg.mpr h1.le) (by ring : q + (1 - q) = 1)
  convert h using 1
  change q • x = q • y + (1 - q) • ((q / (1 - q)) • (x - y))
  rw [smul_smul, mul_div_cancel₀ _ (sub_ne_zero.mpr h1.ne')]
  module

private lemma area_limit {K : ℕ → Bodies} {C : Bodies} (hK : Tendsto K atTop (𝓝 C))
    (hc : ∀ n, Convex ℝ (K n : Set ℂ)) (hb : ∀ n, closedBall 0 (1 / 16) ⊆ (K n : Set ℂ))
    {a : ℝ≥0∞} (ha : Tendsto (fun n ↦ volume (K n : Set ℂ)) atTop (𝓝 a)) :
    volume (C : Set ℂ) ≤ a := by
  have step (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
      ENNReal.ofReal (q ^ 2) * volume (C : Set ℂ) ≤ a := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ha
    have he := (Metric.tendsto_nhds.mp hK) ((1 - q) / (16 * q)) (by positivity)
    filter_upwards [he] with n hn
    rw [dist_comm] at hn
    have h := measure_mono (contraction_subset (hc n) (hb n) hq h1 hn) (μ := volume)
    simpa only [Measure.addHaar_smul_of_nonneg volume hq.le, Complex.finrank_real_complex] using h
  have hcont : Continuous (fun q : ℝ ↦ ENNReal.ofReal (q ^ 2) * volume (C : Set ℂ)) :=
    (ENNReal.continuous_mul_const C.isCompact.measure_lt_top.ne).comp
      (ENNReal.continuous_ofReal.comp (continuous_id.pow 2))
  have h := le_of_tendsto (hcont.continuousWithinAt (s := Iio 1) (x := 1))
    (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) (fun x hx ↦ step x hx.1 hx.2))
  simpa using h

-- A finite comparison area lets the entire minimizing sequence be normalized with one outer ball.
private lemma minimizing_areas : ∃ u : ℕ → ℝ≥0∞, Antitone u ∧
    Tendsto u atTop (𝓝 convexCoverAreaInfimum) ∧ (∀ n, u n ∈ convexCoverAreas) ∧ u 0 ≠ ⊤ := by
  obtain ⟨u, hu, ht, hm⟩ := exists_seq_tendsto_sInf convexCoverAreas_nonempty
    (OrderBot.bddBelow convexCoverAreas)
  by_cases h : ∃ n, u n ≠ ⊤
  · obtain ⟨k, hk⟩ := h
    refine ⟨fun n ↦ u (n + k), fun _ _ h ↦ hu (Nat.add_le_add_right h k), ?_,
      fun n ↦ hm (n + k), by simpa using hk⟩
    exact ht.comp (tendsto_add_atTop_nat k)
  · push Not at h
    have htop : Tendsto u atTop (𝓝 ⊤) := by simpa only [funext h] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (⊤ : ℝ≥0∞)) atTop (𝓝 ⊤))
    exact (convexCoverAreaInfimum_ne_top (tendsto_nhds_unique ht htop)).elim

/-- **A minimal convex cover for unit arcs exists.** Call a nonempty convex set
$\Omega \subseteq \mathbb{C}$ a convex universal cover if every continuous curve
$\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$ can be moved into $\Omega$ by some rotation
followed by a translation, and let the convex worm cover constant be the infimum of the areas
(Lebesgue measures) of all convex universal covers, which is a finite real number. Then some
convex universal cover has area equal to the convex worm cover constant.

Source: Optimization Problems, constant 13a, closed claim `minimalConvexCoverExists`.
-/
theorem minimalConvexCoverExists_holds : minimalConvexCoverExists := by
  classical
  obtain ⟨u, hu, ht, hm, hf⟩ := minimizing_areas
  choose Ω hΩ he using hm
  have hf' (n : ℕ) : volume (Ω n) ≠ ⊤ := by
    rw [he n]; exact ne_top_of_le_ne_top hf (hu (Nat.zero_le n))
  choose K hk hin harea hout using fun n ↦ normalize (hΩ n) (hf' n)
  let R := 64 * (u 0).toReal
  have hbound (n : ℕ) : (K n : Set ℂ) ⊆ closedBall 0 R := by
    apply (hout n).trans (closedBall_subset_closedBall ?_)
    rw [he n]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf (hu (Nat.zero_le n))) (by norm_num)
  have hfamily := NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall (0 : ℂ) R)
  obtain ⟨C, -, φ, hφ, hlim⟩ := hfamily.tendsto_subseq hbound
  have hC : IsConvexUniversalCover (C : Set ℂ) :=
    ⟨C.nonempty, convex_limit hlim (fun n ↦ (hk (φ n)).2.1),
      covers_limit hlim (fun n ↦ hbound (φ n)) (fun n ↦ (hk (φ n)).2.2)⟩
  have hav : Tendsto (fun n ↦ volume (K (φ n) : Set ℂ)) atTop (𝓝 convexCoverAreaInfimum) := by
    simpa only [harea, he, Function.comp_def] using ht.comp hφ.tendsto_atTop
  refine ⟨C, hC, ?_⟩
  rw [convexWormCoverConstant, ENNReal.ofReal_toReal convexCoverAreaInfimum_ne_top]
  exact le_antisymm (area_limit hlim (fun n ↦ (hk (φ n)).2.1) (fun n ↦ hin (φ n)) hav)
    (sInf_le ⟨C, hC, rfl⟩)

end MoserConvexWormCoverConstant
