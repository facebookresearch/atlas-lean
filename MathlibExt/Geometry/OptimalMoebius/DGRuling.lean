/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OptimalMoebius.DGFlat
public import MathlibExt.Geometry.OptimalMoebius.DGHessian

/-!
# Paper Moebius bands: every non-flat point lies on a ruling

Let $f$ be a Moebius band map (`IsMoebiusEmbedding`). This file proves Schwartz's Lemma 2.2: every
non-flat point $p$ of the open strip lies on a ruling, a segment from $(0, y_0)$ to $(1, y_1)$ on
which $f$ is affine, and every point of that ruling, endpoints included, is non-flat
(`exists_ruling_of_mem_nonflatSet`).

## Proof

At a non-flat point the second derivative of $f$ takes values in the normal line and has a
one-dimensional kernel spanned by some $v$ (Gauss equation). Pairing $f$ with a fixed vector $m$
gives a scalar function $\varphi = \langle m, f \rangle$ with degenerate Hessian, and
`hessian_kernel_line` and `hessian_bounded_below` show that $v$ stays in the kernel along the
straight line through $p$ in direction $v$ and that the transverse entry stays away from zero, by a
continuity argument along the line (`kernel_forward`). Hence $f$ is affine on the whole chord of
the strip through $p$ in direction $v$. The chord cannot be vertical: $f$ is $2a$-periodic in $y$,
and an affine map constant on two points of a vertical line has a non-injective derivative.
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open ContDiff Topology Set Filter
open MathlibExt.Geometry.OptimalMoebiusWanted.OptimalMoebius

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {f : ℝ² → ℝ³}

/-! ### Continuous induction on an interval -/

/-- Continuous induction: a property that holds at `0`, propagates to the right from every
point, and passes to limits from the left holds on `[0, T]`. -/
private lemma forall_Icc_of_continuous_induction {P : ℝ → Prop} {T : ℝ} (h0 : P 0)
    (hopen : ∀ t ∈ Ico 0 T, P t → ∀ᶠ s in 𝓝[>] t, P s)
    (hlim : ∀ t ∈ Ioc 0 T, (∀ s ∈ Ico 0 t, P s) → P t) : ∀ t ∈ Icc 0 T, P t := by
  set S : Set ℝ := {t | ∀ s ∈ Icc 0 t, P s}
  have hS0 : (0 : ℝ) ∈ S := fun s hs => by
    rw [le_antisymm hs.2 hs.1]
    exact h0
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htI : t ∈ Icc 0 T := closure_minimal inter_subset_right isClosed_Icc ht
    have hbelow : ∀ s ∈ Ico 0 t, P s := by
      intro s hs
      obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 ht (t - s) (by linarith [hs.2])
      rw [Real.dist_eq] at hdist
      exact hb.1 s ⟨hs.1, by linarith [(abs_lt.1 hdist).2]⟩
    refine ⟨fun s hs => ?_, htI⟩
    rcases hs.2.lt_or_eq with h | h
    · exact hbelow s ⟨hs.1, h⟩
    · rw [h]
      rcases htI.1.lt_or_eq with h0' | h0'
      · exact hlim t ⟨h0', htI.2⟩ hbelow
      · rw [← h0']
        exact h0
  have hsub := hclosed.Icc_subset_of_forall_mem_nhdsWithin hS0 (fun x hx => by
    obtain ⟨u, hu, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (hopen x hx.2 (hx.1 x ⟨hx.2.1, le_rfl⟩))
    filter_upwards [Ioo_mem_nhdsGT hu] with s hs
    intro r hr
    rcases le_or_gt r x with h | h
    · exact hx.1 r ⟨hr.1, h⟩
    · exact hsub ⟨h, lt_of_le_of_lt hr.2 hs.2⟩)
  intro t ht
  exact hsub ht t ⟨ht.1, le_rfl⟩

/-! ### Scalar second fundamental forms -/

lemma contDiffOn_inner_openStrip (hs : ContDiffOn ℝ ∞ f unitStrip) (m : ℝ³) :
    ContDiffOn ℝ ∞ (fun q => inner ℝ m (f q)) openStrip :=
  contDiffOn_const.inner ℝ (hs.mono openStrip_subset_unitStrip)

lemma fderiv_inner_apply (hs : ContDiffOn ℝ ∞ f unitStrip) {q : ℝ²} (hq : q ∈ openStrip)
    (m : ℝ³) (Y : ℝ²) :
    fderiv ℝ (fun q => inner ℝ m (f q)) q Y = inner ℝ m (fderiv ℝ f q Y) := by
  rw [((hasFDerivAt_const m q).inner ℝ (hasFDerivAt_fderiv hs hq)).fderiv]
  simp [fderivInnerCLM_apply]

/-- Let $f$ be smooth on the unit strip. At a point $x$ of the open strip, the Hessian of
$\langle m, f \rangle$ is $\langle m, D^2 f(x) \rangle$, with $D^2 f$ the second derivative
within the strip. -/
lemma fderiv_fderiv_inner (hs : ContDiffOn ℝ ∞ f unitStrip) {x : ℝ²} (hx : x ∈ openStrip)
    (m : ℝ³) (X Y : ℝ²) :
    fderiv ℝ (fderiv ℝ fun q => inner ℝ m (f q)) x X Y = inner ℝ m (stripHess f x X Y) := by
  have hφ : ContDiffAt ℝ ∞ (fun q => inner ℝ m (f q)) x :=
    (contDiffOn_inner_openStrip hs m).contDiffAt (mem_openStrip_nhds hx)
  have hD : HasFDerivAt (fderiv ℝ fun q => inner ℝ m (f q))
      (fderiv ℝ (fderiv ℝ fun q => inner ℝ m (f q)) x) x :=
    ((hφ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 := (ContinuousLinearMap.apply ℝ _ Y).hasFDerivAt.comp x hD
  have h2 := ((hasFDerivAt_const m x).inner ℝ
    ((ContinuousLinearMap.apply ℝ _ Y).hasFDerivAt.comp x
      (hasFDerivAt_fderiv_fderiv hs hx))).congr_of_eventuallyEq
    (f₁ := fun q => fderiv ℝ (fun q => inner ℝ m (f q)) q Y) (by
      filter_upwards [mem_openStrip_nhds hx] with q hq using fderiv_inner_apply hs hq m Y)
  have := congrArg (fun L => L X) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, zero_apply, inner_zero_left,
    add_zero] at this
  rw [this, stripHess_eq hx]

/-! ### The kernel at a non-flat point -/

section Kernel

variable (hs : ContDiffOn ℝ ∞ f unitStrip)
  (hi : ∀ x ∈ unitStrip, Isometry (fderivWithin ℝ f unitStrip x))
include hs hi

/-- Let $f$ be smooth on the unit strip with isometric derivative within it. At a non-flat point
$p$ there are $m$ and linearly independent $v, w$ with
$\langle m, D^2 f(p)(v, v) \rangle = \langle m, D^2 f(p)(v, w) \rangle = 0$ and
$\langle m, D^2 f(p)(w, w) \rangle \ne 0$ (second derivatives within the strip). -/
lemma exists_kernel_of_mem_nonflatSet {p : ℝ²} (hp : p ∈ nonflatSet f) :
    ∃ (m : ℝ³) (v w : ℝ²), v 0 * w 1 - v 1 * w 0 ≠ 0 ∧
      inner ℝ m (stripHess f p v v) = 0 ∧ inner ℝ m (stripHess f p v w) = 0 ∧
      inner ℝ m (stripHess f p w w) ≠ 0 := by
  obtain ⟨hpS, hne⟩ := hp
  obtain ⟨X, Y, hXY⟩ : ∃ X Y, stripHess f p X Y ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hne (ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => h X Y)
  set m := stripHess f p X Y with hm
  set e₀ : ℝ² := !₂[1, 0] with he₀
  set e₁ : ℝ² := !₂[0, 1] with he₁
  have hdet01 : e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0 ≠ 0 := by simp [e₀, e₁]
  have hsym : inner ℝ m (stripHess f p e₁ e₀) = inner ℝ m (stripHess f p e₀ e₁) := by
    rw [stripHess_symm hs hpS e₁ e₀]
  have hMA := inner_stripHess_det hs hi hpS m e₀ e₁
  have hXYne : inner ℝ m (stripHess f p X Y) ≠ 0 := by
    rw [← hm]
    exact fun h => hXY (inner_self_eq_zero.1 h)
  have hnz : ¬ (inner ℝ m (stripHess f p e₀ e₀) = 0 ∧ inner ℝ m (stripHess f p e₀ e₁) = 0 ∧
      inner ℝ m (stripHess f p e₁ e₁) = 0) := by
    rintro ⟨h00, h01, h11⟩
    have h10 : inner ℝ m (stripHess f p e₁ e₀) = 0 := by rw [hsym, h01]
    apply hXYne
    have hbasis : ∀ Z : ℝ², Z = Z 0 • e₀ + Z 1 • e₁ := fun Z => by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    rw [hbasis X, hbasis Y]
    simp only [map_add, map_smul, add_apply, smul_apply,
      inner_add_right, inner_smul_right, h00, h01, h10, h11, mul_zero, add_zero]
  by_cases h00 : inner ℝ m (stripHess f p e₀ e₀) = 0
  · have h01 : inner ℝ m (stripHess f p e₀ e₁) = 0 := by
      rw [h00, zero_mul, eq_comm] at hMA
      exact pow_eq_zero_iff (two_ne_zero) |>.1 hMA
    have h11 : inner ℝ m (stripHess f p e₁ e₁) ≠ 0 := fun h => hnz ⟨h00, h01, h⟩
    exact ⟨m, e₀, e₁, hdet01, h00, h01, h11⟩
  · refine ⟨m, inner ℝ m (stripHess f p e₀ e₁) • e₀ - inner ℝ m (stripHess f p e₀ e₀) • e₁, e₀,
      ?_, ?_, ?_, h00⟩
    · simpa [e₀, e₁] using h00
    · simp only [map_sub, map_smul, sub_apply,
        smul_apply, inner_sub_right, inner_smul_right, hsym]
      linear_combination (inner ℝ m (stripHess f p e₀ e₀)) * hMA
    · simp only [map_sub, map_smul, sub_apply,
        smul_apply, inner_sub_right, inner_smul_right, hsym]
      ring

end Kernel

/-! ### Propagation of the kernel along a line -/

section Propagation

variable (hs : ContDiffOn ℝ ∞ f unitStrip)
  (hi : ∀ x ∈ unitStrip, Isometry (fderivWithin ℝ f unitStrip x))
include hs hi

lemma hessian_inner_det_openStrip (m : ℝ³) (v w : ℝ²) :
    ∀ q ∈ openStrip, fderiv ℝ (fderiv ℝ fun q => inner ℝ m (f q)) q v v *
      fderiv ℝ (fderiv ℝ fun q => inner ℝ m (f q)) q w w =
      fderiv ℝ (fderiv ℝ fun q => inner ℝ m (f q)) q v w ^ 2 := fun q hq => by
  simp only [fderiv_fderiv_inner hs hq]
  exact inner_stripHess_det hs hi (openStrip_subset_unitStrip hq) m v w

omit hi in
lemma continuousOn_inner_stripHess_line (m : ℝ³) (p v X Y : ℝ²) {I : Set ℝ}
    (hI : ∀ t ∈ I, p + t • v ∈ unitStrip) :
    ContinuousOn (fun t : ℝ => inner ℝ m (stripHess f (p + t • v) X Y)) I :=
  (continuousOn_const.inner (continuousOn_stripHess_apply₂ hs X Y)).comp
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hI

/-- **Propagation of the kernel.** Let $f$ be smooth on the unit strip with isometric derivative
within it. Suppose $p + t v$ lies in the open strip for $0 \le t < T$ and in the strip for $t = T$.
If $\langle m, D^2 f(p)(v, v) \rangle = \langle m, D^2 f(p)(v, w) \rangle = 0$ and
$\langle m, D^2 f(p)(w, w) \rangle \ne 0$, then the same holds at $p + t v$ for every
$t \in [0, T]$, the endpoint $T$ included. -/
lemma kernel_forward {m : ℝ³} {p v w : ℝ²} {T : ℝ}
    (hint : ∀ t ∈ Ico 0 T, p + t • v ∈ openStrip) (hT : p + T • v ∈ unitStrip)
    (h0 : inner ℝ m (stripHess f p v v) = 0 ∧ inner ℝ m (stripHess f p v w) = 0 ∧
      inner ℝ m (stripHess f p w w) ≠ 0) :
    ∀ t ∈ Icc 0 T, inner ℝ m (stripHess f (p + t • v) v v) = 0 ∧
      inner ℝ m (stripHess f (p + t • v) v w) = 0 ∧
      inner ℝ m (stripHess f (p + t • v) w w) ≠ 0 := by
  have hstrip : ∀ s ∈ Icc 0 T, p + s • v ∈ unitStrip := fun s hs' => by
    rcases hs'.2.lt_or_eq with h | h
    · exact openStrip_subset_unitStrip (hint s ⟨hs'.1, h⟩)
    · rw [h]
      exact hT
  have hMA := hessian_inner_det_openStrip hs hi m v w
  refine forall_Icc_of_continuous_induction (by simpa using h0) (fun t ht hPt => ?_)
    (fun t ht hbelow => ?_)
  · have hq := hint t ht
    have hk := hessian_kernel_line isOpen_openStrip (contDiffOn_inner_openStrip hs m) hMA hq
      (by rw [fderiv_fderiv_inner hs hq]; exact hPt.2.1)
      (by rw [fderiv_fderiv_inner hs hq]; exact hPt.2.2)
    have htend : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_sub_right t).tendsto t
    have hline : Continuous fun s : ℝ => p + s • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hopen' : ∀ᶠ s in 𝓝 t, p + s • v ∈ openStrip :=
      hline.continuousAt.preimage_mem_nhds (mem_openStrip_nhds hq)
    have hcont : ContinuousAt (fun s : ℝ => inner ℝ m (stripHess f (p + s • v) w w)) t := by
      have h1 : ContinuousAt (fun q => inner ℝ m (stripHess f q w w)) (p + t • v) :=
        (continuousOn_const.inner (continuousOn_stripHess_apply₂ hs w w)).continuousAt
          (unitStrip_mem_nhds hq)
      exact ContinuousAt.comp (f := fun s : ℝ => p + s • v) h1 hline.continuousAt
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [htend.eventually hk, hopen', hcont.eventually_ne hPt.2.2]
      with s hks hos hns
    have heq : p + t • v + (s - t) • v = p + s • v := by
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    rw [heq, fderiv_fderiv_inner hs hos, fderiv_fderiv_inner hs hos] at hks
    exact ⟨hks.1, hks.2, hns⟩
  · have hline : ∀ s ∈ Ioo 0 t, p + s • v ∈ openStrip ∧
        fderiv ℝ (fderiv ℝ fun q => inner ℝ m (f q)) (p + s • v) v v = 0 ∧
        fderiv ℝ (fderiv ℝ fun q => inner ℝ m (f q)) (p + s • v) v w = 0 ∧
        fderiv ℝ (fderiv ℝ fun q => inner ℝ m (f q)) (p + s • v) w w ≠ 0 := by
      intro s hs'
      have hos := hint s ⟨hs'.1.le, hs'.2.trans_le ht.2⟩
      have hP := hbelow s ⟨hs'.1.le, hs'.2⟩
      simp only [fderiv_fderiv_inner hs hos]
      exact ⟨hos, hP⟩
    obtain ⟨δ, hδ, hbound⟩ := hessian_bounded_below isOpen_openStrip
      (contDiffOn_inner_openStrip hs m) hMA hline
    have htcl : t ∈ closure (Ioo 0 t) := by
      rw [closure_Ioo ht.1.ne]
      exact ⟨ht.1.le, le_rfl⟩
    have hsubI : Ioo 0 t ⊆ Icc 0 T := fun s hs' => ⟨hs'.1.le, hs'.2.le.trans ht.2⟩
    have hg : ∀ X Y, ContinuousWithinAt
        (fun s : ℝ => inner ℝ m (stripHess f (p + s • v) X Y)) (Ioo 0 t) t := fun X Y =>
      ((continuousOn_inner_stripHess_line hs m p v X Y hstrip) t
        ⟨ht.1.le, ht.2⟩).mono hsubI
    have hzero : ∀ X Y, (∀ s ∈ Ioo 0 t, inner ℝ m (stripHess f (p + s • v) X Y) = 0) →
        inner ℝ m (stripHess f (p + t • v) X Y) = 0 := by
      intro X Y hXY
      have h1 := (hg X Y).mem_closure_image htcl
      have h2 : (fun s : ℝ => inner ℝ m (stripHess f (p + s • v) X Y)) '' Ioo 0 t ⊆ {0} := by
        rintro _ ⟨s, hs', rfl⟩
        exact hXY s hs'
      simpa using closure_mono h2 h1
    refine ⟨hzero v v fun s hs' => (hbelow s ⟨hs'.1.le, hs'.2⟩).1,
      hzero v w fun s hs' => (hbelow s ⟨hs'.1.le, hs'.2⟩).2.1, fun h => ?_⟩
    have h1 := (hg w w).mem_closure_image htcl
    have h2 : (fun s : ℝ => inner ℝ m (stripHess f (p + s • v) w w)) '' Ioo 0 t ⊆
        {y | δ ≤ |y|} := by
      rintro _ ⟨s, hs', rfl⟩
      have := hbound s hs'
      rwa [fderiv_fderiv_inner hs (hline s hs').1] at this
    have h3 := closure_minimal h2 (isClosed_le continuous_const continuous_abs) h1
    simp only [mem_ofPred_eq, h, abs_zero] at h3
    linarith

/-- **Propagation of the kernel in both directions.** Let $f$ be smooth on the strip with
isometric derivative, let $p$ be in the open strip and let $t_a \le 0 \le t_b$ be such that
$p + t v$ lies in the open strip for $t_a < t < t_b$ and in the strip for $t = t_a, t_b$. If
$\langle m, D^2 f(p)(v, v) \rangle = \langle m, D^2 f(p)(v, w) \rangle = 0$ and
$\langle m, D^2 f(p)(w, w) \rangle \ne 0$, then the same holds at $p + t v$ for every
$t \in [t_a, t_b]$. -/
lemma kernel_interval {m : ℝ³} {p v w : ℝ²} {ta tb : ℝ} (hp : p ∈ openStrip)
    (hta : ta ≤ 0) (htb : 0 ≤ tb) (hint : ∀ t ∈ Ioo ta tb, p + t • v ∈ openStrip)
    (hA : p + ta • v ∈ unitStrip)
    (hB : p + tb • v ∈ unitStrip)
    (h0 : inner ℝ m (stripHess f p v v) = 0 ∧ inner ℝ m (stripHess f p v w) = 0 ∧
      inner ℝ m (stripHess f p w w) ≠ 0) :
    ∀ t ∈ Icc ta tb, inner ℝ m (stripHess f (p + t • v) v v) = 0 ∧
      inner ℝ m (stripHess f (p + t • v) v w) = 0 ∧
      inner ℝ m (stripHess f (p + t • v) w w) ≠ 0 := by
  intro t ht
  rcases le_or_gt 0 t with h | h
  · refine kernel_forward hs hi (T := tb) (fun s hs' => ?_) hB h0 t ⟨h, ht.2⟩
    rcases hs'.1.eq_or_lt with h' | h'
    · rw [← h', zero_smul, add_zero]
      exact hp
    · exact hint s ⟨by linarith, hs'.2⟩
  · have hneg := kernel_forward hs hi (m := m) (v := -v) (w := w) (T := -ta)
      (fun s hs' => ?_) (by rw [smul_neg, ← neg_smul, neg_neg]; exact hA)
      (by simpa only [map_neg, neg_apply, inner_neg_right, neg_neg,
        neg_eq_zero] using h0) (-t) ⟨by linarith, by linarith [ht.1]⟩
    · simpa only [smul_neg, ← neg_smul, neg_neg, map_neg, neg_apply,
        inner_neg_right, neg_neg, neg_eq_zero] using hneg
    · rw [smul_neg, ← neg_smul]
      rcases hs'.1.eq_or_lt with h' | h'
      · rw [← h', neg_zero, zero_smul, add_zero]
        exact hp
      · exact hint (-s) ⟨by linarith [hs'.2], by linarith⟩

end Propagation

/-! ### Affine along a segment -/

/-- Let $f$ be smooth on the unit strip. Let $P, Q$ be in the strip with the open segment between
them in the open strip, and let $D^2 f(\cdot)(Q - P, Q - P)$ (second derivative within the strip)
vanish on that open segment. Then $f$ is affine on the closed segment from $P$ to $Q$. -/
lemma lineMap_of_stripHess_dir (hs : ContDiffOn ℝ ∞ f unitStrip) {P Q : ℝ²} (hP : P ∈ unitStrip)
    (hQ : Q ∈ unitStrip) (hint : ∀ s ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap P Q s ∈ openStrip)
    (hzero : ∀ s ∈ Ioo (0 : ℝ) 1, stripHess f (AffineMap.lineMap P Q s) (Q - P) (Q - P) = 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap P Q s) = AffineMap.lineMap (f P) (f Q) s := by
  set ℓ : ℝ → ℝ² := fun s => AffineMap.lineMap P Q s with hℓdef
  have hℓ : ∀ s, HasDerivAt ℓ (Q - P) s := fun s =>
    AffineMap.hasDerivAt_lineMap (a := P) (b := Q) (x := s)
  have hℓc : Continuous ℓ := AffineMap.lineMap_continuous
  have hℓS : ∀ s ∈ Icc (0 : ℝ) 1, ℓ s ∈ unitStrip := fun s hs' =>
    convex_unitStrip.segment_subset hP hQ (by rw [segment_eq_image_lineMap]; exact ⟨s, hs', rfl⟩)
  -- the derivative of `f ∘ ℓ` is constant on the open interval
  have hk : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r => fderiv ℝ f (ℓ r) (Q - P)) 0 s := by
    intro s hs'
    have h1 := ((ContinuousLinearMap.apply ℝ _ (Q - P)).hasFDerivAt.comp _
      (hasFDerivAt_fderiv_fderiv hs (hint s hs'))).comp_hasDerivAt s (hℓ s)
    have h2 := hzero s hs'
    rw [stripHess_eq (hint s hs')] at h2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, h2] at h1
    exact h1
  have hkconst : ∀ s ∈ Ioo (0 : ℝ) 1, fderiv ℝ f (ℓ s) (Q - P) = fderiv ℝ f (ℓ (1 / 2)) (Q - P) :=
    fun s hs' => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hk r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hk r hr).deriv) hs' ⟨by norm_num, by norm_num⟩
  set K := fderiv ℝ f (ℓ (1 / 2)) (Q - P)
  have hG : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r => f (ℓ r) - r • K) 0 s := by
    intro s hs'
    have h1 := (hasFDerivAt_fderiv hs (hint s hs')).comp_hasDerivAt s (hℓ s)
    have h2 := h1.sub ((hasDerivAt_id s).smul_const K)
    rw [hkconst s hs', one_smul, sub_self] at h2
    exact h2
  have hGconst : ∀ s ∈ Ioo (0 : ℝ) 1, f (ℓ s) - s • K = f (ℓ (1 / 2)) - (1 / 2 : ℝ) • K :=
    fun s hs' => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hG r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hG r hr).deriv) hs' ⟨by norm_num, by norm_num⟩
  set C := f (ℓ (1 / 2)) - (1 / 2 : ℝ) • K
  have hcont : ContinuousOn (fun r => f (ℓ r) - r • K) (Icc 0 1) :=
    (hs.continuousOn.comp hℓc.continuousOn hℓS).sub
      (continuous_id.smul continuous_const).continuousOn
  have hext : EqOn (fun r => f (ℓ r) - r • K) (fun _ => C) (Icc 0 1) :=
    EqOn.of_subset_closure hGconst hcont continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo zero_ne_one).ge
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, f (ℓ s) = C + s • K := fun s hs' => by
    have := hext hs'
    simp only at this
    rw [← this]
    abel
  intro s hs'
  have h0 := hf 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hf 1 ⟨zero_le_one, le_rfl⟩
  simp only [hℓdef, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, zero_smul,
    add_zero, one_smul] at h0 h1
  change f (ℓ s) = _
  rw [hf s hs', h0, h1, AffineMap.lineMap_apply_module]
  module

/-! ### Lemma 2.2 -/

lemma line_apply_zero (p v : ℝ²) (t : ℝ) : (p + t • v) 0 = p 0 + t * v 0 := by simp

lemma line_apply_one (p v : ℝ²) (t : ℝ) : (p + t • v) 1 = p 1 + t * v 1 := by simp

section Ruling

variable (hs : ContDiffOn ℝ ∞ f unitStrip)
  (hi : ∀ x ∈ unitStrip, Isometry (fderivWithin ℝ f unitStrip x))
include hs hi

/-- Let $f$ be smooth on the unit strip with isometric derivative within it. Let $p$ be in the
open strip, and let $m$, a kernel direction $v$ with $v_0 > 0$, and $w$ satisfy
$\langle m, D^2 f(p)(v, v) \rangle = \langle m, D^2 f(p)(v, w) \rangle = 0$ and
$\langle m, D^2 f(p)(w, w) \rangle \ne 0$. Then $p$ lies on a ruling whose segment consists of
non-flat points. -/
lemma exists_ruling_of_kernel {m : ℝ³} {p v w : ℝ²} (hp : p ∈ openStrip) (hv : 0 < v 0)
    (h0 : inner ℝ m (stripHess f p v v) = 0 ∧ inner ℝ m (stripHess f p v w) = 0 ∧
      inner ℝ m (stripHess f p w w) ≠ 0) :
    ∃ y₀ y₁ : ℝ, IsRuling f y₀ y₁ ∧ p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁] ∧
      segment ℝ !₂[0, y₀] !₂[1, y₁] ⊆ nonflatSet f := by
  obtain ⟨hp0, hp1⟩ := hp
  set ta := -(p 0) / v 0 with hta
  set tb := (1 - p 0) / v 0 with htb
  have hlta : ta < 0 := div_neg_of_neg_of_pos (by linarith) hv
  have hltb : 0 < tb := div_pos (by linarith) hv
  have hxA : p 0 + ta * v 0 = 0 := by rw [hta]; field_simp; ring
  have hxB : p 0 + tb * v 0 = 1 := by rw [htb]; field_simp; ring
  have hint : ∀ t ∈ Ioo ta tb, p + t • v ∈ openStrip := by
    intro t ht
    simp only [openStrip, mem_ofPred_eq, line_apply_zero]
    constructor
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  have hA : p + ta • v ∈ unitStrip := by
    simp only [unitStrip, mem_ofPred_eq, line_apply_zero, hxA]; norm_num
  have hB : p + tb • v ∈ unitStrip := by
    simp only [unitStrip, mem_ofPred_eq, line_apply_zero, hxB]; norm_num
  have hK := kernel_interval hs hi ⟨hp0, hp1⟩ hlta.le hltb.le hint hA hB h0
  have hstrip : ∀ t ∈ Icc ta tb, p + t • v ∈ unitStrip := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact hA
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h']; exact hB
    exact openStrip_subset_unitStrip (hint t ⟨h, h'⟩)
  have hvv : ∀ t ∈ Icc ta tb, stripHess f (p + t • v) v v = 0 := fun t ht =>
    stripHess_eq_zero_of_inner hs hi (hstrip t ht) (hK t ht).2.2 (hK t ht).1
  have hU : ∀ t ∈ Icc ta tb, p + t • v ∈ nonflatSet f := fun t ht =>
    ⟨hstrip t ht, fun h => (hK t ht).2.2 (by rw [h]; simp)⟩
  set y₀ := (p + ta • v) 1
  set y₁ := (p + tb • v) 1
  have hP0 : p + ta • v = !₂[0, y₀] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; rw [line_apply_zero, hxA]; simp
    · simp [y₀]
  have hP1 : p + tb • v = !₂[1, y₁] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; rw [line_apply_zero, hxB]; simp
    · simp [y₁]
  have hlm : ∀ s : ℝ, AffineMap.lineMap (p + ta • v) (p + tb • v) s =
      p + (ta + s * (tb - ta)) • v := fun s => by
    rw [AffineMap.lineMap_apply_module]
    module
  have hτ : ∀ s ∈ Icc (0 : ℝ) 1, ta + s * (tb - ta) ∈ Icc ta tb := fun s hs' =>
    ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩
  have hτo : ∀ s ∈ Ioo (0 : ℝ) 1, ta + s * (tb - ta) ∈ Ioo ta tb := fun s hs' =>
    ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩
  have hdiff : p + tb • v - (p + ta • v) = (tb - ta) • v := by module
  refine ⟨y₀, y₁, ?_, ?_, ?_⟩
  · intro s hs'
    rw [← hP0, ← hP1]
    refine lineMap_of_stripHess_dir hs hA hB (fun r hr => ?_) (fun r hr => ?_) s hs'
    · rw [hlm]; exact hint _ (hτo r hr)
    · have h := hvv _ (Ioo_subset_Icc_self (hτo r hr))
      rw [hlm, hdiff]
      simp only [map_smul, smul_apply, h, smul_zero]
  · rw [← hP0, ← hP1, segment_eq_image_lineMap]
    refine ⟨-ta / (tb - ta), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    rw [hlm]
    have hne : tb - ta ≠ 0 := by linarith
    have : ta + -ta / (tb - ta) * (tb - ta) = 0 := by field_simp; ring
    rw [this, zero_smul, add_zero]
  · rw [← hP0, ← hP1, segment_eq_image_lineMap]
    rintro _ ⟨s, hs', rfl⟩
    rw [hlm]
    exact hU _ (hτ s hs')

end Ruling

/-- **No vertical kernel direction.** Let $f$ be a Moebius embedding of aspect ratio $a > 0$ and
let $p$ be in the open strip. There are no $m$ and independent $v, w$ with $v$ vertical
($v_0 = 0$), $\langle m, D^2 f(p)(v, v) \rangle = \langle m, D^2 f(p)(v, w) \rangle = 0$ and
$\langle m, D^2 f(p)(w, w) \rangle \ne 0$. -/
lemma kernel_not_vertical {a : ℝ} (hf : IsMoebiusEmbedding a f) (ha : 0 < a) {m : ℝ³} {p v w : ℝ²}
    (hp : p ∈ openStrip) (hv0 : v 0 = 0) (hdet : v 0 * w 1 - v 1 * w 0 ≠ 0)
    (h0 : inner ℝ m (stripHess f p v v) = 0 ∧ inner ℝ m (stripHess f p v w) = 0 ∧
      inner ℝ m (stripHess f p w w) ≠ 0) : False := by
  have hs := hf.smooth
  have hi := hf.isometry
  have hv1 : v 1 ≠ 0 := by
    intro h
    apply hdet
    rw [hv0, h]
    ring
  set c := 2 * a / v 1 with hc
  have hcv : c * v 1 = 2 * a := by rw [hc]; field_simp
  have hline : ∀ t : ℝ, p + t • v ∈ openStrip := fun t => by
    simpa only [openStrip, mem_ofPred_eq, line_apply_zero, hv0, mul_zero, add_zero] using hp
  have hK := kernel_interval hs hi (ta := min 0 c) (tb := max 0 c) hp (min_le_left _ _)
    (le_max_left _ _) (fun t _ => hline t)
    (openStrip_subset_unitStrip (hline _)) (openStrip_subset_unitStrip (hline _)) h0
  set q := p + c • v
  have hq : q = period a (period a p) := by
    ext i; fin_cases i
    · simp [q, period, hv0]
    · simp only [q, period, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
  have hpS : p ∈ unitStrip := openStrip_subset_unitStrip hp
  have hfq : f q = f p := by
    rw [hq, hf.periodic _ (period_mem_unitStrip hpS), hf.periodic _ hpS]
  have hlm : ∀ s : ℝ, AffineMap.lineMap p q s = p + (s * c) • v := fun s => by
    rw [AffineMap.lineMap_apply_module]
    simp only [q]
    module
  have hsc : ∀ s ∈ Icc (0 : ℝ) 1, s * c ∈ Icc (min 0 c) (max 0 c) := fun s hs' => by
    rcases le_total 0 c with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨by nlinarith [hs'.2], by nlinarith [hs'.1]⟩
  have hdiff : q - p = c • v := by simp only [q]; abel
  have haff := lineMap_of_stripHess_dir hs hpS (openStrip_subset_unitStrip (hline c))
    (fun s _ => by rw [hlm]; exact hline _) (fun s hs' => by
      have hm := hsc s (Ioo_subset_Icc_self hs')
      have h := stripHess_eq_zero_of_inner hs hi (openStrip_subset_unitStrip (hline _))
        (hK _ hm).2.2 (hK _ hm).1
      rw [hlm, hdiff]
      simp only [map_smul, smul_apply, h, smul_zero])
  rw [hfq, AffineMap.lineMap_same] at haff
  -- the derivative of `f` along the segment vanishes at its midpoint
  have hmid : AffineMap.lineMap p q (1 / 2 : ℝ) ∈ openStrip := by rw [hlm]; exact hline _
  have h1 := (hasFDerivAt_fderiv hs hmid).comp_hasDerivAt (1 / 2 : ℝ)
    (AffineMap.hasDerivAt_lineMap (a := p) (b := q))
  have h2 : HasDerivAt (f ∘ fun s : ℝ => AffineMap.lineMap p q s) 0 (1 / 2 : ℝ) := by
    apply (hasDerivAt_const (1 / 2 : ℝ) (f p)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs'
    simpa using haff s (Ioo_subset_Icc_self hs')
  have h3 := h1.unique h2
  have hiso := hi _ (openStrip_subset_unitStrip hmid)
  rw [fderivWithin_unitStrip_eq hmid] at hiso
  have h4 : q - p = 0 := hiso.injective (by rw [h3, map_zero])
  have h5 := congrArg (fun z : ℝ² => z 1) h4
  simp only [hdiff, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hcv] at h5
  linarith

/-- **Lemma 2.2 (Schwartz).** Let $f$ be a Moebius embedding of aspect ratio $a > 0$. Every
non-flat point of the open strip lies on a ruling, and every point of that ruling, endpoints
included, is non-flat. -/
theorem exists_ruling_of_mem_nonflatSet {a : ℝ} (hf : IsMoebiusEmbedding a f) (ha : 0 < a) {p : ℝ²}
    (hp0 : 0 < p 0) (hp1 : p 0 < 1) (hpU : p ∈ nonflatSet f) :
    ∃ y₀ y₁ : ℝ, IsRuling f y₀ y₁ ∧ p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁] ∧
      segment ℝ !₂[0, y₀] !₂[1, y₁] ⊆ nonflatSet f := by
  have hs := hf.smooth
  have hi := hf.isometry
  have hp : p ∈ openStrip := ⟨hp0, hp1⟩
  obtain ⟨m, v, w, hdet, h0⟩ := exists_kernel_of_mem_nonflatSet hs hi hpU
  rcases lt_trichotomy (v 0) 0 with hv | hv | hv
  · refine exists_ruling_of_kernel hs hi (m := m) (v := -v) (w := w) hp (by simpa using hv) ?_
    simpa only [map_neg, neg_apply, inner_neg_right, neg_neg,
      neg_eq_zero] using h0
  · exact (kernel_not_vertical hf ha hp hv hdet h0).elim
  · exact exists_ruling_of_kernel hs hi hp hv h0

end MathlibExt.Geometry.OptimalMoebius
