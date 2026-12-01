/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Topology.FixedPoint.BrouwerConvex
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.UniformSpace.Path
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Path
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MathlibExt.Topology.Geometric.JordanSchoenfliesWanted

open Set Metric Bornology

/-- Vertical segment: the image of `Icc a b` under `t ↦ x + t * I`. -/
private def jcSeg (x a b : ℝ) : Set ℂ :=
  (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) '' Icc a b

/-- A normalized Jordan curve, parametrized by a `2π`-periodic map. -/
private structure jcCurve where
  φ : ℝ → ℂ
  β : ℝ
  cont : Continuous φ
  periodic : Function.Periodic φ (2 * Real.pi)
  inj_mod : ∀ θ θ' : ℝ, φ θ = φ θ' → ∃ k : ℤ, θ' = θ + k * (2 * Real.pi)
  zero : φ 0 = -1
  beta : φ β = 1
  beta_pos : 0 < β
  beta_lt : β < 2 * Real.pi
  bound_add : ∀ θ : ℝ, ‖φ θ + 1‖ ≤ 2
  bound_sub : ∀ θ : ℝ, ‖φ θ - 1‖ ≤ 2

/-- The image `J` of the curve. -/
private def jcCurve.J (c : jcCurve) : Set ℂ := range c.φ

/-- First arc: image of `Icc 0 β`. -/
private def jcCurve.A1 (c : jcCurve) : Set ℂ := c.φ '' Icc 0 c.β

/-- Second arc: image of `Icc β (2π)`. -/
private noncomputable def jcCurve.A2 (c : jcCurve) : Set ℂ := c.φ '' Icc c.β (2 * Real.pi)

/-- Open rectangle `{|re| < 1, |im| < 2}`. -/
private def jcRect : Set ℂ := { z : ℂ | |z.re| < 1 ∧ |z.im| < 2 }

/-- Closed rectangle `{|re| ≤ 1, |im| ≤ 2}`. -/
private def jcClosedRect : Set ℂ := { z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 2 }

/-- Configuration of extremal axis points of a normalized curve. -/
private structure jcConfig where
  c : jcCurve
  l : ℂ
  m : ℂ
  p : ℂ
  q : ℂ
  θl : ℝ
  θm : ℝ
  θp : ℝ
  θq : ℝ
  θl_mem : θl ∈ Ioo 0 c.β
  θm_mem : θm ∈ Ioo 0 c.β
  θp_mem : θp ∈ Ioo c.β (2 * Real.pi)
  θq_mem : θq ∈ Ioo c.β (2 * Real.pi)
  hl : c.φ θl = l
  hm : c.φ θm = m
  hp : c.φ θp = p
  hq : c.φ θq = q
  hre_l : l.re = 0
  hre_m : m.re = 0
  hre_p : p.re = 0
  hre_q : q.re = 0
  hle : q.im ≤ p.im
  hplt : p.im < m.im
  hmlt : m.im ≤ l.im
  hq_lo : -2 ≤ q.im
  hl_hi : l.im ≤ 2
  gap1 : ∀ w ∈ c.J, w.re = 0 → w.im ≤ l.im
  gap2 : ∀ w ∈ c.J, w.re = 0 → q.im ≤ w.im
  gap3 : ∀ w ∈ c.J, w.re = 0 → ¬ (p.im < w.im ∧ w.im < m.im)
  gap4 : ∀ w ∈ c.A1, w.re = 0 → m.im ≤ w.im

/-- Distinguished interior point on the axis. -/
private noncomputable def jcConfig.z0 (K : jcConfig) : ℂ :=
  ((K.m.im + K.p.im) / 2 : ℝ) * Complex.I

/-- Bounded complementary component candidate. -/
private noncomputable def jcConfig.U (K : jcConfig) : Set ℂ := connectedComponentIn K.c.Jᶜ K.z0

/-- Unbounded complementary component candidate. -/
private noncomputable def jcConfig.V (K : jcConfig) : Set ℂ := connectedComponentIn K.c.Jᶜ 3

/-- Brouwer fixed point theorem transported to `ℂ`. -/
private theorem jc_brouwer {K : Set ℂ} (hne : K.Nonempty) (hc : IsCompact K)
    (hconv : Convex ℝ K) {g : ℂ → ℂ} (hcont : ContinuousOn g K)
    (hmaps : Set.MapsTo g K K) : ∃ x ∈ K, g x = x := by
  classical
  let e := Complex.orthonormalBasisOneI.repr
  have hcont_e : Continuous e := e.continuous
  have hcont_esymm : Continuous e.symm := e.symm.continuous
  have hne' : (e '' K).Nonempty := hne.image _
  have hc' : IsCompact (e '' K) := hc.image hcont_e
  have hconv' : Convex ℝ (e '' K) := by
    have h := hconv.linear_image e.toLinearMap
    simpa using h
  have hmaps_symm : Set.MapsTo e.symm (e '' K) K := by
    rintro y ⟨z, hz, rfl⟩
    rw [e.symm_apply_apply]
    exact hz
  have hcont' : ContinuousOn (fun y => e (g (e.symm y))) (e '' K) := by
    have h1 : ContinuousOn (g ∘ e.symm) (e '' K) :=
      hcont.comp hcont_esymm.continuousOn hmaps_symm
    have h2 : ContinuousOn (e ∘ (g ∘ e.symm)) (e '' K) :=
      hcont_e.comp_continuousOn h1
    simpa [Function.comp_def] using h2
  have hmaps' : Set.MapsTo (fun y => e (g (e.symm y))) (e '' K) (e '' K) := by
    rintro y ⟨z, hz, rfl⟩
    change e (g (e.symm (e z))) ∈ e '' K
    rw [e.symm_apply_apply]
    exact mem_image_of_mem _ (hmaps hz)
  obtain ⟨y, hyK, hfix⟩ :=
    MathlibExt.Topology.FixedPoint.brouwer_fixedPoint_of_isCompact_convex
      hne' hc' hconv' hcont' hmaps'
  refine ⟨e.symm y, hmaps_symm hyK, ?_⟩
  have h : e (g (e.symm y)) = y := hfix
  have h2 := congrArg e.symm h
  simpa using h2

/-- Frontier of a component of an open set lies outside the set. -/
private theorem jc_frontier_component {F : Set ℂ} (hF : IsOpen F) (x : ℂ) :
    frontier (connectedComponentIn F x) ⊆ Fᶜ := by
  have hCopen : IsOpen (connectedComponentIn F x) := hF.connectedComponentIn
  rw [hCopen.frontier_eq]
  rintro y ⟨hycl, hyC⟩
  rw [Set.mem_compl_iff]
  intro hyF
  have hDopen : IsOpen (connectedComponentIn F y) := hF.connectedComponentIn
  have hyD : y ∈ connectedComponentIn F y := mem_connectedComponentIn hyF
  obtain ⟨w, hwD, hwC⟩ := mem_closure_iff.mp hycl _ hDopen hyD
  have e1 : connectedComponentIn F x = connectedComponentIn F w :=
    connectedComponentIn_eq hwC
  have e2 : connectedComponentIn F y = connectedComponentIn F w :=
    connectedComponentIn_eq hwD
  have hmem : y ∈ connectedComponentIn F x := by
    rw [e1, ← e2]
    exact hyD
  exact (hyC hmem).elim

/-- Segment facts. -/
private theorem jcSeg_mem_iff {x a b : ℝ} {z : ℂ} :
    z ∈ jcSeg x a b ↔ z.re = x ∧ a ≤ z.im ∧ z.im ≤ b := by
  simp only [jcSeg, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨hat, htb⟩, htz⟩
    have hre : ((x : ℂ) + (t : ℂ) * Complex.I).re = x := by simp
    have him : ((x : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [← htz, hre, him]
    exact ⟨rfl, hat, htb⟩
  · rintro ⟨hre, hat, htb⟩
    refine ⟨z.im, ⟨hat, htb⟩, ?_⟩
    apply Complex.ext <;> simp [hre]

private theorem jcSeg_joinedIn {x a b : ℝ} (hab : a ≤ b) :
    JoinedIn (jcSeg x a b) ((x : ℂ) + (a : ℂ) * Complex.I)
      ((x : ℂ) + (b : ℂ) * Complex.I) := by
  have hcont : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) := by
    fun_prop
  have hpc : IsPathConnected (Icc a b) :=
    (convex_Icc a b).isPathConnected ⟨a, le_refl a, hab⟩
  have himg := hpc.image hcont
  have hleft : (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) a ∈
      (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) '' Icc a b :=
    ⟨a, ⟨le_refl a, hab⟩, rfl⟩
  have hright : (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) b ∈
      (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) '' Icc a b :=
    ⟨b, ⟨hab, le_refl b⟩, rfl⟩
  have h := himg.joinedIn _ hleft _ hright
  change JoinedIn ((fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) '' Icc a b) _ _
  exact h

private theorem jcSeg_isCompact (x a b : ℝ) : IsCompact (jcSeg x a b) := by
  have hcont : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) := by
    fun_prop
  simpa [jcSeg] using isCompact_Icc.image hcont

/-- Maehara's crossing lemma. -/
private theorem jc_cross {S T : Set ℂ} {x y u w : ℂ}
    (hS : JoinedIn S x y) (hx : x.re ≤ -1) (hy : 1 ≤ y.re)
    (hSb : ∀ z ∈ S, |z.im| ≤ 2)
    (hT : JoinedIn T u w) (hu : u.im ≤ -2) (hw : 2 ≤ w.im)
    (hTb : ∀ z ∈ T, |z.re| ≤ 1) :
    (S ∩ T).Nonempty := by
  classical
  by_contra hcon
  set h := hS.somePath
  set v := hT.somePath
  have hHmem : ∀ t : ℝ, h.extend t ∈ S := by
    intro t
    have h0 : h.extend t ∈ range (⇑h.extend) := ⟨t, rfl⟩
    rw [Path.extend_range h] at h0
    obtain ⟨τ, hτ⟩ := h0
    rw [← hτ]
    exact hS.somePath_mem τ
  have hWmem : ∀ t : ℝ, v.extend t ∈ T := by
    intro t
    have h0 : v.extend t ∈ range (⇑v.extend) := ⟨t, rfl⟩
    rw [Path.extend_range v] at h0
    obtain ⟨τ, hτ⟩ := h0
    rw [← hτ]
    exact hT.somePath_mem τ
  set A : ℂ → ℝ :=
    fun z => (v.extend ((z.im + 1) / 2)).re - (h.extend ((z.re + 1) / 2)).re with hAdef
  set B : ℂ → ℝ :=
    fun z => (h.extend ((z.re + 1) / 2)).im - (v.extend ((z.im + 1) / 2)).im with hBdef
  set N : ℂ → ℝ := fun z => max |A z| |B z| with hNdef
  set G : ℂ → ℂ :=
    fun z => (↑(A z / N z) : ℂ) + (↑(B z / N z) : ℂ) * Complex.I with hGdef
  have hscont : Continuous (fun z : ℂ => (z.re + 1) / 2) :=
    (Complex.continuous_re.add continuous_const).div_const 2
  have htcont : Continuous (fun z : ℂ => (z.im + 1) / 2) :=
    (Complex.continuous_im.add continuous_const).div_const 2
  have hHc : Continuous (fun z : ℂ => h.extend ((z.re + 1) / 2)) :=
    h.continuous_extend.comp hscont
  have hWc : Continuous (fun z : ℂ => v.extend ((z.im + 1) / 2)) :=
    v.continuous_extend.comp htcont
  have hAcont : Continuous A := by
    simp only [hAdef]
    exact (Complex.continuous_re.comp hWc).sub (Complex.continuous_re.comp hHc)
  have hBcont : Continuous B := by
    simp only [hBdef]
    exact (Complex.continuous_im.comp hHc).sub (Complex.continuous_im.comp hWc)
  have hNcont : Continuous N := by
    simp only [hNdef]
    exact hAcont.abs.max hBcont.abs
  have hST : ∀ a b : ℝ, h.extend a ≠ v.extend b := by
    intro a b heq
    apply hcon
    have h2 : h.extend a ∈ T := heq.symm ▸ hWmem b
    exact ⟨h.extend a, (mem_inter_iff _ _ _).mpr ⟨hHmem a, h2⟩⟩
  have hNpos : ∀ z : ℂ, 0 < N z := by
    intro z
    by_contra hle
    push Not at hle
    simp only [hNdef] at hle
    have hA0 : A z = 0 := by
      have h3 : |A z| = 0 :=
        le_antisymm (le_trans (le_max_left _ _) hle) (abs_nonneg _)
      exact abs_eq_zero.mp h3
    have hB0 : B z = 0 := by
      have h3 : |B z| = 0 :=
        le_antisymm (le_trans (le_max_right _ _) hle) (abs_nonneg _)
      exact abs_eq_zero.mp h3
    have eA : (v.extend ((z.im + 1) / 2)).re = (h.extend ((z.re + 1) / 2)).re := by
      simp only [hAdef] at hA0
      linarith
    have eB : (h.extend ((z.re + 1) / 2)).im = (v.extend ((z.im + 1) / 2)).im := by
      simp only [hBdef] at hB0
      linarith
    have heq : h.extend ((z.re + 1) / 2) = v.extend ((z.im + 1) / 2) :=
      Complex.ext eA.symm eB
    exact hST _ _ heq
  have hleA : ∀ z : ℂ, |A z| ≤ N z := by
    intro z
    simp only [hNdef]
    exact le_max_left _ _
  have hleB : ∀ z : ℂ, |B z| ≤ N z := by
    intro z
    simp only [hNdef]
    exact le_max_right _ _
  have hKne : {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1}.Nonempty := by
    refine ⟨0, by simp, by simp⟩
  have hKcomp : IsCompact {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} := by
    have heq : {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} =
        (fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ''
          (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
      ext z
      constructor
      · intro hmem
        obtain ⟨h1, h2⟩ := hmem
        refine ⟨(z.re, z.im),
          ⟨mem_Icc.mpr (abs_le.mp h1), mem_Icc.mpr (abs_le.mp h2)⟩, ?_⟩
        exact Complex.re_add_im z
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        have hre : ((((a : ℝ)) : ℂ) + (((b : ℝ)) : ℂ) * Complex.I).re = a := by
          simp
        have him : ((((a : ℝ)) : ℂ) + (((b : ℝ)) : ℂ) * Complex.I).im = b := by
          simp
        rw [mem_Icc] at ha hb
        simp only [mem_ofPred_eq, hre, him, abs_le]
        exact ⟨⟨ha.1, ha.2⟩, ⟨hb.1, hb.2⟩⟩
    rw [heq]
    refine IsCompact.image (isCompact_Icc.prod isCompact_Icc) ?_
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hKconv : Convex ℝ {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} := by
    have heq : {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} =
        {z : ℂ | z.re ≤ 1} ∩ {z : ℂ | -1 ≤ z.re} ∩
          {z : ℂ | z.im ≤ 1} ∩ {z : ℂ | -1 ≤ z.im} := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, abs_le]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨⟨⟨h2, h1⟩, h4⟩, h3⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h2, h1⟩, ⟨h4, h3⟩⟩
    rw [heq]
    exact (((convex_halfSpace_re_le 1).inter (convex_halfSpace_re_ge (-1))).inter
      (convex_halfSpace_im_le 1)).inter (convex_halfSpace_im_ge (-1))
  have hGcont : ContinuousOn G {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} := by
    have hAc : ContinuousOn A {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} :=
      hAcont.continuousOn
    have hBc : ContinuousOn B {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} :=
      hBcont.continuousOn
    have hNc : ContinuousOn N {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} :=
      hNcont.continuousOn
    have hNne : ∀ z ∈ {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1}, N z ≠ 0 :=
      fun z _hz => ne_of_gt (hNpos z)
    simp only [hGdef]
    refine ContinuousOn.add ?_ (ContinuousOn.mul ?_ continuous_const.continuousOn)
    · exact Complex.continuous_ofReal.comp_continuousOn (hAc.div hNc hNne)
    · exact Complex.continuous_ofReal.comp_continuousOn (hBc.div hNc hNne)
  have hGre : ∀ z : ℂ, (G z).re = A z / N z := by
    intro z
    simp [hGdef]
  have hGim : ∀ z : ℂ, (G z).im = B z / N z := by
    intro z
    simp [hGdef]
  have hGmaps : Set.MapsTo G {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1}
      {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} := by
    intro z _hz
    have hNp : 0 < N z := hNpos z
    have h1 : |A z / N z| ≤ 1 := by
      rw [abs_div, abs_of_pos hNp]
      exact (div_le_one hNp).mpr (hleA z)
    have h2 : |B z / N z| ≤ 1 := by
      rw [abs_div, abs_of_pos hNp]
      exact (div_le_one hNp).mpr (hleB z)
    rw [← hGre z] at h1
    rw [← hGim z] at h2
    change |(G z).re| ≤ 1 ∧ |(G z).im| ≤ 1
    exact ⟨h1, h2⟩
  obtain ⟨z, _hzK, hzfix⟩ := jc_brouwer hKne hKcomp hKconv hGcont hGmaps
  have hNp : 0 < N z := hNpos z
  have hNne : N z ≠ 0 := ne_of_gt hNp
  have hAre : A z / N z = z.re := by rw [← hGre z, hzfix]
  have hBim : B z / N z = z.im := by rw [← hGim z, hzfix]
  have h1re : |z.re| = |A z| / N z := by rw [← hAre, abs_div, abs_of_pos hNp]
  have h1im : |z.im| = |B z| / N z := by rw [← hBim, abs_div, abs_of_pos hNp]
  have hmax : max |z.re| |z.im| = 1 := by
    have h3 : N z = |A z| ∨ N z = |B z| := by
      simp only [hNdef]
      exact max_choice _ _
    rcases h3 with h | h
    · have e : |z.re| = 1 := by rw [h1re, ← h, div_self hNne]
      have le : |z.im| ≤ 1 := by
        rw [h1im]
        exact (div_le_one hNp).mpr (hleB z)
      rw [e]
      exact max_eq_left le
    · have e : |z.im| = 1 := by rw [h1im, ← h, div_self hNne]
      have le : |z.re| ≤ 1 := by
        rw [h1re]
        exact (div_le_one hNp).mpr (hleA z)
      rw [e]
      exact max_eq_right le
  rcases max_choice |z.re| |z.im| with hmc | hmc
  · have hre1 : |z.re| = 1 := by rw [← hmc, hmax]
    rcases eq_or_eq_neg_of_abs_eq hre1 with hr | hr
    · have hsz : (z.re + 1) / 2 = 1 := by rw [hr]; norm_num
      have hH : h.extend ((z.re + 1) / 2) = y := by rw [hsz]; exact h.extend_one
      have hWle : (v.extend ((z.im + 1) / 2)).re ≤ 1 :=
        le_trans (le_abs_self _) (hTb _ (hWmem _))
      have hAle : A z ≤ 0 := by
        have e : A z = (v.extend ((z.im + 1) / 2)).re - y.re := by
          simp only [hAdef, hH]
        rw [e]
        linarith
      have hA1 : A z / N z = 1 := by rw [hAre]; exact hr
      have hAeq : A z = N z := by
        have hh := (div_eq_iff hNne).mp hA1
        rwa [one_mul] at hh
      linarith
    · have hsz : (z.re + 1) / 2 = 0 := by rw [hr]; norm_num
      have hH : h.extend ((z.re + 1) / 2) = x := by rw [hsz]; exact h.extend_zero
      have hWge : -1 ≤ (v.extend ((z.im + 1) / 2)).re :=
        neg_le_of_abs_le (hTb _ (hWmem _))
      have hAge : 0 ≤ A z := by
        have e : A z = (v.extend ((z.im + 1) / 2)).re - x.re := by
          simp only [hAdef, hH]
        rw [e]
        linarith
      have hA1 : A z / N z = -1 := by rw [hAre]; exact hr
      have hAeq : A z = -N z := by
        have hh := (div_eq_iff hNne).mp hA1
        rwa [neg_one_mul] at hh
      linarith
  · have him1 : |z.im| = 1 := by rw [← hmc, hmax]
    rcases eq_or_eq_neg_of_abs_eq him1 with hi | hi
    · have htz : (z.im + 1) / 2 = 1 := by rw [hi]; norm_num
      have hW : v.extend ((z.im + 1) / 2) = w := by rw [htz]; exact v.extend_one
      have hHle : (h.extend ((z.re + 1) / 2)).im ≤ 2 :=
        le_trans (le_abs_self _) (hSb _ (hHmem _))
      have hBle : B z ≤ 0 := by
        have e : B z = (h.extend ((z.re + 1) / 2)).im - w.im := by
          simp only [hBdef, hW]
        rw [e]
        linarith
      have hB1 : B z / N z = 1 := by rw [hBim]; exact hi
      have hBeq : B z = N z := by
        have hh := (div_eq_iff hNne).mp hB1
        rwa [one_mul] at hh
      linarith
    · have htz : (z.im + 1) / 2 = 0 := by rw [hi]; norm_num
      have hW : v.extend ((z.im + 1) / 2) = u := by rw [htz]; exact v.extend_zero
      have hHge : -2 ≤ (h.extend ((z.re + 1) / 2)).im :=
        neg_le_of_abs_le (hSb _ (hHmem _))
      have hBge : 0 ≤ B z := by
        have e : B z = (h.extend ((z.re + 1) / 2)).im - u.im := by
          simp only [hBdef, hW]
        rw [e]
        linarith
      have hB1 : B z / N z = -1 := by rw [hBim]; exact hi
      have hBeq : B z = -N z := by
        have hh := (div_eq_iff hNne).mp hB1
        rwa [neg_one_mul] at hh
      linarith

/-- No-retraction lemma. -/
private theorem jc_no_retraction {O A : Set ℂ} {z : ℂ}
    (hbdd : Bornology.IsBounded O) (hzO : z ∈ O) (hzA : z ∉ A)
    (hfr : frontier O ⊆ A) {r : ℂ → ℂ} (hcont : Continuous r)
    (hmem : ∀ x, r x ∈ A) (hfix : ∀ a ∈ A, r a = a) : False := by
  classical
  set g : ℂ → ℂ := O.piecewise r id with hgdef
  have hgc : Continuous g := by
    rw [hgdef]
    refine hcont.piecewise ?_ continuous_id
    intro a ha
    exact hfix a (hfr ha)
  have hg_mem : ∀ x, x ∈ O → g x = r x := by
    intro x hx
    rw [hgdef]
    exact Set.piecewise_eq_of_mem O r id hx
  have hg_notmem : ∀ x, x ∉ O → g x = x := by
    intro x hx
    rw [hgdef]
    exact Set.piecewise_eq_of_notMem O r id hx
  have hg_ne : ∀ x, g x ≠ z := by
    intro x hxz
    by_cases hxO : x ∈ O
    · rw [hg_mem x hxO] at hxz
      apply hzA
      rw [← hxz]
      exact hmem x
    · rw [hg_notmem x hxO] at hxz
      apply hxO
      rw [hxz]
      exact hzO
  obtain ⟨ρ, hρO⟩ := hbdd.subset_ball z
  have hρpos : 0 < ρ := by
    have hmem := hρO hzO
    rw [Metric.mem_ball, dist_self] at hmem
    exact hmem
  have hne_ball : IsCompact (closedBall z ρ) := isCompact_closedBall z ρ
  have hconv_ball : Convex ℝ (closedBall z ρ) := convex_closedBall z ρ
  have hzK : z ∈ closedBall z ρ := by
    rw [Metric.mem_closedBall, dist_self]
    exact hρpos.le
  set G : ℂ → ℂ := fun x => z - (ρ / ‖g x - z‖) • (g x - z) with hGdef
  have hsub : Continuous (fun x => g x - z) := hgc.sub continuous_const
  have hnorm : Continuous (fun x => ‖g x - z‖) := continuous_norm.comp hsub
  have hgne : ∀ x, ‖g x - z‖ ≠ 0 := by
    intro x
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hg_ne x))
  have hdiv : Continuous (fun x => ρ / ‖g x - z‖) :=
    continuous_const.div hnorm hgne
  have hGcont : Continuous G := by
    rw [hGdef]
    exact continuous_const.sub (hdiv.smul hsub)
  have hGsphere : ∀ x, ‖G x - z‖ = ρ := by
    intro x
    have hcpos : 0 < ρ / ‖g x - z‖ :=
      div_pos hρpos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hgne x)))
    have e : G x - z = -((ρ / ‖g x - z‖) • (g x - z)) := by
      simp only [hGdef]
      abel
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    exact div_mul_cancel₀ _ (hgne x)
  have hmaps : Set.MapsTo G (closedBall z ρ) (closedBall z ρ) := by
    intro x _hx
    have h := hGsphere x
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h.le
  obtain ⟨x, _hxK, hxfix⟩ := jc_brouwer ⟨z, hzK⟩ hne_ball hconv_ball
    hGcont.continuousOn hmaps
  have hGsx : ‖x - z‖ = ρ := by
    have h := hGsphere x
    rwa [hxfix] at h
  have hxO : x ∉ O := by
    intro hh
    have hm := hρO hh
    rw [Metric.mem_ball, dist_eq_norm] at hm
    rw [hGsx] at hm
    exact lt_irrefl _ hm
  have hgx : g x = x := hg_notmem x hxO
  have e1 : G x = z - (x - z) := by
    simp only [hGdef]
    rw [hgx, hGsx, div_self hρpos.ne', one_smul]
  have hfin : x - z = -(x - z) := by
    have h2 : G x - z = -(x - z) := by rw [e1]; abel
    rwa [hxfix] at h2
  have h1 : (x - z).re = -((x - z).re) := by
    conv_lhs => rw [hfin]
    exact Complex.neg_re _
  have h2 : (x - z).im = -((x - z).im) := by
    conv_lhs => rw [hfin]
    exact Complex.neg_im _
  have hre0 : (x - z).re = 0 := eq_zero_of_neg_eq h1.symm
  have him0 : (x - z).im = 0 := eq_zero_of_neg_eq h2.symm
  have hzero : x - z = 0 := by
    apply Complex.ext
    · simpa using hre0
    · simpa using him0
  rw [hzero, norm_zero] at hGsx
  exact absurd hGsx.symm hρpos.ne'

/-- An arc in `ℂ` is a retract of `ℂ`. -/
private theorem jc_arc_retraction {φ : ℝ → ℂ} {a b : ℝ} (hcont : Continuous φ)
    (hab : a ≤ b) (hinj : Set.InjOn φ (Icc a b)) :
    ∃ r : ℂ → ℂ, Continuous r ∧ (∀ x, r x ∈ φ '' Icc a b) ∧
      ∀ y ∈ φ '' Icc a b, r y = y := by
  classical
  have hAclosed : IsClosed (φ '' Icc a b) := (isCompact_Icc.image hcont).isClosed
  let F : ↥(Icc a b) → ↥(φ '' Icc a b) :=
    fun t => ⟨φ t.val, mem_image_of_mem _ t.property⟩
  have hFcont : Continuous F :=
    Continuous.subtype_mk (hcont.comp continuous_subtype_val) _
  have hFbij : Function.Bijective F := by
    constructor
    · intro t₁ t₂ h
      have hφ : φ t₁.val = φ t₂.val := Subtype.ext_iff.mp h
      exact Subtype.ext (hinj t₁.property t₂.property hφ)
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht, rfl⟩ := hy
      exact ⟨⟨t, ht⟩, Subtype.ext rfl⟩
  let H : ↥(Icc a b) ≃ₜ ↥(φ '' Icc a b) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFbij)
      (by simpa using hFcont)
  let ψ : C(↥(φ '' Icc a b), ℝ) :=
    ⟨fun y => (H.symm y).val, continuous_subtype_val.comp H.symm.continuous⟩
  have hψmem : ∀ y : ↥(φ '' Icc a b), ψ y ∈ Icc a b :=
    fun y => (H.symm y).property
  obtain ⟨g, hgmem, hgeq⟩ :=
    ψ.exists_extension_forall_mem_of_isClosedEmbedding hψmem
      ⟨a, left_mem_Icc.mpr hab⟩ hAclosed.isClosedEmbedding_subtypeVal
  have hagree : ∀ y : ↥(φ '' Icc a b), g (y : ℂ) = ψ y :=
    fun y => congrFun hgeq y
  refine ⟨fun x => φ (g x), hcont.comp g.continuous,
    fun x => ⟨g x, hgmem x, rfl⟩, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  have key : F (H.symm ⟨φ t, mem_image_of_mem _ ht⟩) = ⟨φ t, mem_image_of_mem _ ht⟩ :=
    H.apply_symm_apply _
  have hφ : φ (H.symm ⟨φ t, mem_image_of_mem _ ht⟩).val = φ t :=
    Subtype.ext_iff.mp key
  calc φ (g (φ t)) = φ (ψ ⟨φ t, mem_image_of_mem _ ht⟩) := by
        exact congrArg φ (hagree ⟨φ t, mem_image_of_mem _ ht⟩)
    _ = φ (H.symm ⟨φ t, mem_image_of_mem _ ht⟩).val := rfl
    _ = φ t := hφ

/-- Curve injectivity on short intervals. -/
private theorem jc_eq_of_abs_lt (c : jcCurve) {θ θ' : ℝ}
    (h : |θ - θ'| < 2 * Real.pi) (heq : c.φ θ = c.φ θ') : θ = θ' := by
  obtain ⟨k, hk⟩ := c.inj_mod θ θ' heq
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have e : θ - θ' = -((k : ℝ) * (2 * Real.pi)) := by rw [hk]; ring
  have e2 : |θ - θ'| = |(k : ℝ)| * (2 * Real.pi) := by
    rw [e, abs_neg, abs_mul, abs_of_pos hpi]
  have hlt : |(k : ℝ)| < 1 := by
    rw [e2] at h
    by_contra hc
    have hc : (1 : ℝ) ≤ |(k : ℝ)| := le_of_not_gt hc
    have hle := mul_le_mul_of_nonneg_right hc (le_of_lt hpi)
    linarith
  have hk0 : k = 0 := by
    have h4 : |(k : ℝ)| < 1 := hlt
    rw [← Int.cast_abs] at h4
    have h5 : |k| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.mp h5
  subst hk0
  simpa using hk.symm

private theorem jc_injOn_Icc (c : jcCurve) {a b : ℝ} (h : b - a < 2 * Real.pi) :
    Set.InjOn c.φ (Icc a b) := by
  intro θ hθ θ' hθ' heq
  refine jc_eq_of_abs_lt c ?_ heq
  rw [Set.mem_Icc] at hθ hθ'
  rw [abs_lt]
  constructor <;> linarith

/-- The range is one period image; hence compact and closed. -/
private theorem jc_range_eq_image (c : jcCurve) (a : ℝ) :
    range c.φ = c.φ '' Icc a (a + 2 * Real.pi) := by
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    have hper : c.φ (θ - toIcoDiv Real.two_pi_pos a θ • (2 * Real.pi)) = c.φ θ :=
      c.periodic.sub_zsmul_eq _
    have hmod : θ - toIcoDiv Real.two_pi_pos a θ • (2 * Real.pi)
        = toIcoMod Real.two_pi_pos a θ :=
      self_sub_toIcoDiv_zsmul Real.two_pi_pos a θ
    rw [hmod] at hper
    have hmem : toIcoMod Real.two_pi_pos a θ ∈ Ico a (a + 2 * Real.pi) :=
      toIcoMod_mem_Ico Real.two_pi_pos a θ
    exact ⟨toIcoMod Real.two_pi_pos a θ, Ico_subset_Icc_self hmem, hper⟩
  · rintro ⟨θ, _, rfl⟩
    exact ⟨θ, rfl⟩

private theorem jc_isCompact_range (c : jcCurve) : IsCompact c.J := by
  have hJ : c.J = range c.φ := rfl
  rw [hJ, jc_range_eq_image c 0]
  exact isCompact_Icc.image c.cont

private theorem jc_isClosed_range (c : jcCurve) : IsClosed c.J := by
  exact (jc_isCompact_range c).isClosed

/-- Diameter bounds. -/
private theorem jc_bounds_re (c : jcCurve) {z : ℂ} (hz : z ∈ c.J) : |z.re| ≤ 1 := by
  have hz' : z ∈ range c.φ := hz
  obtain ⟨θ, rfl⟩ := hz'
  have h1 := c.bound_add θ
  have h2 := c.bound_sub θ
  have h1sq : ‖c.φ θ + 1‖ ^ 2 ≤ 4 := by
    have hn := norm_nonneg (c.φ θ + 1)
    nlinarith
  have h2sq : ‖c.φ θ - 1‖ ^ 2 ≤ 4 := by
    have hn := norm_nonneg (c.φ θ - 1)
    nlinarith
  have e1 : ‖c.φ θ + 1‖ ^ 2 - ((c.φ θ).re + 1) ^ 2 = (c.φ θ).im ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_re (c.φ θ + 1)
    rwa [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      add_zero] at hsq
  have e2 : ‖c.φ θ - 1‖ ^ 2 - ((c.φ θ).re - 1) ^ 2 = (c.φ θ).im ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_re (c.φ θ - 1)
    rwa [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero] at hsq
  have q1 : ((c.φ θ).re + 1) ^ 2 ≤ 4 := by
    nlinarith [h1sq, e1, sq_nonneg (c.φ θ).im]
  have q2 : ((c.φ θ).re - 1) ^ 2 ≤ 4 := by
    nlinarith [h2sq, e2, sq_nonneg (c.φ θ).im]
  have r1 : |(c.φ θ).re + 1| ≤ 2 :=
    abs_le_of_sq_le_sq (by linarith [q1]) (by norm_num)
  have r2 : |(c.φ θ).re - 1| ≤ 2 :=
    abs_le_of_sq_le_sq (by linarith [q2]) (by norm_num)
  rw [abs_le] at r1 r2 ⊢
  exact ⟨by linarith [r2.1], by linarith [r1.2]⟩

private theorem jc_bounds_norm (c : jcCurve) {z : ℂ} (hz : z ∈ c.J) : ‖z‖ < 2 := by
  have hz' : z ∈ range c.φ := hz
  obtain ⟨θ, rfl⟩ := hz'
  have h1 := c.bound_add θ
  have h2 := c.bound_sub θ
  have h1sq : ‖c.φ θ + 1‖ ^ 2 ≤ 4 := by
    have hn := norm_nonneg (c.φ θ + 1)
    nlinarith
  have h2sq : ‖c.φ θ - 1‖ ^ 2 ≤ 4 := by
    have hn := norm_nonneg (c.φ θ - 1)
    nlinarith
  have e1 : ‖c.φ θ + 1‖ ^ 2 - ((c.φ θ).re + 1) ^ 2 = (c.φ θ).im ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_re (c.φ θ + 1)
    rwa [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      add_zero] at hsq
  have e2 : ‖c.φ θ - 1‖ ^ 2 - ((c.φ θ).re - 1) ^ 2 = (c.φ θ).im ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_re (c.φ θ - 1)
    rwa [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero] at hsq
  have enorm : ‖c.φ θ‖ ^ 2 = (c.φ θ).re ^ 2 + (c.φ θ).im ^ 2 := by
    have a1 := Complex.sq_norm_sub_sq_re (c.φ θ)
    have a2 := Complex.sq_norm_sub_sq_im (c.φ θ)
    linarith
  have hnorm : ‖c.φ θ‖ ^ 2 ≤ 3 := by
    nlinarith [h1sq, h2sq, e1, e2, enorm, sq_nonneg (c.φ θ).re]
  nlinarith [hnorm, sq_nonneg (‖c.φ θ‖ - 2)]

private theorem jc_bounds_im (c : jcCurve) {z : ℂ} (hz : z ∈ c.J) : |z.im| < 2 := by
  have hz' : z ∈ range c.φ := hz
  obtain ⟨θ, rfl⟩ := hz'
  have h1 := c.bound_add θ
  have h2 := c.bound_sub θ
  have h1sq : ‖c.φ θ + 1‖ ^ 2 ≤ 4 := by
    have hn := norm_nonneg (c.φ θ + 1)
    nlinarith
  have h2sq : ‖c.φ θ - 1‖ ^ 2 ≤ 4 := by
    have hn := norm_nonneg (c.φ θ - 1)
    nlinarith
  have e1 : ‖c.φ θ + 1‖ ^ 2 - ((c.φ θ).re + 1) ^ 2 = (c.φ θ).im ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_re (c.φ θ + 1)
    rwa [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      add_zero] at hsq
  have e2 : ‖c.φ θ - 1‖ ^ 2 - ((c.φ θ).re - 1) ^ 2 = (c.φ θ).im ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_re (c.φ θ - 1)
    rwa [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero] at hsq
  have hi2 : (c.φ θ).im ^ 2 ≤ 3 := by
    nlinarith [h1sq, h2sq, e1, e2, sq_nonneg (c.φ θ).re]
  rw [abs_lt]
  constructor
  · nlinarith [hi2, sq_nonneg ((c.φ θ).im + 2)]
  · nlinarith [hi2, sq_nonneg ((c.φ θ).im - 2)]

private theorem jc_eq_of_re_eq_one (c : jcCurve) {z : ℂ} (hz : z ∈ c.J)
    (h : z.re = 1) : z = 1 := by
  have hz' : z ∈ range c.φ := hz
  obtain ⟨θ, rfl⟩ := hz'
  have h1 := c.bound_add θ
  have h1sq : ‖c.φ θ + 1‖ ^ 2 ≤ 4 := by
    have hn := norm_nonneg (c.φ θ + 1)
    nlinarith
  have e1 : ‖c.φ θ + 1‖ ^ 2 - ((c.φ θ).re + 1) ^ 2 = (c.φ θ).im ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_re (c.φ θ + 1)
    rwa [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      add_zero] at hsq
  have hi2 : (c.φ θ).im ^ 2 ≤ 0 := by
    nlinarith [h1sq, e1, h, sq_nonneg ((c.φ θ).re - 1)]
  have hi : (c.φ θ).im = 0 := by
    have h0 : (c.φ θ).im ^ 2 = 0 := by
      have hnn := sq_nonneg (c.φ θ).im
      linarith
    exact (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h0
  apply Complex.ext
  · simpa using h
  · simpa using hi

private theorem jc_eq_of_re_eq_neg_one (c : jcCurve) {z : ℂ} (hz : z ∈ c.J)
    (h : z.re = -1) : z = -1 := by
  have hz' : z ∈ range c.φ := hz
  obtain ⟨θ, rfl⟩ := hz'
  have h2 := c.bound_sub θ
  have h2sq : ‖c.φ θ - 1‖ ^ 2 ≤ 4 := by
    have hn := norm_nonneg (c.φ θ - 1)
    nlinarith
  have e2 : ‖c.φ θ - 1‖ ^ 2 - ((c.φ θ).re - 1) ^ 2 = (c.φ θ).im ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_re (c.φ θ - 1)
    rwa [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero] at hsq
  have hi2 : (c.φ θ).im ^ 2 ≤ 0 := by
    nlinarith [h2sq, e2, h, sq_nonneg ((c.φ θ).re + 1)]
  have hi : (c.φ θ).im = 0 := by
    have h0 : (c.φ θ).im ^ 2 = 0 := by
      have hnn := sq_nonneg (c.φ θ).im
      linarith
    exact (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h0
  apply Complex.ext
  · simpa using h
  · simpa using hi

-- Shard D (N9-N12 arc lemmas). Statements copied from
-- MathlibExt/Topology/Geometric/JordanCurve.lean; proofs verified in
-- JcWork/check_D.lean. Cross-shard deps used: jc_range_eq_image,
-- jc_eq_of_abs_lt, jc_injOn_Icc, jc_bounds_norm, jc_arc_retraction,
-- jc_no_retraction.

/-- Arc decomposition facts. -/
private theorem jc_range_eq_union (c : jcCurve) : c.J = c.A1 ∪ c.A2 := by
  unfold jcCurve.J jcCurve.A1 jcCurve.A2
  rw [jc_range_eq_image c 0, zero_add,
    ← Set.Icc_union_Icc_eq_Icc (le_of_lt c.beta_pos) (le_of_lt c.beta_lt),
    Set.image_union]

private theorem jc_arc1_disjoint (c : jcCurve) :
    Disjoint (c.φ '' Ioo 0 c.β) c.A2 := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  obtain ⟨s, hs, rfl⟩ := hy1
  obtain ⟨t, ht, heq⟩ := hy2
  have hst : s < t := lt_of_lt_of_le hs.2 ht.1
  have hne : s ≠ t := ne_of_lt hst
  have habs : |s - t| < 2 * Real.pi := by
    rw [abs_of_neg (sub_neg.mpr hst)]
    have h1 : (0 : ℝ) < s := hs.1
    have h2 : t ≤ 2 * Real.pi := ht.2
    linarith
  have heq2 : c.φ s = c.φ t := heq.symm
  exact hne (jc_eq_of_abs_lt c habs heq2)

private theorem jc_arc2_disjoint (c : jcCurve) :
    Disjoint (c.φ '' Ioo c.β (2 * Real.pi)) c.A1 := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  obtain ⟨s, hs, rfl⟩ := hy1
  obtain ⟨t, ht, heq⟩ := hy2
  have hst : t < s := lt_of_le_of_lt ht.2 hs.1
  have hne : s ≠ t := ne_of_gt hst
  have habs : |s - t| < 2 * Real.pi := by
    rw [abs_of_pos (sub_pos.mpr hst)]
    have h1 : (0 : ℝ) ≤ t := ht.1
    have h2 : s < 2 * Real.pi := hs.2
    linarith
  have heq2 : c.φ s = c.φ t := heq.symm
  exact hne (jc_eq_of_abs_lt c habs heq2)

private theorem jc_mem_A1_of_re_zero (c : jcCurve) {z : ℂ} (hz : z ∈ c.A1)
    (hre : z.re = 0) : ∃ θ ∈ Ioo 0 c.β, c.φ θ = z := by
  obtain ⟨θ, hθ, hφ⟩ := hz
  by_cases h0 : θ = 0
  · subst h0
    rw [c.zero] at hφ
    subst hφ
    simp at hre
  · by_cases hβ : θ = c.β
    · subst hβ
      rw [c.beta] at hφ
      subst hφ
      simp at hre
    · refine ⟨θ, ⟨?_, ?_⟩, hφ⟩
      · exact lt_of_le_of_ne' hθ.1 h0
      · exact lt_of_le_of_ne hθ.2 hβ

private theorem jc_mem_A2_of_re_zero (c : jcCurve) {z : ℂ} (hz : z ∈ c.A2)
    (hre : z.re = 0) : ∃ θ ∈ Ioo c.β (2 * Real.pi), c.φ θ = z := by
  obtain ⟨θ, hθ, hφ⟩ := hz
  have h2 : c.φ (2 * Real.pi) = -1 := by
    have h := c.periodic 0
    rw [zero_add] at h
    rw [h]
    exact c.zero
  by_cases hβ : θ = c.β
  · subst hβ
    rw [c.beta] at hφ
    subst hφ
    simp at hre
  · by_cases h2π : θ = 2 * Real.pi
    · subst h2π
      rw [h2] at hφ
      subst hφ
      simp at hre
    · refine ⟨θ, ⟨?_, ?_⟩, hφ⟩
      · exact lt_of_le_of_ne hθ.1 (Ne.symm hβ)
      · exact lt_of_le_of_ne hθ.2 h2π

private theorem jc_subarc_joinedIn (c : jcCurve) (θ₁ θ₂ : ℝ) :
    JoinedIn (c.φ '' uIcc θ₁ θ₂) (c.φ θ₁) (c.φ θ₂) := by
  have hpc : IsPathConnected (uIcc θ₁ θ₂) :=
    (convex_uIcc θ₁ θ₂).isPathConnected ⟨θ₁, left_mem_uIcc⟩
  have himg : IsPathConnected (c.φ '' uIcc θ₁ θ₂) := hpc.image c.cont
  exact himg.joinedIn _ (mem_image_of_mem _ left_mem_uIcc) _
    (mem_image_of_mem _ right_mem_uIcc)

private theorem jc_subarc1_subset (c : jcCurve) {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Ioo (0 : ℝ) c.β) (h2 : θ₂ ∈ Ioo (0 : ℝ) c.β) :
    c.φ '' uIcc θ₁ θ₂ ⊆ c.φ '' Ioo 0 c.β := by
  apply Set.image_mono
  exact Set.OrdConnected.uIcc_subset Set.ordConnected_Ioo h1 h2

private theorem jc_subarc2_subset (c : jcCurve) {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Ioo c.β (2 * Real.pi)) (h2 : θ₂ ∈ Ioo c.β (2 * Real.pi)) :
    c.φ '' uIcc θ₁ θ₂ ⊆ c.φ '' Ioo c.β (2 * Real.pi) := by
  apply Set.image_mono
  exact Set.OrdConnected.uIcc_subset Set.ordConnected_Ioo h1 h2

/-- A point of `J` off a closed subset can be cut off by a short arc. -/
private theorem jc_arc_avoid (c : jcCurve) {F : Set ℂ} (hFsub : F ⊆ c.J)
    (hFcl : IsClosed F) {x : ℂ} (hxJ : x ∈ c.J) (hxF : x ∉ F) :
    ∃ a b : ℝ, a ≤ b ∧ b - a < 2 * Real.pi ∧ F ⊆ c.φ '' Icc a b ∧
      x ∉ c.φ '' Icc a b := by
  obtain ⟨θx, rfl⟩ := hxJ
  have hopen : IsOpen Fᶜ := hFcl.isOpen_compl
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hopen _ hxF
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.continuous_iff.mp c.cont) θx ε hεpos
  have hπ : (1 : ℝ) < Real.pi := by
    have h := Real.pi_gt_three
    linarith
  set δ' := min (δ / 2) 1 with hδ'def
  have hδ'pos : 0 < δ' := lt_min (by linarith) zero_lt_one
  have hδ'δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ'π : δ' < Real.pi := lt_of_le_of_lt (min_le_right _ _) hπ
  refine ⟨θx + δ', θx + 2 * Real.pi - δ', by linarith, by linarith, ?_, ?_⟩
  · intro y hy
    have hyJ : y ∈ range c.φ := hFsub hy
    rw [jc_range_eq_image c (θx - δ')] at hyJ
    have hb : (θx - δ') + 2 * Real.pi = θx + 2 * Real.pi - δ' := by ring
    rw [hb] at hyJ
    obtain ⟨θ, hθ, hφθ⟩ := hyJ
    have ha : θx + δ' ≤ θ := by
      by_contra hlt
      have hlt' : θ < θx + δ' := lt_of_not_ge hlt
      have habsle : |θ - θx| ≤ δ' := by
        rw [abs_le]
        constructor <;> linarith [hθ.1]
      have hdist : dist θ θx < δ := by
        rw [Real.dist_eq]
        linarith
      have hmem : c.φ θ ∈ Metric.ball (c.φ θx) ε :=
        Metric.mem_ball.mpr (hδ _ hdist)
      have hcontra := hεsub hmem
      rw [hφθ] at hcontra
      exact hcontra hy
    exact ⟨θ, ⟨ha, hθ.2⟩, hφθ⟩
  · rintro ⟨θ, hθ, hφθ⟩
    have habs : |θ - θx| < 2 * Real.pi := by
      have h1 : θx + δ' ≤ θ := hθ.1
      have h2 : θ ≤ θx + 2 * Real.pi - δ' := hθ.2
      rw [abs_of_pos (by linarith : (0 : ℝ) < θ - θx)]
      linarith
    have heq : θ = θx := jc_eq_of_abs_lt c habs hφθ
    linarith [hθ.1, heq, hδ'pos]

/-- Saturation. -/
private theorem jc_saturate (c : jcCurve) {O : Set ℂ} (hbdd : Bornology.IsBounded O)
    {z : ℂ} (hzO : z ∈ O) (hzJ : z ∉ c.J) {F : Set ℂ} (hFcl : IsClosed F)
    (hFsub : F ⊆ c.J) (hfr : frontier O ⊆ F) : c.J ⊆ F := by
  by_contra h
  rw [Set.not_subset] at h
  obtain ⟨x, hxJ, hxF⟩ := h
  obtain ⟨a, b, hab, hlen, hFsub', hxA⟩ :=
    jc_arc_avoid c hFsub hFcl hxJ hxF
  obtain ⟨r, hcont, hmem, hfix⟩ :=
    jc_arc_retraction c.cont hab (jc_injOn_Icc c hlen)
  have hAsub : c.φ '' Icc a b ⊆ c.J := Set.image_subset_range _ _
  have hzA : z ∉ c.φ '' Icc a b := fun hz => hzJ (hAsub hz)
  have hfrA : frontier O ⊆ c.φ '' Icc a b := Subset.trans hfr hFsub'
  exact jc_no_retraction hbdd hzO hzA hfrA hcont hmem hfix

/-- Far points lie in `V`. -/
private theorem jc_three_notMem (c : jcCurve) : (3 : ℂ) ∉ c.J := by
  intro h
  have hn : ‖(3 : ℂ)‖ < 2 := jc_bounds_norm c h
  have h3 : ‖(3 : ℂ)‖ = 3 := by simp
  linarith

private theorem jc_far_subset (c : jcCurve) {z : ℂ} (h : 2 ≤ ‖z‖) :
    z ∈ connectedComponentIn c.Jᶜ 3 := by
  have hnpos : (0 : ℝ) < ‖z‖ := by linarith
  have hz0 : ‖z‖ ≠ 0 := ne_of_gt hnpos
  have hzc : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz0
  set cc : ℝ := 3 / ‖z‖ with hccdef
  have hcc : 0 < cc := by rw [hccdef]; exact div_pos (by norm_num) hnpos
  set w₀ : ℂ := ((cc : ℝ) : ℂ) * z with hw₀def
  set f₁ : ℝ → ℂ := fun t =>
    (3 : ℂ) * Complex.exp ((((t * Complex.arg z : ℝ)) : ℂ) * Complex.I) with hf₁def
  set f₂ : ℝ → ℂ := fun t => (((1 - t : ℝ)) : ℂ) * w₀ + (((t : ℝ)) : ℂ) * z with hf₂def
  have hf1 : Continuous f₁ := by fun_prop
  have hf2 : Continuous f₂ := by fun_prop
  have hf10 : f₁ 0 = 3 := by
    simp only [hf₁def]
    simp
  have hccz' : cc * ‖z‖ = 3 := by rw [hccdef, div_mul_cancel₀ _ hz0]
  have hccz : ((cc : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ) = 3 := by
    rw [hccdef, Complex.ofReal_div, div_mul_cancel₀ _ hzc]
    norm_cast
  have hf11 : f₁ 1 = w₀ := by
    have H := Complex.norm_mul_exp_arg_mul_I z
    simp only [hf₁def, hw₀def, one_mul]
    conv_rhs => rw [← H]
    rw [← mul_assoc, hccz]
  have hf20 : f₂ 0 = w₀ := by
    simp only [hf₂def]
    simp
  have hf21 : f₂ 1 = z := by
    simp only [hf₂def]
    simp
  have hnorm1 : ∀ t : ℝ, ‖f₁ t‖ = 3 := by
    intro t
    simp only [hf₁def]
    rw [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    simp
  have hrewrite : ∀ t : ℝ, f₂ t = ((((1 - t) * cc + t : ℝ)) : ℂ) * z := by
    intro t
    simp only [hf₂def, hw₀def]
    push_cast
    ring
  have hexpand : ∀ t : ℝ, (((1 - t) * cc + t : ℝ)) * ‖z‖
      = (1 - t) * 3 + t * ‖z‖ := by
    intro t
    linear_combination (1 - t) * hccz'
  have hnorm2 : ∀ t ∈ Icc (0 : ℝ) 1, 2 ≤ ‖f₂ t‖ := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hr : (0 : ℝ) ≤ (1 - t) * cc + t :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hcc.le) ht0
    rw [hrewrite t, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, hexpand t]
    have g1 : (0 : ℝ) ≤ (1 - t) * 1 := mul_nonneg (sub_nonneg.mpr ht1) zero_le_one
    have g2 : (0 : ℝ) ≤ t * (‖z‖ - 2) := mul_nonneg ht0 (by linarith)
    linarith
  have hpre1 : IsPreconnected (f₁ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ hf1.continuousOn
  have hpre2 : IsPreconnected (f₂ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ hf2.continuousOn
  have hm3 : (3 : ℂ) ∈ f₁ '' Icc (0 : ℝ) 1 :=
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, hf10⟩
  have hmw1 : w₀ ∈ f₁ '' Icc (0 : ℝ) 1 :=
    ⟨1, Set.right_mem_Icc.mpr zero_le_one, hf11⟩
  have hmw2 : w₀ ∈ f₂ '' Icc (0 : ℝ) 1 :=
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, hf20⟩
  have hmz : z ∈ f₂ '' Icc (0 : ℝ) 1 :=
    ⟨1, Set.right_mem_Icc.mpr zero_le_one, hf21⟩
  have hpre : IsPreconnected (f₁ '' Icc (0 : ℝ) 1 ∪ f₂ '' Icc (0 : ℝ) 1) :=
    hpre1.union w₀ hmw1 hmw2 hpre2
  have hsub : f₁ '' Icc (0 : ℝ) 1 ∪ f₂ '' Icc (0 : ℝ) 1 ⊆ c.Jᶜ := by
    rintro w (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hwJ
    · have hn := jc_bounds_norm c hwJ
      rw [hnorm1 t] at hn
      norm_num at hn
    · have hn := jc_bounds_norm c hwJ
      have hb := hnorm2 t ht
      linarith
  have h3U : (3 : ℂ) ∈ f₁ '' Icc (0 : ℝ) 1 ∪ f₂ '' Icc (0 : ℝ) 1 := Or.inl hm3
  have hzU : z ∈ f₁ '' Icc (0 : ℝ) 1 ∪ f₂ '' Icc (0 : ℝ) 1 := Or.inr hmz
  exact hpre.subset_connectedComponentIn h3U hsub hzU

-- Shard E (N14-N15 config + axis lemmas). Statements copied from
-- MathlibExt/Topology/Geometric/JordanCurve.lean; proofs verified in
-- JcWork/check_E.lean. Cross-shard deps used: jc_cross, jc_bounds_re,
-- jc_bounds_im, jc_range_eq_union, jc_arc1_disjoint, jc_mem_A1_of_re_zero,
-- jc_mem_A2_of_re_zero, jc_subarc_joinedIn, jc_subarc1_subset, jcSeg_mem_iff,
-- jcSeg_joinedIn, jcSeg_isCompact, jc_far_subset.

/-- Extremal configuration exists. -/
private theorem jc_config_exists (c : jcCurve) {l : ℂ} (hlJ : l ∈ c.A1) (hlre : l.re = 0)
    (hlbd : |l.im| ≤ 2)
    (hlmax : ∀ w ∈ c.J, w.re = 0 → |w.im| ≤ 2 → w.im ≤ l.im) :
    ∃ K : jcConfig, K.c = c ∧ K.l = l := by
  obtain ⟨θl, hθlmem, hθl⟩ := jc_mem_A1_of_re_zero c hlJ hlre
  have hA1c : IsCompact c.A1 := by
    change IsCompact (c.φ '' Icc 0 c.β)
    exact isCompact_Icc.image c.cont
  have hA2c : IsCompact c.A2 := by
    change IsCompact (c.φ '' Icc c.β (2 * Real.pi))
    exact isCompact_Icc.image c.cont
  have hl_abs := abs_le.mp hlbd
  have hlM : l ∈ c.A1 ∩ jcSeg 0 (-2) 2 :=
    ⟨hlJ, jcSeg_mem_iff.mpr ⟨hlre, hl_abs.1, hl_abs.2⟩⟩
  have hMc : IsCompact (c.A1 ∩ jcSeg 0 (-2) 2) :=
    hA1c.inter_right (jcSeg_isCompact 0 (-2) 2).isClosed
  obtain ⟨m, hmM, hmin⟩ := hMc.exists_isMinOn ⟨l, hlM⟩
    Complex.continuous_im.continuousOn
  rw [isMinOn_iff] at hmin
  have hmre : m.re = 0 := (jcSeg_mem_iff.mp hmM.2).1
  have hm_lo : -2 ≤ m.im := (jcSeg_mem_iff.mp hmM.2).2.1
  have hm_hi : m.im ≤ 2 := (jcSeg_mem_iff.mp hmM.2).2.2
  obtain ⟨θm, hθmmem, hθm⟩ := jc_mem_A1_of_re_zero c hmM.1 hmre
  have hgap4 : ∀ w ∈ c.A1, w.re = 0 → m.im ≤ w.im := by
    intro w hwA1 hre
    have hwJ : w ∈ c.J := by rw [jc_range_eq_union]; exact Or.inl hwA1
    have him := abs_lt.mp (jc_bounds_im c hwJ)
    exact hmin w ⟨hwA1, jcSeg_mem_iff.mpr ⟨hre, him.1.le, him.2.le⟩⟩
  have hgap1 : ∀ w ∈ c.J, w.re = 0 → w.im ≤ l.im := by
    intro w hwJ hre
    exact hlmax w hwJ hre (le_of_lt (jc_bounds_im c hwJ))
  -- The claim: A2 meets the lower segment.
  have hclaim : (c.A2 ∩ jcSeg 0 (-2) m.im).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have h2pi : c.φ (2 * Real.pi) = -1 := by
      have h := c.periodic 0
      rw [zero_add] at h
      rw [h]
      exact c.zero
    have hml_eq : (m.im : ℂ) * Complex.I = m := by
      apply Complex.ext
      · simp [hmre]
      · simp
    have hll_eq : (l.im : ℂ) * Complex.I = l := by
      apply Complex.ext
      · simp [hlre]
      · simp
    have hseg_lo : JoinedIn (jcSeg 0 (-2) m.im)
        (((-2 : ℝ) : ℂ) * Complex.I) m := by
      have h := jcSeg_joinedIn (x := 0) hm_lo
      simp only [Complex.ofReal_zero, zero_add] at h
      rw [hml_eq] at h
      exact h
    have hsub : JoinedIn (c.φ '' uIcc θl θm) m l := by
      have h := (jc_subarc_joinedIn c θl θm).symm
      rw [hθl, hθm] at h
      exact h
    have hseg_hi : JoinedIn (jcSeg 0 l.im 2)
        l ((((2 : ℝ) : ℂ)) * Complex.I) := by
      have h := jcSeg_joinedIn (x := 0) hl_abs.2
      simp only [Complex.ofReal_zero, zero_add] at h
      rw [hll_eq] at h
      exact h
    have g1 : JoinedIn (jcSeg 0 (-2) m.im ∪ c.φ '' uIcc θl θm ∪ jcSeg 0 l.im 2)
        (((-2 : ℝ) : ℂ) * Complex.I) m :=
      hseg_lo.mono (Set.subset_union_left.trans Set.subset_union_left)
    have g2 : JoinedIn (jcSeg 0 (-2) m.im ∪ c.φ '' uIcc θl θm ∪ jcSeg 0 l.im 2)
        m l :=
      hsub.mono (Set.subset_union_right.trans Set.subset_union_left)
    have g3 : JoinedIn (jcSeg 0 (-2) m.im ∪ c.φ '' uIcc θl θm ∪ jcSeg 0 l.im 2)
        l (((2 : ℝ) : ℂ) * Complex.I) :=
      hseg_hi.mono (Set.subset_union_right)
    have hT : JoinedIn (jcSeg 0 (-2) m.im ∪ c.φ '' uIcc θl θm ∪ jcSeg 0 l.im 2)
        (((-2 : ℝ) : ℂ) * Complex.I) (((2 : ℝ) : ℂ) * Complex.I) :=
      (g1.trans g2).trans g3
    have hTb : ∀ z ∈ jcSeg 0 (-2) m.im ∪ c.φ '' uIcc θl θm ∪ jcSeg 0 l.im 2,
        |z.re| ≤ 1 := by
      intro z hz
      rcases hz with (hz | hz) | hz
      · rw [(jcSeg_mem_iff.mp hz).1]; simp
      · have hsub1 := jc_subarc1_subset c hθlmem hθmmem
        obtain ⟨θ, _, rfl⟩ := hsub1 hz
        exact jc_bounds_re c ⟨θ, rfl⟩
      · rw [(jcSeg_mem_iff.mp hz).1]; simp
    have hA2pc : IsPathConnected c.A2 := by
      have hpc : IsPathConnected (Icc c.β (2 * Real.pi)) :=
        (convex_Icc _ _).isPathConnected
          ⟨c.β, ⟨le_refl _, le_of_lt c.beta_lt⟩⟩
      change IsPathConnected c.A2
      exact hpc.image c.cont
    have hmem1 : (1 : ℂ) ∈ c.A2 := by
      have h : c.φ c.β ∈ c.A2 := ⟨c.β, ⟨le_refl _, le_of_lt c.beta_lt⟩, rfl⟩
      rwa [c.beta] at h
    have hmem2 : (-1 : ℂ) ∈ c.A2 := by
      have h : c.φ (2 * Real.pi) ∈ c.A2 :=
        ⟨2 * Real.pi, ⟨le_of_lt c.beta_lt, le_refl _⟩, rfl⟩
      rwa [h2pi] at h
    have hS : JoinedIn c.A2 (-1) 1 := hA2pc.joinedIn _ hmem2 _ hmem1
    have hSb : ∀ z ∈ c.A2, |z.im| ≤ 2 := by
      intro z hz
      have hzJ : z ∈ c.J := by rw [jc_range_eq_union]; exact Or.inr hz
      exact le_of_lt (jc_bounds_im c hzJ)
    have hu : ((((-2 : ℝ) : ℂ) * Complex.I)).im ≤ -2 := by simp
    have hw : (2 : ℝ) ≤ ((((2 : ℝ) : ℂ) * Complex.I)).im := by simp
    obtain ⟨z, hzS⟩ := jc_cross hS (by simp) (by simp) hSb hT hu hw hTb
    have hzA2 : z ∈ c.A2 := hzS.1
    have hzT := hzS.2
    rcases hzT with (hzlo | hzsub) | hzhi
    · have hmem : z ∈ c.A2 ∩ jcSeg 0 (-2) m.im := ⟨hzA2, hzlo⟩
      rw [hcon] at hmem
      exact Set.notMem_empty z hmem
    · have hzin := (jc_subarc1_subset c hθlmem hθmmem) hzsub
      exact (Set.disjoint_left.mp (jc_arc1_disjoint c)) hzin hzA2
    · have hzJ : z ∈ c.J := by rw [jc_range_eq_union]; exact Or.inr hzA2
      have hseg := jcSeg_mem_iff.mp hzhi
      have habs : |z.im| ≤ 2 := abs_le.mpr ⟨by linarith [hseg.2.1, hl_abs.1],
        hseg.2.2⟩
      have hle1 : z.im ≤ l.im := hlmax z hzJ hseg.1 habs
      have heq : z = l :=
        Complex.ext (by rw [hseg.1, hlre]) (le_antisymm hle1 hseg.2.1)
      have hlIoo : l ∈ c.φ '' Ioo 0 c.β := ⟨θl, hθlmem, hθl⟩
      rw [heq] at hzA2
      exact (Set.disjoint_left.mp (jc_arc1_disjoint c)) hlIoo hzA2
  -- Maximizer on P.
  have hPc : IsCompact (c.A2 ∩ jcSeg 0 (-2) m.im) :=
    hA2c.inter_right (jcSeg_isCompact 0 (-2) m.im).isClosed
  obtain ⟨p, hpP, hmax⟩ := hPc.exists_isMaxOn hclaim
    Complex.continuous_im.continuousOn
  rw [isMaxOn_iff] at hmax
  have hpA2 : p ∈ c.A2 := hpP.1
  have hpseg := jcSeg_mem_iff.mp hpP.2
  have hplt : p.im < m.im := by
    rcases eq_or_lt_of_le hpseg.2.2 with h | h
    · exfalso
      have hpm : p = m := Complex.ext (by rw [hpseg.1, hmre]) h
      have hmA2 : m ∈ c.A2 := by rw [← hpm]; exact hpA2
      have hmIoo : m ∈ c.φ '' Ioo 0 c.β := ⟨θm, hθmmem, hθm⟩
      exact (Set.disjoint_left.mp (jc_arc1_disjoint c)) hmIoo hmA2
    · exact h
  have hmJ : m ∈ c.J := by rw [jc_range_eq_union]; exact Or.inl hmM.1
  have hm2lt : m.im < 2 := (abs_lt.mp (jc_bounds_im c hmJ)).2
  have hQne : (c.A2 ∩ jcSeg 0 (-2) 2).Nonempty := by
    obtain ⟨x, hx⟩ := hclaim
    refine ⟨x, hx.1, jcSeg_mem_iff.mpr ⟨(jcSeg_mem_iff.mp hx.2).1,
      (jcSeg_mem_iff.mp hx.2).2.1,
      le_trans (jcSeg_mem_iff.mp hx.2).2.2 hm2lt.le⟩⟩
  have hQc : IsCompact (c.A2 ∩ jcSeg 0 (-2) 2) :=
    hA2c.inter_right (jcSeg_isCompact 0 (-2) 2).isClosed
  obtain ⟨q, hqQ, hqmin⟩ := hQc.exists_isMinOn hQne
    Complex.continuous_im.continuousOn
  rw [isMinOn_iff] at hqmin
  have hqA2 : q ∈ c.A2 := hqQ.1
  have hqseg := jcSeg_mem_iff.mp hqQ.2
  have hpQ : p ∈ c.A2 ∩ jcSeg 0 (-2) 2 :=
    ⟨hpA2, jcSeg_mem_iff.mpr ⟨hpseg.1, hpseg.2.1, le_trans hpseg.2.2 hm2lt.le⟩⟩
  have hle : q.im ≤ p.im := hqmin p hpQ
  obtain ⟨θp, hθpmem, hθp⟩ := jc_mem_A2_of_re_zero c hpA2 hpseg.1
  obtain ⟨θq, hθqmem, hθq⟩ := jc_mem_A2_of_re_zero c hqA2 hqseg.1
  have hgap2 : ∀ w ∈ c.J, w.re = 0 → q.im ≤ w.im := by
    intro w hwJ hre
    have him := abs_lt.mp (jc_bounds_im c hwJ)
    rw [jc_range_eq_union] at hwJ
    rcases hwJ with hwA1 | hwA2
    · have h1 : m.im ≤ w.im := hgap4 w hwA1 hre
      linarith
    · exact hqmin w ⟨hwA2, jcSeg_mem_iff.mpr ⟨hre, him.1.le, him.2.le⟩⟩
  have hgap3 : ∀ w ∈ c.J, w.re = 0 → ¬ (p.im < w.im ∧ w.im < m.im) := by
    intro w hwJ hre hcon2
    obtain ⟨h1, h2⟩ := hcon2
    have him := abs_lt.mp (jc_bounds_im c hwJ)
    rw [jc_range_eq_union] at hwJ
    rcases hwJ with hwA1 | hwA2
    · have h3 : m.im ≤ w.im := hgap4 w hwA1 hre
      linarith
    · have h4 : w.im ≤ p.im :=
        hmax w ⟨hwA2, jcSeg_mem_iff.mpr ⟨hre, him.1.le, h2.le⟩⟩
      linarith
  refine ⟨jcConfig.mk c l m p q θl θm θp θq hθlmem hθmmem hθpmem hθqmem
    hθl hθm hθp hθq hlre hmre hpseg.1 hqseg.1 hle hplt (hgap4 l hlJ hlre)
    hqseg.2.1 hl_abs.2 hgap1 hgap2 hgap3 hgap4, rfl, rfl⟩

/-- Axis facts for a configuration. -/
private theorem jc_z0_notMem (K : jcConfig) : K.z0 ∉ K.c.J := by
  have hre : K.z0.re = 0 := by simp [jcConfig.z0]
  have him : K.z0.im = (K.m.im + K.p.im) / 2 := by simp [jcConfig.z0]
  intro hmem
  have h1 : K.p.im < K.z0.im := by rw [him]; linarith [K.hplt]
  have h2 : K.z0.im < K.m.im := by rw [him]; linarith [K.hplt]
  exact K.gap3 _ hmem hre ⟨h1, h2⟩

private theorem jc_z0_bounds (K : jcConfig) :
    |K.z0.re| < 1 ∧ |K.z0.im| < 2 ∧ K.p.im < K.z0.im ∧ K.z0.im < K.m.im := by
  have hre : K.z0.re = 0 := by simp [jcConfig.z0]
  have him : K.z0.im = (K.m.im + K.p.im) / 2 := by simp [jcConfig.z0]
  refine ⟨by rw [hre]; norm_num, ?_, ?_, ?_⟩
  · rw [him, abs_lt]
    constructor <;> linarith [K.hplt, K.hle, K.hq_lo, K.hl_hi, K.hmlt]
  · rw [him]; linarith [K.hplt]
  · rw [him]; linarith [K.hplt]

private theorem jc_axis_mem_U (K : jcConfig) {t : ℝ} (h1 : K.p.im < t) (h2 : t < K.m.im) :
    ((t : ℂ) * Complex.I) ∈ K.U := by
  have hcont : Continuous (fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) := by fun_prop
  have hpre : IsPreconnected ((fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) ''
      Ioo K.p.im K.m.im) :=
    isPreconnected_Ioo.image _ hcont.continuousOn
  have hsub : (fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) '' Ioo K.p.im K.m.im ⊆
      K.c.Jᶜ := by
    rintro w ⟨u, ⟨hu1, hu2⟩, rfl⟩
    simp only [Set.mem_compl_iff]
    intro hwJ
    have hre : (((((u : ℝ)) : ℂ)) * Complex.I).re = 0 := by simp
    have him : (((((u : ℝ)) : ℂ)) * Complex.I).im = u := by simp
    have hneg := K.gap3 _ hwJ hre
    rw [him] at hneg
    exact hneg ⟨hu1, hu2⟩
  have hz0 : K.z0 ∈ (fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) ''
      Ioo K.p.im K.m.im := by
    exact ⟨(K.m.im + K.p.im) / 2,
      ⟨by linarith [K.hplt], by linarith [K.hplt]⟩, rfl⟩
  have ht : (((t : ℝ)) : ℂ) * Complex.I ∈ (fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) ''
      Ioo K.p.im K.m.im :=
    ⟨t, ⟨h1, h2⟩, rfl⟩
  change ((t : ℂ) * Complex.I) ∈ connectedComponentIn K.c.Jᶜ K.z0
  exact hpre.subset_connectedComponentIn hz0 hsub ht

private theorem jc_axis_mem_V_upper (K : jcConfig) {t : ℝ} (h1 : K.l.im < t)
    (h2 : t ≤ 2) : ((t : ℂ) * Complex.I) ∈ K.V := by
  have hlA1 : K.l ∈ K.c.A1 := ⟨K.θl, ⟨K.θl_mem.1.le, K.θl_mem.2.le⟩, K.hl⟩
  have hlJ : K.l ∈ K.c.J := by rw [jc_range_eq_union]; exact Or.inl hlA1
  have hl2 : K.l.im < 2 := (abs_lt.mp (jc_bounds_im K.c hlJ)).2
  have hcont : Continuous (fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) := by fun_prop
  have hpre : IsPreconnected ((fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) ''
      Ioc K.l.im 2) :=
    isPreconnected_Ioc.image _ hcont.continuousOn
  have hsub : (fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) '' Ioc K.l.im 2 ⊆
      K.c.Jᶜ := by
    rintro w ⟨u, ⟨hu1, _⟩, rfl⟩
    simp only [Set.mem_compl_iff]
    intro hwJ
    have hre : (((((u : ℝ)) : ℂ)) * Complex.I).re = 0 := by simp
    have him : (((((u : ℝ)) : ℂ)) * Complex.I).im = u := by simp
    have hle := K.gap1 _ hwJ hre
    rw [him] at hle
    linarith
  have htop : (((((2 : ℝ)) : ℂ)) * Complex.I) ∈ (fun u : ℝ => (((u : ℝ)) : ℂ) *
      Complex.I) '' Ioc K.l.im 2 :=
    ⟨2, ⟨hl2, le_refl 2⟩, rfl⟩
  have hn2 : ‖((((2 : ℝ)) : ℂ)) * Complex.I‖ = 2 := by
    rw [show ((((2 : ℝ)) : ℂ)) = (2 : ℂ) by norm_cast, norm_mul]
    simp
  have h2V : (((((2 : ℝ)) : ℂ)) * Complex.I) ∈ K.V :=
    jc_far_subset K.c (by rw [hn2])
  have hmem : (((t : ℝ)) : ℂ) * Complex.I ∈ connectedComponentIn K.c.Jᶜ
      (((((2 : ℝ)) : ℂ)) * Complex.I) :=
    hpre.subset_connectedComponentIn htop hsub ⟨t, ⟨h1, h2⟩, rfl⟩
  have heq := connectedComponentIn_eq h2V
  change (((t : ℝ)) : ℂ) * Complex.I ∈ connectedComponentIn K.c.Jᶜ 3
  rw [heq]
  exact hmem

private theorem jc_axis_mem_V_lower (K : jcConfig) {t : ℝ} (h1 : -2 ≤ t)
    (h2 : t < K.q.im) : ((t : ℂ) * Complex.I) ∈ K.V := by
  have hqA2 : K.q ∈ K.c.A2 := ⟨K.θq, ⟨K.θq_mem.1.le, K.θq_mem.2.le⟩, K.hq⟩
  have hqJ : K.q ∈ K.c.J := by rw [jc_range_eq_union]; exact Or.inr hqA2
  have hqneg : (-2 : ℝ) < K.q.im := (abs_lt.mp (jc_bounds_im K.c hqJ)).1
  have hcont : Continuous (fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) := by fun_prop
  have hpre : IsPreconnected ((fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) ''
      Ico (-2) K.q.im) :=
    isPreconnected_Ico.image _ hcont.continuousOn
  have hsub : (fun u : ℝ => (((u : ℝ)) : ℂ) * Complex.I) '' Ico (-2) K.q.im ⊆
      K.c.Jᶜ := by
    rintro w ⟨u, ⟨_, hu2⟩, rfl⟩
    simp only [Set.mem_compl_iff]
    intro hwJ
    have hre : (((((u : ℝ)) : ℂ)) * Complex.I).re = 0 := by simp
    have him : (((((u : ℝ)) : ℂ)) * Complex.I).im = u := by simp
    have hle := K.gap2 _ hwJ hre
    rw [him] at hle
    linarith
  have hbot : (((((-2 : ℝ)) : ℂ)) * Complex.I) ∈ (fun u : ℝ => (((u : ℝ)) : ℂ) *
      Complex.I) '' Ico (-2) K.q.im :=
    ⟨-2, ⟨le_refl _, hqneg⟩, rfl⟩
  have hn2 : ‖((((-2 : ℝ)) : ℂ)) * Complex.I‖ = 2 := by
    rw [show ((((-2 : ℝ)) : ℂ)) = (-2 : ℂ) by norm_cast, norm_mul]
    simp
  have hbV : ((((-2 : ℝ)) : ℂ)) * Complex.I ∈ K.V :=
    jc_far_subset K.c (by rw [hn2])
  have hmem : (((t : ℝ)) : ℂ) * Complex.I ∈ connectedComponentIn K.c.Jᶜ
      (((-2 : ℝ) : ℂ) * Complex.I) :=
    hpre.subset_connectedComponentIn hbot hsub ⟨t, ⟨h1, h2⟩, rfl⟩
  have heq := connectedComponentIn_eq hbV
  change (((t : ℝ)) : ℂ) * Complex.I ∈ connectedComponentIn K.c.Jᶜ 3
  rw [heq]
  exact hmem

-- Shard F (N16: jc_U_subset_rect). Statement copied from
-- MathlibExt/Topology/Geometric/JordanCurve.lean; proof verified in
-- JcWork/check_F.lean. Cross-shard deps used: jc_isClosed_range,
-- jc_bounds_re, jc_bounds_im, jc_eq_of_re_eq_one,
-- jc_eq_of_re_eq_neg_one, jc_cross, jc_arc1_disjoint,
-- jc_mem_A1_of_re_zero, jc_mem_A2_of_re_zero, jc_subarc_joinedIn,
-- jc_subarc1_subset, jcSeg_mem_iff, jcSeg_joinedIn, jc_z0_notMem,
-- jc_z0_bounds.

/-- The bounded component lies in the rectangle. -/
private theorem jc_U_subset_rect (K : jcConfig) : K.U ⊆ jcRect := by
  have eRe1 : {z : ℂ | |z.re| < 1} = (fun z : ℂ => z.re) ⁻¹' Ioo (-1 : ℝ) 1 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_lt]
  have eIm2 : {z : ℂ | |z.im| < 2} = (fun z : ℂ => z.im) ⁻¹' Ioo (-2 : ℝ) 2 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_lt]
  have hRe1o : IsOpen {z : ℂ | |z.re| < 1} := by
    rw [eRe1]
    exact isOpen_Ioo.preimage Complex.continuous_re
  have hIm2o : IsOpen {z : ℂ | |z.im| < 2} := by
    rw [eIm2]
    exact isOpen_Ioo.preimage Complex.continuous_im
  have hRectOpen : IsOpen jcRect := by
    have heq : jcRect = {z : ℂ | |z.re| < 1} ∩ {z : ℂ | |z.im| < 2} := rfl
    rw [heq]
    exact hRe1o.inter hIm2o
  have eRe1c : {z : ℂ | |z.re| ≤ 1} = (fun z : ℂ => z.re) ⁻¹' Icc (-1 : ℝ) 1 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
  have eIm2c : {z : ℂ | |z.im| ≤ 2} = (fun z : ℂ => z.im) ⁻¹' Icc (-2 : ℝ) 2 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
  have hRe1c : IsClosed {z : ℂ | |z.re| ≤ 1} := by
    rw [eRe1c]
    exact isClosed_Icc.preimage Complex.continuous_re
  have hIm2c : IsClosed {z : ℂ | |z.im| ≤ 2} := by
    rw [eIm2c]
    exact isClosed_Icc.preimage Complex.continuous_im
  have hCREclosed : IsClosed jcClosedRect := by
    have heq : jcClosedRect = {z : ℂ | |z.re| ≤ 1} ∩ {z : ℂ | |z.im| ≤ 2} := rfl
    rw [heq]
    exact hRe1c.inter hIm2c
  have hRectSub : jcRect ⊆ jcClosedRect := by
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    exact ⟨h1.le, h2.le⟩
  have hJclosed : IsClosed K.c.J := jc_isClosed_range K.c
  have hJopen : IsOpen K.c.Jᶜ := hJclosed.isOpen_compl
  have hz0J : K.z0 ∉ K.c.J := jc_z0_notMem K
  have hz0mem : K.z0 ∈ K.c.Jᶜ := hz0J
  obtain ⟨hz0re, hz0im, hz0plt, hz0mlt⟩ := jc_z0_bounds K
  have hz0Rect : K.z0 ∈ jcRect := ⟨hz0re, hz0im⟩
  have hUopen : IsOpen K.U := hJopen.connectedComponentIn
  have hUconn : IsConnected K.U := isConnected_connectedComponentIn_iff.mpr hz0mem
  have hUpath : IsPathConnected K.U :=
    hUopen.isConnected_iff_isPathConnected.mp hUconn
  have hz0U : K.z0 ∈ K.U := mem_connectedComponentIn hz0mem
  have hUsub : K.U ⊆ K.c.Jᶜ := connectedComponentIn_subset _ _
  by_contra hsub
  rw [Set.not_subset] at hsub
  obtain ⟨x, hxU, hxR⟩ := hsub
  obtain ⟨γ, hγmem⟩ := hUpath.joinedIn _ hz0U _ hxU
  have hΓcont : Continuous γ.extend := γ.continuous_extend
  have hΓ0 : γ.extend 0 = K.z0 := γ.extend_zero
  have hΓ1 : γ.extend 1 = x := γ.extend_one
  set E : Set ℝ := Icc (0 : ℝ) 1 ∩ γ.extend ⁻¹' jcRectᶜ with hEdef
  have hEclosed : IsClosed E := by
    rw [hEdef]
    exact isClosed_Icc.inter (hRectOpen.isClosed_compl.preimage hΓcont)
  have hEcompact : IsCompact E :=
    isCompact_Icc.of_isClosed_subset hEclosed Set.inter_subset_left
  have h1E : (1 : ℝ) ∈ E := by
    rw [hEdef, Set.mem_inter_iff]
    refine ⟨right_mem_Icc.mpr zero_le_one, ?_⟩
    change γ.extend 1 ∈ jcRectᶜ
    rw [hΓ1]
    exact hxR
  obtain ⟨tstar, htstar⟩ := hEcompact.exists_isLeast ⟨1, h1E⟩
  obtain ⟨htstar_mem, htstar_lb⟩ := htstar
  have htstarE : tstar ∈ E := htstar_mem
  rw [hEdef, Set.mem_inter_iff] at htstar_mem
  obtain ⟨htIcc, htNot⟩ := htstar_mem
  have ht0 : (0 : ℝ) ≤ tstar := htIcc.1
  have ht1 : tstar ≤ 1 := htIcc.2
  have h0notE : (0 : ℝ) ∉ E := by
    rw [hEdef, Set.mem_inter_iff]
    rintro ⟨_, h0pre⟩
    have h0R : γ.extend 0 ∈ jcRect := by
      rw [hΓ0]
      exact hz0Rect
    exact h0pre h0R
  have htne : tstar ≠ 0 := fun h => h0notE (h ▸ htstarE)
  have htpos : (0 : ℝ) < tstar := lt_of_le_of_ne ht0 htne.symm
  set C : Set ℂ := γ.extend '' Icc (0 : ℝ) tstar with hCdef
  set w : ℂ := γ.extend tstar with hwdef
  have hwNotRect : w ∉ jcRect := htNot
  have hIcc01_sub : Icc (0 : ℝ) tstar ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ht.1, le_trans ht.2 ht1⟩
  have hIco_image : γ.extend '' Ico (0 : ℝ) tstar ⊆ jcRect := by
    rintro y ⟨t, ht, rfl⟩
    by_contra hyR
    have htE : t ∈ E := by
      rw [hEdef, Set.mem_inter_iff]
      refine ⟨⟨ht.1, le_trans ht.2.le ht1⟩, ?_⟩
      exact hyR
    have hle : tstar ≤ t := htstar_lb htE
    exact absurd hle (not_le.mpr ht.2)
  have hclosure_eq : closure (Ico (0 : ℝ) tstar) = Icc (0 : ℝ) tstar :=
    closure_Ico (ne_of_lt htpos)
  have hCsub_closed : C ⊆ jcClosedRect := by
    rw [hCdef]
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hy
    have h1mem : t ∈ closure (Ico (0 : ℝ) tstar) := by
      rw [hclosure_eq]
      exact ht
    have h2 : γ.extend t ∈ closure (γ.extend '' Ico (0 : ℝ) tstar) :=
      image_closure_subset_closure_image hΓcont ⟨t, h1mem, rfl⟩
    have h3 : γ.extend t ∈ closure jcRect := closure_mono hIco_image h2
    exact closure_minimal hRectSub hCREclosed h3
  have hCsubU : C ⊆ K.U := by
    rw [hCdef]
    rintro y ⟨t, ht, rfl⟩
    have ht1mem : t ∈ Icc (0 : ℝ) 1 := hIcc01_sub ht
    rw [Path.extend_apply γ ht1mem]
    exact hγmem _
  have hz0C : K.z0 ∈ C := ⟨0, ⟨le_refl 0, ht0⟩, hΓ0⟩
  have hwC : w ∈ C := ⟨tstar, ⟨ht0, le_refl tstar⟩, rfl⟩
  have hwU : w ∈ K.U := hCsubU hwC
  have hwJc : w ∈ K.c.Jᶜ := hUsub hwU
  have hwJ : w ∉ K.c.J := hwJc
  have hwClosed : w ∈ jcClosedRect := hCsub_closed hwC
  obtain ⟨hwre_le, hwim_le⟩ := hwClosed
  have hA1sub : K.c.A1 ⊆ K.c.J := Set.image_subset_range _ _
  have hA2sub : K.c.A2 ⊆ K.c.J := Set.image_subset_range _ _
  have hneg1J : (-1 : ℂ) ∈ K.c.J := ⟨0, K.c.zero⟩
  have h1J : (1 : ℂ) ∈ K.c.J := ⟨K.c.β, K.c.beta⟩
  have hwne_neg : w ≠ -1 := fun h => hwJ (h ▸ hneg1J)
  have hwne_one : w ≠ 1 := fun h => hwJ (h ▸ h1J)
  have hwbound : |w.re| = 1 ∨ |w.im| = 2 := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hne1, hne2⟩ := hcon
    have hlt1 : |w.re| < 1 := lt_of_le_of_ne hwre_le hne1
    have hlt2 : |w.im| < 2 := lt_of_le_of_ne hwim_le hne2
    exact hwNotRect ⟨hlt1, hlt2⟩
  have hwim_ne : w.im ≠ 0 := by
    intro him0
    rcases hwbound with h1 | h2
    · rcases eq_or_eq_neg_of_abs_eq h1 with hre | hre
      · exact hwne_one (Complex.ext hre (by simp [him0]))
      · exact hwne_neg (Complex.ext hre (by simp [him0]))
    · rw [him0, abs_zero] at h2
      norm_num at h2
  have hCpath : IsPathConnected C :=
    ((convex_Icc (0 : ℝ) tstar).isPathConnected ⟨0, ⟨le_refl 0, ht0⟩⟩).image hΓcont
  have hCjoin : JoinedIn C K.z0 w := hCpath.joinedIn _ hz0C _ hwC
  have hz0re0 : K.z0.re = 0 := by simp [jcConfig.z0]
  have hz0_eq : (((K.z0.im : ℝ)) : ℂ) * Complex.I = K.z0 := by
    have h := Complex.re_add_im K.z0
    rw [hz0re0, Complex.ofReal_zero, zero_add] at h
    exact h
  have ew0 : (((w.re)) : ℂ) + (((w.im)) : ℂ) * Complex.I = w :=
    Complex.re_add_im w
  rcases lt_or_gt_of_ne hwim_ne with hneg | hpos
  · -- Case `w.im < 0`: downward barrier, flipped with `.symm` for `jc_cross`.
    have habs_bot : (-2 : ℝ) ≤ w.im := (abs_le.mp hwim_le).1
    have hz0m : K.z0.im ≤ K.m.im := hz0mlt.le
    have el_eq : (((0 : ℝ)) : ℂ) + (((K.l.im : ℝ)) : ℂ) * Complex.I = K.l := by
      have h := Complex.re_add_im K.l
      rw [K.hre_l] at h
      simpa using h
    have em_eq : (((0 : ℝ)) : ℂ) + (((K.m.im : ℝ)) : ℂ) * Complex.I = K.m := by
      have h := Complex.re_add_im K.m
      rw [K.hre_m] at h
      simpa using h
    have eaxis2 : (((0 : ℝ)) : ℂ) + (((2 : ℝ)) : ℂ) * Complex.I =
        (((2 : ℝ)) : ℂ) * Complex.I := by simp
    have hseg_top : JoinedIn (jcSeg 0 K.l.im 2) K.l ((((2 : ℝ)) : ℂ) * Complex.I) := by
      have h := jcSeg_joinedIn (x := 0) (a := K.l.im) (b := 2) K.hl_hi
      rwa [el_eq, eaxis2] at h
    have hphi2pi : K.c.φ (2 * Real.pi) = -1 := by
      have h := K.c.periodic 0
      rw [zero_add] at h
      exact h.trans K.c.zero
    have harc : JoinedIn (K.c.φ '' uIcc K.θl K.θm) K.l K.m := by
      have h := jc_subarc_joinedIn K.c K.θl K.θm
      rwa [K.hl, K.hm] at h
    have hseg_mid : JoinedIn (jcSeg 0 K.z0.im K.m.im) K.z0 K.m := by
      have h := jcSeg_joinedIn (x := 0) (a := K.z0.im) (b := K.m.im) hz0m
      have e0 : (((0 : ℝ)) : ℂ) + (((K.z0.im : ℝ)) : ℂ) * Complex.I = K.z0 := by
        simp only [Complex.ofReal_zero, zero_add]
        exact hz0_eq
      rwa [e0, em_eq] at h
    have hseg_bot : JoinedIn (jcSeg w.re (-2) w.im)
        ((((w.re)) : ℂ) + (((-2 : ℝ)) : ℂ) * Complex.I) w := by
      have h := jcSeg_joinedIn (x := w.re) (a := -2) (b := w.im) habs_bot
      rwa [ew0] at h
    set T : Set ℂ := jcSeg 0 K.l.im 2 ∪ K.c.φ '' uIcc K.θl K.θm ∪
      jcSeg 0 K.z0.im K.m.im ∪ C ∪ jcSeg w.re (-2) w.im with hTdef
    have hsubTop : jcSeg 0 K.l.im 2 ⊆ T := by
      rw [hTdef]
      intro z hz
      exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
    have hsubArc : K.c.φ '' uIcc K.θl K.θm ⊆ T := by
      rw [hTdef]
      intro z hz
      exact Or.inl (Or.inl (Or.inl (Or.inr hz)))
    have hsubMid : jcSeg 0 K.z0.im K.m.im ⊆ T := by
      rw [hTdef]
      intro z hz
      exact Or.inl (Or.inl (Or.inr hz))
    have hsubCC : C ⊆ T := by
      rw [hTdef]
      intro z hz
      exact Or.inl (Or.inr hz)
    have hsubBot : jcSeg w.re (-2) w.im ⊆ T := by
      rw [hTdef]
      intro z hz
      exact Or.inr hz
    have hTdown : JoinedIn T ((((2 : ℝ)) : ℂ) * Complex.I)
        ((((w.re)) : ℂ) + (((-2 : ℝ)) : ℂ) * Complex.I) :=
      ((((hseg_top.symm.mono hsubTop).trans (harc.mono hsubArc)).trans
        (hseg_mid.symm.mono hsubMid)).trans (hCjoin.mono hsubCC)).trans
        (hseg_bot.symm.mono hsubBot)
    have hTjoin : JoinedIn T ((((w.re)) : ℂ) + (((-2 : ℝ)) : ℂ) * Complex.I)
        ((((2 : ℝ)) : ℂ) * Complex.I) := hTdown.symm
    have hTre : ∀ z ∈ T, |z.re| ≤ 1 := by
      intro z hz
      rw [hTdef, Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union] at hz
      rcases hz with ((((hzA | hzB) | hzC) | hzD) | hzE)
      · obtain ⟨hre, _, _⟩ := jcSeg_mem_iff.mp hzA
        rw [hre]
        simp
      · obtain ⟨t, _, rfl⟩ := hzB
        exact jc_bounds_re K.c ⟨t, rfl⟩
      · obtain ⟨hre, _, _⟩ := jcSeg_mem_iff.mp hzC
        rw [hre]
        simp
      · exact (hCsub_closed hzD).1
      · obtain ⟨hre, _, _⟩ := jcSeg_mem_iff.mp hzE
        rw [hre]
        exact hwre_le
    have hdisj : Disjoint K.c.A2 T := by
      rw [Set.disjoint_left]
      intro z hzA hzT
      rw [hTdef, Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union] at hzT
      rcases hzT with ((((hz1 | hz2) | hz3) | hz4) | hz5)
      · obtain ⟨hre, himlo, _⟩ := jcSeg_mem_iff.mp hz1
        obtain ⟨θ, _, hφθ⟩ := jc_mem_A2_of_re_zero K.c hzA hre
        have hzJ : z ∈ K.c.J := hA2sub hzA
        have hle : z.im ≤ K.l.im := K.gap1 z hzJ hre
        have heq : z.im = K.l.im := le_antisymm hle himlo
        have hzeq : z = K.l := by
          apply Complex.ext
          · rw [hre]
            exact K.hre_l.symm
          · exact heq
        have hlmem : K.l ∈ K.c.φ '' Ioo 0 K.c.β := ⟨K.θl, K.θl_mem, K.hl⟩
        have hlA2 : K.l ∈ K.c.A2 := hzeq ▸ hzA
        exact (Set.disjoint_left.mp (jc_arc1_disjoint K.c)) hlmem hlA2
      · have hsub := jc_subarc1_subset K.c K.θl_mem K.θm_mem
        exact (Set.disjoint_left.mp (jc_arc1_disjoint K.c)) (hsub hz2) hzA
      · obtain ⟨hre, himlo, himhi⟩ := jcSeg_mem_iff.mp hz3
        obtain ⟨θ, _, hφθ⟩ := jc_mem_A2_of_re_zero K.c hzA hre
        have hzJ : z ∈ K.c.J := hA2sub hzA
        have hplt : K.p.im < z.im := lt_of_lt_of_le hz0plt himlo
        rcases lt_or_eq_of_le himhi with hlt | heq
        · exact K.gap3 z hzJ hre ⟨hplt, hlt⟩
        · have hzeq : z = K.m := by
            apply Complex.ext
            · rw [hre]
              exact K.hre_m.symm
            · exact heq
          have hmmem : K.m ∈ K.c.φ '' Ioo 0 K.c.β := ⟨K.θm, K.θm_mem, K.hm⟩
          have hmA2 : K.m ∈ K.c.A2 := hzeq ▸ hzA
          exact (Set.disjoint_left.mp (jc_arc1_disjoint K.c)) hmmem hmA2
      · exact hUsub (hCsubU hz4) (hA2sub hzA)
      · obtain ⟨hre, himlo, himhi⟩ := jcSeg_mem_iff.mp hz5
        have hzJ : z ∈ K.c.J := hA2sub hzA
        rcases eq_or_lt_of_le hwre_le with habs1 | habs1
        · have hz1 : |z.re| = 1 := hre ▸ habs1
          rcases eq_or_eq_neg_of_abs_eq hz1 with h11 | h11
          · have hzz : z = 1 := jc_eq_of_re_eq_one K.c hzJ h11
            have him0 : z.im = 0 := by
              rw [hzz]
              simp
            linarith
          · have hzz : z = -1 := jc_eq_of_re_eq_neg_one K.c hzJ h11
            have him0 : z.im = 0 := by
              rw [hzz]
              simp
            linarith
        · have hwim_eq : |w.im| = 2 := by
            by_contra hc
            have hlt : |w.im| < 2 := lt_of_le_of_ne hwim_le hc
            exact hwNotRect ⟨habs1, hlt⟩
          rcases eq_or_eq_neg_of_abs_eq hwim_eq with h | h
          · linarith
          · rw [h] at himhi
            have hzim : z.im = -2 := le_antisymm himhi himlo
            have hb := jc_bounds_im K.c hzJ
            rw [hzim] at hb
            norm_num at hb
    have hA2ne : (Icc K.c.β (2 * Real.pi)).Nonempty :=
      ⟨K.c.β, left_mem_Icc.mpr K.c.beta_lt.le⟩
    have hA2path : IsPathConnected K.c.A2 := by
      have h := (convex_Icc K.c.β (2 * Real.pi)).isPathConnected hA2ne
      have h2 := h.image K.c.cont
      exact h2
    have h1memA2 : (1 : ℂ) ∈ K.c.A2 :=
      ⟨K.c.β, left_mem_Icc.mpr K.c.beta_lt.le, K.c.beta⟩
    have hneg1memA2 : (-1 : ℂ) ∈ K.c.A2 :=
      ⟨2 * Real.pi, right_mem_Icc.mpr K.c.beta_lt.le, hphi2pi⟩
    have hA2join : JoinedIn K.c.A2 (-1) 1 :=
      (hA2path.joinedIn _ h1memA2 _ hneg1memA2).symm
    have hA2im : ∀ z ∈ K.c.A2, |z.im| ≤ 2 := by
      intro z hz
      exact (jc_bounds_im K.c (hA2sub hz)).le
    have hbot_im : ((((w.re)) : ℂ) + (((-2 : ℝ)) : ℂ) * Complex.I).im = -2 := by
      simp
    have haxis_im : ((((2 : ℝ)) : ℂ) * Complex.I).im = 2 := by
      simp
    obtain hcon := jc_cross hA2join (by simp) (by simp) hA2im hTjoin hbot_im.le
      haxis_im.ge hTre
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj] at hcon
    exact Set.not_nonempty_empty hcon
  · -- Case `0 < w.im`: upward barrier against `A1`.
    have habs_top : w.im ≤ 2 := (abs_le.mp hwim_le).2
    have hseg1_le : (-2 : ℝ) ≤ K.z0.im := by
      have h1 : (-2 : ℝ) ≤ K.q.im := K.hq_lo
      have h2 : K.q.im ≤ K.p.im := K.hle
      linarith
    have hseg1j : JoinedIn (jcSeg 0 (-2) K.z0.im)
        ((((-2 : ℝ)) : ℂ) * Complex.I) K.z0 := by
      have h := jcSeg_joinedIn (x := 0) (a := -2) (b := K.z0.im) hseg1_le
      have e0 : (((0 : ℝ)) : ℂ) + (((-2 : ℝ)) : ℂ) * Complex.I =
          (((-2 : ℝ)) : ℂ) * Complex.I := by simp
      have e1 : (((0 : ℝ)) : ℂ) + (((K.z0.im : ℝ)) : ℂ) * Complex.I = K.z0 := by
        simp only [Complex.ofReal_zero, zero_add]
        exact hz0_eq
      rwa [e0, e1] at h
    have hseg3j : JoinedIn (jcSeg w.re w.im 2) w
        ((((w.re)) : ℂ) + (((2 : ℝ)) : ℂ) * Complex.I) := by
      have h := jcSeg_joinedIn (x := w.re) (a := w.im) (b := 2) habs_top
      rwa [ew0] at h
    set T : Set ℂ := jcSeg 0 (-2) K.z0.im ∪ C ∪ jcSeg w.re w.im 2 with hTdef
    have hsub1 : jcSeg 0 (-2) K.z0.im ⊆ T := by
      rw [hTdef]
      intro z hz
      exact Or.inl (Or.inl hz)
    have hsubC : C ⊆ T := by
      rw [hTdef]
      intro z hz
      exact Or.inl (Or.inr hz)
    have hsub3 : jcSeg w.re w.im 2 ⊆ T := by
      rw [hTdef]
      intro z hz
      exact Or.inr hz
    have hTjoin : JoinedIn T ((((-2 : ℝ)) : ℂ) * Complex.I)
        ((((w.re)) : ℂ) + (((2 : ℝ)) : ℂ) * Complex.I) :=
      ((hseg1j.mono hsub1).trans (hCjoin.mono hsubC)).trans (hseg3j.mono hsub3)
    have hTre : ∀ z ∈ T, |z.re| ≤ 1 := by
      intro z hz
      rw [hTdef, Set.mem_union, Set.mem_union] at hz
      rcases hz with (hz1 | hzC) | hz3
      · obtain ⟨hre, _, _⟩ := jcSeg_mem_iff.mp hz1
        rw [hre]
        simp
      · exact (hCsub_closed hzC).1
      · obtain ⟨hre, _, _⟩ := jcSeg_mem_iff.mp hz3
        rw [hre]
        exact hwre_le
    have hdisj : Disjoint K.c.A1 T := by
      rw [Set.disjoint_left]
      intro z hzA hzT
      rw [hTdef, Set.mem_union, Set.mem_union] at hzT
      rcases hzT with (hz1 | hzC) | hz3
      · obtain ⟨hre, _, himhi⟩ := jcSeg_mem_iff.mp hz1
        obtain ⟨θ, _, hφθ⟩ := jc_mem_A1_of_re_zero K.c hzA hre
        have hgap : K.m.im ≤ z.im := K.gap4 z hzA hre
        linarith
      · exact hUsub (hCsubU hzC) (hA1sub hzA)
      · obtain ⟨hre, himlo, himhi⟩ := jcSeg_mem_iff.mp hz3
        have hzJ : z ∈ K.c.J := hA1sub hzA
        rcases eq_or_lt_of_le hwre_le with habs1 | habs1
        · have hz1 : |z.re| = 1 := hre ▸ habs1
          rcases eq_or_eq_neg_of_abs_eq hz1 with h11 | h11
          · have hzz : z = 1 := jc_eq_of_re_eq_one K.c hzJ h11
            have him0 : z.im = 0 := by
              rw [hzz]
              simp
            linarith
          · have hzz : z = -1 := jc_eq_of_re_eq_neg_one K.c hzJ h11
            have him0 : z.im = 0 := by
              rw [hzz]
              simp
            linarith
        · have hwim_eq : |w.im| = 2 := by
            by_contra hc
            have hlt : |w.im| < 2 := lt_of_le_of_ne hwim_le hc
            exact hwNotRect ⟨habs1, hlt⟩
          rcases eq_or_eq_neg_of_abs_eq hwim_eq with h | h
          · rw [h] at himlo
            have hzim : z.im = 2 := le_antisymm himhi himlo
            have hb := jc_bounds_im K.c hzJ
            rw [hzim] at hb
            norm_num at hb
          · linarith
    have hA1ne : (Icc (0 : ℝ) K.c.β).Nonempty :=
      ⟨0, left_mem_Icc.mpr K.c.beta_pos.le⟩
    have hA1path : IsPathConnected K.c.A1 := by
      have h := (convex_Icc (0 : ℝ) K.c.β).isPathConnected hA1ne
      have h2 := h.image K.c.cont
      exact h2
    have hA1join : JoinedIn K.c.A1 (-1) 1 :=
      hA1path.joinedIn _ ⟨0, left_mem_Icc.mpr K.c.beta_pos.le, K.c.zero⟩ _
        ⟨K.c.β, right_mem_Icc.mpr K.c.beta_pos.le, K.c.beta⟩
    have hA1im : ∀ z ∈ K.c.A1, |z.im| ≤ 2 := by
      intro z hz
      exact (jc_bounds_im K.c (hA1sub hz)).le
    have hsrc_im : ((((-2 : ℝ)) : ℂ) * Complex.I).im = -2 := by
      simp
    have hdst_im : ((((w.re)) : ℂ) + (((2 : ℝ)) : ℂ) * Complex.I).im = 2 := by
      simp
    obtain hcon := jc_cross hA1join (by simp) (by simp) hA1im hTjoin hsrc_im.le
      hdst_im.ge hTre
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj] at hcon
    exact Set.not_nonempty_empty hcon

-- Shard G (N17-N20 frontier/disjointness/union/core). Statements copied from
-- MathlibExt/Topology/Geometric/JordanCurve.lean; proofs verified in
-- JcWork/check_G.lean. Cross-shard deps used: jc_frontier_component,
-- jc_isClosed_range, jc_bounds_re, jc_arc1_disjoint, jc_arc2_disjoint,
-- jc_subarc_joinedIn, jc_subarc1_subset, jc_subarc2_subset, jc_saturate,
-- jc_three_notMem, jc_far_subset, jcSeg_mem_iff, jcSeg_joinedIn,
-- jcSeg_isCompact, jc_z0_notMem, jc_axis_mem_U, jc_axis_mem_V_upper,
-- jc_axis_mem_V_lower, jc_U_subset_rect, jc_cross.

/-- Axis point in `t * I` form. -/
private theorem jc_axis_form (w : ℂ) (hw : w.re = 0) :
    w = ((w.im : ℝ) : ℂ) * Complex.I := by
  have h := Complex.re_add_im w
  rw [hw] at h
  simpa using h.symm

/-- The complement of `J` is open. -/
private theorem jc_auxJopen (K : jcConfig) : IsOpen K.c.Jᶜ :=
  (jc_isClosed_range K.c).isOpen_compl

/-- The rectangle lies in `closedBall 0 3`. -/
private theorem jc_auxRect3 : jcRect ⊆ closedBall (0 : ℂ) 3 := by
  intro z hz
  have hr : |z.re| < 1 ∧ |z.im| < 2 := hz
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  linarith [hr.1, hr.2]

/-- Frontier of `U` and disjointness. -/
private theorem jc_frontier_U (K : jcConfig) : frontier K.U = K.c.J := by
  have hsub : frontier K.U ⊆ K.c.J := by
    have h := jc_frontier_component (jc_auxJopen K) K.z0
    have h2 : frontier K.U ⊆ (K.c.Jᶜ)ᶜ := h
    rwa [compl_compl] at h2
  have hbdd : Bornology.IsBounded K.U :=
    Metric.isBounded_closedBall.subset ((jc_U_subset_rect K).trans jc_auxRect3)
  have hz0Jc : K.z0 ∈ K.c.Jᶜ := fun h => jc_z0_notMem K h
  have hz0U : K.z0 ∈ K.U := mem_connectedComponentIn hz0Jc
  have hJsub : K.c.J ⊆ frontier K.U :=
    jc_saturate K.c hbdd hz0U (jc_z0_notMem K) isClosed_frontier hsub Subset.rfl
  exact Subset.antisymm hsub hJsub

private theorem jc_disjoint_UV (K : jcConfig) : Disjoint K.U K.V := by
  rw [Set.disjoint_left]
  intro w hwU hwV
  have e1 : K.U = connectedComponentIn K.c.Jᶜ w := connectedComponentIn_eq hwU
  have e2 : K.V = connectedComponentIn K.c.Jᶜ w := connectedComponentIn_eq hwV
  have h3Jc : (3 : ℂ) ∈ K.c.Jᶜ := fun h => jc_three_notMem K.c h
  have h3V : (3 : ℂ) ∈ K.V := mem_connectedComponentIn h3Jc
  rw [e2] at h3V
  rw [← e1] at h3V
  have hrect : |(3 : ℂ).re| < 1 ∧ |(3 : ℂ).im| < 2 := jc_U_subset_rect K h3V
  have hre3 : (3 : ℂ).re = 3 := by simp
  rw [hre3] at hrect
  norm_num at hrect

/-- Frontier of `V`. -/
private theorem jc_frontier_V (K : jcConfig) : frontier K.V = K.c.J := by
  have hsub : frontier K.V ⊆ K.c.J := by
    have h := jc_frontier_component (jc_auxJopen K) (3 : ℂ)
    have h2 : frontier K.V ⊆ (K.c.Jᶜ)ᶜ := h
    rwa [compl_compl] at h2
  have hUopen : IsOpen K.U := by
    change IsOpen (connectedComponentIn K.c.Jᶜ K.z0)
    exact (jc_auxJopen K).connectedComponentIn
  have hdisjC : Disjoint K.U (closure K.V) :=
    (jc_disjoint_UV K).closure_right hUopen
  have hz0Jc : K.z0 ∈ K.c.Jᶜ := fun h => jc_z0_notMem K h
  have hz0U : K.z0 ∈ K.U := mem_connectedComponentIn hz0Jc
  have hz0O : K.z0 ∈ (closure K.V)ᶜ := by
    intro hcon
    exact Set.disjoint_left.mp hdisjC hz0U hcon
  have hsubball : (closure K.V)ᶜ ⊆ ball (0 : ℂ) 2 := by
    intro z hz
    have hlt : ‖z‖ < 2 := by
      by_contra hcon
      push Not at hcon
      exact hz (subset_closure (jc_far_subset K.c hcon))
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact hlt
  have hbddO : Bornology.IsBounded (closure K.V)ᶜ :=
    Metric.isBounded_ball.subset hsubball
  have hfr : frontier (closure K.V)ᶜ ⊆ frontier K.V := by
    rw [frontier_compl]
    exact frontier_closure_subset
  have hJsub : K.c.J ⊆ frontier K.V :=
    jc_saturate K.c hbddO hz0O (jc_z0_notMem K) isClosed_frontier hsub hfr
  exact Subset.antisymm hsub hJsub

/-- No third component. -/
private theorem jc_union_UV (K : jcConfig) : K.c.Jᶜ ⊆ K.U ∪ K.V := by
  intro y hyJc
  by_contra hcon
  have hyU : y ∉ K.U := fun h => hcon (Or.inl h)
  have hyV : y ∉ K.V := fun h => hcon (Or.inr h)
  have hyJ : y ∉ K.c.J := hyJc
  have hopen : IsOpen K.c.Jᶜ := jc_auxJopen K
  set W := connectedComponentIn K.c.Jᶜ y with hWdef
  have hyW : y ∈ W := mem_connectedComponentIn hyJc
  have hWopen : IsOpen W := by
    rw [hWdef]
    exact hopen.connectedComponentIn
  have hWU : Disjoint W K.U := by
    rw [Set.disjoint_left]
    intro w hwW hwU
    have e1 : W = connectedComponentIn K.c.Jᶜ w := connectedComponentIn_eq hwW
    have e2 : K.U = connectedComponentIn K.c.Jᶜ w := connectedComponentIn_eq hwU
    have heq : W = K.U := e1.trans e2.symm
    have hyU' : y ∈ K.U := by rw [← heq]; exact hyW
    exact hyU hyU'
  have hWV : Disjoint W K.V := by
    rw [Set.disjoint_left]
    intro w hwW hwV
    have e1 : W = connectedComponentIn K.c.Jᶜ w := connectedComponentIn_eq hwW
    have e2 : K.V = connectedComponentIn K.c.Jᶜ w := connectedComponentIn_eq hwV
    have heq : W = K.V := e1.trans e2.symm
    have hyV' : y ∈ K.V := by rw [← heq]; exact hyW
    exact hyV hyV'
  have hWJ : W ⊆ K.c.Jᶜ := connectedComponentIn_subset _ _
  have hWball : W ⊆ ball (0 : ℂ) 2 := by
    intro w hwW
    have hlt : ‖w‖ < 2 := by
      by_contra hcon2
      push Not at hcon2
      exact (Set.disjoint_left.mp hWV hwW) (jc_far_subset K.c hcon2)
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact hlt
  have hWbdd : Bornology.IsBounded W := Metric.isBounded_ball.subset hWball
  have hWsub : frontier W ⊆ K.c.J := by
    have h := jc_frontier_component hopen y
    have h2 : frontier W ⊆ (K.c.Jᶜ)ᶜ := h
    rwa [compl_compl] at h2
  have hWfront : K.c.J ⊆ frontier W :=
    jc_saturate K.c hWbdd hyW hyJ isClosed_frontier hWsub Subset.rfl
  have hm1J : (-1 : ℂ) ∈ K.c.J := ⟨0, K.c.zero⟩
  have h1J : (1 : ℂ) ∈ K.c.J := ⟨K.c.β, K.c.beta⟩
  have hcl1 : (-1 : ℂ) ∈ closure W := frontier_subset_closure (hWfront hm1J)
  have hcl2 : (1 : ℂ) ∈ closure W := frontier_subset_closure (hWfront h1J)
  -- The vertical barrier `T` from `-2 * I` to `2 * I`.
  set S1 := jcSeg 0 (-2) K.q.im with hS1def
  set A2' := K.c.φ '' uIcc K.θp K.θq with hA2def
  set SM := jcSeg 0 K.p.im K.m.im with hSMdef
  set A1' := K.c.φ '' uIcc K.θm K.θl with hA1def
  set S2 := jcSeg 0 K.l.im 2 with hS2def
  have hq : K.q = ((K.q.im : ℝ) : ℂ) * Complex.I := jc_axis_form K.q K.hre_q
  have hp : K.p = ((K.p.im : ℝ) : ℂ) * Complex.I := jc_axis_form K.p K.hre_p
  have hm : K.m = ((K.m.im : ℝ) : ℂ) * Complex.I := jc_axis_form K.m K.hre_m
  have hl : K.l = ((K.l.im : ℝ) : ℂ) * Complex.I := jc_axis_form K.l K.hre_l
  have hφ2 : K.c.φ (2 * Real.pi) = -1 := by
    have h := K.c.periodic 0
    rwa [zero_add, K.c.zero] at h
  have subS1 : S1 ⊆ S1 ∪ A2' ∪ SM ∪ A1' ∪ S2 :=
    subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have subA2 : A2' ⊆ S1 ∪ A2' ∪ SM ∪ A1' ∪ S2 :=
    subset_union_right.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have subSM : SM ⊆ S1 ∪ A2' ∪ SM ∪ A1' ∪ S2 :=
    subset_union_right.trans (subset_union_left.trans subset_union_left)
  have subA1 : A1' ⊆ S1 ∪ A2' ∪ SM ∪ A1' ∪ S2 :=
    subset_union_right.trans subset_union_left
  have subS2 : S2 ⊆ S1 ∪ A2' ∪ SM ∪ A1' ∪ S2 := subset_union_right
  have j1 : JoinedIn (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2)
      (((-2 : ℝ) : ℂ) * Complex.I) K.q := by
    have h := jcSeg_joinedIn (x := 0) (a := -2) (b := K.q.im) K.hq_lo
    have e1 : ((0 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I =
        ((-2 : ℝ) : ℂ) * Complex.I := by simp
    have e2 : ((0 : ℝ) : ℂ) + ((K.q.im : ℝ) : ℂ) * Complex.I = K.q := by
      rw [hq]; simp
    rw [e1, e2] at h
    have hS : JoinedIn S1 (((-2 : ℝ) : ℂ) * Complex.I) K.q := h
    exact hS.mono subS1
  have j2 : JoinedIn (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2) K.q K.p := by
    have h := jc_subarc_joinedIn K.c K.θp K.θq
    rw [K.hp, K.hq] at h
    have hA : JoinedIn A2' K.p K.q := h
    exact hA.symm.mono subA2
  have j3 : JoinedIn (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2) K.p K.m := by
    have h := jcSeg_joinedIn (x := 0) (a := K.p.im) (b := K.m.im) K.hplt.le
    have e1 : ((0 : ℝ) : ℂ) + ((K.p.im : ℝ) : ℂ) * Complex.I = K.p := by
      rw [hp]; simp
    have e2 : ((0 : ℝ) : ℂ) + ((K.m.im : ℝ) : ℂ) * Complex.I = K.m := by
      rw [hm]; simp
    rw [e1, e2] at h
    have hS : JoinedIn SM K.p K.m := h
    exact hS.mono subSM
  have j4 : JoinedIn (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2) K.m K.l := by
    have h := jc_subarc_joinedIn K.c K.θm K.θl
    rw [K.hm, K.hl] at h
    have hA : JoinedIn A1' K.m K.l := h
    exact hA.mono subA1
  have j5 : JoinedIn (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2) K.l
      (((2 : ℝ) : ℂ) * Complex.I) := by
    have h := jcSeg_joinedIn (x := 0) (a := K.l.im) (b := 2) K.hl_hi
    have e1 : ((0 : ℝ) : ℂ) + ((K.l.im : ℝ) : ℂ) * Complex.I = K.l := by
      rw [hl]; simp
    have e2 : ((0 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I =
        ((2 : ℝ) : ℂ) * Complex.I := by simp
    rw [e1, e2] at h
    have hS : JoinedIn S2 K.l (((2 : ℝ) : ℂ) * Complex.I) := h
    exact hS.mono subS2
  have jT : JoinedIn (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2)
      (((-2 : ℝ) : ℂ) * Complex.I) (((2 : ℝ) : ℂ) * Complex.I) :=
    ((((j1.trans j2).trans j3).trans j4).trans j5)
  have hTb : ∀ z ∈ S1 ∪ A2' ∪ SM ∪ A1' ∪ S2, |z.re| ≤ 1 := by
    rintro z ((((hz | hz) | hz) | hz) | hz)
    · obtain ⟨hre, -, -⟩ := jcSeg_mem_iff.mp hz
      rw [hre]
      simp
    · obtain ⟨θ, -, rfl⟩ := hz
      exact jc_bounds_re K.c ⟨θ, rfl⟩
    · obtain ⟨hre, -, -⟩ := jcSeg_mem_iff.mp hz
      rw [hre]
      simp
    · obtain ⟨θ, -, rfl⟩ := hz
      exact jc_bounds_re K.c ⟨θ, rfl⟩
    · obtain ⟨hre, -, -⟩ := jcSeg_mem_iff.mp hz
      rw [hre]
      simp
  have hTW : ∀ t ∈ S1 ∪ A2' ∪ SM ∪ A1' ∪ S2, t ∉ W := by
    intro t ht htW
    rcases ht with ((((hz | hz) | hz) | hz) | hz)
    · obtain ⟨hre, hlo, hhi⟩ := jcSeg_mem_iff.mp hz
      have htx : t = ((t.im : ℝ) : ℂ) * Complex.I := jc_axis_form t hre
      by_cases hlt : t.im < K.q.im
      · have hmem : ((t.im : ℝ) : ℂ) * Complex.I ∈ K.V :=
          jc_axis_mem_V_lower K hlo hlt
        have hV : t ∈ K.V := by rw [htx]; exact hmem
        exact (Set.disjoint_left.mp hWV htW) hV
      · have heq : t.im = K.q.im := le_antisymm hhi (le_of_not_gt hlt)
        have hqq : K.q ∈ K.c.J := ⟨K.θq, K.hq⟩
        have hJ : t ∈ K.c.J := by rw [htx, heq, ← hq]; exact hqq
        exact (hWJ htW) hJ
    · obtain ⟨θ, -, hteq⟩ := hz
      have hJ : t ∈ K.c.J := by rw [← hteq]; exact ⟨θ, rfl⟩
      exact (hWJ htW) hJ
    · obtain ⟨hre, hlo, hhi⟩ := jcSeg_mem_iff.mp hz
      have htx : t = ((t.im : ℝ) : ℂ) * Complex.I := jc_axis_form t hre
      by_cases h1 : K.p.im < t.im
      · by_cases h2 : t.im < K.m.im
        · have hmem : ((t.im : ℝ) : ℂ) * Complex.I ∈ K.U :=
            jc_axis_mem_U K h1 h2
          have hU : t ∈ K.U := by rw [htx]; exact hmem
          exact (Set.disjoint_left.mp hWU htW) hU
        · have heq : t.im = K.m.im := le_antisymm hhi (le_of_not_gt h2)
          have hmm : K.m ∈ K.c.J := ⟨K.θm, K.hm⟩
          have hJ : t ∈ K.c.J := by rw [htx, heq, ← hm]; exact hmm
          exact (hWJ htW) hJ
      · have heq : t.im = K.p.im := le_antisymm (le_of_not_gt h1) hlo
        have hpp : K.p ∈ K.c.J := ⟨K.θp, K.hp⟩
        have hJ : t ∈ K.c.J := by rw [htx, heq, ← hp]; exact hpp
        exact (hWJ htW) hJ
    · obtain ⟨θ, -, hteq⟩ := hz
      have hJ : t ∈ K.c.J := by rw [← hteq]; exact ⟨θ, rfl⟩
      exact (hWJ htW) hJ
    · obtain ⟨hre, hlo, hhi⟩ := jcSeg_mem_iff.mp hz
      have htx : t = ((t.im : ℝ) : ℂ) * Complex.I := jc_axis_form t hre
      by_cases hlt : K.l.im < t.im
      · have hmem : ((t.im : ℝ) : ℂ) * Complex.I ∈ K.V :=
          jc_axis_mem_V_upper K hlt hhi
        have hV : t ∈ K.V := by rw [htx]; exact hmem
        exact (Set.disjoint_left.mp hWV htW) hV
      · have heq : t.im = K.l.im := le_antisymm (le_of_not_gt hlt) hlo
        have hll : K.l ∈ K.c.J := ⟨K.θl, K.hl⟩
        have hJ : t ∈ K.c.J := by rw [htx, heq, ← hl]; exact hll
        exact (hWJ htW) hJ
  have hnm1 : (-1 : ℂ) ∉ S1 ∪ A2' ∪ SM ∪ A1' ∪ S2 := by
    rintro ((((hz | hz) | hz) | hz) | hz)
    · obtain ⟨hre, -, -⟩ := jcSeg_mem_iff.mp hz
      have hr1 : (-1 : ℂ).re = -1 := by simp
      rw [hr1] at hre
      norm_num at hre
    · have hmem : (-1 : ℂ) ∈ K.c.φ '' Ioo K.c.β (2 * Real.pi) :=
        jc_subarc2_subset K.c K.θp_mem K.θq_mem hz
      have hA1x : (-1 : ℂ) ∈ K.c.A1 :=
        ⟨0, ⟨le_refl _, K.c.beta_pos.le⟩, K.c.zero⟩
      exact (Set.disjoint_left.mp (jc_arc2_disjoint K.c) hmem) hA1x
    · obtain ⟨hre, -, -⟩ := jcSeg_mem_iff.mp hz
      have hr1 : (-1 : ℂ).re = -1 := by simp
      rw [hr1] at hre
      norm_num at hre
    · have hmem : (-1 : ℂ) ∈ K.c.φ '' Ioo 0 K.c.β :=
        jc_subarc1_subset K.c K.θm_mem K.θl_mem hz
      have hA2x : (-1 : ℂ) ∈ K.c.A2 :=
        ⟨2 * Real.pi, ⟨K.c.beta_lt.le, le_refl _⟩, hφ2⟩
      exact (Set.disjoint_left.mp (jc_arc1_disjoint K.c) hmem) hA2x
    · obtain ⟨hre, -, -⟩ := jcSeg_mem_iff.mp hz
      have hr1 : (-1 : ℂ).re = -1 := by simp
      rw [hr1] at hre
      norm_num at hre
  have hn1 : (1 : ℂ) ∉ S1 ∪ A2' ∪ SM ∪ A1' ∪ S2 := by
    rintro ((((hz | hz) | hz) | hz) | hz)
    · obtain ⟨hre, -, -⟩ := jcSeg_mem_iff.mp hz
      have hr1 : (1 : ℂ).re = 1 := by simp
      rw [hr1] at hre
      norm_num at hre
    · have hmem : (1 : ℂ) ∈ K.c.φ '' Ioo K.c.β (2 * Real.pi) :=
        jc_subarc2_subset K.c K.θp_mem K.θq_mem hz
      have hA1x : (1 : ℂ) ∈ K.c.A1 :=
        ⟨K.c.β, ⟨K.c.beta_pos.le, le_refl _⟩, K.c.beta⟩
      exact (Set.disjoint_left.mp (jc_arc2_disjoint K.c) hmem) hA1x
    · obtain ⟨hre, -, -⟩ := jcSeg_mem_iff.mp hz
      have hr1 : (1 : ℂ).re = 1 := by simp
      rw [hr1] at hre
      norm_num at hre
    · have hmem : (1 : ℂ) ∈ K.c.φ '' Ioo 0 K.c.β :=
        jc_subarc1_subset K.c K.θm_mem K.θl_mem hz
      have hA2x : (1 : ℂ) ∈ K.c.A2 :=
        ⟨K.c.β, ⟨le_refl _, K.c.beta_lt.le⟩, K.c.beta⟩
      exact (Set.disjoint_left.mp (jc_arc1_disjoint K.c) hmem) hA2x
    · obtain ⟨hre, -, -⟩ := jcSeg_mem_iff.mp hz
      have hr1 : (1 : ℂ).re = 1 := by simp
      rw [hr1] at hre
      norm_num at hre
  have hTcompact : IsCompact (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2) :=
    ((((jcSeg_isCompact 0 (-2) K.q.im).union
      (isCompact_uIcc.image K.c.cont)).union
      (jcSeg_isCompact 0 K.p.im K.m.im)).union
      (isCompact_uIcc.image K.c.cont)).union
      (jcSeg_isCompact 0 K.l.im 2)
  have hTclosed : IsClosed (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2) := hTcompact.isClosed
  have hTopen : IsOpen (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2)ᶜ := hTclosed.isOpen_compl
  obtain ⟨ε₁, hε₁pos, hε₁sub⟩ := Metric.isOpen_iff.mp hTopen _ hnm1
  obtain ⟨ε₂, hε₂pos, hε₂sub⟩ := Metric.isOpen_iff.mp hTopen _ hn1
  set ε := min (min ε₁ ε₂) 1 with hεdef
  have hεpos : 0 < ε := lt_min (lt_min hε₁pos hε₂pos) zero_lt_one
  have hball1 : ball (-1 : ℂ) ε ⊆ (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2)ᶜ :=
    (ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _))).trans hε₁sub
  have hball2 : ball (1 : ℂ) ε ⊆ (S1 ∪ A2' ∪ SM ∪ A1' ∪ S2)ᶜ :=
    (ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))).trans hε₂sub
  have hε1 : ε ≤ 1 := min_le_right _ _
  have ha' : (ball (-1 : ℂ) ε ∩ W).Nonempty :=
    mem_closure_iff.mp hcl1 _ Metric.isOpen_ball (Metric.mem_ball_self hεpos)
  obtain ⟨a', ha'b, ha'W⟩ := ha'
  have hb' : (ball (1 : ℂ) ε ∩ W).Nonempty :=
    mem_closure_iff.mp hcl2 _ Metric.isOpen_ball (Metric.mem_ball_self hεpos)
  obtain ⟨b', hb'b, hb'W⟩ := hb'
  have hpc1 : IsPathConnected (ball (-1 : ℂ) ε) :=
    (convex_ball (-1 : ℂ) ε).isPathConnected ⟨-1, Metric.mem_ball_self hεpos⟩
  have hpc2 : IsPathConnected (ball (1 : ℂ) ε) :=
    (convex_ball (1 : ℂ) ε).isPathConnected ⟨1, Metric.mem_ball_self hεpos⟩
  have hWpc : IsPathConnected W :=
    hWopen.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hyJc)
  have subBS1 : ball (-1 : ℂ) ε ⊆ ball (-1 : ℂ) ε ∪ W ∪ ball (1 : ℂ) ε :=
    subset_union_left.trans subset_union_left
  have subBSW : W ⊆ ball (-1 : ℂ) ε ∪ W ∪ ball (1 : ℂ) ε :=
    subset_union_right.trans subset_union_left
  have subBS2 : ball (1 : ℂ) ε ⊆ ball (-1 : ℂ) ε ∪ W ∪ ball (1 : ℂ) ε :=
    subset_union_right
  have gS : JoinedIn (ball (-1 : ℂ) ε ∪ W ∪ ball (1 : ℂ) ε) (-1) 1 := by
    have g1 : JoinedIn (ball (-1 : ℂ) ε ∪ W ∪ ball (1 : ℂ) ε) (-1) a' :=
      (hpc1.joinedIn _ (Metric.mem_ball_self hεpos) _ ha'b).mono subBS1
    have g2 : JoinedIn (ball (-1 : ℂ) ε ∪ W ∪ ball (1 : ℂ) ε) a' b' :=
      (hWpc.joinedIn _ ha'W _ hb'W).mono subBSW
    have g3 : JoinedIn (ball (-1 : ℂ) ε ∪ W ∪ ball (1 : ℂ) ε) b' 1 :=
      (hpc2.joinedIn _ hb'b _ (Metric.mem_ball_self hεpos)).mono subBS2
    exact (g1.trans g2).trans g3
  have hSb : ∀ z ∈ ball (-1 : ℂ) ε ∪ W ∪ ball (1 : ℂ) ε, |z.im| ≤ 2 := by
    rintro z ((hz | hz) | hz)
    · have h2 := Metric.mem_ball.mp hz
      have h1 : |z.im| ≤ ‖z - (-1)‖ := by
        have h := Complex.abs_im_le_norm (z - (-1))
        simpa using h
      rw [← dist_eq_norm] at h1
      linarith [hε1]
    · have hmem := hWball hz
      have h2 := Metric.mem_ball.mp hmem
      have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have e : ‖z‖ = dist z (0 : ℂ) := by rw [dist_eq_norm, sub_zero]
      linarith
    · have h2 := Metric.mem_ball.mp hz
      have h1 : |z.im| ≤ ‖z - 1‖ := by
        have h := Complex.abs_im_le_norm (z - 1)
        simpa using h
      rw [← dist_eq_norm] at h1
      linarith [hε1]
  have hx : (-1 : ℂ).re ≤ -1 := by simp
  have hy : 1 ≤ (1 : ℂ).re := by simp
  have hu : (((-2 : ℝ) : ℂ) * Complex.I).im ≤ -2 := by simp
  have hw : 2 ≤ (((2 : ℝ) : ℂ) * Complex.I).im := by simp
  obtain ⟨z, hzS, hzT⟩ := jc_cross gS hx hy hSb jT hu hw hTb
  rcases hzS with ((hz | hz) | hz)
  · exact (hball1 hz) hzT
  · exact hTW _ hzT hz
  · exact (hball2 hz) hzT

/-- All ten conclusions for a configuration. -/
private theorem jc_core (K : jcConfig) :
    IsOpen K.U ∧ IsOpen K.V ∧ IsConnected K.U ∧ IsConnected K.V ∧
    Bornology.IsBounded K.U ∧ ¬ Bornology.IsBounded K.V ∧
    Disjoint K.U K.V ∧ K.U ∪ K.V = K.c.Jᶜ ∧
    frontier K.U = K.c.J ∧ frontier K.V = K.c.J := by
  have hUopen : IsOpen K.U := by
    change IsOpen (connectedComponentIn K.c.Jᶜ K.z0)
    exact (jc_auxJopen K).connectedComponentIn
  have hVopen : IsOpen K.V := by
    change IsOpen (connectedComponentIn K.c.Jᶜ 3)
    exact (jc_auxJopen K).connectedComponentIn
  have hz0Jc : K.z0 ∈ K.c.Jᶜ := fun h => jc_z0_notMem K h
  have h3Jc : (3 : ℂ) ∈ K.c.Jᶜ := fun h => jc_three_notMem K.c h
  have hUconn : IsConnected K.U := isConnected_connectedComponentIn_iff.mpr hz0Jc
  have hVconn : IsConnected K.V := isConnected_connectedComponentIn_iff.mpr h3Jc
  have hUbdd : Bornology.IsBounded K.U :=
    Metric.isBounded_closedBall.subset ((jc_U_subset_rect K).trans jc_auxRect3)
  have hVunbdd : ¬ Bornology.IsBounded K.V := by
    intro hcon
    obtain ⟨R, hR⟩ := hcon.subset_ball (0 : ℂ)
    have hM2 : 2 ≤ max R 2 + 1 :=
      (le_max_right R 2).trans (le_add_of_nonneg_right zero_le_one)
    have hMpos : 0 < max R 2 + 1 := by linarith
    have enorm : ‖((max R 2 + 1 : ℝ) : ℂ)‖ = max R 2 + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    have hMz : ((max R 2 + 1 : ℝ) : ℂ) ∈ K.V :=
      jc_far_subset K.c (by rw [enorm]; exact hM2)
    have hlt := Metric.mem_ball.mp (hR hMz)
    have edist : dist ((max R 2 + 1 : ℝ) : ℂ) (0 : ℂ) = max R 2 + 1 := by
      rw [dist_eq_norm, sub_zero]
      exact enorm
    have hMR : R < max R 2 + 1 :=
      lt_of_le_of_lt (le_max_left R 2) (lt_add_one _)
    linarith
  have hunion : K.U ∪ K.V = K.c.Jᶜ := by
    apply Subset.antisymm
    · intro z hz
      rcases hz with hz | hz
      · exact connectedComponentIn_subset _ _ hz
      · exact connectedComponentIn_subset _ _ hz
    · exact jc_union_UV K
  exact ⟨hUopen, hVopen, hUconn, hVconn, hUbdd, hVunbdd, jc_disjoint_UV K,
    hunion, jc_frontier_U K, jc_frontier_V K⟩

-- Shard H (N21 reflection, N22 separation, N23 sphere curve). Statements copied from
-- MathlibExt/Topology/Geometric/JordanCurve.lean; proofs verified in
-- JcWork/check_H.lean. Cross-shard deps used: jc_range_eq_union,
-- jc_isCompact_range, jc_bounds_im, jc_subarc_joinedIn, jc_config_exists,
-- jc_core, jc_cross, jcSeg_mem_iff, jcSeg_joinedIn, jcSeg_isCompact.
-- Extra import needed: Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic.

/-- Reflection of a curve. -/
private noncomputable def jc_reflect (c : jcCurve) : jcCurve :=
  ⟨fun θ => c.φ (-θ), 2 * Real.pi - c.β,
    c.cont.comp continuous_neg,
    (fun x => by
      change c.φ (-(x + 2 * Real.pi)) = c.φ (-x)
      have h : -(x + 2 * Real.pi) = -x - 2 * Real.pi := by ring
      rw [h]
      exact c.periodic.sub_eq _),
    (fun θ θ' heq => by
      obtain ⟨k, hk⟩ := c.inj_mod (-θ) (-θ') heq
      refine ⟨-k, by push_cast; linear_combination -hk⟩),
    (by show c.φ (-(0 : ℝ)) = -1; rw [neg_zero]; exact c.zero),
    (by show c.φ (-(2 * Real.pi - c.β)) = 1
        have h : -(2 * Real.pi - c.β) = c.β - 2 * Real.pi := by ring
        have e := c.periodic.sub_eq c.β
        rw [h, e]
        exact c.beta),
    (by linarith [Real.pi_pos, c.beta_lt]),
    (by linarith [c.beta_pos]),
    (fun θ => c.bound_add (-θ)), (fun θ => c.bound_sub (-θ))⟩

private theorem jc_reflect_range (c : jcCurve) : (jc_reflect c).J = c.J := by
  have hφ : (jc_reflect c).φ = fun θ => c.φ (-θ) := rfl
  unfold jcCurve.J
  rw [hφ]
  ext y
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨-θ, rfl⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨-θ, ?_⟩
    change c.φ (- -θ) = c.φ θ
    rw [neg_neg]

private theorem jc_reflect_A1 (c : jcCurve) : (jc_reflect c).A1 = c.A2 := by
  have hφ : (jc_reflect c).φ = fun θ => c.φ (-θ) := rfl
  have hβ : (jc_reflect c).β = 2 * Real.pi - c.β := rfl
  unfold jcCurve.A1 jcCurve.A2
  rw [hφ, hβ]
  ext y
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    refine ⟨-s + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
    change c.φ (-s + 2 * Real.pi) = c.φ (-s)
    exact c.periodic (-s)
  · rintro ⟨t, ⟨hlo, hhi⟩, rfl⟩
    refine ⟨-(t - 2 * Real.pi), ⟨by linarith, by linarith⟩, ?_⟩
    change c.φ (- -(t - 2 * Real.pi)) = c.φ t
    rw [neg_neg]
    exact c.periodic.sub_eq t

/-- Separation for every normalized curve. -/
private theorem jc_curve_separation (c : jcCurve) :
    ∃ U V : Set ℂ,
      IsOpen U ∧ IsOpen V ∧
      IsConnected U ∧ IsConnected V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
      Disjoint U V ∧ U ∪ V = c.Jᶜ ∧
      frontier U = c.J ∧ frontier V = c.J := by
  have hA1 : JoinedIn c.A1 (-1) 1 := by
    have h := jc_subarc_joinedIn c 0 c.β
    rw [uIcc_of_le c.beta_pos.le, c.zero, c.beta] at h
    exact h
  have hSb : ∀ z ∈ c.A1, |z.im| ≤ 2 := by
    intro z hz
    have hJ : z ∈ c.J := by
      rw [jc_range_eq_union]
      exact Or.inl hz
    exact le_of_lt (jc_bounds_im c hJ)
  have hT := jcSeg_joinedIn (x := (0 : ℝ)) (a := (-2 : ℝ)) (b := (2 : ℝ)) (by norm_num)
  have hu : ((((0 : ℝ)) : ℂ) + (((-2 : ℝ)) : ℂ) * Complex.I).im ≤ -2 := by simp
  have hw : (2 : ℝ) ≤ ((((0 : ℝ)) : ℂ) + (((2 : ℝ)) : ℂ) * Complex.I).im := by simp
  have hTb : ∀ z ∈ jcSeg (0 : ℝ) (-2) 2, |z.re| ≤ 1 := by
    intro z hz
    rw [jcSeg_mem_iff] at hz
    rw [hz.1]
    norm_num
  obtain ⟨l, hlA1, hlseg⟩ :=
    jc_cross hA1 (by simp) (by simp) hSb hT hu hw hTb
  have hlJ : l ∈ c.J := by
    rw [jc_range_eq_union]
    exact Or.inl hlA1
  have hMcomp : IsCompact (c.J ∩ jcSeg (0 : ℝ) (-2) 2) :=
    (jc_isCompact_range c).inter_right (jcSeg_isCompact 0 (-2) 2).isClosed
  have hMne : (c.J ∩ jcSeg (0 : ℝ) (-2) 2).Nonempty := ⟨l, hlJ, hlseg⟩
  obtain ⟨lstar, hmM, hmax⟩ :=
    hMcomp.exists_isMaxOn hMne Complex.continuous_im.continuousOn
  have hlre : lstar.re = 0 := (jcSeg_mem_iff.mp hmM.2).1
  have hlim : |lstar.im| ≤ 2 :=
    abs_le.mpr ⟨(jcSeg_mem_iff.mp hmM.2).2.1, (jcSeg_mem_iff.mp hmM.2).2.2⟩
  have hlmax : ∀ w ∈ c.J, w.re = 0 → |w.im| ≤ 2 → w.im ≤ lstar.im := by
    intro w hwJ hre him
    have hwM : w ∈ c.J ∩ jcSeg (0 : ℝ) (-2) 2 :=
      ⟨hwJ, jcSeg_mem_iff.mpr ⟨hre, (abs_le.mp him).1, (abs_le.mp him).2⟩⟩
    exact hmax hwM
  by_cases hA1star : lstar ∈ c.A1
  · obtain ⟨K, hKc, _⟩ := jc_config_exists c hA1star hlre hlim hlmax
    obtain ⟨hoU, hoV, hcU, hcV, hbU, hnbV, hdis, huni, hfrU, hfrV⟩ := jc_core K
    rw [hKc] at huni hfrU hfrV
    exact ⟨K.U, K.V, hoU, hoV, hcU, hcV, hbU, hnbV, hdis, huni, hfrU, hfrV⟩
  · have hA2star : lstar ∈ c.A2 := by
      have hU : lstar ∈ c.A1 ∪ c.A2 := by
        rw [← jc_range_eq_union]
        exact hmM.1
      rcases hU with h | h
      · exact absurd h hA1star
      · exact h
    have hA1R : lstar ∈ (jc_reflect c).A1 := by
      rw [jc_reflect_A1]
      exact hA2star
    have hJR : lstar ∈ (jc_reflect c).J := by
      rw [jc_reflect_range]
      exact hmM.1
    have hlmaxR : ∀ w ∈ (jc_reflect c).J, w.re = 0 → |w.im| ≤ 2 → w.im ≤ lstar.im := by
      rw [jc_reflect_range]
      exact hlmax
    obtain ⟨K, hKc, _⟩ := jc_config_exists (jc_reflect c) hA1R hlre hlim hlmaxR
    obtain ⟨hoU, hoV, hcU, hcV, hbU, hnbV, hdis, huni, hfrU, hfrV⟩ := jc_core K
    rw [hKc, jc_reflect_range] at huni hfrU hfrV
    exact ⟨K.U, K.V, hoU, hoV, hcU, hcV, hbU, hnbV, hdis, huni, hfrU, hfrV⟩

/-- A normalized curve from a sphere map. -/
private theorem jc_curve_of_sphere {g : Metric.sphere (0 : ℂ) 1 → ℂ}
    (hg_cont : Continuous g) (hg_inj : Function.Injective g)
    {ζ₀ ζ₁ : Metric.sphere (0 : ℂ) 1} (h0 : g ζ₀ = -1) (h1 : g ζ₁ = 1)
    (hb0 : ∀ ζ, ‖g ζ + 1‖ ≤ 2) (hb1 : ∀ ζ, ‖g ζ - 1‖ ≤ 2) :
    ∃ c : jcCurve, c.J = range g := by
  set th0 : ℝ := Complex.arg (ζ₀ : ℂ)
  set b0 : ℝ := Complex.arg (ζ₁ : ℂ) - th0 with hb0def
  set β : ℝ := toIcoMod Real.two_pi_pos 0 b0
  have hmem : ∀ θ : ℝ,
      Complex.exp (↑(θ + th0) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
    intro θ
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_ofReal_mul_I _
  set φ : ℝ → ℂ := fun θ =>
    g ⟨Complex.exp (↑(θ + th0) * Complex.I), hmem θ⟩
  have hφeq : ∀ θ : ℝ,
      φ θ = g ⟨Complex.exp (↑(θ + th0) * Complex.I), hmem θ⟩ :=
    fun θ => rfl
  have he : Continuous (fun θ : ℝ =>
      Complex.exp (↑(θ + th0) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).mul
        continuous_const)
  have hcont : Continuous φ :=
    hg_cont.comp (he.subtype_mk (fun θ => hmem θ))
  have hexp_arg : ∀ ζ : Metric.sphere (0 : ℂ) 1,
      ((ζ : ℂ)) = Complex.exp (↑(Complex.arg (ζ : ℂ)) * Complex.I) := by
    intro ζ
    have h1 : ‖(ζ : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
    have h2 := Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    exact h2.symm
  have hper : Function.Periodic φ (2 * Real.pi) := by
    intro x
    have h2 : (↑(x + 2 * Real.pi + th0) : ℂ) * Complex.I =
        (↑(x + th0) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hφeq, hφeq]
    have hE : Complex.exp (↑(x + 2 * Real.pi + th0) * Complex.I) =
        Complex.exp (↑(x + th0) * Complex.I) := by
      rw [h2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    refine congrArg g (Subtype.ext ?_)
    exact hE
  have hinj : ∀ θ θ' : ℝ, φ θ = φ θ' →
      ∃ k : ℤ, θ' = θ + k * (2 * Real.pi) := by
    intro θ θ' heq
    rw [hφeq, hφeq] at heq
    have hsub := hg_inj heq
    have hcon := congrArg Subtype.val hsub
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcon
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat] at him
    refine ⟨-n, by push_cast; linarith⟩
  have hzero : φ 0 = -1 := by
    have hζ : φ 0 = g ζ₀ := by
      rw [hφeq]
      have hE : Complex.exp (↑(0 + th0) * Complex.I) = ((ζ₀ : ℂ)) := by
        rw [zero_add]
        exact (hexp_arg ζ₀).symm
      refine congrArg g (Subtype.ext ?_)
      exact hE
    rw [hζ]
    exact h0
  have hφb0 : φ b0 = 1 := by
    have e : b0 + th0 = Complex.arg (ζ₁ : ℂ) := by
      rw [hb0def]
      ring
    have hζ : φ b0 = g ζ₁ := by
      rw [hφeq]
      have hE : Complex.exp (↑(b0 + th0) * Complex.I) = ((ζ₁ : ℂ)) := by
        rw [e]
        exact (hexp_arg ζ₁).symm
      refine congrArg g (Subtype.ext ?_)
      exact hE
    rw [hζ]
    exact h1
  have hmod : β + toIcoDiv Real.two_pi_pos 0 b0 • (2 * Real.pi) = b0 :=
    toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 b0
  have hβ : φ β = 1 := by
    have e : φ b0 = φ β := by
      rw [← hmod]
      exact (hper.zsmul (toIcoDiv Real.two_pi_pos 0 b0)) β
    rw [← e]
    exact hφb0
  have hβne : β ≠ 0 := by
    intro hcon
    have e : φ β = φ 0 := by rw [hcon]
    rw [hβ, hzero] at e
    norm_num at e
  have hβmem : β ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    toIcoMod_mem_Ico Real.two_pi_pos 0 b0
  have hβlo : (0 : ℝ) ≤ β := (Set.mem_Ico.mp hβmem).1
  have hβhi : β < 2 * Real.pi := by
    have h := (Set.mem_Ico.mp hβmem).2
    linarith
  refine ⟨⟨φ, β, hcont, hper, hinj, hzero, hβ, lt_of_le_of_ne' hβlo hβne, hβhi,
    (fun θ => hb0 _), (fun θ => hb1 _)⟩, ?_⟩
  change Set.range φ = Set.range g
  ext y
  constructor
  · rintro ⟨θ, rfl⟩
    rw [hφeq]
    exact ⟨_, rfl⟩
  · rintro ⟨ζ, rfl⟩
    refine ⟨Complex.arg (ζ : ℂ) - th0, ?_⟩
    have e : Complex.arg (ζ : ℂ) - th0 + th0 = Complex.arg (ζ : ℂ) :=
      sub_add_cancel _ _
    rw [hφeq]
    have hE : Complex.exp (↑(Complex.arg (ζ : ℂ) - th0 + th0) * Complex.I) =
        ((ζ : ℂ)) := by
      rw [e]
      exact (hexp_arg ζ).symm
    refine congrArg g (Subtype.ext ?_)
    exact hE

/--
For a continuous injective `f : Metric.sphere (0 : ℂ) 1 → ℂ`, the complement of `range f` is the
disjoint union of two open connected sets, one bounded and one unbounded, each with frontier
`range f`. Source: C. Jordan, Cours d'analyse 1887, Jordan curve theorem; Munkres, Topology 2nd
ed.; Hatcher, Algebraic Topology, bounded/unbounded components.

Proves `Wanted` entry `jordan_curve_separation`.
-/
public theorem jordan_curve_separation
    (f : Metric.sphere (0 : ℂ) 1 → ℂ)
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    ∃ U V : Set ℂ,
      IsOpen U ∧ IsOpen V ∧
      IsConnected U ∧ IsConnected V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
      Disjoint U V ∧ U ∪ V = (range f)ᶜ ∧
      frontier U = range f ∧ frontier V = range f := by
  classical
  have hJcomp : IsCompact (range f) := isCompact_range hf_cont
  have h1mem : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp
  have hneg1mem : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp
  have h1ne : (⟨1, h1mem⟩ : Metric.sphere (0 : ℂ) 1) ≠ ⟨-1, hneg1mem⟩ := by
    intro h
    have hval : (1 : ℂ) = (-1 : ℂ) := congrArg Subtype.val h
    norm_num at hval
  have hf1ne : f ⟨1, h1mem⟩ ≠ f ⟨-1, hneg1mem⟩ := fun h => h1ne (hf_inj h)
  have hJne : (range f).Nonempty := ⟨_, ⟨⟨1, h1mem⟩, rfl⟩⟩
  have hprod : IsCompact (range f ×ˢ range f) := hJcomp.prod hJcomp
  have hprodne : (range f ×ˢ range f).Nonempty := hJne.prod hJne
  have hcont2 : ContinuousOn (fun p : ℂ × ℂ => ‖p.1 - p.2‖) (range f ×ˢ range f) :=
    ((continuous_fst.sub continuous_snd).norm).continuousOn
  obtain ⟨p, hpmem, hmax⟩ := hprod.exists_isMaxOn hprodne hcont2
  obtain ⟨a, b⟩ := p
  rw [Set.mem_prod] at hpmem
  obtain ⟨ha_mem, hb_mem⟩ := hpmem
  have hle : ∀ x ∈ range f, ∀ y ∈ range f, ‖x - y‖ ≤ ‖a - b‖ := by
    intro x hx y hy
    exact isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩
  have hpos : 0 < ‖a - b‖ := by
    have h := hle _ ⟨⟨1, h1mem⟩, rfl⟩ _ ⟨⟨-1, hneg1mem⟩, rfl⟩
    have hne : f ⟨1, h1mem⟩ - f ⟨-1, hneg1mem⟩ ≠ 0 := sub_ne_zero.mpr hf1ne
    have hnn := norm_pos_iff.mpr hne
    linarith
  have hne12 : a ≠ b := by
    intro h
    rw [h, sub_self, norm_zero] at hpos
    exact lt_irrefl _ hpos
  have hba : (b - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne12)
  set c₀ : ℂ := 2 / (b - a) with hc₀def
  set dd : ℂ := -(a + b) / (b - a) with hdddef
  have hc₀ne : c₀ ≠ 0 := div_ne_zero (by norm_num) hba
  let T : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ c₀ hc₀ne).trans (Homeomorph.addRight dd)
  have hTapply : ∀ z, T z = c₀ * z + dd := fun z => rfl
  have hTa : T a = -1 := by
    have e : c₀ * a + dd = -1 := by
      rw [hc₀def, hdddef]
      field_simp
      ring
    exact e
  have hTb : T b = 1 := by
    have e : c₀ * b + dd = 1 := by
      rw [hc₀def, hdddef]
      field_simp
      ring
    exact e
  have hbanorm : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr hba
  have hc₀pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀ne
  have hc₀norm : ‖c₀‖ * ‖b - a‖ = 2 := by
    rw [hc₀def, norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2, div_mul_cancel₀ _ hbanorm]
  have hTnorm : ∀ z w, ‖T z - T w‖ = ‖c₀‖ * ‖z - w‖ := by
    intro z w
    have e : T z - T w = c₀ * (z - w) := by
      change c₀ * z + dd - (c₀ * w + dd) = c₀ * (z - w)
      ring
    rw [e, norm_mul]
  have ⟨ζ₀, hζ₀⟩ := ha_mem
  have ⟨ζ₁, hζ₁⟩ := hb_mem
  let g : Metric.sphere (0 : ℂ) 1 → ℂ := fun ζ => T (f ζ)
  have hg_cont : Continuous g := T.continuous.comp hf_cont
  have hg_inj : Function.Injective g := T.injective.comp hf_inj
  have hg0 : g ζ₀ = -1 := by
    change T (f ζ₀) = -1
    rw [hζ₀, hTa]
  have hg1 : g ζ₁ = 1 := by
    change T (f ζ₁) = 1
    rw [hζ₁, hTb]
  have hgb0 : ∀ ζ, ‖g ζ + 1‖ ≤ 2 := by
    intro ζ
    have hmem : f ζ ∈ range f := ⟨ζ, rfl⟩
    have h2 : ‖f ζ - a‖ ≤ ‖b - a‖ := by
      have h := hle (f ζ) hmem a ha_mem
      rwa [norm_sub_rev a b] at h
    have e : g ζ + 1 = c₀ * (f ζ - a) := by
      have key : T (f ζ) - T a = c₀ * (f ζ - a) := by
        rw [hTapply, hTapply]
        ring
      rw [hTa, sub_neg_eq_add] at key
      exact key
    rw [e, norm_mul]
    calc ‖c₀‖ * ‖f ζ - a‖ ≤ ‖c₀‖ * ‖b - a‖ :=
          mul_le_mul_of_nonneg_left h2 hc₀pos.le
      _ = 2 := hc₀norm
  have hgb1 : ∀ ζ, ‖g ζ - 1‖ ≤ 2 := by
    intro ζ
    have hmem : f ζ ∈ range f := ⟨ζ, rfl⟩
    have h2 : ‖f ζ - b‖ ≤ ‖b - a‖ := by
      have h := hle (f ζ) hmem b hb_mem
      rwa [norm_sub_rev a b] at h
    have e : g ζ - 1 = c₀ * (f ζ - b) := by
      have key : T (f ζ) - T b = c₀ * (f ζ - b) := by
        rw [hTapply, hTapply]
        ring
      rw [hTb] at key
      exact key
    rw [e, norm_mul]
    calc ‖c₀‖ * ‖f ζ - b‖ ≤ ‖c₀‖ * ‖b - a‖ :=
          mul_le_mul_of_nonneg_left h2 hc₀pos.le
      _ = 2 := hc₀norm
  obtain ⟨cc, hcc⟩ := jc_curve_of_sphere hg_cont hg_inj hg0 hg1 hgb0 hgb1
  obtain ⟨U', V', hU'o, hV'o, hU'c, hV'c, hU'b, hV'nb, hdisj', hunion', hfrU', hfrV'⟩ :=
    jc_curve_separation cc
  rw [hcc] at hunion' hfrU' hfrV'
  have hpre : (⇑T ⁻¹' (range g)) = range f := by
    ext y
    constructor
    · rintro ⟨ζ, hζ⟩
      have e : T y = T (f ζ) := by
        rw [← hζ]
      have ey : y = f ζ := T.injective e
      exact ⟨ζ, ey.symm⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨ζ, rfl⟩
  refine ⟨T ⁻¹' U', T ⁻¹' V', hU'o.preimage T.continuous,
    hV'o.preimage T.continuous, (T.isConnected_preimage).mpr hU'c,
    (T.isConnected_preimage).mpr hV'c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hU'b
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(R + ‖dd‖) / ‖c₀‖, ?_⟩
    intro z hz
    have hz' : T z ∈ closedBall (0 : ℂ) R := hR hz
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz'
    have hcz : ‖c₀‖ * ‖z‖ ≤ R + ‖dd‖ := by
      have h1 : c₀ * z = T z - dd := by
        rw [hTapply]
        ring
      have h2 : ‖c₀ * z‖ ≤ R + ‖dd‖ := by
        rw [h1]
        calc ‖T z - dd‖ ≤ ‖T z‖ + ‖dd‖ := norm_sub_le _ _
          _ ≤ R + ‖dd‖ := add_le_add hz' le_rfl
      rwa [norm_mul] at h2
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, le_div_iff₀ hc₀pos]
    rw [mul_comm]
    exact hcz
  · intro hcon
    apply hV'nb
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hcon
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨‖c₀‖ * R + ‖dd‖, ?_⟩
    intro w hw
    obtain ⟨z, hzT⟩ := T.surjective w
    have hz : z ∈ (⇑T ⁻¹' V') := by
      change T z ∈ V'
      rw [hzT]
      exact hw
    have hz' : z ∈ closedBall (0 : ℂ) R := hR hz
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz' ⊢
    have e : T z = c₀ * z + dd := hTapply z
    rw [← hzT, e]
    calc ‖c₀ * z + dd‖ ≤ ‖c₀ * z‖ + ‖dd‖ := norm_add_le _ _
      _ = ‖c₀‖ * ‖z‖ + ‖dd‖ := by rw [norm_mul]
      _ ≤ ‖c₀‖ * R + ‖dd‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hz' hc₀pos.le) le_rfl
  · exact Disjoint.preimage _ hdisj'
  · have hunion : ⇑T ⁻¹' (U' ∪ V') = (range f)ᶜ := by
      rw [hunion', Set.preimage_compl, hpre]
    rwa [Set.preimage_union] at hunion
  · have hfr := T.preimage_frontier U'
    rw [hfrU'] at hfr
    rw [hpre] at hfr
    exact hfr.symm
  · have hfr := T.preimage_frontier V'
    rw [hfrV'] at hfr
    rw [hpre] at hfr
    exact hfr.symm

end JordanSchoenfliesWanted

end Geometric

end Topology

end MathlibExt
