/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SupportingGradient
public import PhyslibExt.Chemistry.Amounts.MolarMassComposition
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The tangent-plane test for stability against phase splitting

At fixed temperature and pressure, a homogeneous mixture with feed composition `z` in the
relative interior of the composition simplex is stable against phase splitting into finitely
many phases described by the same molar Gibbs energy model `g` if and only if the
tangent-plane distance `D_z(w) = g w - g z - L (w - z)` is nonnegative for every trial
composition `w` in the simplex. The forward direction weights supporting-gradient
inequalities by phase fractions; the reverse builds a two-phase split from a violating trial
composition using differentiability within the affine hull.

## Main results

* `WantedExt.Chemistry.tangent_plane_stability`

## References

* M. L. Michelsen, *The isothermal flash problem. Part I. Stability*,
  Fluid Phase Equilibria 9 (1982), 1–19.
* J. Gernert, A. Jäger and R. Span,
  *Calculation of phase equilibria for multi-component mixtures using highly accurate Helmholtz
  energy equations of state*, Fluid Phase Equilibria 375 (2014), 209–218, §3.1.3.
-/

public section

open Chemistry.Amounts MathlibExt.SupportingGradient

namespace PhyslibExt.Chemistry

private theorem sum_n_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℝ) (hn : ∀ i, 0 < n i) : 0 < ∑ i, n i := by
  apply Finset.sum_pos (fun i _ => hn i)
  exact Finset.univ_nonempty

private theorem moleFraction_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℝ) (hn : ∀ i, 0 < n i) (i : ι) : 0 < moleFraction n i := by
  unfold moleFraction
  apply div_pos (hn i)
  apply Finset.sum_pos (fun j _ => hn j)
  exact Finset.univ_nonempty

private theorem moleFraction_sum_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℝ) (hn : ∀ i, 0 < n i) : ∑ i, moleFraction n i = 1 := by
  apply sum_moleFraction
  apply Finset.sum_pos (fun j _ => hn j)
  exact Finset.univ_nonempty

private theorem moleFraction_mem_simplex {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℝ) (hn : ∀ i, 0 < n i) :
    moleFraction n ∈ {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  constructor
  · intro i
    exact le_of_lt (moleFraction_pos n hn i)
  · exact moleFraction_sum_eq_one n hn

private theorem fwd_vanishing {ι : Type*} [Nonempty ι]
    (z : ι → ℝ) (L : (ι → ℝ) →L[ℝ] ℝ)
    (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → ι → ℝ)
    (hsum : ∑ j, lam j = 1) (hbal : ∑ j, lam j • w j = z) :
    ∑ j, lam j * L (w j - z) = 0 := by
  have hsub : ∀ j, L (w j - z) = L (w j) - L z := fun j => map_sub L (w j) z
  have h1 : ∑ j, lam j * L (w j - z)
      = ∑ j, (lam j * L (w j) - lam j * L z) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hsub j, mul_sub]
  rw [h1, Finset.sum_sub_distrib]
  have h2 : ∑ j, lam j * L z = L z := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hLbal : ∑ j, lam j * L (w j) = L z := by
    have h : L (∑ j, lam j • w j) = ∑ j, lam j * L (w j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul]
    rw [hbal] at h
    exact h.symm
  rw [hLbal, h2, sub_self]

private theorem fwd_direction {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : (ι → ℝ) → ℝ) (z : ι → ℝ) (S : Set (ι → ℝ))
    (L : (ι → ℝ) →L[ℝ] ℝ) (hsupp : IsSupportingGradient g S z L)
    (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hw : ∀ j, w j ∈ S)
    (hsum : ∑ j, lam j = 1) (hbal : ∑ j, lam j • w j = z) :
    g z ≤ ∑ j, lam j * g (w j) := by
  have hle : ∀ j, g z + L (w j - z) ≤ g (w j) := fun j => hsupp (w j) (hw j)
  have hmul : ∀ j, lam j * (g z + L (w j - z)) ≤ lam j * g (w j) :=
    fun j => mul_le_mul_of_nonneg_left (hle j) (hlam j)
  have hsum_le : ∑ j, lam j * (g z + L (w j - z)) ≤ ∑ j, lam j * g (w j) :=
    Finset.sum_le_sum (fun j _ => hmul j)
  have hLHS : ∑ j, lam j * (g z + L (w j - z)) = g z := by
    have h1 : ∑ j, lam j * (g z + L (w j - z))
        = ∑ j, (lam j * g z + lam j * L (w j - z)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_add]
    rw [h1, Finset.sum_add_distrib]
    have h2 : ∑ j, lam j * g z = g z := by
      rw [← Finset.sum_mul, hsum, one_mul]
    have h3 : ∑ j, lam j * L (w j - z) = 0 :=
      fwd_vanishing z L m lam w hsum hbal
    rw [h2, h3, add_zero]
  rw [hLHS] at hsum_le
  exact hsum_le

private theorem coord_le_one {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (i : ι) :
    w i ≤ 1 := by
  have h : w i ≤ ∑ j, w j :=
    Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
  rw [hw1] at h
  exact h

private theorem sum_sub_zero {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (hw : ∑ i, w i = 1) (hz : ∑ i, z i = 1) :
    ∑ i, (w i - z i) = 0 := by
  rw [Finset.sum_sub_distrib, hw, hz, sub_self]

private theorem curve_mem_affine {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (hw : ∑ i, w i = 1) (hz : ∑ i, z i = 1)
    (t : ℝ) : ∑ i, (z + t • (w - z)) i = 1 := by
  have hd : ∑ i, (w - z) i = 0 := by
    have h : ∑ i, (w i - z i) = 0 := sum_sub_zero w z hw hz
    simpa only [Pi.sub_apply] using h
  have h1 : ∀ i, (z + t • (w - z)) i = z i + t * (w - z) i := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  rw [Finset.sum_add_distrib, hz, ← Finset.mul_sum, hd, mul_zero, add_zero]

private theorem curve_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z d : E) : HasDerivAt (fun t : ℝ => z + t • d) d (0 : ℝ) := by
  have h1 : HasDerivAt (fun y : ℝ => y • d) d (0 : ℝ) := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const d
    simpa only [id_eq, one_smul] using h
  exact h1.const_add z

private theorem comp_hasDeriv {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : (ι → ℝ) → ℝ) (z d : ι → ℝ)
    (L : (ι → ℝ) →L[ℝ] ℝ)
    (hdiff : HasFDerivWithinAt g L {w : ι → ℝ | ∑ i, w i = 1} z)
    (hmem : ∀ t : ℝ, (z + t • d) ∈ {w : ι → ℝ | ∑ i, w i = 1}) :
    HasDerivAt (g ∘ (fun t : ℝ => z + t • d)) (L d) 0 := by
  have hc0 : (fun t : ℝ => z + t • d) 0 = z := by simp
  have hderiv : HasDerivAt (fun t : ℝ => z + t • d) d 0 := curve_hasDerivAt z d
  have ht : ∀ᶠ x' in nhds (0 : ℝ),
      (fun t : ℝ => z + t • d) x' ∈ {w : ι → ℝ | ∑ i, w i = 1} :=
    Filter.Eventually.of_forall (fun t => hmem t)
  have h := hdiff.comp_hasDerivAt_of_eq (x := 0) hderiv ht hc0.symm
  simpa only [Function.comp] using h

private theorem zmin_exists {ι : Type*} [Finite ι] [Nonempty ι]
    (z : ι → ℝ) (hz : ∀ i, 0 < z i) :
    ∃ zmin : ℝ, 0 < zmin ∧ ∀ i, zmin ≤ z i := by
  have := Fintype.ofFinite ι
  use Finset.univ.inf' Finset.univ_nonempty z
  constructor
  · rw [Finset.lt_inf'_iff]
    intro i _
    exact hz i
  · intro i
    apply Finset.inf'_le
    exact Finset.mem_univ i

private theorem littleo_abs (φ : ℝ → ℝ) (φ' : ℝ) (h : HasDerivAt φ φ' 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in nhds (0 : ℝ), |φ t - φ 0 - t * φ'| ≤ ε * |t| := by
  have hev := h.isLittleO.def hε
  apply hev.mono
  intro t ht
  simpa only [sub_zero, smul_eq_mul, Real.norm_eq_abs] using ht

private theorem t_exists (zmin δ : ℝ) (hzmin : 0 < zmin) (hzmin1 : zmin ≤ 1)
    (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ≤ 1 / 2 ∧ t ≤ zmin / 2 ∧ t / (1 - t) < δ := by
  set M := min (zmin / 2) (δ / 3) with hM
  have hM_pos : 0 < M := by
    rw [hM, lt_min_iff]
    constructor <;> linarith
  set t := M / 2 with ht
  have ht_pos : 0 < t := by rw [ht]; linarith
  have ht_le_M : t ≤ M := by rw [ht]; linarith
  have hM_le_z : M ≤ zmin / 2 := min_le_left _ _
  have hM_le_d : M ≤ δ / 3 := min_le_right _ _
  have ht_le_z : t ≤ zmin / 2 := le_trans ht_le_M hM_le_z
  have ht_le_d3 : t ≤ δ / 3 := le_trans ht_le_M hM_le_d
  have ht_le_half : t ≤ 1 / 2 := by linarith
  have ht_lt_one : t < 1 := by linarith
  have h1t_pos : 0 < (1 : ℝ) - t := by linarith
  have hu_le_2t : t / (1 - t) ≤ 2 * t := by
    rw [div_le_iff₀ h1t_pos]
    have h : (1 : ℝ) ≤ 2 * (1 - t) := by linarith
    calc t = t * 1 := by ring
      _ ≤ t * (2 * (1 - t)) := by
        apply mul_le_mul_of_nonneg_left h (le_of_lt ht_pos)
      _ = 2 * t * (1 - t) := by ring
  have h2t_lt : 2 * t < δ := by linarith
  have hu_lt : t / (1 - t) < δ := lt_of_le_of_lt hu_le_2t h2t_lt
  exact ⟨t, ht_pos, ht_lt_one, ht_le_half, ht_le_z, hu_lt⟩

private theorem w2_nonneg {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hz0 : ∀ i, 0 ≤ z i)
    (zmin : ℝ) (hzmin_le : ∀ i, zmin ≤ z i)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (ht_half : t ≤ 1 / 2)
    (ht_zmin : t ≤ zmin / 2) :
    let s := -t / (1 - t)
    let w2 := z + s • (w - z)
    ∀ i, 0 ≤ w2 i := by
  simp only
  have h1t_pos : 0 < (1 : ℝ) - t := by linarith
  set u := t / (1 - t) with hu
  have hu_nonneg : 0 ≤ u := le_of_lt (div_pos ht h1t_pos)
  have hu_le : u ≤ zmin := by
    have h2t : (2 : ℝ) * t ≤ zmin := by linarith
    have hu_le_2t : u ≤ 2 * t := by
      rw [hu, div_le_iff₀ h1t_pos]
      have h : (1 : ℝ) ≤ 2 * (1 - t) := by linarith
      calc t = t * 1 := by ring
        _ ≤ t * (2 * (1 - t)) := by
          apply mul_le_mul_of_nonneg_left h (le_of_lt ht)
        _ = 2 * t * (1 - t) := by ring
    linarith
  intro i
  have hwi1 := coord_le_one w hw0 hw1 i
  have hzi0 := hz0 i
  have hzi_min := hzmin_le i
  have hdiff_le : w i - z i ≤ 1 := by linarith
  have hmul_le : u * (w i - z i) ≤ u := by
    calc u * (w i - z i) ≤ u * 1 := by
          apply mul_le_mul_of_nonneg_left hdiff_le hu_nonneg
      _ = u := by ring
  have hcoord : (z + (-t / (1 - t)) • (w - z)) i = z i - u * (w i - z i) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hu]
    ring
  rw [hcoord]
  linarith

private theorem balance_eq {ι : Type*}
    (t : ℝ) (w z : ι → ℝ) (ht1 : t < 1) :
    let s := -t / (1 - t)
    let w2 := z + s • (w - z)
    t • w + (1 - t) • w2 = z := by
  simp only
  have h1t : (1 : ℝ) - t ≠ 0 := by linarith
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

private theorem energy_alg (t gw gz gw2 Ld : ℝ) (ht1 : t < 1) :
    let s := -t / (1 - t)
    let D := gw - gz - Ld
    let err := gw2 - gz - s * Ld
    let E := t * gw + (1 - t) * gw2
    E - gz = t * D + (1 - t) * err := by
  simp only
  have h1t : (1 : ℝ) - t ≠ 0 := by linarith
  field_simp
  ring

private theorem bound_calc (t ε err : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (s : ℝ) (hs : s = -t / (1 - t))
    (herr : |err| ≤ ε * |s|) :
    (1 - t) * err ≤ ε * t := by
  have h1t_pos : 0 < (1 : ℝ) - t := by linarith
  have ht1t_pos : 0 < t / (1 - t) := div_pos ht h1t_pos
  have hs_abs : |s| = t / (1 - t) := by
    rw [hs, neg_div, abs_of_neg (neg_lt_zero.mpr ht1t_pos), neg_neg]
  have herr_le : err ≤ ε * |s| := le_trans (le_abs_self err) herr
  have h1 : (1 - t) * err ≤ (1 - t) * (ε * |s|) := by
    apply mul_le_mul_of_nonneg_left herr_le (le_of_lt h1t_pos)
  rw [hs_abs] at h1
  have h2 : (1 - t) * (ε * (t / (1 - t))) = ε * t := by
    have h1t_ne : (1 : ℝ) - t ≠ 0 := ne_of_gt h1t_pos
    field_simp
  linarith

private theorem reverse_direction {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : (ι → ℝ) → ℝ) (n : ι → ℝ) (hn : ∀ i, 0 < n i)
    (L : (ι → ℝ) →L[ℝ] ℝ)
    (hdiff : HasFDerivWithinAt g L {w : ι → ℝ | ∑ i, w i = 1} (moleFraction n))
    (hsplit : ∀ (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → ι → ℝ),
      (∀ j, 0 ≤ lam j) →
      (∀ j, w j ∈ {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}) →
      (∑ j, lam j = 1) → (∑ j, lam j • w j = moleFraction n) →
      g (moleFraction n) ≤ ∑ j, lam j * g (w j)) :
    IsSupportingGradient g {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
      (moleFraction n) L := by
  by_contra hcon
  unfold IsSupportingGradient at hcon
  push Not at hcon
  obtain ⟨w, hwS, hneg⟩ := hcon
  obtain ⟨hw0, hw1⟩ := hwS
  have hz_pos : ∀ i, 0 < moleFraction n i := fun i => moleFraction_pos n hn i
  have hz_sum : ∑ i, moleFraction n i = 1 := moleFraction_sum_eq_one n hn
  have hz0 : ∀ i, 0 ≤ moleFraction n i := fun i => le_of_lt (hz_pos i)
  have hD_neg : g w - g (moleFraction n) - L (w - moleFraction n) < 0 := by
    have hlt : g w < g (moleFraction n) + L (w - moleFraction n) := hneg
    linarith
  set D := g w - g (moleFraction n) - L (w - moleFraction n) with hD_def
  have hD_lt : D < 0 := hD_neg
  set ε := -D / 2 with hε_def
  have hε_pos : 0 < ε := by linarith
  set d := w - moleFraction n with hd_def
  have hmem : ∀ t : ℝ, (moleFraction n + t • d) ∈ {w : ι → ℝ | ∑ i, w i = 1} := by
    intro t
    change ∑ i, (moleFraction n + t • d) i = 1
    have h := curve_mem_affine w (moleFraction n) hw1 hz_sum t
    have heq : (moleFraction n + t • d) = (moleFraction n + t • (w - moleFraction n)) := by
      rw [hd_def]
    rw [heq]
    exact h
  have hderiv : HasDerivAt (g ∘ (fun t : ℝ => moleFraction n + t • d)) (L d) 0 :=
    comp_hasDeriv g (moleFraction n) d L hdiff hmem
  have hev : ∀ᶠ t in nhds (0 : ℝ),
      |(g ∘ (fun s : ℝ => moleFraction n + s • d)) t -
        (g ∘ (fun s : ℝ => moleFraction n + s • d)) 0 - t * L d| ≤ ε * |t| :=
    littleo_abs (g ∘ (fun t : ℝ => moleFraction n + t • d)) (L d) hderiv hε_pos
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  obtain ⟨zmin, hzmin_pos, hzmin_le⟩ := zmin_exists (moleFraction n) hz_pos
  obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
  have hzmin1 : zmin ≤ 1 := by
    have h1 := hzmin_le i0
    have h2 := coord_le_one (moleFraction n) hz0 hz_sum i0
    linarith
  obtain ⟨t, ht_pos, ht1, ht_half, ht_zmin, ht_div_lt⟩ := t_exists zmin δ hzmin_pos hzmin1 hδ_pos
  set s := -t / (1 - t) with hs_def
  have h1t_pos : 0 < (1 : ℝ) - t := by linarith
  have ht1t_pos : 0 < t / (1 - t) := div_pos ht_pos h1t_pos
  have hs_abs_eq : |s| = t / (1 - t) := by
    rw [hs_def, neg_div, abs_of_neg (neg_lt_zero.mpr ht1t_pos), neg_neg]
  have hs_lt : |s| < δ := by rw [hs_abs_eq]; exact ht_div_lt
  have hs_mem : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hs_lt
  have hbound := hδ_ball s hs_mem
  have hc0 : (fun t : ℝ => moleFraction n + t • d) 0 = moleFraction n := by simp
  have hcomp0 : (g ∘ (fun t : ℝ => moleFraction n + t • d)) 0 = g (moleFraction n) := by
    simp only [Function.comp, hc0]
  set w2 := moleFraction n + s • d with hw2_def
  have hcomps : (g ∘ (fun t : ℝ => moleFraction n + t • d)) s = g w2 := rfl
  have herr : |g w2 - g (moleFraction n) - s * L d| ≤ ε * |s| := by
    have h := hbound
    rw [hcomps, hcomp0] at h
    exact h
  have hw2_0 : ∀ i, 0 ≤ w2 i := by
    have h : ∀ i, 0 ≤ (moleFraction n + (-t / (1 - t)) • (w - moleFraction n)) i :=
      w2_nonneg w (moleFraction n) hw0 hw1 hz0 zmin hzmin_le t ht_pos ht1 ht_half ht_zmin
    have heq : w2 = (moleFraction n + (-t / (1 - t)) • (w - moleFraction n)) := by
      rw [hw2_def, hs_def, hd_def]
    rw [heq]
    exact h
  have hw2_sum : ∑ i, w2 i = 1 := by
    have h : ∑ i, (moleFraction n + s • (w - moleFraction n)) i = 1 :=
      curve_mem_affine w (moleFraction n) hw1 hz_sum s
    have heq : w2 = (moleFraction n + s • (w - moleFraction n)) := by
      rw [hw2_def, hd_def]
    rw [heq]
    exact h
  have hw2S : w2 ∈ {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := ⟨hw2_0, hw2_sum⟩
  have hlam : ∀ j : Fin 2, 0 ≤ (![t, 1 - t] : Fin 2 → ℝ) j := by
    rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> linarith
  have hw' : ∀ j : Fin 2, (![w, w2] : Fin 2 → ι → ℝ) j ∈
      {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨hw0, hw1⟩, hw2S⟩
  have hsum : ∑ j : Fin 2, (![t, 1 - t] : Fin 2 → ℝ) j = 1 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hbal : ∑ j : Fin 2, (![t, 1 - t] : Fin 2 → ℝ) j • (![w, w2] : Fin 2 → ι → ℝ) j =
      moleFraction n := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h := balance_eq t w (moleFraction n) ht1
    have heq : w2 = (moleFraction n + (-t / (1 - t)) • (w - moleFraction n)) := by
      rw [hw2_def, hs_def, hd_def]
    rw [heq]
    exact h
  have hsplit2 := hsplit 2 (![t, 1 - t] : Fin 2 → ℝ) (![w, w2] : Fin 2 → ι → ℝ) hlam hw' hsum hbal
  have hsum_eq : ∑ j : Fin 2, (![t, 1 - t] : Fin 2 → ℝ) j * g ((![w, w2] : Fin 2 → ι → ℝ) j) =
      t * g w + (1 - t) * g w2 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hsum_eq] at hsplit2
  have henergy : (t * g w + (1 - t) * g w2) - g (moleFraction n) =
      t * D + (1 - t) * (g w2 - g (moleFraction n) - s * L d) := by
    rw [hD_def, hs_def, hd_def]
    have h1t : (1 : ℝ) - t ≠ 0 := by linarith
    field_simp
    ring
  have hbound_le : (1 - t) * (g w2 - g (moleFraction n) - s * L d) ≤ ε * t :=
    bound_calc t ε (g w2 - g (moleFraction n) - s * L d) ht_pos ht1 s hs_def herr
  have hDE : D + ε = D / 2 := by linarith
  have hD2_neg : D / 2 < 0 := by linarith
  have htD_neg : t * (D / 2) < 0 := mul_neg_of_pos_of_neg ht_pos hD2_neg
  have hEq : t * D + ε * t = t * (D / 2) := by
    rw [hε_def]
    ring
  have hle : (t * g w + (1 - t) * g w2) - g (moleFraction n) ≤ t * (D / 2) := by
    calc (t * g w + (1 - t) * g w2) - g (moleFraction n)
        = t * D + (1 - t) * (g w2 - g (moleFraction n) - s * L d) := henergy
      _ ≤ t * D + ε * t := add_le_add_right hbound_le (t * D)
      _ = t * (D / 2) := hEq
  have hlt : t * g w + (1 - t) * g w2 < g (moleFraction n) := by
    have h1 : (t * g w + (1 - t) * g w2) - g (moleFraction n) < 0 := lt_of_le_of_lt hle htD_neg
    linarith
  linarith

/-- At fixed temperature and pressure, let `g` be the finite, real-valued molar Gibbs energy
of one phase model, neglecting interfacial energy. The closed composition simplex `S` includes
boundary compositions. Strictly positive component amounts `n` give a relative-interior feed
`z = moleFraction n`.

The hypothesis `hdiff` requires differentiability only within the affine hull `∑ i, w i = 1`.
The ambient functional `L` represents its derivative on zero-sum directions; its values on
other directions are immaterial.

The tangent-plane distance is `D_z(w) = g w - g z - L (w - z)`. Nonnegativity at every `w ∈ S`,
expressed by `IsSupportingGradient`, is equivalent to every finite material-balanced split
having energy at least `g z`. Fractions may be zero. No convexity of `g` is assumed; equality
permits coexistence. All phases use the same model `g`.

Sources: M. L. Michelsen, *The isothermal flash problem. Part I. Stability*,
Fluid Phase Equilibria 9 (1982), 1–19; J. Gernert, A. Jäger and R. Span,
*Calculation of phase equilibria for multi-component mixtures using highly accurate Helmholtz
energy equations of state*, Fluid Phase Equilibria 375 (2014), 209–218, §3.1.3. -/
public theorem tangent_plane_stability {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : (ι → ℝ) → ℝ) (n : ι → ℝ) (hn : ∀ i, 0 < n i)
    (L : (ι → ℝ) →L[ℝ] ℝ)
    (hdiff : HasFDerivWithinAt g L {w : ι → ℝ | ∑ i, w i = 1} (moleFraction n)) :
    let z := moleFraction n
    let S : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
    IsSupportingGradient g S z L ↔
      ∀ (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → ι → ℝ),
        (∀ j, 0 ≤ lam j) → (∀ j, w j ∈ S) →
        (∑ j, lam j = 1) → (∑ j, lam j • w j = z) →
        g z ≤ ∑ j, lam j * g (w j) := by
  simp only
  constructor
  · intro hsupp m lam w hlam hw hsum hbal
    exact fwd_direction g (moleFraction n)
      {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} L hsupp m lam w hlam hw hsum hbal
  · intro hsplit
    exact reverse_direction g n hn L hdiff hsplit

end PhyslibExt.Chemistry
