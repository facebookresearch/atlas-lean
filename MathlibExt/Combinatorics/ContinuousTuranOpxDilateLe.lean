/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import MathlibExt.Combinatorics.ContinuousTuranAvoidance
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Continuous Turán number of a dilated finite pattern

For a finite planar pattern `P`, positive reals `c` and `n`, a real `d`, and `q > 1`, where any
two consecutive distinct `x`-coordinates of `P` differ by at least `c` and at most `d`, and
likewise for `y`-coordinates, `opx_dilate_le` bounds `opx n (q • P)` by
`(⌈q * d / c⌉ + 1)^2` times `opx m P`, where
`m = ⌈⌈n / c⌉ / (⌈q * d / c⌉ + 1)⌉ * c`. The proof scales an open avoiding competitor down by
`⌈q * d / c⌉ + 1`, shows the scaled set still avoids `P`, and applies monotonicity of `opx` in
the side length.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 2.12.
  <https://math.colgate.edu/~integers/y1/y1.pdf>
-/

namespace MetaMathlibExt

open scoped Classical in
private theorem exists_consecutive_pair {F : Finset ℝ} (h2 : ∃ a ∈ F, ∃ b ∈ F, a ≠ b) :
    ∃ a ∈ F, ∃ b ∈ F, a < b ∧ ∀ c ∈ F, ¬ (a < c ∧ c < b) := by
  classical
  obtain ⟨a0, ha0, b0, hb0, hne⟩ := h2
  let S := (F ×ˢ F).filter (fun p : ℝ × ℝ => p.1 < p.2)
  have hSne : S.Nonempty := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(a0, b0), by simp [S, ha0, hb0, hlt]⟩
    · exact ⟨(b0, a0), by simp [S, ha0, hb0, hgt]⟩
  let G := S.image (fun p : ℝ × ℝ => p.2 - p.1)
  have hGne : G.Nonempty := hSne.image _
  let m := G.min' hGne
  have hm_mem : m ∈ G := Finset.min'_mem _ _
  obtain ⟨ab, habS, habm⟩ := Finset.mem_image.mp hm_mem
  obtain ⟨habFS, hablt⟩ := Finset.mem_filter.mp habS
  obtain ⟨haF, hbF⟩ := Finset.mem_product.mp habFS
  refine ⟨ab.1, haF, ab.2, hbF, hablt, ?_⟩
  intro c hcF hcon
  obtain ⟨hac, hcb⟩ := hcon
  have hacS : (ab.1, c) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haF, hcF⟩, hac⟩
  have hcG : c - ab.1 ∈ G := Finset.mem_image.mpr ⟨(ab.1, c), hacS, rfl⟩
  have hle : m ≤ c - ab.1 := Finset.min'_le _ _ hcG
  have hlt : c - ab.1 < m := by
    have : c - ab.1 < ab.2 - ab.1 := by linarith
    simpa [m, habm] using this
  exact (lt_irrefl _ (hlt.trans_le hle)).elim

open scoped Classical in
private theorem le_of_not_subsingleton {P : Set (ℝ × ℝ)} (hP : P.Finite) {c d : ℝ}
    (hx : ∀ p ∈ P, ∀ p' ∈ P, p.1 < p'.1 → (∀ r ∈ P, ¬ (p.1 < r.1 ∧ r.1 < p'.1)) →
      c ≤ p'.1 - p.1 ∧ p'.1 - p.1 ≤ d)
    (hy : ∀ p ∈ P, ∀ p' ∈ P, p.2 < p'.2 → (∀ r ∈ P, ¬ (p.2 < r.2 ∧ r.2 < p'.2)) →
      c ≤ p'.2 - p.2 ∧ p'.2 - p.2 ≤ d)
    (hns : ¬ P.Subsingleton) : c ≤ d := by
  classical
  obtain ⟨a, haP, b, hbP, hab⟩ := Set.not_subsingleton_iff.mp hns
  have hcoord : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra hcon
    push Not at hcon
    exact hab (Prod.ext hcon.1 hcon.2)
  rcases hcoord with h1ne | h2ne
  · let F := hP.toFinset.image Prod.fst
    have haF : a.1 ∈ F := Finset.mem_image.mpr ⟨a, hP.mem_toFinset.mpr haP, rfl⟩
    have hbF : b.1 ∈ F := Finset.mem_image.mpr ⟨b, hP.mem_toFinset.mpr hbP, rfl⟩
    obtain ⟨x, hxF, y, hyF, hxy, hconsec⟩ := exists_consecutive_pair ⟨a.1, haF, b.1, hbF, h1ne⟩
    obtain ⟨p, hpF, hpx⟩ := Finset.mem_image.mp hxF
    obtain ⟨p', hp'F, hpx'⟩ := Finset.mem_image.mp hyF
    have hpP : p ∈ P := hP.mem_toFinset.mp hpF
    have hp'P : p' ∈ P := hP.mem_toFinset.mp hp'F
    have hlt : p.1 < p'.1 := by simpa [hpx, hpx'] using hxy
    have hnone : ∀ r ∈ P, ¬ (p.1 < r.1 ∧ r.1 < p'.1) := by
      intro r hrP hbet
      have hrF : r.1 ∈ F := Finset.mem_image.mpr ⟨r, hP.mem_toFinset.mpr hrP, rfl⟩
      exact hconsec _ hrF (by simpa [hpx, hpx'] using hbet)
    obtain ⟨hle, hle'⟩ := hx p hpP p' hp'P hlt hnone
    exact hle.trans hle'
  · let F := hP.toFinset.image Prod.snd
    have haF : a.2 ∈ F := Finset.mem_image.mpr ⟨a, hP.mem_toFinset.mpr haP, rfl⟩
    have hbF : b.2 ∈ F := Finset.mem_image.mpr ⟨b, hP.mem_toFinset.mpr hbP, rfl⟩
    obtain ⟨x, hxF, y, hyF, hxy, hconsec⟩ := exists_consecutive_pair ⟨a.2, haF, b.2, hbF, h2ne⟩
    obtain ⟨p, hpF, hpx⟩ := Finset.mem_image.mp hxF
    obtain ⟨p', hp'F, hpx'⟩ := Finset.mem_image.mp hyF
    have hpP : p ∈ P := hP.mem_toFinset.mp hpF
    have hp'P : p' ∈ P := hP.mem_toFinset.mp hp'F
    have hlt : p.2 < p'.2 := by simpa [hpx, hpx'] using hxy
    have hnone : ∀ r ∈ P, ¬ (p.2 < r.2 ∧ r.2 < p'.2) := by
      intro r hrP hbet
      have hrF : r.2 ∈ F := Finset.mem_image.mpr ⟨r, hP.mem_toFinset.mpr hrP, rfl⟩
      exact hconsec _ hrF (by simpa [hpx, hpx'] using hbet)
    obtain ⟨hle, hle'⟩ := hy p hpP p' hp'P hlt hnone
    exact hle.trans hle'

private theorem opx_of_subsingleton {n : ℝ} {Q : Set (ℝ × ℝ)} (hQ : Q.Subsingleton) :
    opx n Q = 0 := by
  rcases hQ.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · exact opx_empty n
  · exact (osat_singleton_and_opx_singleton n x).2

private theorem lt_k_of_le {c d q : ℝ} (hc : 0 < c) (hq : 1 < q) (hcd : c ≤ d) :
    q < (⌈q * d / c⌉ : ℝ) + 1 := by
  have hqd : q ≤ q * d / c := by
    have h1 : (1 : ℝ) ≤ d / c := by
      rw [le_div_iff₀ hc]
      simpa using hcd
    have hq0 : (0 : ℝ) ≤ q := by linarith
    calc q = q * 1 := by ring
      _ ≤ q * (d / c) := by gcongr
      _ = q * d / c := by ring
  have hceil : q * d / c ≤ (⌈q * d / c⌉ : ℝ) := Int.le_ceil _
  linarith

private theorem k_pos_of_le {c d q : ℝ} (hc : 0 < c) (hq : 1 < q) (hcd : c ≤ d) :
    0 < (⌈q * d / c⌉ : ℝ) + 1 := by
  have h := lt_k_of_le hc hq hcd
  linarith

private theorem div_k_le_m {c d q n : ℝ} (hc : 0 < c)
    (hk : 0 < (⌈q * d / c⌉ : ℝ) + 1) :
    n / ((⌈q * d / c⌉ : ℝ) + 1) ≤ (⌈(⌈n / c⌉ : ℝ) / ((⌈q * d / c⌉ : ℝ) + 1)⌉ : ℝ) * c := by
  set k : ℝ := (⌈q * d / c⌉ : ℝ) + 1 with hkdef
  have hNc : n / c ≤ (⌈n / c⌉ : ℝ) := Int.le_ceil _
  have hM : (⌈n / c⌉ : ℝ) / k ≤ (⌈(⌈n / c⌉ : ℝ) / k⌉ : ℝ) := Int.le_ceil _
  have h1 : n / k ≤ (⌈n / c⌉ : ℝ) / k * c := by
    have hk0 : k ≠ 0 := ne_of_gt hk
    have hc0 : c ≠ 0 := ne_of_gt hc
    have heq : n / k / c = n / c / k := by
      rw [div_div, div_div, mul_comm k c]
    have h2 : n / k / c ≤ (⌈n / c⌉ : ℝ) / k := by
      rw [heq]
      gcongr
    calc n / k = n / k / c * c := by field_simp
      _ ≤ (⌈n / c⌉ : ℝ) / k * c := by gcongr
  calc n / k ≤ (⌈n / c⌉ : ℝ) / k * c := h1
    _ ≤ (⌈(⌈n / c⌉ : ℝ) / k⌉ : ℝ) * c := by gcongr

open scoped Pointwise in
private theorem image_subset_div {S : Set (ℝ × ℝ)} {n k : ℝ} (hk : 0 < k)
    (hS : S ⊆ Set.Icc 0 n ×ˢ Set.Icc 0 n) :
    k⁻¹ • S ⊆ Set.Icc 0 (n / k) ×ˢ Set.Icc 0 (n / k) := by
  rw [← Set.image_smul]
  intro p' hp'
  obtain ⟨p, hpS, rfl⟩ := hp'
  have hmem := hS hpS
  rw [Set.mem_prod] at hmem ⊢
  obtain ⟨⟨hx0, hxn⟩, ⟨hy0, hyn⟩⟩ := by simpa [Set.mem_Icc] using hmem
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e1 : k⁻¹ * p.1 = p.1 / k := (div_eq_inv_mul _ _).symm
  have e2 : k⁻¹ * p.2 = p.2 / k := (div_eq_inv_mul _ _).symm
  rw [Set.mem_Icc, Set.mem_Icc, e1, e2]
  exact ⟨⟨div_nonneg hx0 hk.le, div_le_div_of_nonneg_right hxn hk.le⟩,
    ⟨div_nonneg hy0 hk.le, div_le_div_of_nonneg_right hyn hk.le⟩⟩

open scoped Pointwise in
private theorem not_contains_of_not_contains_smul {S P : Set (ℝ × ℝ)} {q k : ℝ}
    (hq0 : 0 < q) (hk0 : 0 < k) (hqk : q ≤ k)
    (hfree : ¬ PointSetContainsPattern S ((fun p : ℝ × ℝ => q • p) '' P)) :
    ¬ PointSetContainsPattern (k⁻¹ • S) P := by
  rintro ⟨fX, fY, hfX, hfY, hmem⟩
  apply hfree
  have hq0' : q ≠ 0 := ne_of_gt hq0
  have hk0' : k ≠ 0 := ne_of_gt hk0
  refine ⟨fun t => k * fX (t / q), fun t => k * fY (t / q), ?_, ?_, ?_⟩
  · intro p' hp' q' hq' hlt
    obtain ⟨p, hpP, rfl⟩ := hp'
    obtain ⟨q0, hq0P, rfl⟩ := hq'
    simp only [Prod.smul_fst, smul_eq_mul] at hlt ⊢
    have hlt0 : q0.1 < p.1 := lt_of_mul_lt_mul_left hlt hq0.le
    have hexp : p.1 - q0.1 ≤ fX p.1 - fX q0.1 := hfX p hpP q0 hq0P hlt0
    have hpos : 0 < p.1 - q0.1 := sub_pos.mpr hlt0
    have heps : 0 ≤ fX p.1 - fX q0.1 := le_trans hpos.le hexp
    have hdiv1 : q * p.1 / q = p.1 := by field_simp
    have hdiv2 : q * q0.1 / q = q0.1 := by field_simp
    change q * p.1 - q * q0.1 ≤ k * fX (q * p.1 / q) - k * fX (q * q0.1 / q)
    rw [hdiv1, hdiv2]
    have h1 : q * (p.1 - q0.1) ≤ q * (fX p.1 - fX q0.1) :=
      mul_le_mul_of_nonneg_left hexp hq0.le
    have h2 : q * (fX p.1 - fX q0.1) ≤ k * (fX p.1 - fX q0.1) :=
      mul_le_mul_of_nonneg_right hqk heps
    have h3 : q * p.1 - q * q0.1 ≤ k * fX p.1 - k * fX q0.1 := by linarith
    simpa [sub_eq_add_neg, mul_sub] using h3
  · intro p' hp' q' hq' hlt
    obtain ⟨p, hpP, rfl⟩ := hp'
    obtain ⟨q0, hq0P, rfl⟩ := hq'
    simp only [Prod.smul_snd, smul_eq_mul] at hlt ⊢
    have hlt0 : q0.2 < p.2 := lt_of_mul_lt_mul_left hlt hq0.le
    have hexp : p.2 - q0.2 ≤ fY p.2 - fY q0.2 := hfY p hpP q0 hq0P hlt0
    have hpos : 0 < p.2 - q0.2 := sub_pos.mpr hlt0
    have heps : 0 ≤ fY p.2 - fY q0.2 := le_trans hpos.le hexp
    have hdiv1 : q * p.2 / q = p.2 := by field_simp
    have hdiv2 : q * q0.2 / q = q0.2 := by field_simp
    change q * p.2 - q * q0.2 ≤ k * fY (q * p.2 / q) - k * fY (q * q0.2 / q)
    rw [hdiv1, hdiv2]
    have h1 : q * (p.2 - q0.2) ≤ q * (fY p.2 - fY q0.2) :=
      mul_le_mul_of_nonneg_left hexp hq0.le
    have h2 : q * (fY p.2 - fY q0.2) ≤ k * (fY p.2 - fY q0.2) :=
      mul_le_mul_of_nonneg_right hqk heps
    have h3 : q * p.2 - q * q0.2 ≤ k * fY p.2 - k * fY q0.2 := by linarith
    simpa [sub_eq_add_neg, mul_sub] using h3
  · intro p' hp'
    obtain ⟨p, hpP, rfl⟩ := hp'
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hdiv1 : q * p.1 / q = p.1 := by field_simp
    have hdiv2 : q * p.2 / q = p.2 := by field_simp
    change (k * fX (q * p.1 / q), k * fY (q * p.2 / q)) ∈ S
    rw [hdiv1, hdiv2]
    have hmem0 := hmem p hpP
    rw [← Set.image_smul, Set.mem_image] at hmem0
    obtain ⟨s, hsS, hsEq⟩ := hmem0
    have h1 : k⁻¹ * s.1 = fX p.1 := by
      have h := congrArg Prod.fst hsEq
      simpa [Prod.smul_fst, smul_eq_mul] using h
    have h2 : k⁻¹ * s.2 = fY p.2 := by
      have h := congrArg Prod.snd hsEq
      simpa [Prod.smul_snd, smul_eq_mul] using h
    have hs1 : s.1 = k * fX p.1 := by
      have h := congrArg (fun x => k * x) h1
      rwa [← mul_assoc, mul_inv_cancel₀ hk0', one_mul] at h
    have hs2 : s.2 = k * fY p.2 := by
      have h := congrArg (fun x => k * x) h2
      rwa [← mul_assoc, mul_inv_cancel₀ hk0', one_mul] at h
    have : (k * fX p.1, k * fY p.2) = s := by
      ext
      · simpa using hs1.symm
      · simpa using hs2.symm
    rw [this]
    exact hsS

@[expose] public section

open scoped Pointwise in
/-- **Continuous Turán number of a dilated finite pattern.** Let $P \subseteq \mathbb{R}^2$ be
finite, and let $c > 0$ and $d$ be real numbers such that any two consecutive distinct
$x$-coordinates of points of $P$ differ by at least $c$ and at most $d$, and likewise for
$y$-coordinates. Let $q > 1$ and $qP = \{qp : p \in P\}$. Then for every real $n > 0$,
$\mathrm{opx}(n, qP) \le (\lceil qd/c \rceil + 1)^2 \, \mathrm{opx}(m, P)$, where
$m = \lceil \lceil n/c \rceil / (\lceil qd/c \rceil + 1) \rceil \, c$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 2.12
(`integers-2024-A1-lem-2-12`). -/
public theorem opx_dilate_le {P : Set (ℝ × ℝ)} (hP : P.Finite) {c d q n : ℝ} (hc : 0 < c) (hq
: 1 < q)
    (hn : 0 < n)
    (hx : ∀ p ∈ P, ∀ p' ∈ P, p.1 < p'.1 → (∀ r ∈ P, ¬ (p.1 < r.1 ∧ r.1 < p'.1)) →
      c ≤ p'.1 - p.1 ∧ p'.1 - p.1 ≤ d)
    (hy : ∀ p ∈ P, ∀ p' ∈ P, p.2 < p'.2 → (∀ r ∈ P, ¬ (p.2 < r.2 ∧ r.2 < p'.2)) →
      c ≤ p'.2 - p.2 ∧ p'.2 - p.2 ≤ d) :
    opx n ((fun p : ℝ × ℝ => q • p) '' P) ≤
      ((⌈q * d / c⌉ : ℝ) + 1) ^ 2 *
        opx ((⌈(⌈n / c⌉ : ℝ) / ((⌈q * d / c⌉ : ℝ) + 1)⌉ : ℝ) * c) P := by
  have _ : 0 < n := hn
  by_cases hsub : P.Subsingleton
  · have hLHS : opx n ((fun p : ℝ × ℝ => q • p) '' P) = 0 :=
      opx_of_subsingleton (hsub.image _)
    have hRHS : 0 ≤ ((⌈q * d / c⌉ : ℝ) + 1) ^ 2 *
        opx ((⌈(⌈n / c⌉ : ℝ) / ((⌈q * d / c⌉ : ℝ) + 1)⌉ : ℝ) * c) P :=
      mul_nonneg (sq_nonneg _) (opx_nonneg _ _)
    rw [hLHS]
    exact hRHS
  · have hcd : c ≤ d := le_of_not_subsingleton hP hx hy hsub
    have hqk : q < (⌈q * d / c⌉ : ℝ) + 1 := lt_k_of_le hc hq hcd
    have hk0 : 0 < (⌈q * d / c⌉ : ℝ) + 1 := k_pos_of_le hc hq hcd
    have hq0 : 0 < q := by linarith
    have hle : n / ((⌈q * d / c⌉ : ℝ) + 1) ≤
        (⌈(⌈n / c⌉ : ℝ) / ((⌈q * d / c⌉ : ℝ) + 1)⌉ : ℝ) * c :=
      div_k_le_m hc hk0
    have hk2 : 0 ≤ ((⌈q * d / c⌉ : ℝ) + 1) ^ 2 := sq_nonneg _
    have ha : 0 ≤ ((⌈q * d / c⌉ : ℝ) + 1) ^ 2 *
        opx ((⌈(⌈n / c⌉ : ℝ) / ((⌈q * d / c⌉ : ℝ) + 1)⌉ : ℝ) * c) P :=
      mul_nonneg hk2 (opx_nonneg _ _)
    refine (opx_le_iff ha).2 ?_
    intro S hSopen hSsub hSfree
    set k : ℝ := (⌈q * d / c⌉ : ℝ) + 1 with hkdef
    have hk0k : 0 < k := hk0
    have hqk' : q ≤ k := hqk.le
    have hkinv : k⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hk0k)
    have hTopen : IsOpen (k⁻¹ • S) := by
      rw [← Set.image_smul]
      exact (Homeomorph.smulOfNeZero k⁻¹ hkinv).isOpen_image.mpr hSopen
    have hTsub : k⁻¹ • S ⊆ Set.Icc 0 (n / k) ×ˢ Set.Icc 0 (n / k) :=
      image_subset_div hk0k hSsub
    have hTfree : ¬ PointSetContainsPattern (k⁻¹ • S) P :=
      not_contains_of_not_contains_smul hq0 hk0k hqk' hSfree
    have hvol : MeasureTheory.volume (k⁻¹ • S)
        = ENNReal.ofReal (1 / k ^ 2) * MeasureTheory.volume S := by
      have hvol_eq : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
          = (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
            (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
        MeasureTheory.Measure.volume_eq_prod _ _
      have : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).IsAddHaarMeasure := by
        rw [hvol_eq]
        infer_instance
      have h := MeasureTheory.Measure.addHaar_smul
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) k⁻¹ S
      have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by
        rw [Module.finrank_prod, Module.finrank_self]
      rw [hfin] at h
      have hkpos : 0 < k⁻¹ := inv_pos.mpr hk0k
      have hpowpos : 0 < k⁻¹ ^ 2 := pow_pos hkpos 2
      have habs : |k⁻¹ ^ 2| = 1 / k ^ 2 := by
        rw [abs_of_pos hpowpos, inv_pow, inv_eq_one_div]
      rw [habs] at h
      exact h
    have hk20 : 0 < k ^ 2 := by positivity
    have h1k2 : 0 ≤ (1 : ℝ) / k ^ 2 := by positivity
    have hreal : MeasureTheory.volume.real (k⁻¹ • S)
        = (1 / k ^ 2) * MeasureTheory.volume.real S := by
      have h1 : MeasureTheory.volume.real (k⁻¹ • S)
          = (MeasureTheory.volume (k⁻¹ • S)).toReal := rfl
      have h2 : MeasureTheory.volume.real S
          = (MeasureTheory.volume S).toReal := rfl
      rw [h1, h2, hvol, ENNReal.toReal_ofReal_mul _ _ h1k2]
    have hTle : MeasureTheory.volume.real (k⁻¹ • S) ≤ opx (n / k) P :=
      volume_real_le_opx_of_avoids hTopen hTsub hTfree
    have hmono : opx (n / k) P ≤
        opx ((⌈(⌈n / c⌉ : ℝ) / k⌉ : ℝ) * c) P :=
      opx_mono_left P hle
    have hS_eq : MeasureTheory.volume.real S
        = k ^ 2 * MeasureTheory.volume.real (k⁻¹ • S) := by
      have hk20' : k ^ 2 ≠ 0 := ne_of_gt hk20
      field_simp at hreal ⊢
      linarith
    calc MeasureTheory.volume.real S
        = k ^ 2 * MeasureTheory.volume.real (k⁻¹ • S) := hS_eq
      _ ≤ k ^ 2 * opx (n / k) P :=
          mul_le_mul_of_nonneg_left hTle hk2
      _ ≤ k ^ 2 * opx ((⌈(⌈n / c⌉ : ℝ) / k⌉ : ℝ) * c) P :=
          mul_le_mul_of_nonneg_left hmono hk2


end

end MetaMathlibExt
