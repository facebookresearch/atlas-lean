/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

/-!
# Nonconvexity before saturation

The theorem
Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.spectrum_nonconvex_before_saturation
states that, for `2 ≤ n` and `2 ≤ k < κ`, the spectrum image is nonconvex, where `κ`
is the least positive saturating epoch count.

## Main results

Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.spectrum_nonconvex_before_saturation

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, Theorem 8.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

private lemma two_epoch_form {n : ℕ} {c : Fin (n - 1) → ℝ} (hc : c ∈ coalSet n 2) :
    ∃ x u v : ℝ, x ∈ Set.Ioo 0 1 ∧ 0 < u ∧ 0 < v ∧
      ∀ i, ((i.val + 2).choose 2 : ℝ) * c i = u + (v - u) * x ^ (i.val + 2).choose 2 := by
  obtain ⟨x, y, hx, hl, hy, he⟩ := (mem_coalSet_iff_epochSum (by decide) c).mp hc
  have hl' : x 1 = 0 := hl
  refine ⟨x 0, y 0, y 1, hx 0 (by decide), hy 0 (by decide), hy 1 (by decide), ?_⟩
  intro i
  let a := (i.val + 2).choose 2
  have ha : a ≠ 0 := (Nat.choose_pos (by omega : 2 ≤ i.val + 2)).ne'
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  rw [he i]
  change (a : ℝ) * epochSum 2 a x y = _
  simp [epochSum, Finset.sum_range_succ, hl', zero_pow ha]
  field_simp
  ring

private lemma two_epoch_mem {n : ℕ} (x u v : ℝ) (hx : x ∈ Set.Ioo 0 1)
    (hu : 0 < u) (hv : 0 < v) :
    (fun i : Fin (n - 1) => (u + (v - u) * x ^ (i.val + 2).choose 2) /
      ((i.val + 2).choose 2 : ℝ)) ∈ coalSet n 2 := by
  refine (mem_coalSet_iff_epochSum (by decide) _).mpr
    ⟨(fun j => if j = 0 then x else 0), (fun j => if j = 0 then u else v), ?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j = 0 := by omega
    simpa [this] using hx
  · norm_num
  · intro j _
    dsimp only
    split <;> assumption
  · intro i
    have ha : (i.val + 2).choose 2 ≠ 0 := (Nat.choose_pos (by omega : 2 ≤ i.val + 2)).ne'
    simp [epochSum, Finset.sum_range_succ, zero_pow ha]
    ring

private lemma coalSet_two_nonconvex {n : ℕ} (hn : 4 ≤ n) : ¬ Convex ℝ (coalSet n 2) := by
  intro h
  let c : Fin (n - 1) → ℝ := fun i =>
    (1 + (2 - 1) * (1 / 2 : ℝ) ^ (i.val + 2).choose 2) / ((i.val + 2).choose 2 : ℝ)
  let d : Fin (n - 1) → ℝ := fun i =>
    (2 + (47 / 64 - 2) * (1 / 3 : ℝ) ^ (i.val + 2).choose 2) / ((i.val + 2).choose 2 : ℝ)
  have hc : c ∈ coalSet n 2 := two_epoch_mem _ _ _ (by constructor <;> norm_num)
    (by norm_num) (by norm_num)
  have hd : d ∈ coalSet n 2 := two_epoch_mem _ _ _ (by constructor <;> norm_num)
    (by norm_num) (by norm_num)
  have hm := h hc hd (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x, u, v, hx, _, _, he⟩ := two_epoch_form hm
  have e0 := he ⟨0, by omega⟩
  have e1 := he ⟨1, by omega⟩
  have e2 := he ⟨2, by omega⟩
  norm_num [c, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show Nat.choose 4 2 = 6 by decide] at e0 e1 e2
  have hx2 : x ^ 2 < 1 := pow_lt_one₀ hx.1.le hx.2 (by decide)
  have hp : 0 < x - x ^ 3 := by nlinarith [mul_pos hx.1 (sub_pos.mpr hx2)]
  have hz : (v - u) * (x - x ^ 3) = 0 := by linear_combination e1 - e0
  have hvu : v - u = 0 := (mul_eq_zero.mp hz).resolve_right hp.ne'
  rw [hvu, zero_mul, add_zero] at e0 e2
  linarith

private lemma convex_coalSet_of_convex_spectrumSet {n k : ℕ}
    (h : Convex ℝ (spectrumSet n k)) : Convex ℝ (coalSet n k) := by
  intro c hc d hd a b ha hb hab
  obtain ⟨e, he, heq⟩ := h ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ ha hb hab
  have heq' : (sfsMatrix n).mulVec e = (sfsMatrix n).mulVec (a • c + b • d) := by
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul] using heq
  exact (sfsMatrix_bijective n).injective heq' ▸ he

private lemma small_sample_saturates {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 3) :
    ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n 2 := by
  intro q hq v hv
  obtain ⟨c, hc, rfl⟩ := hv
  refine ⟨c, ?_, rfl⟩
  have hncase : n = 2 ∨ n = 3 := by omega
  rcases hncase with rfl | rfl
  · rw [coalSet_two hq] at hc
    rwa [coalSet_two (by decide)]
  · rw [coalSet_three (by decide)]
    obtain ⟨h, rfl⟩ := hc
    exact ⟨coalVector_pos h hq 1, firstCoalMean_three_lt_two h hq⟩

private lemma sample_ge_four {n κ : ℕ} (hn : 2 ≤ n)
    (hκ : IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l} κ)
    (hκ' : 2 < κ) : 4 ≤ n := by
  by_contra h
  have hle := hκ.2 (show 2 ∈ {l : ℕ | 0 < l ∧
    ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l} from
    ⟨by decide, small_sample_saturates hn (by omega)⟩)
  omega

private lemma exists_coalSet_outside {n k κ : ℕ} (hk : 0 < k)
    (hκ : IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l} κ)
    (hlt : k < κ) : ∃ q, 0 < q ∧ ∃ c, c ∈ coalSet n q ∧ c ∉ coalSet n k := by
  by_contra h
  push Not at h
  have hsat : ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n k := by
    intro q hq v hv
    obtain ⟨c, hc, rfl⟩ := hv
    exact ⟨c, h q hq c hc, rfl⟩
  have := hκ.2 ⟨hk, hsat⟩
  omega

private lemma epochSum_scaled {k a : ℕ} (ha : a ≠ 0) (x y : ℕ → ℝ) :
    (a : ℝ) * epochSum k a x y = ∑ j ∈ Finset.range k,
      y j * ((∏ r ∈ Finset.range j, x r ^ a) -
        ∏ r ∈ Finset.range (j + 1), x r ^ a) := by
  rw [epochSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_range_succ]
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  field_simp

private lemma epochSum_bump {k a l : ℕ} (hk : 0 < k) (ha : a ≠ 0) (hl : l < k)
    (x : ℕ → ℝ) (hx : x (k - 1) = 0) (e h : ℝ) :
    epochSum k a x (fun j => e + if j = l then h else 0) =
      (e + h * ((∏ r ∈ Finset.range l, x r ^ a) -
        ∏ r ∈ Finset.range (l + 1), x r ^ a)) / a := by
  let p (j : ℕ) := ∏ r ∈ Finset.range j, x r ^ a
  have hpk : p k = 0 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hxq : x q = 0 := hx
    simp [p, Finset.prod_range_succ, hxq, zero_pow ha]
  have ht : ∑ j ∈ Finset.range k, (p j - p (j + 1)) = 1 := by
    have ht := Finset.sum_range_sub (fun j => -p j) k
    simpa only [neg_sub_neg, hpk, sub_zero, show p 0 = 1 by simp [p]] using ht
  apply (eq_div_iff (Nat.cast_ne_zero.mpr ha)).mpr
  rw [mul_comm, epochSum_scaled ha]
  change (∑ j ∈ Finset.range k, (e + if j = l then h else 0) *
    (p j - p (j + 1))) = e + h * (p l - p (l + 1))
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [← Finset.mul_sum, ht, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hl]

private lemma bump_mem {n k l : ℕ} (hk : 0 < k) (hl : l < k)
    (x : ℕ → ℝ) (hx : ∀ j, j + 1 < k → x j ∈ Set.Ioo 0 1)
    (hxlast : x (k - 1) = 0) (e h : ℝ) (he : 0 < e) (heh : 0 < e + h) :
    (fun i : Fin (n - 1) => (e + h * ((∏ r ∈ Finset.range l,
      x r ^ (i.val + 2).choose 2) - ∏ r ∈ Finset.range (l + 1),
      x r ^ (i.val + 2).choose 2)) / ((i.val + 2).choose 2 : ℝ)) ∈ coalSet n k := by
  refine (mem_coalSet_iff_epochSum hk _).mpr
    ⟨x, (fun j => e + if j = l then h else 0), hx, hxlast, ?_, ?_⟩
  · intro j _
    dsimp only
    split
    · exact heh
    · simpa using he
  · intro i
    exact (epochSum_bump hk (Nat.choose_pos (by omega : 2 ≤ i.val + 2)).ne'
      hl x hxlast e h).symm

private lemma interval_mem {n k : ℕ} (hk : 3 ≤ k) (s t e h : ℝ)
    (ht : 0 ≤ t) (hst : t < s) (hs : s ≤ 1) (he : 0 < e) (hh : 0 < h) :
    (fun i : Fin (n - 1) => (e + h * (s ^ (i.val + 2).choose 2 -
      t ^ (i.val + 2).choose 2)) / ((i.val + 2).choose 2 : ℝ)) ∈ coalSet n k := by
  have hs0 : 0 < s := ht.trans_lt hst
  by_cases hs1 : s = 1
  · subst s
    by_cases ht0 : t = 0
    · subst t
      let x (j : ℕ) : ℝ := if j + 1 < k then 1 / 2 else 0
      have hx : ∀ j, j + 1 < k → x j ∈ Set.Ioo 0 1 := by
        intro j hj
        dsimp [x]
        rw [ite_eq_left hj]
        constructor <;> norm_num
      have hxl : x (k - 1) = 0 := by simp [x, show ¬ k - 1 + 1 < k by omega]
      have hm := bump_mem (n := n) (by omega) (l := 0) (by omega) x hx hxl
        (e + h) 0 (by linarith) (by linarith)
      convert hm using 1
      ext i
      simp [zero_pow (Nat.choose_pos (by omega : 2 ≤ i.val + 2)).ne']
    · let x (j : ℕ) : ℝ := if j + 1 < k then (if j = 0 then t else 1 / 2) else 0
      have hx : ∀ j, j + 1 < k → x j ∈ Set.Ioo 0 1 := by
        intro j hj
        dsimp [x]
        rw [ite_eq_left hj]
        split
        · exact ⟨lt_of_le_of_ne ht (Ne.symm ht0), hst⟩
        · constructor <;> norm_num
      have hxl : x (k - 1) = 0 := by simp [x, show ¬ k - 1 + 1 < k by omega]
      have hm := bump_mem (n := n) (by omega) (l := 0) (by omega) x hx hxl e h he
        (by linarith)
      simpa [x, show 0 + 1 < k by omega] using hm
  · have hslt : s < 1 := lt_of_le_of_ne hs hs1
    by_cases ht0 : t = 0
    · subst t
      let x (j : ℕ) : ℝ := if j + 1 < k then (if j = 0 then s else 1 / 2) else 0
      have hx : ∀ j, j + 1 < k → x j ∈ Set.Ioo 0 1 := by
        intro j hj
        dsimp [x]
        rw [ite_eq_left hj]
        split
        · exact ⟨hs0, hslt⟩
        · constructor <;> norm_num
      have hxl : x (k - 1) = 0 := by simp [x, show ¬ k - 1 + 1 < k by omega]
      have hm := bump_mem (n := n) (by omega) (l := 0) (by omega) x hx hxl
        (e + h) (-h) (by linarith) (by linarith)
      convert hm using 1
      ext i
      simp [x, show 0 + 1 < k by omega,
        zero_pow (Nat.choose_pos (by omega : 2 ≤ i.val + 2)).ne']
      ring
    · let x (j : ℕ) : ℝ := if j + 1 < k then
        (if j = 0 then s else if j = 1 then t / s else 1 / 2) else 0
      have hx : ∀ j, j + 1 < k → x j ∈ Set.Ioo 0 1 := by
        intro j hj
        dsimp [x]
        rw [ite_eq_left hj]
        split
        · exact ⟨hs0, hslt⟩
        · split
          · exact ⟨div_pos (lt_of_le_of_ne ht (Ne.symm ht0)) hs0,
              (div_lt_one hs0).mpr hst⟩
          · constructor <;> norm_num
      have hxl : x (k - 1) = 0 := by simp [x, show ¬ k - 1 + 1 < k by omega]
      have hm := bump_mem (n := n) (by omega) (l := 1) (by omega) x hx hxl e h he
        (by linarith)
      convert hm using 1
      ext i
      have hx0 : x 0 = s := by simp [x, show 1 < k by omega]
      have hx1 : x 1 = t / s := by simp [x, show 2 < k by omega]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hx0, hx1]
      rw [← mul_pow, mul_div_cancel₀ t hs0.ne']

private lemma add_mem_of_convex {n k : ℕ} (hk : 0 < k) (h : Convex ℝ (coalSet n k))
    {c d : Fin (n - 1) → ℝ} (hc : c ∈ coalSet n k) (hd : d ∈ coalSet n k) :
    c + d ∈ coalSet n k := by
  have hm := h hc hd (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hs := smul_mem_coalSet hk hm (r := 2) (by norm_num)
  convert hs using 1
  ext i
  simp
  ring

private lemma sum_mem_of_convex {n k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (h : Convex ℝ (coalSet n k)) (c : ℕ → Fin (n - 1) → ℝ)
    (hc : ∀ j < q, c j ∈ coalSet n k) : (∑ j ∈ Finset.range q, c j) ∈ coalSet n k := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hq0 : q = 0
    · subst q
      simpa using hc 0 (by decide)
    · rw [Finset.sum_range_succ]
      exact add_mem_of_convex hk h (ih (by omega) (fun j hj => hc j (by omega)))
        (hc q (by omega))

private lemma convex_coalSet_saturates {n k : ℕ} (hk : 3 ≤ k)
    (h : Convex ℝ (coalSet n k)) : ∀ q, 0 < q → coalSet n q ⊆ coalSet n k := by
  classical
  intro q hq c hc
  obtain ⟨x, y, hx, hxl, hy, heq⟩ := (mem_coalSet_iff_epochSum hq c).mp hc
  let p (j : ℕ) := ∏ r ∈ Finset.range j, x r
  have hxb (j : ℕ) (hj : j < q) : 0 ≤ x j ∧ x j < 1 := by
    by_cases hj' : j + 1 < q
    · exact ⟨(hx j hj').1.le, (hx j hj').2⟩
    · have hjq : j = q - 1 := by omega
      simp [hjq, hxl]
  have hp (j : ℕ) (hj : j < q) : 0 < p j := by
    exact Finset.prod_pos fun r hr => (hx r (by have := Finset.mem_range.mp hr; omega)).1
  have hp1 (j : ℕ) (hj : j < q) : p j ≤ 1 := by
    calc p j ≤ ∏ _r ∈ Finset.range j, (1 : ℝ) := by
           apply Finset.prod_le_prod₀
           · intro r hr
             exact (hxb r (by have := Finset.mem_range.mp hr; omega)).1
           · intro r hr
             exact (hxb r (by have := Finset.mem_range.mp hr; omega)).2.le
         _ = 1 := by simp
  have hps (j : ℕ) : p (j + 1) = p j * x j := Finset.prod_range_succ _ _
  have hpi (j : ℕ) (hj : j < q) : 0 ≤ p (j + 1) ∧ p (j + 1) < p j := by
    rw [hps]
    exact ⟨mul_nonneg (hp j hj).le (hxb j hj).1,
      mul_lt_of_lt_one_right (hp j hj) (hxb j hj).2⟩
  let s := (Finset.range q).image y
  have hs : s.Nonempty := ⟨y 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hq, rfl⟩⟩
  let e := s.min' hs / 2
  have hmin : 0 < s.min' hs := by
    obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp (s.min'_mem hs)
    rw [← hjy]
    exact hy j (Finset.mem_range.mp hj)
  have he : 0 < e := div_pos hmin (by norm_num)
  have hey (j : ℕ) (hj : j < q) : e < y j := by
    exact (half_lt_self hmin).trans_le (s.min'_le (y j)
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let b (j : ℕ) (i : Fin (n - 1)) := (e / q + (y j - e) *
    (p j ^ (i.val + 2).choose 2 - p (j + 1) ^ (i.val + 2).choose 2)) /
      ((i.val + 2).choose 2 : ℝ)
  have hb (j : ℕ) (hj : j < q) : b j ∈ coalSet n k :=
    interval_mem hk _ _ _ _ (hpi j hj).1 (hpi j hj).2 (hp1 j hj)
      (div_pos he (Nat.cast_pos.mpr hq)) (sub_pos.mpr (hey j hj))
  have hsum : (∑ j ∈ Finset.range q, b j) = c := by
    ext i
    let a := (i.val + 2).choose 2
    have ha : a ≠ 0 := (Nat.choose_pos (by omega : 2 ≤ i.val + 2)).ne'
    have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    have hpa (j : ℕ) : p j ^ a = ∏ r ∈ Finset.range j, x r ^ a := by
      simp [p, Finset.prod_pow]
    have hpq : p q = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      have hxr : x r = 0 := hxl
      simp [p, Finset.prod_range_succ, hxr]
    have ht : ∑ j ∈ Finset.range q, (p j ^ a - p (j + 1) ^ a) = 1 := by
      have ht := Finset.sum_range_sub (fun j => -(p j ^ a)) q
      simpa only [neg_sub_neg, hpq, zero_pow ha, sub_zero,
        show p 0 = 1 by simp [p], one_pow] using ht
    have hconst : ∑ j ∈ Finset.range q, e / (q : ℝ) = e := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hq']
    simp only [Finset.sum_apply]
    apply mul_left_cancel₀ (a := (a : ℝ)) ha'
    rw [heq i, epochSum_scaled ha]
    change (a : ℝ) * (∑ j ∈ Finset.range q,
      (e / q + (y j - e) * (p j ^ a - p (j + 1) ^ a)) / a) = _
    rw [Finset.mul_sum]
    simp only [mul_div_cancel₀ _ ha', ← hpa]
    rw [Finset.sum_add_distrib, hconst]
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ht, mul_one]
    ring
  exact hsum ▸ sum_mem_of_convex (by omega) hq h b hb

/-- **Spectrum nonconvex before saturation.**
For $n \ge 2$ and $2 \le k < \kappa$, where $\kappa$ is the least positive saturating epoch
count, the spectrum image is nonconvex (Theorem 8). -/
public theorem spectrum_nonconvex_before_saturation {n k κ : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hκ : IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l} κ)
    (hlt : k < κ) : ¬ Convex ℝ (spectrumSet n k) := by
  intro h
  have hc := convex_coalSet_of_convex_spectrumSet h
  by_cases hk2 : k = 2
  · subst k
    exact coalSet_two_nonconvex (sample_ge_four hn hκ hlt) hc
  · obtain ⟨q, hq, c, hcq, hck⟩ := exists_coalSet_outside (by omega) hκ hlt
    exact hck (convex_coalSet_saturates (by omega) hc q hq hcq)

end Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
