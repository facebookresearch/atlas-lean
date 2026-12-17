/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.ContinuousLib.RigidCube

/-!
# Rigidity of the rigid cube

Lemma 2.2 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024), for the rigid cube `rigidCube` of
`MathlibExt.Combinatorics.PeriodicTilingConjecture.ContinuousLib.RigidCube`: every tiling set of
`rigidCube` (in the almost-everywhere sense of `IsContinuousTiling`) is a translate `t + ℤ^d` of
the integer lattice.

The proof: a tiling set is countable, so the hole `(j, b)` of a tile `τ + rigidCube` is covered in
positive measure by another tile; by the forcing lemma `eq_neg_shift_of_inter_hole` that tile is
`τ ∓ e_j`. Hence the tiling set contains `τ + ℤ^d`, which already tiles, so it equals `τ + ℤ^d`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.ContinuousLib

open Set Bornology MeasureTheory
open scoped Pointwise
open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

variable {d : ℕ}

/-- The numerical inequality behind `volume_vadd_body_inter_body_ne_zero`: a cube of side `1/8`
has larger volume than twice the union of the `2d` holes. -/
theorem four_mul_holeSide_pow_lt (hd : 0 < d) : 4 * d * holeSide d ^ d < (1 / 8 : ℝ) ^ d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs := holeSide_pos hd
  have h8 : (1 / 8 : ℝ) = 8 * d * holeSide d := by
    unfold holeSide
    field_simp
    norm_num
  rw [h8, mul_pow]
  refine mul_lt_mul_of_pos_right ?_ (pow_pos hs d)
  calc (4 * d : ℝ) < 8 * d := by linarith
    _ ≤ (8 * d) ^ d := le_self_pow₀ (by linarith) hd.ne'

/-- If a vector has all coordinates at most `7/8` in absolute value, the corresponding translate
of the body of the rigid cube meets the body in positive measure. -/
theorem volume_vadd_body_inter_body_ne_zero (hd : 0 < d) {v : Fin d → ℝ}
    (hv : ∀ m, |v m| ≤ 7 / 8) : volume ((v +ᵥ body d) ∩ body d) ≠ 0 := by
  set W : Set (Fin d → ℝ) := box (fun m => max (v m) 0) (1 / 8)
  set H : Set (Fin d → ℝ) := ⋃ i, hole i
  have hWX : W \ (H ∪ (v +ᵥ H)) ⊆ (v +ᵥ body d) ∩ body d := by
    rintro x ⟨hW, hX⟩
    simp only [mem_union, not_or] at hX
    rw [mem_box] at hW
    have hc : ∀ j, (0 ≤ x j ∧ x j < 1) ∧ (0 ≤ x j - v j ∧ x j - v j < 1) := by
      intro j
      have h1 := hW j
      have h2 := abs_le.mp (hv j)
      rcases le_total (v j) 0 with h | h
      · rw [max_eq_right h] at h1
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2]
      · rw [max_eq_left h] at h1
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2]
    refine ⟨?_, mem_unitCube.mpr fun j => (hc j).1, hX.1⟩
    rw [mem_vadd_iff_sub_mem]
    refine ⟨mem_unitCube.mpr fun j => (hc j).2, ?_⟩
    rw [← mem_vadd_iff_sub_mem]
    exact hX.2
  intro h0
  have hle : volume W ≤ volume (H ∪ (v +ᵥ H)) := by
    have := le_measure_sdiff (μ := volume) (s₁ := W) (s₂ := H ∪ (v +ᵥ H))
    rw [measure_mono_null hWX h0, nonpos_iff_eq_zero, tsub_eq_zero_iff_le] at this
    exact this
  have hH : volume H ≤ (d * 2 : ℕ) * ENNReal.ofReal (holeSide d) ^ d := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    simp [hole, volume_box]
  have hHv : volume (H ∪ (v +ᵥ H)) ≤ ENNReal.ofReal (4 * d * holeSide d ^ d) := by
    refine (measure_union_le _ _).trans ?_
    rw [volume_vadd]
    refine (add_le_add hH hH).trans (le_of_eq ?_)
    have hs := (holeSide_pos hd).le
    rw [← two_mul, ← ENNReal.ofReal_pow hs, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    push_cast
    ring
  have hW : volume W = ENNReal.ofReal ((1 / 8 : ℝ) ^ d) := by
    rw [volume_box, ENNReal.ofReal_pow (by norm_num)]
  have := hle.trans hHv
  have hs := (holeSide_pos hd).le
  rw [hW, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  exact absurd (four_mul_holeSide_pow_lt hd) (not_lt.mpr this)

/-- Two boxes of the same positive side length, one almost contained in the other, have the same
lower corner. -/
theorem eq_of_volume_box_diff_eq_zero {a b : Fin d → ℝ} {w : ℝ} (hw : 0 < w)
    (h : volume (box a w \ box b w) = 0) : a = b := by
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  obtain ⟨lo, hi, hlohi, hlo, hhi, hout⟩ : ∃ lo hi : ℝ, lo < hi ∧ a j ≤ lo ∧ hi ≤ a j + w ∧
      ∀ t, lo ≤ t → t < hi → ¬ (b j ≤ t ∧ t < b j + w) := by
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact ⟨a j, min (a j + w) (b j), lt_min (by linarith) hlt, le_rfl, min_le_left _ _,
        fun t _ ht hb => by linarith [min_le_right (a j + w) (b j), hb.1]⟩
    · exact ⟨max (a j) (b j + w), a j + w, max_lt (by linarith) (by linarith), le_max_left _ _,
        le_rfl, fun t ht _ hb => by linarith [le_max_right (a j) (b j + w), hb.2]⟩
  set lo' : Fin d → ℝ := fun m => if m = j then lo else a m
  set hi' : Fin d → ℝ := fun m => if m = j then hi else a m + w
  have hsub : univ.pi (fun m => Ico (lo' m) (hi' m)) ⊆ box a w \ box b w := by
    intro x hx
    simp only [mem_univ_pi, mem_Ico] at hx
    refine ⟨mem_box.mpr fun m => ?_, fun hb => ?_⟩
    · have := hx m
      by_cases hm : m = j
      · subst hm
        simp only [lo', hi', ite_true] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · simpa [lo', hi', hm] using this
    · have := hx j
      simp only [lo', hi', ite_true] at this
      exact hout (x j) this.1 this.2 (mem_box.mp hb j)
  have hpos : volume (univ.pi (fun m => Ico (lo' m) (hi' m))) ≠ 0 := by
    rw [Real.volume_pi_Ico, Finset.prod_ne_zero_iff]
    intro m _
    rw [Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    by_cases hm : m = j
    · simp [lo', hi', hm, hlohi]
    · simp [lo', hi', hm, hw]
  exact hpos (measure_mono_null hsub h)

/-- The translate taking a key `i` onto a different hole `k` moves the cube by a vector with all
coordinates at most `7/8` in absolute value. -/
theorem abs_corner_sub_corner_sub_shiftVec_le {i k : Fin d × Bool} (hik : i ≠ k) (m : Fin d) :
    |corner k m - corner i m - (shiftVec i m : ℝ)| ≤ 7 / 8 := by
  obtain ⟨j₁, b₁⟩ := i
  obtain ⟨j₂, b₂⟩ := k
  simp only [corner, shiftVec, Pi.single_apply]
  by_cases h1 : m = j₁ <;> by_cases h2 : m = j₂
  · subst h1; subst h2
    have hb : b₁ ≠ b₂ := fun hb => hik (by rw [hb])
    cases b₁ <;> cases b₂ <;> simp_all [sgn] <;> norm_num [abs_le]
  · subst h1
    rcases sgn_cases b₁ with h | h <;> simp [h2, h] <;> norm_num [abs_le]
  · subst h2
    rcases sgn_cases b₂ with h | h <;> simp [h1, h] <;> norm_num [abs_le]
  · simp [h1, h2]
    norm_num

/-- **The forcing lemma.** If a translate `v +ᵥ rigidCube` overlaps `rigidCube` only in a null set
but meets the hole `k = (j, b)` of `rigidCube`, then it is the translate by `-(± e_j)`, whose
key `k` fills that hole. -/
theorem eq_neg_shift_of_inter_hole (k : Fin d × Bool) {v : Fin d → ℝ}
    (h0 : volume ((v +ᵥ rigidCube d) ∩ rigidCube d) = 0)
    (hk : ((v +ᵥ rigidCube d) ∩ hole k).Nonempty) : v = -zcast (shiftVec k) := by
  have hd : 0 < d := k.1.pos
  have hs := holeSide_pos hd
  have hbody : volume ((v +ᵥ body d) ∩ body d) = 0 :=
    measure_mono_null (inter_subset_inter (vadd_set_mono (body_subset_rigidCube (d := d)))
      (body_subset_rigidCube (d := d))) h0
  obtain ⟨x, hxv, hxk⟩ := hk
  rw [mem_vadd_iff_sub_mem, mem_rigidCube] at hxv
  rcases hxv with hb | ⟨i, hi⟩
  · exfalso
    refine volume_vadd_body_inter_body_ne_zero hd (fun m => ?_) hbody
    have h1 := (mem_unitCube.mp hb.1) m
    have h2 := margin_bounds (hole_subset_margin k hxk) m
    simp only [Pi.sub_apply] at h1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · set a := v + (zcast (shiftVec i) + corner i) with ha
    have hbox : v +ᵥ key i = box a (holeSide d) := by rw [key_eq_box, vadd_box]
    have hxa : ∀ j, a j ≤ x j ∧ x j < a j + holeSide d := by
      intro j
      have := (mem_box.mp hi) j
      simp only [ha, Pi.add_apply, Pi.sub_apply] at this ⊢
      constructor <;> linarith [this.1, this.2]
    have hsub : box a (holeSide d) ⊆ margin k := by
      intro y hy
      rw [mem_box] at hy
      rw [margin, mem_box]
      intro j
      have h1 := hy j
      have h2 := hxa j
      have h3 := (mem_box.mp hxk) j
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have hdiff : volume (box a (holeSide d) \ hole k) = 0 := by
      refine measure_mono_null ?_ h0
      intro y hy
      refine ⟨?_, ?_⟩
      · rw [← hbox] at hy
        exact vadd_set_mono (key_subset_rigidCube i) hy.1
      · have hyb : y ∈ body d := by
          refine ⟨margin_subset_unitCube k (hsub hy.1), ?_⟩
          rw [mem_iUnion, not_exists]
          intro i'
          by_cases hi' : i' = k
          · exact hi' ▸ hy.2
          · exact not_mem_hole_of_mem_margin hi' (hsub hy.1)
        exact body_subset_rigidCube hyb
    have hak := eq_of_volume_box_diff_eq_zero hs hdiff
    by_cases hik : i = k
    · subst hik
      rw [ha, ← add_assoc, add_eq_right, add_eq_zero_iff_eq_neg] at hak
      exact hak
    · exfalso
      refine volume_vadd_body_inter_body_ne_zero hd (fun m => ?_) hbody
      have hvm : v m = corner k m - corner i m - (shiftVec i m : ℝ) := by
        have := congrFun hak m
        simp only [ha, Pi.add_apply, zcast_apply] at this
        linarith
      rw [hvm]
      exact abs_corner_sub_corner_sub_shiftVec_le hik m

/-- The key `(j, true)` is moved by `e_j`. -/
theorem shiftVec_true (j : Fin d) : shiftVec (j, true) = Pi.single j 1 := rfl

/-- The key `(j, false)` is moved by `-e_j`. -/
theorem shiftVec_false (j : Fin d) : shiftVec (j, false) = -Pi.single j 1 := by
  simp [shiftVec, sgn, Pi.single_neg]

namespace IsContinuousTiling

variable {T : Set (Fin d → ℝ)}

/-- In a tiling by the rigid cube, the tile `τ` forces the tile `τ - shiftVec k`. -/
theorem sub_shiftVec_mem (h : IsContinuousTiling (rigidCube d) T) {τ : Fin d → ℝ} (hτ : τ ∈ T)
    (k : Fin d × Bool) : τ - zcast (shiftVec k) ∈ T := by
  have hc := countable h isBounded_rigidCube measurableSet_rigidCube
    (pos_iff_ne_zero.mpr volume_rigidCube_ne_zero)
  have hB : volume (τ +ᵥ hole k) ≠ 0 := by
    rw [volume_vadd, hole, volume_box]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (holeSide_pos k.1.pos)).ne'
  obtain ⟨v, hv, hvol⟩ := exists_volume_inter_pos h hc hB
  have hne : v ≠ τ := by
    rintro rfl
    rw [← Set.vadd_set_inter, rigidCube_inter_hole, Set.vadd_set_empty, measure_empty] at hvol
    exact hvol rfl
  have h0 := volume_inter_eq_zero h hv hτ hne
  rw [volume_vadd_inter_vadd] at h0 hvol
  have := eq_neg_shift_of_inter_hole k h0 (nonempty_of_measure_ne_zero hvol)
  have hv' : v = τ - zcast (shiftVec k) := by
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    abel
  exact hv' ▸ hv

/-- In a tiling by the rigid cube, the tile `τ` forces the tiles `τ + n e_j` for all
integers `n`. -/
theorem add_single_mem (h : IsContinuousTiling (rigidCube d) T) {τ : Fin d → ℝ} (hτ : τ ∈ T)
    (j : Fin d) (n : ℤ) : τ + zcast (Pi.single j n) ∈ T := by
  induction n using Int.induction_on generalizing τ with
  | zero => simpa using hτ
  | succ n ih =>
    have := sub_shiftVec_mem h (ih hτ) (j, false)
    rw [shiftVec_false, map_neg, sub_neg_eq_add, add_assoc, ← map_add, ← Pi.single_add] at this
    exact this
  | pred n ih =>
    have := sub_shiftVec_mem h (ih hτ) (j, true)
    rw [shiftVec_true, add_sub_assoc, ← map_sub, ← Pi.single_sub] at this
    exact this

/-- In a tiling by the rigid cube, the tile `τ` forces all tiles of `τ + ℤ^d`. -/
theorem add_zcast_mem (h : IsContinuousTiling (rigidCube d) T) {τ : Fin d → ℝ} (hτ : τ ∈ T)
    (m : Fin d → ℤ) : τ + zcast m ∈ T := by
  have key : ∀ S : Finset (Fin d), ∀ τ ∈ T, τ + zcast (∑ j ∈ S, Pi.single j (m j)) ∈ T := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro τ hτ; simpa using hτ
    | insert j S hj ih =>
      intro τ hτ
      rw [Finset.sum_insert hj, map_add, ← add_assoc]
      exact ih _ (add_single_mem h hτ j (m j))
  have := key Finset.univ τ hτ
  rwa [Finset.univ_sum_single] at this

end IsContinuousTiling

/-- **Rigidity of the rigid cube** (Greenfeld–Tao, Lemma 2.2). Every set `T` with which the rigid
cube continuously tiles `ℝ^d` is a translate `t + ℤ^d` of the integer lattice. -/
theorem eq_range_of_isContinuousTiling_rigidCube {T : Set (Fin d → ℝ)}
    (h : IsContinuousTiling (rigidCube d) T) : ∃ t, T = range fun m => t + zcast m := by
  have hne : T.Nonempty := by
    have : (ae (volume : Measure (Fin d → ℝ))).NeBot := ae_neBot.mpr (NeZero.ne volume)
    obtain ⟨x, v, hv, _⟩ := (IsContinuousTiling.ae_covered h).exists
    exact ⟨v, hv⟩
  obtain ⟨τ, hτ⟩ := hne
  refine ⟨τ, subset_antisymm (fun τ' hτ' => ?_) ?_⟩
  · have hcov : τ' +ᵥ rigidCube d ⊆ ⋃ m : Fin d → ℤ,
        (τ' +ᵥ rigidCube d) ∩ ((τ + zcast m) +ᵥ rigidCube d) := by
      intro x hx
      obtain ⟨m, hm⟩ := exists_mem_vadd_rigidCube (x - τ)
      refine mem_iUnion.mpr ⟨m, hx, ?_⟩
      rw [mem_vadd_iff_sub_mem] at hm ⊢
      rwa [sub_sub] at hm
    obtain ⟨m, hm⟩ : ∃ m : Fin d → ℤ,
        volume ((τ' +ᵥ rigidCube d) ∩ ((τ + zcast m) +ᵥ rigidCube d)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply volume_rigidCube_ne_zero
      rw [← volume_vadd τ']
      exact measure_mono_null hcov (measure_iUnion_null hcon)
    by_contra hnot
    refine hm (IsContinuousTiling.volume_inter_eq_zero h hτ'
      (IsContinuousTiling.add_zcast_mem h hτ m) fun heq => hnot ⟨m, heq.symm⟩)
  · rintro _ ⟨m, rfl⟩
    exact IsContinuousTiling.add_zcast_mem h hτ m

end MathlibExt.Combinatorics.PeriodicTiling.ContinuousLib
