/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Model
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Periodic linear interpolation

Draft. Bounds for `interpolate`: it is a convex combination of two vertex values, so it is
bounded by the largest absolute vertex value and is `1`-Lipschitz in the vertex values for the
maximum norm.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology

namespace Interpolation

variable {m : ℕ+}

/-- The interpolation weight at a point lies in `[0, 1)`. -/
theorem weight_mem {r : ℝ} (hr : 0 ≤ r) : 0 ≤ r - Nat.floor r ∧ r - Nat.floor r < 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hr), by linarith [Nat.lt_floor_add_one r]⟩

theorem convex_bound {s a c M : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : |a| ≤ M) (hc : |c| ≤ M) :
    |(1 - s) * a + s * c| ≤ M := by
  rw [abs_le] at ha hc ⊢
  constructor <;> nlinarith

theorem rep_nonneg (x : Trait) : 0 ≤ ((AddCircle.equivIco (1 : ℝ) 0) x).val * (m : ℝ) :=
  mul_nonneg ((AddCircle.equivIco (1 : ℝ) 0) x).2.1 (Nat.cast_nonneg _)

/-- **The interpolation is bounded by the vertex values.** -/
theorem abs_interpolate_le (v : Fin (m : ℕ) → ℝ) {M : ℝ} (hv : ∀ i, |v i| ≤ M) (x : Trait) :
    |interpolate m v x| ≤ M := by
  have hw := weight_mem (rep_nonneg (m := m) x)
  unfold interpolate
  dsimp only
  exact convex_bound hw.1 hw.2.le (hv _) (hv _)

/-- **The interpolation is linear in the vertex values.** -/
theorem interpolate_sub (v w : Fin (m : ℕ) → ℝ) (x : Trait) :
    interpolate m v x - interpolate m w x = interpolate m (v - w) x := by
  simp only [interpolate, Pi.sub_apply]
  ring

/-- **The interpolation is `1`-Lipschitz in the vertex values.** -/
theorem abs_interpolate_sub_le (v w : Fin (m : ℕ) → ℝ) {M : ℝ} (hvw : ∀ i, |v i - w i| ≤ M)
    (x : Trait) : |interpolate m v x - interpolate m w x| ≤ M := by
  rw [interpolate_sub]
  exact abs_interpolate_le _ (fun i => by simpa using hvw i) x

/-- The vertex of an integer index, modulo `m`. -/
def idx (m : ℕ+) (l : ℤ) : Fin (m : ℕ) :=
  ⟨(l % (m : ℤ)).toNat, by
    have h1 := Int.emod_nonneg l (by exact_mod_cast m.ne_zero : (m : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos l (by exact_mod_cast m.pos : (0 : ℤ) < m)
    omega⟩

/-- The interpolation on the cell `[l/m, (l+1)/m]`, as an affine function of a real lift. -/
noncomputable def affine (v : Fin (m : ℕ) → ℝ) (l : ℤ) (y : ℝ) : ℝ :=
  (1 - (y * m - l)) * v (idx m l) + (y * m - l) * v (idx m (l + 1))

/-- The interpolation along the real line. -/
noncomputable def lift (v : Fin (m : ℕ) → ℝ) (y : ℝ) : ℝ := affine v ⌊y * m⌋ y

theorem idx_natCast_mod (j : ℕ) : idx m j = ⟨j % m, Nat.mod_lt _ m.pos⟩ := by
  ext
  simp only [idx, Fin.val_mk]
  omega

/-- The interpolation on the circle is the interpolation along the line. -/
theorem interpolate_coe (v : Fin (m : ℕ) → ℝ) (y : ℝ) :
    interpolate m v (y : Trait) = lift v y := by
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  unfold interpolate lift affine
  dsimp only
  simp only [AddCircle.coe_equivIco_mk_apply, div_one, mul_one]
  have hfr : 0 ≤ Int.fract y * m := mul_nonneg (Int.fract_nonneg y) hm.le
  set j := Nat.floor (Int.fract y * m) with hj
  have hjz : (j : ℤ) = ⌊Int.fract y * m⌋ := by
    rw [hj, ← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hfr)]
  have hfloor : ⌊y * m⌋ = ⌊y⌋ * m + j := by
    have : y * m = Int.fract y * m + ((⌊y⌋ * m : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [this, Int.floor_add_intCast, ← hjz]
    ring
  have hjr : ((j : ℤ) : ℝ) = (j : ℝ) := by norm_cast
  have hs : Int.fract y * m - j = y * m - ⌊y * m⌋ := by
    rw [hfloor, Int.fract]
    push_cast
    ring
  have hi1 : idx m ⌊y * m⌋ = ⟨j % m, Nat.mod_lt _ m.pos⟩ := by
    rw [← idx_natCast_mod, hfloor]
    ext
    simp only [idx]
    congr 1
    rw [Int.add_comm, Int.add_mul_emod_self_right]
  have hi2 : idx m (⌊y * m⌋ + 1) = ⟨(j + 1) % m, Nat.mod_lt _ m.pos⟩ := by
    rw [← idx_natCast_mod, hfloor]
    ext
    simp only [idx]
    congr 1
    push_cast
    rw [show ⌊y⌋ * (m : ℤ) + j + 1 = (j + 1) + ⌊y⌋ * m by ring, Int.add_mul_emod_self_right]
  rw [hi1, hi2, hs]

theorem lift_eq_affine_of_mem (v : Fin (m : ℕ) → ℝ) {l : ℤ} {y : ℝ}
    (h1 : (l : ℝ) ≤ y * m) (h2 : y * m ≤ l + 1) : lift v y = affine v l y := by
  rcases eq_or_lt_of_le h2 with h | h
  · have hf : ⌊y * m⌋ = l + 1 := by rw [h]; exact_mod_cast Int.floor_intCast (l + 1)
    unfold lift affine
    rw [hf, h]
    push_cast
    ring
  · have hf : ⌊y * m⌋ = l := Int.floor_eq_iff.mpr ⟨h1, h⟩
    unfold lift
    rw [hf]

theorem continuous_affine (v : Fin (m : ℕ) → ℝ) (l : ℤ) : Continuous (affine v l) := by
  unfold affine
  fun_prop

theorem continuous_lift (v : Fin (m : ℕ) → ℝ) : Continuous (lift v) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  refine continuous_iff_continuousAt.2 fun y => ?_
  set l := ⌊y * m⌋
  have hl1 : (l : ℝ) ≤ y * m := Int.floor_le _
  have hl2 : y * m < l + 1 := Int.lt_floor_add_one _
  refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hl1 with heq | hlt
    · -- `y` is a grid point: on the left `lift = affine (l - 1)`.
      refine ((continuous_affine v (l - 1)).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioc_mem_nhdsLE (show y - 1 / m < y by
          have : 0 < 1 / (m : ℝ) := by positivity
          linarith)] with z hz
        refine lift_eq_affine_of_mem v ?_ ?_
        · have := hz.1
          have h3 : (y - 1 / m) * m = y * m - 1 := by field_simp
          push_cast
          nlinarith [mul_lt_mul_of_pos_right this hm]
        · push_cast
          nlinarith [mul_le_mul_of_nonneg_right hz.2 hm.le]
      · refine lift_eq_affine_of_mem v ?_ ?_ <;> push_cast <;> linarith
    · refine ((continuous_affine v l).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · have hlt' : (l : ℝ) / m < y := by rw [div_lt_iff₀ hm]; exact hlt
        filter_upwards [Ioc_mem_nhdsLE hlt'] with z hz
        refine lift_eq_affine_of_mem v ?_ ?_
        · have := mul_lt_mul_of_pos_right hz.1 hm
          rw [div_mul_cancel₀ _ hm.ne'] at this
          linarith
        · nlinarith [mul_le_mul_of_nonneg_right hz.2 hm.le]
      · exact lift_eq_affine_of_mem v hl1 hl2.le
  · refine ((continuous_affine v l).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · have hlt' : y < ((l : ℝ) + 1) / m := by rw [lt_div_iff₀ hm]; exact hl2
      filter_upwards [Ico_mem_nhdsGE hlt'] with z hz
      refine lift_eq_affine_of_mem v ?_ ?_
      · nlinarith [mul_le_mul_of_nonneg_right hz.1 hm.le]
      · have := mul_lt_mul_of_pos_right hz.2 hm
        rw [div_mul_cancel₀ _ hm.ne'] at this
        linarith
    · exact lift_eq_affine_of_mem v hl1 hl2.le

theorem lift_neg (v : Fin (m : ℕ) → ℝ) (y : ℝ) : lift (-v) y = -lift v y := by
  unfold lift affine
  simp only [Pi.neg_apply]
  ring

/-- One-sided bound: the line interpolation grows at most at rate `L`. -/
theorem lift_le (v : Fin (m : ℕ) → ℝ) {L : ℝ}
    (hv : ∀ l : ℤ, v (idx m (l + 1)) - v (idx m l) ≤ L / m) {a b : ℝ} (hab : a ≤ b) :
    lift v b ≤ lift v a + L * (b - a) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := lift v) (a := a) (b := b)
    (continuous_lift v).continuousOn (B := fun x => lift v a + L * (x - a)) (B' := fun _ => L)
    (by simp) (by fun_prop)
    (fun x _ => by
      have := ((hasDerivAt_id x).sub_const a).const_mul L |>.const_add (lift v a)
      simpa using this.hasDerivWithinAt)
    (fun x _ r hr => by
      set l := ⌊x * m⌋
      have hl1 : (l : ℝ) ≤ x * m := Int.floor_le _
      have hl2 : x * m < l + 1 := Int.lt_floor_add_one _
      have hlt' : x < ((l : ℝ) + 1) / m := by rw [lt_div_iff₀ hm]; exact hl2
      refine Eventually.frequently ?_
      filter_upwards [Ioo_mem_nhdsGT hlt'] with z hz
      have hz1 : (l : ℝ) ≤ z * m := by nlinarith [mul_le_mul_of_nonneg_right hz.1.le hm.le]
      have hz2 : z * m ≤ l + 1 := by
        have := mul_lt_mul_of_pos_right hz.2 hm
        rw [div_mul_cancel₀ _ hm.ne'] at this
        linarith
      rw [slope_def_field, lift_eq_affine_of_mem v hz1 hz2,
        lift_eq_affine_of_mem v hl1 hl2.le]
      have hzx : 0 < z - x := sub_pos.mpr hz.1
      have heq : affine v l z - affine v l x =
          (z - x) * (m * (v (idx m (l + 1)) - v (idx m l))) := by
        unfold affine; ring
      rw [heq, mul_div_cancel_left₀ _ hzx.ne']
      have := hv l
      have h3 : (m : ℝ) * (v (idx m (l + 1)) - v (idx m l)) ≤ L := by
        rw [le_div_iff₀ hm] at this; linarith
      linarith)
  exact key ⟨hab, le_rfl⟩

/-- **Lipschitz bound for the line interpolation.** -/
theorem abs_lift_sub_le (v : Fin (m : ℕ) → ℝ) {L : ℝ}
    (hv : ∀ l : ℤ, |v (idx m (l + 1)) - v (idx m l)| ≤ L / m) (y y' : ℝ) :
    |lift v y - lift v y'| ≤ L * |y - y'| := by
  have h1 : ∀ l : ℤ, v (idx m (l + 1)) - v (idx m l) ≤ L / m := fun l => (abs_le.mp (hv l)).2
  have h2 : ∀ l : ℤ, (-v) (idx m (l + 1)) - (-v) (idx m l) ≤ L / m := fun l => by
    have := (abs_le.mp (hv l)).1
    simp only [Pi.neg_apply]; linarith
  rcases le_total y' y with h | h
  · have a := lift_le v h1 h
    have c := lift_le (-v) h2 h
    rw [lift_neg, lift_neg] at c
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]
    constructor <;> linarith
  · have a := lift_le v h1 h
    have c := lift_le (-v) h2 h
    rw [lift_neg, lift_neg] at c
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]
    constructor <;> linarith

theorem dist_coe_le_abs_sub_add (y y' : ℝ) (n : ℤ) :
    dist (y : Trait) (y' : Trait) ≤ |y - y' - n| := by
  have h1 : ((y : ℝ) : Trait) - (y' : Trait) = ((y - y' - n : ℝ) : Trait) := by
    rw [← AddCircle.coe_sub, show y - y' - n = (y - y') + (-n : ℤ) • (1 : ℝ) by simp; ring,
      AddCircle.coe_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [dist_eq_norm, h1]
  simpa [Real.norm_eq_abs] using
    QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := y - y' - n)

/-- Nearest lifts realize the circle distance. -/
theorem exists_lift_dist (y y' : ℝ) :
    ∃ n : ℤ, |y - (y' + n)| = dist (y : Trait) (y' : Trait) := by
  refine ⟨round (y - y'), ?_⟩
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  congr 1
  simp only [inv_one, one_mul, mul_one]
  ring

/-- **Circle-Lipschitz bound for the interpolation.** -/
theorem abs_interpolate_sub_le_dist (v : Fin (m : ℕ) → ℝ) {L : ℝ}
    (hv : ∀ l : ℤ, |v (idx m (l + 1)) - v (idx m l)| ≤ L / m) (x x' : Trait) :
    |interpolate m v x - interpolate m v x'| ≤ L * dist x x' := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective x'
  obtain ⟨n, hn⟩ := exists_lift_dist y y'
  have hy' : ((y' + n : ℝ) : Trait) = (y' : Trait) := by
    rw [show (y' + n : ℝ) = y' + (n : ℤ) • (1 : ℝ) by simp, AddCircle.coe_add,
      QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have e : interpolate m v (y' : Trait) = lift v (y' + n) := by rw [← hy', interpolate_coe]
  change |interpolate m v (y : Trait) - interpolate m v (y' : Trait)| ≤
    L * dist (y : Trait) (y' : Trait)
  rw [interpolate_coe, e, ← hn]
  exact abs_lift_sub_le v hv y (y' + n)

/-- Adjacent vertices are at circle distance at most `1/m`. -/
theorem dist_trait_idx_succ_le (l : ℤ) :
    dist (trait m (idx m (l + 1))) (trait m (idx m l)) ≤ 1 / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  have hmz : (0 : ℤ) < m := by exact_mod_cast m.pos
  have e1 : ((idx m (l + 1) : ℕ) : ℝ) = (((l + 1) % (m : ℤ) : ℤ) : ℝ) := by
    simp only [idx]
    have := Int.emod_nonneg (l + 1) hmz.ne'
    exact_mod_cast Int.toNat_of_nonneg this
  have e2 : ((idx m l : ℕ) : ℝ) = ((l % (m : ℤ) : ℤ) : ℝ) := by
    simp only [idx]
    have := Int.emod_nonneg l hmz.ne'
    exact_mod_cast Int.toNat_of_nonneg this
  set n : ℤ := (l + 1) / m - l / m
  have key : ((idx m (l + 1) : ℕ) : ℝ) * (1 / m) - ((idx m l : ℕ) : ℝ) * (1 / m) - (-n : ℤ) =
      1 / m := by
    rw [e1, e2, Int.emod_def, Int.emod_def]
    simp only [n]
    push_cast
    field_simp
    ring
  unfold trait spacing
  refine (dist_coe_le_abs_sub_add _ _ (-n)).trans ?_
  rw [key, abs_of_pos (by positivity)]

/-- A discretely circle-Lipschitz vector satisfies the cell bound. -/
theorem cell_bound (v : Fin (m : ℕ) → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hv : ∀ i j, |v i - v j| ≤ L * dist (trait m i) (trait m j)) (l : ℤ) :
    |v (idx m (l + 1)) - v (idx m l)| ≤ L / m :=
  (hv _ _).trans (by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (dist_trait_idx_succ_le l) hL)

end Interpolation

end WantedExt.Biology.HamiltonJacobiLimitWanted
