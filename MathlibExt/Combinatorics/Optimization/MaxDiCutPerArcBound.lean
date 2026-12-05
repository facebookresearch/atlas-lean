/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Optimization.MaxDiCutRelaxation
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# The MAX-DICUT per-arc bound

Goemans and Williamson, *J. ACM* 42(6) (1995), §7.3, Lemma 7.3.2 (p. 1139).
We reduce the sum of cosines of the three angles to an equilateral or flat triangle
at the same perimeter. The equilateral case uses the definition of `beta`, and the
flat case uses only the upper bound `beta ≤ 4 / 5`.
-/

namespace MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut

open Real Set

private theorem cos_two_pi_div_three : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = 2 * (π / 3) by ring, cos_two_mul, cos_pi_div_three]
  norm_num

private theorem cos_beta_endpoint : cos (arccos (-(1 / 3 : ℝ))) = -(1 / 3) :=
  cos_arccos (by norm_num) (by norm_num)

private theorem betaRatio_nonneg {t : ℝ} (ht : t ∈ betaDomain) : 0 ≤ betaRatio t := by
  have hcos := cos_lt_cos_of_nonneg_of_le_pi ht.1 (arccos_le_pi _) ht.2
  rw [cos_beta_endpoint] at hcos
  have hden : 0 < 1 + 3 * cos t := by linarith
  have ht' : arccos (-(1 / 3 : ℝ)) ≤ 2 * π / 3 := by
    by_contra! h
    have := cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2 * π / 3)
      (arccos_le_pi _) h
    rw [cos_beta_endpoint, cos_two_pi_div_three] at this
    norm_num at this
  have hnum : 0 ≤ 2 * π - 3 * t := by linarith [ht.2]
  unfold betaRatio
  positivity

private theorem betaRatio_bddBelow : BddBelow (betaRatio '' betaDomain) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact betaRatio_nonneg ht

private theorem beta_bounds : 0 ≤ beta ∧ beta ≤ 4 / 5 := by
  have hmem : π / 3 ∈ betaDomain := by
    refine ⟨by positivity, ?_⟩
    by_contra! h
    have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg (-(1 / 3 : ℝ)))
      (by linarith [pi_pos] : π / 3 ≤ π) h
    rw [cos_pi_div_three, cos_beta_endpoint] at this
    norm_num at this
  have hvalue : betaRatio (π / 3) = 4 / 5 := by
    unfold betaRatio
    rw [cos_pi_div_three]
    field_simp
    ring
  have hb : (4 / 5 : ℝ) ∈ betaRatio '' betaDomain := ⟨_, hmem, hvalue⟩
  exact ⟨le_csInf ⟨_, hb⟩ (fun _ ⟨_, ht, ht'⟩ ↦ ht' ▸ betaRatio_nonneg ht),
    csInf_le betaRatio_bddBelow hb⟩

private theorem equilateral_bound {t : ℝ} (ht : 0 ≤ t) (ht' : 3 * t ≤ 2 * π) :
    beta * ((1 + 3 * cos t) / 4) ≤ 1 - 3 * t / (2 * π) := by
  by_cases h : t < arccos (-(1 / 3 : ℝ))
  · have hden : 0 < 1 + 3 * cos t := by
      have := cos_lt_cos_of_nonneg_of_le_pi ht (arccos_le_pi _) h
      rw [cos_beta_endpoint] at this
      linarith
    have hb : beta ≤ betaRatio t := csInf_le betaRatio_bddBelow ⟨t, ⟨ht, h⟩, rfl⟩
    calc
      beta * ((1 + 3 * cos t) / 4) ≤ betaRatio t * ((1 + 3 * cos t) / 4) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 1 - 3 * t / (2 * π) := by
        unfold betaRatio
        field_simp [hden.ne']
        ring
  · have hc := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg (-(1 / 3 : ℝ)))
        (by linarith [pi_pos] : t ≤ π) (le_of_not_gt h)
    rw [cos_beta_endpoint] at hc
    exact (mul_nonpos_of_nonneg_of_nonpos beta_bounds.1 (by linarith)).trans
      (by rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < 2 * π), one_mul]; exact ht')

-- An upper Taylor bound for sine with a rational cubic coefficient on the interval needed below.
private theorem sin_le_cubic {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 4 / 3) :
    sin t ≤ t - 3 / 20 * t ^ 3 := by
  have hcos : ∀ x : ℝ, 0 ≤ x → cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    intro x hx
    have hm : MonotoneOn (fun y : ℝ ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (f' := fun y ↦ sin y - (y - y ^ 3 / 6))
      · fun_prop
      · intro y _
        convert ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub
          (hasDerivAt_cos y) |>.hasDerivWithinAt using 1
        ring
      · intro y hy
        rw [interior_Ici] at hy
        exact sub_nonneg.mpr (sin_ge_sub_cube hy.le)
    have := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx) hx
    simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
      zero_div, sub_zero, add_zero, cos_zero, sub_self] at this
    linarith
  have hm : MonotoneOn (fun y : ℝ ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - sin y) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
    · fun_prop
    · intro y _
      convert ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub
        (hasDerivAt_sin y)).hasDerivWithinAt using 1
      · funext z
        simp only [id, Pi.sub_apply, Pi.add_apply]
      · ring
    · intro y hy
      rw [interior_Ici] at hy
      exact sub_nonneg.mpr (hcos y hy.le)
  have hs := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show t ∈ Ici 0 from ht) ht
  simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 5 ≠ 0),
    zero_div, sub_zero, add_zero, sin_zero] at hs
  have ht2 : t ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right ht2 (show 0 ≤ t ^ 3 by positivity)]

private theorem sin_mul_one_add_sin_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π / 2) :
    sin t * (1 + sin t) ≤ 5 / π * t := by
  have hsin := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
  have hquot : (19 / 12 : ℝ) ≤ 5 / π := by
    rw [le_div_iff₀ pi_pos]
    linarith [pi_lt_d2]
  apply le_trans _ (mul_le_mul_of_nonneg_right hquot ht)
  rcases le_or_gt t (4 / 3) with hsmall | hlarge
  · let p : ℝ := t - 3 / 20 * t ^ 3
    have hsp : sin t ≤ p := sin_le_cubic ht hsmall
    have hpoly : (1 - 3 / 20 * t ^ 2) * (1 + p) ≤ 19 / 12 := by
      have ht2 : t ^ 2 ≤ 2 * t := by nlinarith [mul_nonneg ht (show 0 ≤ 2 - t by linarith)]
      have ht3 : t ^ 3 ≤ 4 * t := by
        nlinarith [mul_nonneg ht (sub_nonneg.mpr ht2), mul_nonneg ht (show 0 ≤ 2 - t by linarith)]
      have hfactor : 0 ≤ 93 / 400 * t - 9 / 200 * t ^ 2 - 9 / 400 * t ^ 3 := by
        linarith
      have hrem := mul_nonneg (sq_nonneg (t - 1)) hfactor
      have hquad : 0 ≤ 13 / 1200 + 7 / 80 * (t - 1) + 33 / 50 * (t - 1) ^ 2 := by
        nlinarith only [sq_nonneg (t - 1 + 35 / 528)]
      dsimp [p]
      nlinarith only [hrem, hquad]
    calc
      sin t * (1 + sin t) ≤ p * (1 + p) :=
        mul_le_mul hsp (by linarith) (by linarith) (hsin.trans hsp)
      _ = ((1 - 3 / 20 * t ^ 2) * (1 + p)) * t := by dsimp [p]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpoly ht
  · calc
      sin t * (1 + sin t) ≤ 1 * 2 :=
        mul_le_mul (sin_le_one _) (by linarith [sin_le_one t]) (by linarith) zero_le_one
      _ ≤ _ := by linarith

private theorem flat_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    beta * ((1 + 2 * cos x + cos (2 * x)) / 4) ≤ 1 - 4 * x / (2 * π) := by
  have hc := cos_nonneg_of_mem_Icc (show x ∈ Icc (-(π / 2)) (π / 2) from
    ⟨by linarith [pi_pos], hx'⟩)
  have hsin := sin_mul_one_add_sin_le (show 0 ≤ π / 2 - x by linarith)
    (show π / 2 - x ≤ π / 2 by linarith)
  rw [sin_pi_div_two_sub] at hsin
  rw [cos_two_mul, show (1 + 2 * cos x + (2 * cos x ^ 2 - 1)) / 4 =
    cos x * (1 + cos x) / 2 by ring]
  calc
    _ ≤ 4 / 5 * (cos x * (1 + cos x) / 2) :=
      mul_le_mul_of_nonneg_right beta_bounds.2 (by positivity)
    _ ≤ 4 / 5 * ((5 / π * (π / 2 - x)) / 2) := by gcongr
    _ = _ := by field_simp; ring

-- Averaging `a` and `b` does not decrease their cosine sum when `cos ((a + b) / 2)` is
-- nonnegative, as it is for nonnegative angles with `a + b ≤ π`.
private theorem cos_pair_le {a b : ℝ} (h : 0 ≤ cos ((a + b) / 2)) :
    cos a + cos b ≤ 2 * cos ((a + b) / 2) := by
  set x := (a + b) / 2 with hx
  set y := (a - b) / 2 with hy
  have ha : a = x + y := by rw [hx, hy]; ring
  have hb : b = x - y := by rw [hx, hy]; ring
  calc
    cos a + cos b = 2 * cos x * cos y := by
      rw [ha, hb, cos_add, cos_sub]
      ring
    _ ≤ 2 * cos x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (cos_le_one y) (by positivity)

-- Moving the largest angle from the mean towards half the perimeter cannot
-- give a larger cosine sum than at one of those endpoints. The derivative
-- has the sign of `-cos ((p + z) / 4)` once `z ≥ p / 3`.
private theorem cos_sum_le_endpoints {p c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2 * π)
    (hc : p / 3 ≤ c) (hc' : c ≤ p / 2) :
    2 * cos ((p - c) / 2) + cos c ≤
      max (3 * cos (p / 3)) (2 * cos (p / 4) + cos (p / 2)) := by
  let f : ℝ → ℝ := fun z ↦ 2 * cos ((p - z) / 2) + cos z
  have hd (z : ℝ) : HasDerivAt f
      (-2 * cos ((p + z) / 4) * sin ((3 * z - p) / 4)) z := by
    have h := (((hasDerivAt_cos ((p - z) / 2)).comp z
      (((hasDerivAt_id z).const_sub p).div_const 2)).const_mul 2).add (hasDerivAt_cos z)
    have htrig : sin ((p - z) / 2) - sin z =
        -2 * cos ((p + z) / 4) * sin ((3 * z - p) / 4) := by
      set s := (p + z) / 4 with hs
      set t := (3 * z - p) / 4 with ht
      rw [show (p - z) / 2 = s - t by rw [hs, ht]; ring,
        show z = s + t by rw [hs, ht]; ring, sin_sub, sin_add]
      ring
    convert h using 1
    · rfl
    · rw [← htrig]
      simp only [neg_mul, mul_neg, ← mul_assoc]
      ring
  have hlo : f (p / 3) = 3 * cos (p / 3) := by
    dsimp only [f]
    rw [show (p - p / 3) / 2 = p / 3 by ring]
    ring
  have hhi : f (p / 2) = 2 * cos (p / 4) + cos (p / 2) := by
    dsimp only [f]
    rw [show (p - p / 2) / 2 = p / 4 by ring]
  have hs {z : ℝ} (hz : p / 3 ≤ z) (hz' : z ≤ p / 2) :
      0 ≤ sin ((3 * z - p) / 4) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  change f c ≤ _
  rw [← hlo, ← hhi]
  rcases le_or_gt (p + c) (2 * π) with hl | hr
  · apply le_max_of_le_left
    have hm : AntitoneOn f (Icc (p / 3) c) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := fun z ↦ -2 * cos ((p + z) / 4) * sin ((3 * z - p) / 4))
      · exact (continuous_iff_continuousAt.mpr fun z ↦ (hd z).continuousAt).continuousOn
      · exact fun z _ ↦ (hd z).hasDerivWithinAt
      · intro z hz
        have hz' : z ∈ Icc (p / 3) c := interior_subset hz
        have hcos := cos_nonneg_of_mem_Icc (show (p + z) / 4 ∈ Icc (-(π / 2)) (π / 2) from
          ⟨by linarith [hz'.1, pi_pos], by linarith [hz'.2]⟩)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hs hz'.1 (hz'.2.trans hc'))
    exact hm ⟨le_rfl, hc⟩ ⟨hc, le_rfl⟩ hc
  · apply le_max_of_le_right
    have hm : MonotoneOn f (Icc c (p / 2)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := fun z ↦ -2 * cos ((p + z) / 4) * sin ((3 * z - p) / 4))
      · exact (continuous_iff_continuousAt.mpr fun z ↦ (hd z).continuousAt).continuousOn
      · exact fun z _ ↦ (hd z).hasDerivWithinAt
      · intro z hz
        have hz' : z ∈ Icc c (p / 2) := interior_subset hz
        have hcos := cos_nonpos_of_pi_div_two_le_of_le
          (show π / 2 ≤ (p + z) / 4 by linarith [hz'.1]) (by linarith [hz'.2, pi_pos])
        exact mul_nonneg (by linarith) (hs (hc.trans hz'.1) hz'.2)
    exact hm ⟨le_rfl, hc'⟩ ⟨hc', le_rfl⟩ hc'

private theorem angle_triple_bound_of_largest {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbc : b ≤ c) (hc : c ≤ a + b) (hp : a + b + c ≤ 2 * π) :
    beta * ((1 + cos a + cos b + cos c) / 4) ≤ 1 - (a + b + c) / (2 * π) := by
  let p := a + b + c
  have h0 : 0 ≤ p := by dsimp only [p]; linarith
  have hlc : p / 3 ≤ c := by dsimp only [p]; linarith
  have hrc : c ≤ p / 2 := by dsimp only [p]; linarith
  let l := 3 * cos (p / 3)
  let r := 2 * cos (p / 4) + cos (p / 2)
  have hsum : cos a + cos b + cos c ≤ max l r := by
    rcases le_or_gt (a + b) π with hab | hab
    · have hpair : cos a + cos b ≤ 2 * cos ((p - c) / 2) := by
        rw [show p - c = a + b by dsimp only [p]; ring]
        exact cos_pair_le (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩)
      exact (add_le_add_left hpair (cos c)).trans (cos_sum_le_endpoints h0 hp hlc hrc)
    · -- When even the smallest pair sums to more than π, all three factors
      -- in the product-to-sum identity are nonpositive.
      have hcos {s : ℝ} (hs : π ≤ s) (hs' : s ≤ 2 * π) : cos (s / 2) ≤ 0 :=
        cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos])
      have hc0 : 0 ≤ c := ha.trans hac
      have hprod := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (hcos (s := a + b) hab.le (by linarith))
          (hcos (s := a + c) (by linarith) (by linarith)))
        (hcos (s := b + c) (by linarith) (by linarith))
      have heq : cos a + cos b + cos c + cos p =
          4 * (cos ((a + b) / 2) * cos ((a + c) / 2) * cos ((b + c) / 2)) := by
        set x := (a + b) / 2 with hx
        set y := (a + c) / 2 with hy
        set z := (b + c) / 2 with hz
        rw [show a = x + y - z by rw [hx, hy, hz]; ring,
          show b = x - y + z by rw [hx, hy, hz]; ring,
          show c = -(x - y - z) by rw [hx, hy, hz]; ring,
          show p = x + y + z by dsimp only [p]; rw [hx, hy, hz]; ring,
          cos_neg]
        simp only [cos_add, cos_sub, sin_add, sin_sub]
        ring
      have hstep : cos a + cos b + cos c ≤ cos (p - π) := by
        rw [cos_sub, cos_pi, sin_pi]
        linarith
      have hz : p / 3 ≤ p - π := by dsimp only [p] at *; linarith
      have hz' : p - π ≤ p / 2 := by linarith [show p ≤ 2 * π from hp]
      have hend := cos_sum_le_endpoints h0 hp hz hz'
      rw [show (p - (p - π)) / 2 = π / 2 by ring, cos_pi_div_two, mul_zero, zero_add] at hend
      exact hstep.trans hend
  change _ ≤ 1 - p / (2 * π)
  calc
    _ ≤ beta * ((1 + max l r) / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) beta_bounds.1
    _ ≤ _ := by
      rcases le_total l r with h | h
      · rw [max_eq_right h]
        have hf := flat_bound (x := p / 4) (by positivity) (by linarith)
        dsimp only [r]
        rw [show 2 * (p / 4) = p / 2 by ring, show 4 * (p / 4) = p by ring] at hf
        convert hf using 1
        ring
      · rw [max_eq_left h]
        have he := equilateral_bound (t := p / 3) (by positivity) (by linarith)
        convert he using 1
        ring

private theorem angle_triple_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hta : a ≤ b + c) (htb : b ≤ a + c) (htc : c ≤ a + b) (hp : a + b + c ≤ 2 * π) :
    beta * ((1 + cos a + cos b + cos c) / 4) ≤ 1 - (a + b + c) / (2 * π) := by
  rcases le_total a c with hac | hca
  · rcases le_total b c with hbc | hcb
    · exact angle_triple_bound_of_largest ha hb hac hbc htc hp
    · have h := angle_triple_bound_of_largest ha hc (hac.trans hcb) hcb htb (by linarith)
      convert h using 1 <;> ring
  · rcases le_total b a with hba | hab
    · have h := angle_triple_bound_of_largest hb hc hba hca hta (by linarith)
      convert h using 1 <;> ring
    · have h := angle_triple_bound_of_largest ha hc hab (hca.trans hab) htb (by linarith)
      convert h using 1 <;> ring

open InnerProductGeometry

/-- Goemans–Williamson Lemma 7.3.2 (p. 1139), applied to the reference vector, the tail vector,
and the negative of the head vector. This is a per-arc inequality, not a ratio; it also states
the bound when the arc's relaxation contribution is zero or negative. -/
public theorem beta_mul_arcScore_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r u v : E) (hr : ‖r‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    beta * arcScore (inner ℝ r u) (inner ℝ r v) (inner ℝ u v) ≤
      1 - (Real.arccos (inner ℝ r u) + Real.arccos (-(inner ℝ r v)) +
        Real.arccos (-(inner ℝ u v))) / (2 * Real.pi) := by
  have hru := angle_le_angle_add_angle r (-v) u
  rw [angle_comm (-v) u] at hru
  have hrv := angle_le_angle_add_angle r u (-v)
  have huv := angle_le_angle_add_angle u r (-v)
  rw [angle_comm u r] at huv
  have hp := angle_le_angle_add_angle r (-u) (-v)
  rw [angle_neg_right r u, angle_neg_left u (-v)] at hp
  have h := angle_triple_bound (angle_nonneg r u) (angle_nonneg r (-v)) (angle_nonneg u (-v))
    hru hrv huv (by linarith)
  rw [cos_angle r u, cos_angle r (-v), cos_angle u (-v)] at h
  simp only [angle, norm_neg, hr, hu, hv, mul_one, div_one, inner_neg_right] at h
  unfold arcScore
  exact h

end MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut
