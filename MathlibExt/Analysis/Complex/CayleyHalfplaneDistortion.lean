/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.Complex.DiskToUpperHalfPlaneCayley

/-!
# Euclidean distortion of the half-plane Cayley map

The real coordinate map in Lebl's half-plane exercise has an exact two-point distance formula
and a sharp Euclidean Lipschitz constant on every closed upper half-plane of nonnegative height.
-/

public section

open Set Metric Complex Filter
open scoped Topology ContDiff

open MathlibExt.Analysis.Complex.DiskToUpperHalfPlaneCayleyWanted

namespace CayleyHalfplaneDistortion

private noncomputable abbrev F (z : ℂ) := (z - I) / (z + I)
private noncomputable abbrev G (w : ℂ) := I * (1 + w) / (1 - w)
private abbrev H := {z : ℂ | 0 < z.im}
private noncomputable abbrev D := ball (0 : ℂ) 1

private theorem denom {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := by
  intro h; have e := congrArg Complex.im h; simp only [add_im, I_im, zero_im] at e; linarith

private theorem other {w : ℂ} (hw : w ∈ D) : 1 - w ≠ 0 := by
  rintro h; obtain rfl := (sub_eq_zero.mp h).symm; simp [D] at hw

private theorem both {z : ℂ} (hz : 0 ≤ z.im) : G (F z) = z := by
  have h₁ := denom hz
  have h₂ : 1 - F z ≠ 0 := by
    intro h; have he := (div_eq_iff h₁).mp (sub_eq_zero.mp h).symm
    have hi : I = 0 := by linear_combination -he / 2
    exact I_ne_zero hi
  unfold G; apply (div_eq_iff h₂).mpr; unfold F; field_simp; ring

private theorem reverse {w : ℂ} (hw : w ∈ D) (hG : G w ∈ H) : F (G w) = w := by
  have h₁ := other hw
  apply (div_eq_iff (denom hG.le)).mpr; unfold G; field_simp; ring

/-- **Smooth half-plane to disk coordinates and their inverse.**
For $z=x+iy$ with $y>0$, the map $F(z)=(z-i)/(z+i)$ has real coordinates
$(x^2+y^2-1,-2x)/(x^2+(y+1)^2)$. It maps the upper half-plane bijectively onto the open unit
disk. Its inverse there is $G(w)=i(1+w)/(1-w)$, and both maps are smooth over the reals on
their respective domains.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.9, p. 59, with the forward map in real coordinates and $C^1$ regularity in
both directions. The inverse formula and smoothness of all orders are derived here; the disk
bijection uses the existing Cayley map after negating the disk coordinate. -/
theorem coordinate_equivalence :
    let f := fun z : ℂ => (z - I) / (z + I)
    let g := fun w : ℂ => I * (1 + w) / (1 - w)
    let U := {z : ℂ | 0 < z.im}
    let B := ball (0 : ℂ) 1
    BijOn f U B ∧ LeftInvOn g f U ∧ RightInvOn g f B ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g B ∧
      ∀ z ∈ U, (f z).re = (z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + (z.im + 1) ^ 2) ∧
        (f z).im = -2 * z.re / (z.re ^ 2 + (z.im + 1) ^ 2) := by
  have hφ := bijOn_cayley_ball_upperHalfPlane _ rfl
  have hn {w : ℂ} (hw : w ∈ D) : -w ∈ D := by simpa [D] using hw
  have hG : MapsTo G D H := fun w hw => by simpa [G, sub_eq_add_neg] using hφ.mapsTo (hn hw)
  have hF : MapsTo F H D := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := hφ.surjOn hz
    have e := reverse (hn hu) (hG (hn hu))
    have eid : I * (1 - u) / (1 + u) = G (-u) := by simp [G, sub_eq_add_neg]
    change F (I * (1 - u) / (1 + u)) ∈ D
    rw [eid, e]; exact hn hu
  have hleft : LeftInvOn G F H := fun _ hz => both hz.le
  refine ⟨⟨hF, hleft.injOn,
    fun w hw => ⟨G w, hG hw, reverse hw (hG hw)⟩⟩, fun z hz => both hz.le,
    fun w hw => reverse hw (hG hw), ?_, ?_, ?_⟩
  · apply ContDiffOn.restrict_scalars ℝ (𝕜' := ℂ)
    exact (contDiffOn_id.sub contDiffOn_const).div (contDiffOn_id.add contDiffOn_const)
      (fun z (hz : z ∈ H) => denom hz.le)
  · apply ContDiffOn.restrict_scalars ℝ (𝕜' := ℂ)
    exact (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_id)).div
      (contDiffOn_const.sub contDiffOn_id) (fun w hw => other hw)
  · intro z _
    have hn : normSq (z + I) = z.re ^ 2 + (z.im + 1) ^ 2 := by simp [normSq_apply, sq]
    constructor <;> simp only [div_re, div_im, hn, sub_re, sub_im, add_re, add_im, I_re, I_im,
      sub_zero, add_zero] <;> ring

/-- **Exact two-point distortion of the half-plane Cayley map.**
For $z,w$ in the closed upper half-plane and $F(z)=(z-i)/(z+i)$, the Euclidean distance
between $F(z)$ and $F(w)$ is $2|z-w|/(|z+i|\,|w+i|)$, including when the points coincide.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.9, p. 59, gives the coordinate map on the open upper half-plane. This distance identity
and its extension to the real boundary are derived here. -/
theorem dist_image {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    dist ((z - I) / (z + I)) ((w - I) / (w + I)) = 2 * dist z w / (‖z + I‖ * ‖w + I‖) := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : (z - I) / (z + I) - (w - I) / (w + I) = 2 * I * (z - w) / ((z + I) * (w + I)) := by
    field_simp [denom hz, denom hw]; ring
  rw [he]; simp

private theorem denom_bound {b : ℝ} {z : ℂ} (hz : b ≤ z.im) : b + 1 ≤ ‖z + I‖ := by
  have H := abs_im_le_norm (z + I)
  rw [add_im, I_im] at H; exact (add_le_add_left hz 1).trans ((le_abs_self _).trans H)

/-- **Best Lipschitz constant on a closed horizontal half-plane.**
Let $b\ge0$. The smallest real $L$ for which the map $F(z)=(z-i)/(z+i)$ satisfies
$|F(z)-F(w)|\le L|z-w|$ whenever $\operatorname{Im}z,\operatorname{Im}w\ge b$ is
$2/(1+b)^2$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.9, p. 59, poses the disk correspondence, not a Lipschitz estimate. The optimal constant on
the horizontal half-planes, including the boundary height zero, is derived here. -/
theorem isLeast_lipschitz {b : ℝ} (hb : 0 ≤ b) :
    IsLeast {L : ℝ | ∀ z w : ℂ, b ≤ z.im → b ≤ w.im →
      dist ((z - I) / (z + I)) ((w - I) / (w + I)) ≤ L * dist z w} (2 / (b + 1) ^ 2) := by
  have hp : 0 < b + 1 := by linarith
  refine ⟨fun z w hz hw => ?_, fun L hL => ?_⟩
  · rw [dist_image (hb.trans hz) (hb.trans hw), div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp)
    rw [sq]; exact mul_le_mul (denom_bound hz) (denom_bound hw) hp.le (norm_nonneg _)
  · have h (t : ℝ) (ht : 0 < t) : 2 ≤ L * ((b + 1) * (b + t + 1)) := by
      let z : ℂ := ↑b * I
      let w : ℂ := ↑(b + t) * I
      have hz : z.im = b := by simp [z]
      have hw : w.im = b + t := by simp [w]
      have hd : 0 < dist z w := dist_pos.mpr (fun he => by
        have e := congrArg Complex.im he; rw [hz, hw] at e; linarith)
      have hz' : ‖z + I‖ = b + 1 := by
        change ‖(b : ℂ) * I + I‖ = _
        rw [← add_one_mul, norm_mul, norm_I, mul_one, ← ofReal_one, ← ofReal_add, norm_real]
        exact abs_of_pos hp
      have hw' : ‖w + I‖ = b + t + 1 := by
        change ‖((b + t : ℝ) : ℂ) * I + I‖ = _
        rw [← add_one_mul, norm_mul, norm_I, mul_one, ← ofReal_one, ← ofReal_add, norm_real]
        exact abs_of_pos (by linarith)
      have H := hL z w hz.ge (hw ▸ (by linarith : b ≤ b + t))
      rw [dist_image (hz ▸ hb) (hw ▸ (by linarith : 0 ≤ b + t)), hz', hw',
        div_le_iff₀ (mul_pos hp (by linarith))] at H
      exact (le_of_mul_le_mul_right (by linarith only [H] :
        2 * dist z w ≤ (L * ((b + 1) * (b + t + 1))) * dist z w) hd)
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 ≤ L * ((b + 1) * (b + t + 1)) :=
      by filter_upwards [self_mem_nhdsWithin] with t ht using h t ht
    have H := le_of_tendsto_of_tendsto (g := fun t : ℝ => L * ((b + 1) * (b + t + 1)))
      tendsto_const_nhds (show Continuous (fun t : ℝ => L * ((b + 1) * (b + t + 1))) by fun_prop
        ).continuousWithinAt.tendsto he
    rw [div_le_iff₀ (sq_pos_of_pos hp)]; simpa only [add_zero, sq] using H

end CayleyHalfplaneDistortion
