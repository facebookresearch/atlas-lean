/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.DiscPlaneWave
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distance and coverage of the boundary chart -/

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate UpperHalfPlane

namespace Complex.UnitDisc

private theorem add_I_ne (z : ℍ) : (z : ℂ) + I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [add_im, I_im, zero_im, UpperHalfPlane.coe_im] at hi
  linarith [z.im_pos]

/-- The upper half-plane chart of the disc that sends `i` to zero and infinity to the chosen
unit boundary point `b` sends a half-plane point `z` to `b(z−i)/(z+i)`.
Sources: the Cayley transform, S. Helgason, *Groups and Geometric Analysis* (2000), Ch. I;
curvature convention as in P. Chossat (2020), §5.1, doi:10.1186/s13408-020-0079-y. -/
def boundaryChart (b : Circle) (z : ℍ) : UnitDisc :=
  mk ((b : ℂ) * (((z : ℂ) - I) / (z + I))) <| by
    rw [norm_mul, Circle.norm_coe, one_mul, norm_div, div_lt_one (norm_pos_iff.mpr (add_I_ne z))]
    have h : normSq ((z : ℂ) - I) < normSq ((z : ℂ) + I) := by
      simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im, UpperHalfPlane.coe_im]
      nlinarith [z.im_pos]
    simp only [normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg ((z : ℂ) - I), norm_nonneg ((z : ℂ) + I)]

/-- For a point `z` of the upper half-plane and unit boundary point `b`, the unit-disc
Poisson kernel at the image of `z` under the boundary chart, evaluated at `b`, is `Im z`.
Sources: derived here from the Cayley transform and the unit-disc Poisson kernel formula;
P. Chossat (2020), §5.1, doi:10.1186/s13408-020-0079-y (horocyclic height). -/
theorem poissonKernel_boundaryChart (b : Circle) (z : ℍ) :
    poissonKernel 0 (boundaryChart b z) b = z.im := by
  let p : ℂ := boundaryChart b z
  have hb : (b : ℂ) ≠ p := fun h ↦ (boundaryChart b z).norm_ne_one
    ((congrArg norm h).symm.trans (Circle.norm_coe b))
  have he : p * ((z : ℂ) + I) = (b : ℂ) * (z - I) := by
    change ((b : ℂ) * (_ / _)) * _ = _
    rw [mul_assoc, div_mul_cancel₀ _ (add_I_ne z)]
  have hk : ((b : ℂ) + p) / (b - p) = -I * z := by
    apply (div_eq_iff (sub_ne_zero.mpr hb)).2
    linear_combination -I * he + (p + (b : ℂ)) * I_sq
  simp only [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel,
    sub_zero]
  change (((b : ℂ) + p) / (b - p)).re = z.im
  rw [hk]
  simp [mul_re]

/-- The boundary wave in a chart directed at `b` is `exp((iρ+1/2) log(Im z))`, for every
complex parameter `ρ`, unit point `b` and upper half-plane point `z`.
Sources: P. Chossat (2020), Eq. (23) and §5.1, doi:10.1186/s13408-020-0079-y. -/
theorem horocyclicWave_boundaryChart (ρ : ℂ) (b : Circle) (z : ℍ) :
    horocyclicWave ρ b (boundaryChart b z) = exp ((I * ρ + 1 / 2) * Real.log z.im) := by
  rw [horocyclicWave, poissonKernel_boundaryChart]

/-- For every unit boundary point `b`, the Cayley chart pointing at `b` covers the entire open
unit disc. Its preimage of `z` is `i(1+q)/(1−q)` for `q=z/b`.
Sources: the Cayley transform, S. Helgason, *Groups and Geometric Analysis* (2000), Ch. I;
P. Chossat (2020), §5.1, doi:10.1186/s13408-020-0079-y (disc normalization). -/
theorem boundaryChart_surjective (b : Circle) : Function.Surjective (boundaryChart b) := by
  intro z
  let q := (z : ℂ) / b
  have hq : ‖q‖ < 1 := by simpa [q, norm_div] using z.norm_lt_one
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ hq.ne (by rw [← h, norm_one])
  let H := (1 + q) / (1 - q)
  have hH : 0 < H.re := by
    have h := poissonKernel_pos (mk q hq) (1 : Circle)
    simpa [poissonKernel_eq_re_herglotzRieszKernel, herglotzRieszKernel, H] using h
  let p : ℍ := ⟨I * H, by simpa [mul_im] using hH⟩
  refine ⟨p, coe_injective ?_⟩
  change (b : ℂ) * (((p : ℂ) - I) / (p + I)) = z
  have he : H * (1 - q) = 1 + q := div_mul_cancel₀ _ hne
  have hQ : ((p : ℂ) - I) / (p + I) = q := by
    apply (div_eq_iff (add_I_ne p)).2
    change I * H - I = q * (I * H + I)
    linear_combination I * he
  rw [hQ, mul_comm, div_mul_cancel₀ _ b.coe_ne_zero]

/-- For either half-plane point `p,q` and any unit boundary direction `b`, the disc distance
`2 artanh |(z−w)/(1−conj(z)w)|` between their Cayley images equals Mathlib's hyperbolic
distance between `p` and `q` on the upper half-plane.
Sources: J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., §4.5; derived here by
the Cayley transform, with the metric preceding Proposition 1 of P. Chossat (2020),
doi:10.1186/s13408-020-0079-y. -/
theorem poincareDistance_boundaryChart (b : Circle) (p q : ℍ) :
    poincareDistance (boundaryChart b p) (boundaryChart b q) = dist p q := by
  let U : ℂ := p
  let V : ℂ := q
  let a := (U - I) / (U + I)
  let d := (V - I) / (V + I)
  have hu : a * (U + I) = U - I := div_mul_cancel₀ _ (add_I_ne p)
  have hv : d * (V + I) = V - I := div_mul_cancel₀ _ (add_I_ne q)
  have hcu : conj a * (conj U - I) = conj U + I := by
    simpa only [map_mul, map_add, map_sub, conj_I, ← sub_eq_add_neg, sub_neg_eq_add] using
      congrArg conj hu
  have hn : (a - d) * ((U + I) * (V + I)) = (2 * I) * (U - V) := by
    calc
      _ = (a * (U + I)) * (V + I) - (d * (V + I)) * (U + I) := by ring
      _ = _ := by rw [hu, hv]; ring
  have hd : (1 - conj a * d) * ((conj U - I) * (V + I)) = (2 * I) * (conj U - V) := by
    calc
      _ = (conj U - I) * (V + I) - (conj a * (conj U - I)) * (d * (V + I)) := by ring
      _ = _ := by rw [hcu, hv]; ring
  have hnorm : ‖conj U - I‖ = ‖U + I‖ := by
    simpa only [map_add, conj_I, ← sub_eq_add_neg] using norm_conj (U + I)
  have hnorm' : ‖conj U - V‖ = ‖U - conj V‖ := by
    simpa only [map_sub, conj_conj] using norm_conj (U - conj V)
  have hnn := congrArg norm hn
  have hdd := congrArg norm hd
  simp only [norm_mul] at hnn hdd
  rw [hnorm, hnorm'] at hdd
  have hfac : ‖U + I‖ * ‖V + I‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr (add_I_ne p))
      (norm_ne_zero_iff.mpr (add_I_ne q))
  have hconst : ‖(2 : ℂ)‖ * ‖I‖ ≠ 0 := by norm_num
  have hc : ‖a - d‖ / ‖1 - conj a * d‖ = ‖U - V‖ / ‖U - conj V‖ := by
    rw [← mul_div_mul_right ‖a - d‖ ‖1 - conj a * d‖ hfac, hnn, hdd,
      mul_div_mul_left _ _ hconst]
  have hb : conj (b : ℂ) * b = 1 := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_mul_cancel₀ b.coe_ne_zero]
  have hrot : conj ((b : ℂ) * a) * (b * d) = conj a * d := by
    rw [map_mul, show conj (b : ℂ) * conj a * (b * d) =
      (conj (b : ℂ) * b) * (conj a * d) by ring, hb, one_mul]
  change 2 * Real.artanh ‖((b : ℂ) * a - b * d) / (1 - conj ((b : ℂ) * a) * (b * d))‖ = _
  rw [hrot, ← mul_sub, norm_div, norm_mul, Circle.norm_coe, one_mul, hc]
  change 2 * Real.artanh (dist (p : ℂ) q / dist (p : ℂ) (conj (q : ℂ))) = _
  rw [← UpperHalfPlane.tanh_half_dist, Real.artanh_tanh]
  ring

end Complex.UnitDisc
