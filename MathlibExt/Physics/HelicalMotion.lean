/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension


/-!
# Helical motion of a charge in a uniform magnetic field

For a nonzero charge, positive mass and limiting speed, and a constant nonzero magnetic field,
a twice continuously differentiable subluminal trajectory satisfying the relativistic Lorentz
equation has constant speed, Lorentz factor and longitudinal velocity. Its perpendicular velocity
rotates with the stated angular velocity. The trajectory has the stated helix center, radius and
frequency when its initial perpendicular velocity is nonzero, and is uniform along the field when
that velocity is zero. Constancy of squared momentum gives constancy of squared speed;
cross-product identities then construct the center.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 29-1, Eq. (29.1), and Section 29-2.
-/

open Matrix Real

private lemma dot_deriv {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  simpa [dotProduct, Finset.sum_add_distrib, Function.comp_def] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (((ContinuousLinearMap.proj i).hasFDerivAt.comp t hf.hasFDerivAt).hasDerivAt).mul
        (((ContinuousLinearMap.proj i).hasFDerivAt.comp t hg.hasFDerivAt).hasDerivAt))

private lemma gamma_square {a : ℝ} (ha : 0 < a) :
    (a ^ (-1 / 2 : ℝ)) ^ 2 = a⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num [Real.rpow_neg_one]

private lemma cross_deriv {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (b : Fin 3 → ℝ) :
    HasDerivAt (fun s => f s ⨯₃ b) (f' ⨯₃ b) t := by
  simpa [Function.comp_def] using
    (((crossProduct.flip b).toContinuousLinearMap.hasFDerivAt).comp t hf.hasFDerivAt).hasDerivAt

private lemma sqrt_dot_smul (a : ℝ) (w : Fin 3 → ℝ) :
    √((a • w) ⬝ᵥ (a • w)) = |a| * √(w ⬝ᵥ w) := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

namespace MathlibExt.Physics

/-- Let `q ≠ 0`, `m > 0`, `c > 0` and a constant magnetic field `B ≠ 0` in `ℝ³`, written
`Fin 3 → ℝ`,
with `|w| = √(w ⬝ᵥ w)` and `b = |B|⁻¹ • B`. Let `x : ℝ → ℝ³` be `C²` with velocity `v = deriv x` and
`|v t| < c` for all `t`, and let it solve the relativistic Lorentz equation without electric field,
`d/dt (γ t * m • v t) = q • (v t × B)`, with `γ t = (1 - |v t| ^ 2 / c ^ 2) ^ (-1 / 2)`.
Then `|v|`, `γ` and `v ⬝ᵥ b` are constant. With `Ω = -(q / (γ 0 * m)) • B` and the perpendicular
velocity `v⊥ t = v t - (v t ⬝ᵥ b) • b`, one has `deriv v⊥ t = Ω × v⊥ t`: `v⊥` rotates about `b`
with angular velocity vector `Ω`, which for `q > 0` points against `B` (a positive charge circles
clockwise as seen looking against `B`). If `v⊥ 0 ≠ 0`, the trajectory is a circular helix: there is
`x_c` such that, with `r t = x t - x_c - ((v 0 ⬝ᵥ b) * t) • b`, one has `r t ⬝ᵥ b = 0`,
`deriv r t = Ω × r t` and `|r t| = R`, where `R = |p⊥| / (|q| * |B|)` and `p⊥ = γ 0 * m • v⊥ 0`, and
the angular frequency `|Ω|` is `|q| * |B| / (γ 0 * m)`. If `v⊥ 0 = 0`, the motion is uniform along
`b`: `x t = x 0 + (v 0 ⬝ᵥ b * t) • b`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 29-1, Eq. (29.1), and Section 29-2. -/
public theorem helical_motion {q m c : ℝ} (hq : q ≠ 0) (hm : 0 < m) (hc : 0 < c)
    (B : Fin 3 → ℝ) (hB : B ≠ 0) (x : ℝ → Fin 3 → ℝ) (hx : ContDiff ℝ 2 x)
    (hv : ∀ t, deriv x t ⬝ᵥ deriv x t < c ^ 2)
    (hLorentz : ∀ t, deriv (fun s => ((1 - deriv x s ⬝ᵥ deriv x s / c ^ 2) ^ (-1 / 2 : ℝ) * m) •
        deriv x s) t = q • (deriv x t ⨯₃ B)) :
    let nrm : (Fin 3 → ℝ) → ℝ := fun w => √(w ⬝ᵥ w)
    let b : Fin 3 → ℝ := (nrm B)⁻¹ • B
    let v : ℝ → Fin 3 → ℝ := deriv x
    let γ : ℝ → ℝ := fun t => (1 - v t ⬝ᵥ v t / c ^ 2) ^ (-1 / 2 : ℝ)
    let Ω : Fin 3 → ℝ := -(q / (γ 0 * m)) • B
    let vp : ℝ → Fin 3 → ℝ := fun t => v t - (v t ⬝ᵥ b) • b
    (∀ t, nrm (v t) = nrm (v 0) ∧ γ t = γ 0 ∧ v t ⬝ᵥ b = v 0 ⬝ᵥ b) ∧
    (∀ t, deriv vp t = Ω ⨯₃ vp t) ∧ (0 < q → Ω ⬝ᵥ B < 0) ∧ (q < 0 → 0 < Ω ⬝ᵥ B) ∧
    (vp 0 ≠ 0 → ∃ xc : Fin 3 → ℝ, ∀ t,
      let r : ℝ → Fin 3 → ℝ := fun s => x s - xc - ((v 0 ⬝ᵥ b) * s) • b
      r t ⬝ᵥ b = 0 ∧ deriv r t = Ω ⨯₃ r t ∧
        nrm (r t) = nrm ((γ 0 * m) • vp 0) / (|q| * nrm B) ∧
        nrm Ω = |q| * nrm B / (γ 0 * m)) ∧
    (vp 0 = 0 → ∀ t, x t = x 0 + ((v 0 ⬝ᵥ b) * t) • b)
    := by
  intro nrm b v γ Ω vp
  have hcs : 0 < c ^ 2 := sq_pos_of_pos hc
  have ha (t : ℝ) : 0 < 1 - v t ⬝ᵥ v t / c ^ 2 := by
    exact sub_pos.mpr ((div_lt_one hcs).mpr (hv t))
  have hg (t : ℝ) : 0 < γ t := Real.rpow_pos_of_pos (ha t) _
  have hgs (t : ℝ) : (γ t) ^ 2 = (1 - v t ⬝ᵥ v t / c ^ 2)⁻¹ :=
    gamma_square (ha t)
  have hdv : Differentiable ℝ v := hx.differentiable_deriv_two
  have hds (t : ℝ) := dot_deriv (hdv t).hasDerivAt (hdv t).hasDerivAt
  have hdg : Differentiable ℝ γ := by
    intro t
    exact (((hasDerivAt_const t (1 : ℝ)).sub
      ((hds t).div_const (c ^ 2))).rpow_const (Or.inl (ne_of_gt (ha t)))).differentiableAt
  let p : ℝ → Fin 3 → ℝ := fun t => (γ t * m) • v t
  have hdp : Differentiable ℝ p := fun t => ((hdg t).mul_const m).smul (hdv t)
  have hp (t : ℝ) : HasDerivAt p (q • (v t ⨯₃ B)) t := by
    have he : deriv p t = q • (v t ⨯₃ B) := hLorentz t
    rw [← he]
    exact (hdp t).hasDerivAt
  have hpp (t : ℝ) : HasDerivAt (fun s => p s ⬝ᵥ p s) 0 t := by
    have h := dot_deriv (hp t) (hp t)
    simpa [p, smul_dotProduct, dotProduct_smul, dotProduct_comm] using h
  have hpc (t : ℝ) : p t ⬝ᵥ p t = p 0 ⬝ᵥ p 0 :=
    is_const_of_deriv_eq_zero (fun s => (hpp s).differentiableAt)
      (fun s => (hpp s).deriv) t 0
  have hrel (t : ℝ) : (p t ⬝ᵥ p t) * (c ^ 2 - v t ⬝ᵥ v t) =
      m ^ 2 * (v t ⬝ᵥ v t) * c ^ 2 := by
    have hA := ne_of_gt (ha t)
    dsimp only [p]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hgA := mul_inv_cancel₀ hA
    rw [← hgs t] at hgA
    field_simp at hgA
    calc
      _ = ((c ^ 2 - v t ⬝ᵥ v t) * (γ t) ^ 2) *
          (m ^ 2 * (v t ⬝ᵥ v t)) := by ring
      _ = _ := by rw [hgA]; ring
  have hsc (t : ℝ) : v t ⬝ᵥ v t = v 0 ⬝ᵥ v 0 := by
    have h1 := hrel t
    have h0 := hrel 0
    rw [hpc t] at h1
    have hp0 : 0 ≤ p 0 ⬝ᵥ p 0 := by
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (p 0 i))
    have hcoef : 0 < p 0 ⬝ᵥ p 0 + m ^ 2 * c ^ 2 := by positivity
    nlinarith
  have hgc (t : ℝ) : γ t = γ 0 := by simp only [γ, hsc t]
  have hgm : 0 < γ 0 * m := mul_pos (hg 0) hm
  have hvd (t : ℝ) : HasDerivAt v ((q / (γ 0 * m)) • (v t ⨯₃ B)) t := by
    have hp' : HasDerivAt (fun s => (γ 0 * m) • v s) (q • (v t ⨯₃ B)) t := by
      simpa only [p, hgc] using hp t
    have heq := ((hdv t).hasDerivAt.const_smul (γ 0 * m)).unique hp'
    have heq' := congrArg (fun w : Fin 3 → ℝ => (γ 0 * m)⁻¹ • w) heq
    have hvder : deriv v t = (q / (γ 0 * m)) • (v t ⨯₃ B) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hgm), one_smul, smul_smul] at heq'
      simpa only [div_eq_mul_inv, mul_comm] using heq'
    exact hvder ▸ (hdv t).hasDerivAt
  have hBB : 0 < B ⬝ᵥ B := by
    have hn : 0 ≤ B ⬝ᵥ B := Finset.sum_nonneg (fun i _ => mul_self_nonneg (B i))
    exact lt_of_le_of_ne hn (Ne.symm (mt dotProduct_self_eq_zero.mp hB))
  have hnB : 0 < nrm B := Real.sqrt_pos.mpr hBB
  have hnBs : (nrm B) ^ 2 = B ⬝ᵥ B := Real.sq_sqrt hBB.le
  have hbb : b ⬝ᵥ b = 1 := by
    simp only [b, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← hnBs]
    field_simp
  have hBb : B = (nrm B) • b := by
    simp only [b, smul_smul, mul_inv_cancel₀ (ne_of_gt hnB), one_smul]
  have hlongd (t : ℝ) : HasDerivAt (fun s => v s ⬝ᵥ b) 0 t := by
    simpa [b, smul_dotProduct, dotProduct_smul, dotProduct_comm] using
      dot_deriv (hvd t) (hasDerivAt_const t b)
  have hlong (t : ℝ) : v t ⬝ᵥ b = v 0 ⬝ᵥ b :=
    is_const_of_deriv_eq_zero (fun s => (hlongd s).differentiableAt)
      (fun s => (hlongd s).deriv) t 0
  have hrot (t : ℝ) : (q / (γ 0 * m)) • (v t ⨯₃ B) = Ω ⨯₃ v t := by
    simp only [Ω, map_smul, LinearMap.smul_apply]
    rw [← cross_anticomm]
    simp only [neg_smul, smul_neg]
  have hOv (t : ℝ) : HasDerivAt v (Ω ⨯₃ v t) t := hrot t ▸ hvd t
  have hOb : Ω ⨯₃ b = 0 := by
    simp [Ω, b, map_smul, LinearMap.smul_apply]
  have hvp (t : ℝ) : HasDerivAt vp (Ω ⨯₃ vp t) t := by
    have hh : HasDerivAt (fun s => v s - (v 0 ⬝ᵥ b) • b) (Ω ⨯₃ v t) t := by
      exact (hOv t).sub_const ((v 0 ⬝ᵥ b) • b)
    convert hh using 1
    · funext s
      simp only [vp, hlong s]
    · simp only [vp, map_sub, map_smul, hOb, smul_zero, sub_zero]
  have hvpb (t : ℝ) : vp t ⬝ᵥ b = 0 := by
    simp [vp, sub_dotProduct, smul_dotProduct, hbb]
  have hvpsd (t : ℝ) : HasDerivAt (fun s => vp s ⬝ᵥ vp s) 0 t := by
    simpa [dotProduct_comm] using dot_deriv (hvp t) (hvp t)
  have hvpsc (t : ℝ) : vp t ⬝ᵥ vp t = vp 0 ⬝ᵥ vp 0 :=
    is_const_of_deriv_eq_zero (fun s => (hvpsd s).differentiableAt)
      (fun s => (hvpsd s).deriv) t 0
  have hsign : Ω ⬝ᵥ B = -(q / (γ 0 * m)) * (B ⬝ᵥ B) := by
    simp only [Ω, smul_dotProduct, smul_eq_mul]
  refine ⟨?_, fun t => (hvp t).deriv, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨congrArg Real.sqrt (hsc t), hgc t, hlong t⟩
  · intro hqpos
    rw [hsign]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hqpos hgm)) hBB
  · intro hqneg
    rw [hsign]
    exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos hqneg hgm)) hBB
  · intro _
    let ω : ℝ := -(q / (γ 0 * m)) * nrm B
    have hw : ω ≠ 0 := mul_ne_zero (neg_ne_zero.mpr
      (div_ne_zero hq (ne_of_gt hgm))) (ne_of_gt hnB)
    have hΩ : Ω = ω • b := by
      calc
        Ω = -(q / (γ 0 * m)) • ((nrm B) • b) := by rw [← hBb]
        _ = ω • b := smul_smul _ _ _
    have hcross (s : ℝ) : (Ω ⨯₃ vp s) ⨯₃ b = ω • vp s := by
      simp only [hΩ, map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul,
        hbb, hvpb s, one_smul, zero_smul, sub_zero]
    let ρ : ℝ → Fin 3 → ℝ := fun s => ω⁻¹ • (vp s ⨯₃ b)
    have hrhod (s : ℝ) : HasDerivAt ρ (vp s) s := by
      have hh := (cross_deriv (hvp s) b).const_smul ω⁻¹
      change HasDerivAt ρ (ω⁻¹ • ((Ω ⨯₃ vp s) ⨯₃ b)) s at hh
      simpa only [hcross s, smul_smul, inv_mul_cancel₀ hw, one_smul] using hh
    have hrhob (s : ℝ) : ρ s ⬝ᵥ b = 0 := by
      simp [ρ, dotProduct_comm]
    have hrhor (s : ℝ) : Ω ⨯₃ ρ s = vp s := by
      simp only [ρ, hΩ, map_smul, LinearMap.smul_apply,
        cross_cross_eq_smul_sub_smul', hbb, hvpb s, one_smul, zero_smul, sub_zero,
        smul_smul, inv_mul_cancel₀ hw, one_smul]
    have hnvp (s : ℝ) : nrm (vp s ⨯₃ b) = nrm (vp 0) := by
      apply congrArg Real.sqrt
      simp only [cross_dot_cross, hbb, hvpb s, mul_one, zero_mul, sub_zero, hvpsc s]
    have habsw : |ω| = |q| * nrm B / (γ 0 * m) := by
      simp only [ω, abs_mul, abs_neg, abs_div, abs_of_pos hgm, abs_of_pos hnB]
      ring
    have hnρ (s : ℝ) : nrm (ρ s) = nrm ((γ 0 * m) • vp 0) / (|q| * nrm B) := by
      change √((ω⁻¹ • (vp s ⨯₃ b)) ⬝ᵥ (ω⁻¹ • (vp s ⨯₃ b))) = _
      rw [sqrt_dot_smul]
      change |ω⁻¹| * nrm (vp s ⨯₃ b) = _
      rw [hnvp s, abs_inv, habsw]
      change _ = √(((γ 0 * m) • vp 0) ⬝ᵥ ((γ 0 * m) • vp 0)) / (|q| * nrm B)
      rw [sqrt_dot_smul, abs_of_pos hgm]
      simp only [inv_div]
      ring
    have hnΩ : nrm Ω = |q| * nrm B / (γ 0 * m) := by
      change √(Ω ⬝ᵥ Ω) = _
      rw [hΩ, sqrt_dot_smul, hbb, Real.sqrt_one, mul_one, habsw]
    have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
    let y : ℝ → Fin 3 → ℝ := fun s => x s - ((v 0 ⬝ᵥ b) * s) • b - ρ s
    have hyd (s : ℝ) : HasDerivAt y 0 s := by
      have hh := ((hxd s).hasDerivAt.sub
        (((hasDerivAt_id s).const_mul (v 0 ⬝ᵥ b)).smul_const b)).sub (hrhod s)
      change HasDerivAt y (v s - ((v 0 ⬝ᵥ b) * 1) • b - vp s) s at hh
      simpa only [mul_one, vp, hlong s, sub_self] using hh
    have hyc (s : ℝ) : y s = x 0 - ρ 0 := by
      have hh := is_const_of_deriv_eq_zero (fun u => (hyd u).differentiableAt)
        (fun u => (hyd u).deriv) s 0
      simpa only [y, mul_zero, zero_smul, sub_zero] using hh
    refine ⟨x 0 - ρ 0, ?_⟩
    intro t r
    have hr (s : ℝ) : r s = ρ s := by
      have hh := hyc s
      dsimp only [y] at hh
      dsimp only [r]
      linear_combination hh
    have hre : r = ρ := funext hr
    rw [hre]
    exact ⟨hrhob t, (hrhod t).deriv.trans (hrhor t).symm, hnρ t, hnΩ⟩
  · intro hzero t
    have hvpzero (s : ℝ) : vp s = 0 := by
      apply dotProduct_self_eq_zero.mp
      rw [hvpsc s, hzero, zero_dotProduct]
    have hvs (s : ℝ) : v s = (v 0 ⬝ᵥ b) • b := by
      have hh := hvpzero s
      dsimp only [vp] at hh
      rw [hlong s] at hh
      exact sub_eq_zero.mp hh
    have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
    have hcst (s : ℝ) : HasDerivAt
        (fun u => x u - ((v 0 ⬝ᵥ b) * u) • b) 0 s := by
      have ht := (hxd s).hasDerivAt.sub
        (((hasDerivAt_id s).const_mul (v 0 ⬝ᵥ b)).smul_const b)
      change HasDerivAt (fun u => x u - ((v 0 ⬝ᵥ b) * u) • b)
        (v s - ((v 0 ⬝ᵥ b) * 1) • b) s at ht
      simpa only [mul_one, hvs s, sub_self] using ht
    have hh := is_const_of_deriv_eq_zero (fun s => (hcst s).differentiableAt)
      (fun s => (hcst s).deriv) t 0
    simpa only [mul_zero, zero_smul, sub_zero] using eq_add_of_sub_eq hh

end MathlibExt.Physics
