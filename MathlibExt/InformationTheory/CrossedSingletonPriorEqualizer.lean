/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set Filter Topology

/-- **Two crossed Bernoulli counters have a unique prior-robust sampling fraction.**
Measure mixing-prior displacement $t$ over a closed interval with zero in its interior.
Two counters have affine success probabilities $p+dt$ and $q+et$ strictly between zero
and one there, with positive slopes $d,e$. At zero assume $p<1/2<q$ and equal Fisher
information $1/D$ for the counters. Put $s=(1-2p)/d$ and $u=(2q-1)/e$. Record which counter
was used. Only the fraction $u/(u+s)$ on the first counter guarantees information at least
$1/D$ throughout the interval. At this allocation every displacement $t$ gains at least
$t^2/D^2$ information above the common value at zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.46, p. 184, asks about Fisher information under processing.
Proved here: the unique allocation and its uniform excess-information guarantee.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem crossed_singleton_prior_equalizer (p q d e l h : ℝ) (dp : 0 < d) (ep : 0 < e)
    (lh : l < 0) (hh : 0 < h) (ph : p < 1 / 2) (qh : 1 / 2 < q)
    (ok : ∀ t ∈ Icc l h, p + d * t ∈ Ioo 0 1 ∧ q + e * t ∈ Ioo 0 1)
    (cross : p * (1 - p) / d ^ 2 = q * (1 - q) / e ^ 2) :
    let D := p*(1-p)/d^2; let s := (1-2*p)/d; let u := (2*q-1)/e
    let W := u/(u+s)
    let I := fun (w t : ℝ) => w*d^2/((p+d*t)*(1-(p+d*t)))+
      (1-w)*e^2/((q+e*t)*(1-(q+e*t)))
    W∈Ioo (0:ℝ) 1 ∧ (∀ t∈Icc l h,1/D+t^2/D^2≤I W t) ∧
      ∀ w : ℝ,(∀ t∈Icc l h,1/D≤I w t) ↔ w=W := by
  intro D s u W I
  have sp : 0<s := div_pos (by linarith only [ph]) dp
  have up : 0<u := div_pos (by linarith only [qh]) ep
  have den := add_pos up sp
  have wi : W∈Ioo (0:ℝ) 1 := ⟨div_pos up den,(div_lt_one den).mpr (by linarith)⟩
  let V := fun k t : ℝ => D+k*t-t^2
  have v1 t : V s t=(p+d*t)*(1-(p+d*t))/d^2 := by dsimp only [V,D,s]; field_simp; ring
  have v2 t : V (-u) t=(q+e*t)*(1-(q+e*t))/e^2 := by
    dsimp only [V,u]; rw [show D=q*(1-q)/e^2 from cross]; field_simp; ring
  have vp t (ti : t∈Icc l h) : 0<V s t ∧ 0<V (-u) t := by
    rw [v1,v2]; obtain ⟨a,b⟩ := ok t ti
    exact ⟨div_pos (mul_pos a.1 (sub_pos.mpr a.2)) (sq_pos_of_pos dp),
      div_pos (mul_pos b.1 (sub_pos.mpr b.2)) (sq_pos_of_pos ep)⟩
  have Dp : 0<D := by simpa [V] using (vp 0 ⟨lh.le,hh.le⟩).1
  have id w : I w=fun t => w/(V s t)+(1-w)/(V (-u) t) := by
    funext t; dsimp only [I]; rw [v1,v2]; simp only [div_div_eq_mul_div]
  have w0 : W*(u+s)=u := div_mul_cancel₀ _ den.ne'
  have cert t (ti : t∈Icc l h) : 1/D+t^2/D^2≤I W t := by
    obtain ⟨a,b⟩ := vp _ ti
    have inv r (rp : 0<r) : 1/r=1/D-(r-D)/D^2+(r-D)^2/(r*D^2) := by field_simp; ring
    have v := inv _ a; have z := inv _ b
    have lower₁ : 0≤W*((V s t-D)^2/(V s t*D^2)) := by positivity
    have lower₂ : 0≤(1-W)*((V (-u) t-D)^2/(V (-u) t*D^2)) := by
      exact mul_nonneg (sub_nonneg.mpr wi.2.le) (div_nonneg (sq_nonneg _) (by positivity))
    rw [id]; dsimp only
    have eq : W/(V s t)+(1-W)/(V (-u) t)-(1/D+t^2/D^2)=
        W*((V s t-D)^2/(V s t*D^2))+(1-W)*((V (-u) t-D)^2/(V (-u) t*D^2)) := by
      linear_combination W*v+(1-W)*z - t/D^2*w0
    linarith only [eq,lower₁,lower₂]
  refine ⟨wi,cert,?_⟩; intro w; constructor
  · intro bound; have zero : I w 0=1/D := by rw [id]; dsimp only [V]; ring
    have der k : HasDerivAt (V k) k 0 := by
      convert (((((hasDerivAt_id (0:ℝ)).const_mul k).const_add D).sub ((hasDerivAt_id 0).pow 2)))
        using 1 <;> first | rfl | simp
    have dr k := (der k).inv (show V k 0≠0 by simpa [V] using Dp.ne')
    have z : HasDerivAt (I w) ((u-w*(u+s))/D^2) 0 := by
      rw [id]; convert (((dr s).const_mul w).add ((dr (-u)).const_mul (1-w))) using 1
      · funext t; simp [div_eq_mul_inv]
      · simp [V]; ring
    have lower : IsMinOn (I w) (Icc l h) 0 := fun t ht => zero ▸ bound t ht
    have k := (lower.isLocalMin (Icc_mem_nhds lh hh)).hasDerivAt_eq_zero z
    have factor := (div_eq_zero_iff.mp k).resolve_right (sq_pos_of_pos Dp).ne'
    exact (eq_div_iff den.ne').mpr (sub_eq_zero.mp factor).symm
  · rintro rfl t ti
    exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg t) (sq_nonneg D))).trans (cert _ ti)

end InformationTheory
