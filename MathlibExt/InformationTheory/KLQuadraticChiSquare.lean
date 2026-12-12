/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.InformationMeasures
public import Mathlib.Analysis.Calculus.LHopital
import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open MeasureTheory Real Filter Set Finset
open scoped ENNReal Topology
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

private lemma atom_limit (q v : ℝ) (hq : 0 < q) :
    Tendsto (fun t : ℝ => ((q+t*v)*log ((q+t*v)/q) - t*v) / t^2)
      (𝓝[>] 0) (𝓝 (v^2/(2*q))) := by
  let f := fun t : ℝ => (q+t*v)*log ((q+t*v)/q) - t*v
  let f' := fun t : ℝ => v*log ((q+t*v)/q)
  have der (t : ℝ) (h : q+t*v ≠ 0) : HasDerivAt f (f' t) t := by
    have hx : HasDerivAt (fun x : ℝ => q+x*v) v t := by
      simpa using ((hasDerivAt_id t).mul_const v).const_add q
    have hlog := (hx.div_const q).log (div_ne_zero h hq.ne')
    have hd := (hx.mul hlog).sub ((hasDerivAt_id t).mul_const v)
    change HasDerivAt f _ t at hd
    convert hd using 1
    have hc : v / q / ((q+t*v)/q) = v / (q+t*v) := by field_simp
    have hm : (q+t*v)*(v/(q+t*v)) = v := by field_simp
    dsimp only [f']; rw [hc,hm,one_mul,add_sub_cancel_right]
  have h0 := der 0 (by simpa using hq.ne')
  have hlog0 : HasDerivAt f' (v^2/q) 0 := by
    have hx : HasDerivAt (fun x : ℝ => q+x*v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add q
    convert ((hx.div_const q).log (by simp [hq.ne'])).const_mul v using 1
    simp [hq.ne']; ring
  have hlim := hlog0.tendsto_slope_zero_right
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, q+t*v ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => q+t*v) 0 := by fun_prop
    exact (hc.eventually_ne (by simpa using hq.ne')).filter_mono nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := f') (g' := fun t => 2*t)
  · exact hp.mono fun t ht => der t ht
  · exact Filter.Eventually.of_forall fun t => by simpa using (hasDerivAt_pow 2 t)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); positivity
  · simpa [f,hq.ne'] using h0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simpa using (((continuous_pow 2).continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  · have hh := hlim.div_const 2
    simpa [f',hq.ne', smul_eq_mul, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hh

/-- **KL divergence is locally chi-square.** On a finite alphabet set $R_t=(1-t)Q+tP$.
In nats, $D(R_t\Vert Q)/t^2$ tends from the right at zero to half of Pearson's chi-square
divergence. Under support inclusion this is the finite sum of $(P(x)-Q(x))^2/(2Q(x))$,
with shared zeros contributing zero. Without support inclusion the divergence is infinite
for each positive mixing weight up to one, and the limit is infinite as well.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.6.1, Proposition 2.21, (2.30), pp. 37–38, gives the scaled KL liminf; its
proof gives the limit for finite chi-square divergence. This finite-alphabet proof uses nats and
also shows that a support violation makes KL infinite at every mixing weight in $(0,1]$.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem kl_mixture_quadratic_limit {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p q : PMF A) (R : ℝ → PMF A)
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (R t x).toReal =
      (q x).toReal + t * ((p x).toReal - (q x).toReal)) :
    let hac := ∀ x, q x = 0 → p x = 0
    let c := ∑ x, ((p x).toReal - (q x).toReal)^2 / (2 * (q x).toReal)
    (hac → Tendsto (fun t => klDiv (R t).toMeasure q.toMeasure / ENNReal.ofReal (t^2))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal c))) ∧
    (¬hac → (∀ t ∈ Set.Ioc (0 : ℝ) 1, klDiv (R t).toMeasure q.toMeasure = ⊤) ∧
      Tendsto (fun t => klDiv (R t).toMeasure q.toMeasure / ENNReal.ofReal (t^2))
        (𝓝[>] 0) (𝓝 ⊤)) := by
  classical
  let Q := fun x => (q x).toReal
  let v := fun x => (p x).toReal - Q x
  have hv : ∑ x, v x = 0 := by simp [v,Q,sum_sub_distrib,sum_toReal_eq_one]
  constructor
  · intro hs
    have hl (x : A) : Tendsto (fun t : ℝ =>
        ((Q x+t*v x)*log ((Q x+t*v x)/Q x) - t*v x) / t^2)
        (𝓝[>] 0) (𝓝 ((v x)^2/(2*Q x))) := by
      by_cases h : q x = 0
      · simp [v,Q,h,hs x h]
      · exact atom_limit _ _ (ENNReal.toReal_pos h (q.apply_ne_top x))
    have hlim := ENNReal.tendsto_ofReal (tendsto_finsetSum univ fun x _ => hl x)
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
    have hm := hR t ⟨ht.1.le, ht.2.le⟩
    have hz (x : A) (h : q x = 0) : R t x = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp (by simp [hm x,h,hs x h])).resolve_right
        ((R t).apply_ne_top x)
    rw [← sum_div, sum_sub_distrib, ← mul_sum, hv, mul_zero, sub_zero,
      ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht.1)]
    have ha := klDiv_toMeasure_eq_ofReal_sum hz
    simpa only [hm, Q, v] using congrArg (fun z => z / ENNReal.ofReal (t^2)) ha.symm
  · intro hs
    push Not at hs
    obtain ⟨x,hq,hp⟩ := hs
    have he (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) : klDiv (R t).toMeasure q.toMeasure = ⊤ := by
      apply klDiv_toMeasure_eq_top_iff.mpr
      refine ⟨x,hq,fun h => ?_⟩
      have hpos := mul_pos ht.1 (ENNReal.toReal_pos hp (p.apply_ne_top x))
      have he := hR t ⟨ht.1.le, ht.2⟩ x
      simp only [h,hq,ENNReal.toReal_zero,sub_zero,zero_add] at he
      exact hpos.ne' he.symm
    refine ⟨he,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
    rw [he t ⟨ht.1,ht.2.le⟩, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

end InformationTheory
