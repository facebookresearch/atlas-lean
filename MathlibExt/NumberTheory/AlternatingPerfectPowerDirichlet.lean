/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.AbscissaOfConv
public import Mathlib.NumberTheory.LSeries.Dirichlet
import MathlibExt.Analysis.SpecialFunctions.Log.AlternatingHarmonic
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Filter Topology Finset
private abbrev ix (r k : ℕ) := (k+1)^r
private lemma strict (r : ℕ) (hr : 0 < r) : StrictMono (ix r) := fun _ _ h ↦
  Nat.pow_lt_pow_left (Nat.succ_lt_succ h) hr.ne'
/-- Coefficients supported on positive rth powers, with alternating signs in root order. -/
public def alternatingPowerCoefficient (r : ℕ) : ℕ → ℂ :=
  Function.extend (ix r) (fun k ↦ (-1:ℂ)^k) (fun _ ↦ 0)
private lemma onP (r k : ℕ) (hr : 0 < r) : alternatingPowerCoefficient r (ix r k)=(-1:ℂ)^k :=
  (strict r hr).injective.extend_apply ..
private lemma offP (r n : ℕ) (h : n ∉ Set.range (ix r)) : alternatingPowerCoefficient r n=0 :=
  Function.extend_apply' _ _ _ h
private lemma large (r N : ℕ) (hr : 0 < r) : ∃ k, N ≤ ix r k :=
  ⟨N,(Nat.le_succ _).trans (Nat.le_self_pow hr.ne' _)⟩
private def cut (r N : ℕ) (hr : 0 < r) := Nat.find (large r N hr)
private lemma cut_spec (r N k : ℕ) (hr : 0 < r) : k<cut r N hr ↔ ix r k<N := by
  constructor
  · intro h; exact lt_of_not_ge (Nat.find_min (large r N hr) h)
  · intro h; by_contra! e
    exact h.not_ge ((Nat.find_spec (large r N hr)).trans ((strict r hr).monotone e))
private lemma cut_lim (r : ℕ) (hr : 0 < r) : Tendsto (fun N ↦ cut r N hr) atTop atTop := by
  apply tendsto_atTop.mpr; intro k; filter_upwards [eventually_ge_atTop (ix r k+1)] with N h
  exact ((cut_spec r N k hr).mpr (by omega)).le
private lemma partialCut {A : Type*} [AddCommMonoid A] (r : ℕ) (hr : 0 < r) (f : ℕ → A)
    (h : ∀ n ∉ Set.range (ix r), f n = 0) (N : ℕ) :
    ∑ n∈range N,f n=∑ k∈range (cut r N hr),f (ix r k) := by
  classical
  let s := (range (cut r N hr)).image (ix r)
  have sub : s ⊆ range N := by
    rintro n hn; obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr ((cut_spec ..).mp (mem_range.mp hk))
  rw [← Finset.sum_subset sub (fun i hi ex ↦ h i (by
    rintro ⟨k,rfl⟩; apply ex
    exact mem_image.mpr ⟨k,mem_range.mpr ((cut_spec ..).mpr (mem_range.mp hi)),rfl⟩))]
  exact Finset.sum_image (fun x _ y _ e ↦ (strict r hr).injective e)
private abbrev dense (w : ℂ) (k : ℕ) := (-1:ℂ)^k/((k+1:ℕ):ℂ)^w
private lemma termP (r k : ℕ) (hr : 0 < r) (s : ℂ) :
    LSeries.term (alternatingPowerCoefficient r) s (ix r k)=dense (r*s) k := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero _)),onP _ _ hr];
  dsimp only [ix,dense]; rw [Complex.natCast_cpow_natCast_mul,Nat.cast_pow]
private lemma sparseSum (r N : ℕ) (hr : 0 < r) (s : ℂ) :
    ∑ n∈range N,LSeries.term (alternatingPowerCoefficient r) s n=
      ∑ k∈range (cut r N hr),dense (r*s) k := by
  rw [partialCut r hr _ (fun n h ↦ by rw [LSeries.term]; simp [offP r n h])]; simp_rw [termP r _ hr]
private lemma signSum (k : ℕ) : (∑ n∈range k,(-1:ℂ)^n)=if k%2=0 then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; rcases Nat.even_or_odd k with ev|od
                 · simp [Even.neg_one_pow ev, Nat.even_iff.mp ev, Nat.add_mod]
                 · simp [Odd.neg_one_pow od, Nat.odd_iff.mp od, Nat.add_mod]
private lemma absDense (w : ℂ) : Summable (dense w) ↔ 1<w.re := by
  rw [← summable_norm_iff]; have eq (k : ℕ) : ‖dense w k‖ = 1/((k+1:ℕ):ℝ)^w.re := by
    simp only [dense,norm_div,norm_pow,norm_neg,norm_one,one_pow,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _)]
  simp_rw [eq]
  exact (summable_nat_add_iff (f:=fun k : ℕ ↦ 1/(k:ℝ)^w.re) 1).trans
    Real.summable_one_div_nat_rpow
private lemma absolute (r : ℕ) (hr : 0 < r) (s : ℂ) :
    LSeriesSummable (alternatingPowerCoefficient r) s ↔ 1<(r:ℝ)*s.re := by
  have e := (strict r hr).injective.summable_iff (f:=LSeries.term (alternatingPowerCoefficient r) s)
    (fun n h ↦ by rw [LSeries.term]; simp [offP r n h])
  change Summable _ ↔ _; rw [← e]; change Summable (fun k ↦ LSeries.term _ _ (ix r k)) ↔ _
  simp_rw [termP r _ hr]; simpa using absDense ((r:ℂ)*s)
private lemma realOrd (r : ℕ) (hr : 0 < r) (x : ℝ) (hx : 0 < x) :
    Summable (LSeries.term (alternatingPowerCoefficient r) x) (SummationFilter.conditional ℕ) := by
  let u := (r:ℝ)*x; have pos : 0<u := by dsimp [u]; positivity
  let f (i : ℕ) := (((i+1:ℕ):ℝ)^u)⁻¹
  have anti : Antitone f  := by
    intro a b h; change (((b+1:ℕ):ℝ)^u)⁻¹ ≤ (((a+1:ℕ):ℝ)^u)⁻¹
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ h) pos.le)
  have lim : Tendsto f atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop pos).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  obtain ⟨l,hl⟩ := anti.tendsto_alternating_series_of_tendsto_zero lim
  rw [LSeries.summable_conditional_iff_exists_tendsto]; refine ⟨(l:ℂ),?_⟩
  have H := (Complex.continuous_ofReal.tendsto _).comp (hl.comp (cut_lim r hr))
  apply H.congr; intro n; rw [sparseSum r n hr]; dsimp only [Function.comp_apply]; push_cast
  apply sum_congr rfl; intro k _
  dsimp only [f,u,dense,Function.comp_apply]; push_cast
  rw [← Complex.ofReal_natCast r,← Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity : 0≤(k:ℝ)+1)]
  push_cast; simp [div_eq_mul_inv]
private lemma ordinary (r : ℕ) (hr : 0 < r) (s : ℂ) :
    Summable (LSeries.term (alternatingPowerCoefficient r) s) (SummationFilter.conditional ℕ) ↔
      0<s.re := by
  constructor
  · intro H; by_contra! neg; obtain ⟨l,h⟩ := LSeries.summable_conditional_iff_exists_tendsto.mp H
    have inc := (h.comp (tendsto_add_atTop_nat 1)).sub h
    have zero : Tendsto (LSeries.term (alternatingPowerCoefficient r) s) atTop (𝓝 0) := by
      simpa only [Function.comp_def,sum_range_succ,add_sub_cancel_left,sub_self] using inc
    have bad := (zero.comp (strict r hr).tendsto_atTop).norm
    have ev := (Metric.tendsto_atTop.mp bad 1 (by norm_num)); obtain ⟨k,hk⟩ := ev
    have v := hk k le_rfl; simp only [Function.comp_apply,termP r k hr,dense,norm_div,norm_pow,
      norm_neg,norm_one,one_pow,norm_zero,dist_zero_right, Real.norm_eq_abs] at v
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _)] at v
    have le : ((k+1:ℕ):ℝ)^((r:ℂ)*s).re≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        (by simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
            using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) neg)
    have po : 0<((k+1:ℕ):ℝ)^((r:ℂ)*s).re := by positivity
    have ge := (one_le_div₀ po).mpr le; rw [abs_of_pos po] at v; exact ge.not_gt v
  · intro pos; apply LSeries.summable_conditional_of_re_lt_re (s₀:=((s.re/2:ℝ):ℂ))
      (realOrd r hr _ (by positivity))
    simp; linarith
private lemma atBoundary (r : ℕ) (hr : 0 < r) : Tendsto
    (fun N ↦ ∑ n∈range N,LSeries.term (alternatingPowerCoefficient r) ((r:ℂ)⁻¹) n) atTop
      (𝓝 (Real.log 2:ℂ)) := by
  have H := (Complex.continuous_ofReal.tendsto _).comp
    (Real.tendsto_sum_alternating_harmonic.comp (cut_lim r hr))
  apply H.congr; intro N; rw [sparseSum r N hr]; dsimp only [Function.comp_apply]; push_cast
  simp [dense,show (r:ℂ)≠0 by exact_mod_cast hr.ne']
private lemma shiftedZeta (w : ℂ) (hw : 1 < w.re) :
    HasSum (fun k : ℕ ↦ 1/((k+1:ℕ):ℂ)^w) (riemannZeta w) := by
  have h := LSeriesHasSum_one hw; change HasSum (LSeries.term 1 w) _ at h
  have a := (hasSum_nat_add_iff' 1).mpr h
  simpa [LSeries.term] using a
private lemma denseValue (w : ℂ) (hw : 1 < w.re) :
    HasSum (dense w) ((1-(2:ℂ)^(1-w))*riemannZeta w) := by
  let f (k : ℕ) := 1/((k+1:ℕ):ℂ)^w
  let h (k : ℕ) := if k%2=1 then f k else 0
  have z := shiftedZeta w hw
  have even : HasSum h ((2:ℂ)^(-w)*riemannZeta w) := by
    let j (k : ℕ) := 2*k+1
    have inj : Function.Injective j := by intro a b e; dsimp [j] at e; omega
    apply (inj.hasSum_iff (f:=h) ?_).mp
    · convert z.mul_left ((2:ℂ)^(-w)) using 1
      funext k; dsimp only [j,h,f,Function.comp_apply]; rw [ite_eq_left (by omega)]
      rw [show 2*k+1+1=2*(k+1) by omega,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
      simp [Complex.cpow_neg,div_eq_mul_inv,mul_comm]
    · intro n out; apply ite_eq_right; intro e; exact out ⟨n/2,by dsimp [j]; omega⟩
  have H := z.sub (even.mul_left 2)
  convert H using 1
  · funext k; change (-1:ℂ)^k/ _ = f k-2*h k; dsimp only [h,f]
    rcases Nat.even_or_odd k with ev|od
    · rw [ev.neg_one_pow,ite_eq_right (by have := Nat.even_iff.mp ev; omega)]; ring
    · rw [od.neg_one_pow,ite_eq_left (Nat.odd_iff.mp od)]; ring
  · rw [sub_eq_add_neg 1 w,Complex.cpow_add _ _ (by norm_num : (2:ℂ)≠0),Complex.cpow_one]; ring

/-- **Alternating perfect-power supports have different ordinary and absolute abscissae.**
Give successive positive rth powers alternating coefficients starting at one, and other
integers coefficient zero. The ordinary Dirichlet series converges exactly in the open right
half-plane. Absolute convergence requires real part greater than the reciprocal of r. At the
positive real boundary the ordered sum is the logarithm of two. The unsmoothed coefficient
partial sums are zero or one although the coefficients do not tend to zero.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 16 §4, Example 3,
p. 203, with §§5 and 8, pp. 205–206 and 210–211,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=203>.
The zeta absolute-convergence comparison and the alternating series are the inputs; the
perfect-power family and its precise convergence domains are derived. -/
public theorem alternating_perfect_power_dirichlet_convergence_domains (r : ℕ) (hr : 2 ≤ r) :
    let a := alternatingPowerCoefficient r
    (∀ N, (∑ n∈range N,a n)=0 ∨ (∑ n∈range N,a n)=1) ∧ ¬ Tendsto a atTop (𝓝 0) ∧
    (∀ s : ℂ,(∃ v,Tendsto (fun N ↦ ∑ n∈range N,LSeries.term a s n) atTop (𝓝 v)) ↔ 0<s.re) ∧
    (∀ s : ℂ,LSeriesSummable a s ↔ (r:ℝ)⁻¹<s.re) ∧
    Tendsto (fun N ↦ ∑ n∈range N,LSeries.term a ((r:ℂ)⁻¹) n) atTop (𝓝 (Real.log 2:ℂ)) ∧
    ∀ s : ℂ,(r:ℝ)⁻¹<s.re → LSeriesHasSum a s ((1-(2:ℂ)^(1-r*s))*riemannZeta (r*s)) := by
  have pos : 0<r := by omega
  have rp : (0:ℝ)<r := by exact_mod_cast pos
  refine ⟨?_,?_,fun s ↦
    LSeries.summable_conditional_iff_exists_tendsto.symm.trans (ordinary r pos s),
    ?_,atBoundary r pos,?_⟩
  · intro N; rw [partialCut r pos _ (offP r)]; simp_rw [onP r _ pos]; rw [signSum]
    split_ifs <;> simp
  · intro lim; have h := (lim.comp (strict r pos).tendsto_atTop).norm
    obtain ⟨N,v⟩ := Metric.tendsto_atTop.mp h 1 (by norm_num); have e := v N le_rfl
    simp [onP r _ pos] at e
  · intro s; rw [absolute _ pos,inv_eq_one_div,div_lt_iff₀ rp,mul_comm]
  · intro s hs; have hw : 1<((r:ℂ)*s).re := by
      simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
      rw [inv_eq_one_div,div_lt_iff₀ rp] at hs; linarith
    change HasSum (LSeries.term _ _) _; apply ((strict r pos).injective.hasSum_iff ?_).mp
    · simpa only [Function.comp_def,termP r _ pos] using denseValue ((r:ℂ)*s) hw
    · intro n h; rw [LSeries.term]; simp [offP _ _ h]

end
end MetaMathlibExt
