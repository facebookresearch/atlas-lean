/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open IsDiscreteValuationRing
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The reciprocal of the usual valuation weight on nonzero elements, extended by zero. -/
public def reciprocalOrderWeight (a : ℝ) (x : R) : ℝ := by
  classical exact if x = 0 then 0 else a ^ (addVal R x).toNat

/-- The quotient by a uniformizer power. -/
public abbrev clarkTruncation (π : R) (m : ℕ) := R ⧸ Ideal.span ({π^m} : Set R)

/-- The largest power less than the truncation depth which divides a nonzero residue. -/
public def truncatedOrderWeight (a : ℝ) (π : R) (m : ℕ) (x : clarkTruncation π m) : ℝ := by
  classical exact if x = 0 then 0 else a ^ ((Finset.range m).filter fun i ↦
    (Ideal.Quotient.mk _ π)^i ∣ x).sup id

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma dv (π : R) {i m : ℕ} (hi : i ≤ m) (x : R) :
    (Ideal.Quotient.mk (Ideal.span {π^m}) π)^i ∣ Ideal.Quotient.mk _ x ↔ π^i ∣ x := by
  let f := Ideal.Quotient.mk (Ideal.span {π^m})
  constructor
  · rintro ⟨c,h⟩; obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective c
    have hh : f x = f (π^i*b) := by simpa [f] using h
    have d := Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mp hh)
    have k : π^i ∣ x-π^i*b := (pow_dvd_pow π hi).trans d
    exact (dvd_sub_left (dvd_mul_right ..)).mp k
  · rintro ⟨b,rfl⟩; exact ⟨f b,by simp [f]⟩

private lemma residue_weight (a : ℝ) {π : R} (hp : Irreducible π) {m n : ℕ} (hn : n < m)
    {x : R} (hx : addVal R x = n) :
    truncatedOrderWeight a π m (Ideal.Quotient.mk _ x) = a^n := by
  classical
  have q : Ideal.Quotient.mk (Ideal.span {π^m}) x ≠ 0 := by
    rw [ne_eq,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,← addVal_le_iff_dvd,
      hp.addVal_pow,hx]; exact_mod_cast hn.not_ge
  rw [truncatedOrderWeight,ite_eq_right q]; congr 1
  apply le_antisymm
  · apply Finset.sup_le; intro i hi
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hi
    have z := (dv π (Finset.mem_range.mp hm).le x).mp hd
    rw [← addVal_le_iff_dvd,hp.addVal_pow,hx] at z; exact_mod_cast z
  · apply Finset.le_sup (f := id); apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hn,(dv π hn.le x).mpr ?_⟩
    rw [← addVal_le_iff_dvd,hp.addVal_pow,hx]

private lemma unitMinus {π : R} (hp : Irreducible π) {n : ℕ} (hn : 0 < n) :
    IsUnit (π^n-1) := by
  have non : ¬IsUnit (π^n) := fun u ↦ hp.not_isUnit (isUnit_pow_iff hn.ne' |>.mp u)
  have h := (IsLocalRing.isUnit_or_isUnit_one_sub_self (π^n)).resolve_left non
  simpa using h.neg

private lemma extreme (a : ℝ) (ha : 2 ≤ a) {π : R} (hp : Irreducible π) (m : ℕ) (hm : 2 ≤ m) :
    let N := truncatedOrderWeight a π m
    (∀ x y, N (x+y) ≤ a^(m-1)*max (N x) (N y)) ∧
    (∀ x y, N (x+y) ≤ a^(m-1)/2*(N x+N y)) ∧
    (∃ x y, N x = 1 ∧ N y = 1 ∧ N (x+y) = a^(m-1)) := by
  classical
  let N := truncatedOrderWeight a π m
  have ha1 : 1 ≤ a := by linarith
  have hC : 2 ≤ a^(m-1) := ha.trans (le_self_pow₀ ha1 (by omega))
  have z0 : N 0 = 0 := by simp [N,truncatedOrderWeight]
  have lo (x) (h : x ≠ 0) : 1 ≤ N x := by
    simp only [N,truncatedOrderWeight,ite_eq_right h]; exact one_le_pow₀ ha1
  have pos (x) : 0 ≤ N x := by
    by_cases h : x = 0
    · simp [h,z0]
    · exact (lo x h).trans' zero_le_one
  have upper (x) : N x ≤ a^(m-1) := by
    by_cases h : x = 0
    · rw [h,z0]; positivity
    · simp only [N,truncatedOrderWeight,ite_eq_right h]; apply pow_le_pow_right₀ ha1
      apply Finset.sup_le; intro i hi; have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      change i ≤ m-1; omega
  change (∀ x y, N (x+y) ≤ _*max (N x) (N y)) ∧
    (∀ x y, N (x+y) ≤ _*(N x+N y)) ∧ ∃ x y, N x = 1 ∧ N y = 1 ∧ N (x+y) = _
  refine ⟨?_,?_,?_⟩
  · intro x y; by_cases hx : x=0 <;> by_cases hy : y=0
    · simp [hx,hy,z0]
    all_goals apply (upper _).trans; apply le_mul_of_one_le_right (by positivity)
    · exact le_max_of_le_right (lo y hy)
    · exact le_max_of_le_left (lo x hx)
    · exact le_max_of_le_left (lo x hx)
  · intro x y; by_cases hx : x = 0
    · simp only [hx,zero_add,z0]; nlinarith [mul_nonneg (sub_nonneg.mpr hC) (pos y)]
    by_cases hy : y = 0
    · simp only [hy,add_zero,z0]; nlinarith [mul_nonneg (sub_nonneg.mpr hC) (pos x)]
    apply (upper _).trans; nlinarith [mul_nonneg (show 0 ≤ a^(m-1) by positivity)
      (show 0 ≤ N x+N y-2 by linarith [lo x hx,lo y hy])]
  · let f := Ideal.Quotient.mk (Ideal.span {π^m}); let n := m-1
    have hn : n < m := by dsimp [n]; omega
    have hu := unitMinus hp (n := n) (by dsimp [n]; omega)
    refine ⟨f (π^n-1),f 1,?_,?_,?_⟩
    · simpa [N,f] using residue_weight a hp (n := 0) (m := m) (by omega) (addVal_eq_zero_iff.mpr hu)
    · simpa [N,f] using residue_weight a hp (n := 0) (m := m) (by omega) (addVal_one (R := R))
    · rw [← map_add,sub_add_cancel]; exact residue_weight a hp hn (hp.addVal_pow _)

/-- **Sharp max and sum triangle constants on each truncated discrete valuation ring.**
Let $R$ be a discrete valuation ring with uniformizer $\pi$ and valuation $v$, and let $a\ge2$. Put
$|x|=a^{v(x)}$ for $x\ne0$ and $|0|=0$. There is no $C$ with $|x+y|\le C\max(|x|,|y|)$ on $R$. On
$R/(\pi^m)$, $m\ge2$, with $|x|=a^i$ for the largest $i<m$ such that $\pi^i\mid x$, the least
constants in $|x+y|\le C\max(|x|,|y|)$ and $|x+y|\le C(|x|+|y|)$ are $a^{m-1}$ and $a^{m-1}/2$, even
without finite residue field. No multiplicativity of the truncated weight is asserted.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, Example 18.23,
p. 148, <https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf#page=148>. The example uses the square of a uniformizer; unbounded distortion and the optimal quotient constants are derived here. -/
public theorem reciprocal_valuation_triangle_constants (a : ℝ) (ha : 2 ≤ a) {π : R}
    (hp : Irreducible π) (m : ℕ) (hm : 2 ≤ m) :
    (∀ C : ℝ, ∃ x y : R, reciprocalOrderWeight a x = 1 ∧ reciprocalOrderWeight a y = 1 ∧
      C < reciprocalOrderWeight a (x+y)) ∧
    let N := truncatedOrderWeight a π m
    (∀ C : ℝ, (∀ x y, N (x+y) ≤ C*max (N x) (N y)) ↔ a^(m-1) ≤ C) ∧
    (∀ C : ℝ, (∀ x y, N (x+y) ≤ C*(N x+N y)) ↔ a^(m-1)/2 ≤ C) := by
  classical
  refine ⟨?_,?_⟩
  · intro C; obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (show 1 < a by linarith)
    have hu := unitMinus hp (Nat.zero_lt_succ n)
    refine ⟨π^(n+1)-1,1,?_,?_,?_⟩
    · simp [reciprocalOrderWeight,hu.ne_zero,addVal_eq_zero_iff.mpr hu]
    · simp [reciprocalOrderWeight]
    · rw [sub_add_cancel]
      rw [reciprocalOrderWeight,ite_eq_right (pow_ne_zero _ hp.ne_zero),
        hp.addVal_pow,ENat.toNat_natCast]
      exact hn.trans_le (pow_le_pow_right₀ (by linarith) (by omega))
  · obtain ⟨h,k,x,y,hx,hy,hxy⟩ := extreme a ha hp m hm
    have pos (x : clarkTruncation π m) : 0 ≤ truncatedOrderWeight a π m x := by
      unfold truncatedOrderWeight; split <;> positivity
    constructor <;> intro C <;> constructor
    · intro z; simpa [hxy,hx,hy] using z x y
    · intro z x y; exact (h x y).trans (mul_le_mul_of_nonneg_right z (le_max_of_le_left (pos x)))
    · intro z; have := z x y; rw [hxy,hx,hy] at this; linarith
    · intro z x y; exact (k x y).trans (mul_le_mul_of_nonneg_right z (add_nonneg (pos x) (pos y)))

end
end MetaMathlibExt
