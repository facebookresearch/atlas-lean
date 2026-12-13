/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic

namespace MetaMathlibExt
namespace PartialSquare
open Function Filter
open scoped Topology
/-- The affine chart of [X²:Y²:XZ] in coordinates x=Y/X and y=Z/X. -/
public def F (p : ℚ × ℚ) := (p.1 ^ 2, p.2)
/-- The least positive common denominator of the two affine coordinates. -/
public def scale (x y : ℚ) := x.den.lcm y.den
/-- Homogeneous coordinates after clearing the two denominators. -/
public def vec (x y : ℚ) : Fin 3→ℤ := ![scale x y,x.num*((scale x y/x.den:ℕ):ℤ),y.num*((scale
    x y/y.den:ℕ):ℤ)]
/-- Ordinary multiplicative height of a rational point on the line. -/
public def oneH (x : ℚ) : ℚ := (x.den:ℚ)*max 1 |x|
/-- Ordinary multiplicative height of [1:x:y] on the plane. -/
public def H (x y : ℚ) : ℚ := (scale x y:ℚ)*max (max 1 |x|) |y|
private lemma powH (x : ℚ) (m : ℕ) : oneH (x^m)=oneH x^m := by
  rw [oneH,oneH,Rat.den_pow,Nat.cast_pow,mul_pow,abs_pow]; congr 1
  rcases le_total |x| 1 with h|h
  · rw [max_eq_left h,one_pow,max_eq_left (pow_le_one₀ (abs_nonneg _) h)]
  · rw [max_eq_right h,max_eq_right (one_le_pow₀ h)]
private lemma lineH (x : ℚ) : oneH x=max x.num.natAbs x.den := by
  have d : (0:ℚ)≤x.den := by positivity
  rw [oneH,mul_max_of_nonneg _ _ d,mul_one,mul_comm _ |x|,←abs_of_nonneg d,←abs_mul,
    Rat.mul_den_eq_num]; norm_cast; simp [max_comm]
private lemma bounds (x y : ℚ) : oneH x≤H x y ∧ H x y≤oneH x*oneH y := by
  have sc : 0<scale x y := Nat.lcm_pos x.den_pos y.den_pos
  have lo : x.den≤scale x y := Nat.le_of_dvd sc (Nat.dvd_lcm_left ..)
  have hi : scale x y≤x.den*y.den := Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos)
    (Nat.lcm_dvd_mul ..)
  let u := max 1 |x|; let v := max 1 |y|; have a : 1≤u := le_max_left ..; have b : 1≤v :=
    le_max_left ..
  have nd : 0≤max u |y| := a.trans' (by norm_num) |>.trans (le_max_left ..)
  change (↑x.den:ℚ)*u≤(↑(scale x y):ℚ)*max u |y| ∧ (↑(scale x y):ℚ)*max u |y|≤(↑x.den*u)*(↑y.den*v)
  constructor
  · exact mul_le_mul (by exact_mod_cast lo) (le_max_left ..) (by linarith) (by positivity)
  · have h : max u |y|≤u*v := by
      apply max_le
      · nlinarith [mul_nonneg (show 0≤u by linarith) (sub_nonneg.mpr b)]
      · nlinarith [le_max_right 1 |y|,mul_nonneg (sub_nonneg.mpr a) (show 0≤v by linarith)]
    calc
      _ ≤ (↑x.den*↑y.den:ℚ)*(u*v) := mul_le_mul (by exact_mod_cast hi) h nd (by positivity)
      _ = _ := by ring
private lemma scaled (x : ℚ) (l : ℕ) (h : x.den ∣ l) : (l:ℚ)*x=((x.num*(l/x.den:ℕ):ℤ):ℚ) := by
  have q : (l:ℚ)=(l/x.den:ℕ)*x.den := by exact_mod_cast (Nat.div_mul_cancel h).symm
  rw [Int.cast_mul,Int.cast_natCast]; conv_lhs => rw [q]
  calc
    _ = (x*x.den)*↑(l/x.den) := by ring
    _ = _ := by rw [Rat.mul_den_eq_num]
private lemma prim (x y : ℚ) (g : ℕ) (h : ∀ i, (g : ℤ) ∣ vec x y i) : g = 1 := by
  let l := scale x y
  have ln : 0<l := Nat.lcm_pos x.den_pos y.den_pos
  have g0 : g ∣ l := by have k := h 0; change (g:ℤ) ∣ (l:ℤ) at k; exact_mod_cast k
  obtain ⟨d,hd⟩ := g0; have gn : g≠0 := by intro e; rw [hd,e,zero_mul] at ln; omega
  have dn : d≠0 := by intro e; rw [hd,e,mul_zero] at ln; omega
  have div (q : ℚ) (hq : q.den ∣ l) (hv : (g:ℤ) ∣ q.num*(l/q.den:ℕ)) : q.den ∣ d := by
    obtain ⟨a,ha⟩ := hv; have he := scaled q l hq
    rw [ha,hd] at he; push_cast at he; have ge : (g:ℚ)≠0 := by exact_mod_cast gn
    have eq : q=Rat.divInt a (d:ℤ) := by
      rw [Rat.divInt_eq_div,eq_div_iff (by exact_mod_cast dn)]; apply mul_left_cancel₀ ge
      linear_combination he
    have dd := Rat.den_dvd a (d:ℤ); rw [←eq] at dd; exact_mod_cast dd
  have k : l ∣ d := Nat.lcm_dvd (div x (Nat.dvd_lcm_left ..) (h 1)) (div y (Nat.dvd_lcm_right
    ..) (h 2))
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero dn) k; rw [hd] at le
  by_contra hg; have z : 1<g := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_right z (Nat.pos_of_ne_zero dn)]
private lemma iter (p : ℚ × ℚ) (n : ℕ) : F^[n] p = (p.1 ^ (2 ^ n), p.2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,pow_succ,pow_mul]; rfl
/-- Logarithmic height normalized by the iterate degree. -/
public noncomputable def normalized (p : ℚ × ℚ) (n : ℕ) := Real.log (H (F^[n] p).1
    (F^[n] p).2)/(2:ℝ)^n
private lemma error (p : ℚ × ℚ) (n : ℕ) : 0 ≤ normalized p n - Real.log (oneH p.1) ∧
    normalized p n-Real.log (oneH p.1)≤Real.log (oneH p.2)/(2:ℝ)^n := by
  have pos (x : ℚ) : 0<oneH x := by unfold oneH; positivity
  have b := bounds (p.1^(2^n)) p.2; rw [powH] at b
  have lo : (oneH p.1:ℝ)^(2^n)≤H (p.1^(2^n)) p.2 := by exact_mod_cast b.1
  have hi : (H (p.1^(2^n)) p.2:ℝ)≤(oneH p.1:ℝ)^(2^n)*(oneH p.2:ℝ) := by exact_mod_cast b.2
  have a : (0:ℝ)<oneH p.1 := by exact_mod_cast pos _
  have b2 : (0:ℝ)<oneH p.2 := by exact_mod_cast pos _
  have g := Real.log_le_log (pow_pos a _) lo
  have j := Real.log_le_log ((pow_pos a _).trans_le lo) hi
  rw [Real.log_pow] at g; rw [Real.log_mul (pow_pos a _).ne' b2.ne',Real.log_pow] at j
  unfold normalized; rw [iter]; push_cast at g j; constructor <;> field_simp <;> linarith
private lemma limit (p : ℚ × ℚ) : Tendsto (normalized p) atTop (𝓝 (Real.log (oneH p.1))) := by
  have e : Tendsto (fun n : ℕ => Real.log (oneH p.2)/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have upper : Tendsto (fun n : ℕ => Real.log (oneH p.1)+Real.log (oneH p.2)/(2:ℝ)^n) atTop
      (𝓝 (Real.log (oneH p.1)+0)) := tendsto_const_nhds.add e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using upper)
  · exact Filter.Eventually.of_forall fun n => by linarith [(error p n).1]
  · exact Filter.Eventually.of_forall fun n => by linarith [(error p n).2]
private lemma finite (p : ℚ × ℚ) : (∃ i j : ℕ, i<j
    ∧ F^[i] p = F^[j] p) ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.1 = -1 := by
  constructor
  · rintro ⟨i,j,ij,eq⟩; rw [iter,iter] at eq
    have e := congrArg oneH (Prod.mk.inj eq).1; rw [powH,powH] at e
    have l : 1≤oneH p.1 := by rw [lineH]; exact_mod_cast (p.1.den_pos.trans_le (le_max_right ..))
    have u : oneH p.1=1 := by
      by_contra h
      exact (ne_of_lt (pow_lt_pow_right₀ (lt_of_le_of_ne l (Ne.symm h)) (Nat.pow_lt_pow_right
        (by decide : 1<2) ij))) e
    rw [lineH] at u; have zz : max p.1.num.natAbs p.1.den=1 := by exact_mod_cast u
    have den : p.1.den=1 := by have := p.1.den_pos; omega
    have num : -1≤p.1.num ∧ p.1.num≤1 := by
      rw [←abs_le]
      exact_mod_cast (Int.natCast_natAbs p.1.num ▸ (show (p.1.num.natAbs:ℤ)≤1 by omega))
    rw [←Rat.intCast_num_of_den_eq_one den]; rcases num with ⟨l,r⟩; let t := p.1.num
    change -1≤t at l; change t≤1 at r; change (t:ℚ)=0 ∨ (t:ℚ)=1 ∨ (t:ℚ)= -1
    interval_cases t <;> norm_num
  · intro h; refine ⟨1,2,by decide,?_⟩; rw [iter,iter]; rcases h with h|h|h <;> rw [h] <;> norm_num
private lemma plateau (k n : ℕ) : H ((F^[n] ((1/2:ℚ),(1/2:ℚ)^(2^k))).1) ((F^[n] ((1/2:ℚ),
    (1/2:ℚ)^(2^k))).2)=2^(max (2^n) (2^k)) := by
  rw [iter]; let a := 2^n; let b := 2^k
  have form (i : ℕ) : ((1/2:ℚ)^i).den=2^i := by
    rw [Rat.den_pow,show (1/2:ℚ).den=2 by decide +kernel]
  have bd (i : ℕ) : |(1/2:ℚ)^i|≤1 := by
    rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
  change H ((1/2:ℚ)^a) ((1/2:ℚ)^b)=_; unfold H scale
  rw [form,form,max_eq_left (bd _),max_eq_left (bd _)]; simp only [mul_one]
  rcases le_total a b with l|l
  · rw [Nat.lcm_eq_right (Nat.pow_dvd_pow 2 l),max_eq_right l]; push_cast; rfl
  · rw [Nat.lcm_eq_left (Nat.pow_dvd_pow 2 l),max_eq_left l]; push_cast; rfl
end PartialSquare
open PartialSquare Filter
open scoped Topology

/-- **Arbitrarily long height plateaus for a quadratic map of the projective plane.**
For F[X:Y:Z]=[X²:Y²:XZ] take X≠0 and write [1:x:y]. The nth iterate is [1:xᵐ:y], m=2ⁿ.
If x=a/b and y=c/d are reduced with positive denominators, put L=lcm(bᵐ,d). The primitive
height is Hₙ=L max(1,|x|ᵐ,|y|). Hence h(x)≤2⁻ⁿlog Hₙ≤h(x)+2⁻ⁿh(y) for the ordinary
logarithmic line height. Its limit is h(x). The rational orbit is finite exactly for x=0,1,−1.

For [1:1/2:2^(−2ᵏ)] the height is 2^max(2ⁿ,2ᵏ). This wandering point starts with k+1 equal
heights and then increases strictly. For x=3/10 and y=7/3520 the first five heights are
3520, 17600, 440000, 1100000000 and 110000000000000000.

Source: J. H. Silverman, *Geometry and Arithmetic of Dominant Rational Self-Maps of Projective
Space*, [slides 7 and 16](https://www.math.brown.edu/johsilve/Presentations/Japan2011.pdf#page=10).
The map is Silverman's example; the denominator formula and the plateau lengths follow here. -/
public theorem arbitrarily_long_height_plateaus_for_a_quadratic_map_of_the_projective_plane :
    (∀ x y : ℚ,∀ g : ℕ,(∀ i,(g:ℤ) ∣ vec x y i) → g=1) ∧
    (∀ p : ℚ×ℚ,∀ n,F^[n] p=(p.1^(2^n),p.2)) ∧ (∀ p : ℚ×ℚ,∀ n,0≤normalized p n-Real.log
      (oneH p.1) ∧ normalized p n-Real.log (oneH p.1)≤Real.log (oneH p.2)/(2:ℝ)^n) ∧
    (∀ p : ℚ×ℚ,Tendsto (normalized p) atTop (𝓝 (Real.log (oneH p.1)))) ∧
    (∀ p : ℚ×ℚ,(∃ i j : ℕ,i<j ∧ F^[i] p=F^[j] p) ↔ p.1=0 ∨ p.1=1 ∨ p.1= -1) ∧
    (∀ k n : ℕ,H ((1/2:ℚ)^(2^n)) ((1/2:ℚ)^(2^k))=2^(max (2^n) (2^k))) ∧
    (List.range 5).map (fun n => H ((3/10:ℚ)^(2^n)) (7/3520))=[3520,17600,440000,1100000000,
      110000000000000000] :=
  ⟨prim,iter,error,limit,finite,fun k n => by simpa only [iter] using plateau k n,by decide +kernel⟩
end MetaMathlibExt
