/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CharacterDisks
open Filter MeasureTheory Finset Complex Real Asymptotics
open scoped Topology BigOperators
private def p (i : Bool) : ℕ := if i then 163 else 67
private def N (i : Bool) := 4*p i
private def M (i : Bool) : ℕ := if i then 9 else 6
private def numerator (i : Bool) : ℤ := if i then 4102569 else 6376906
private abbrev Q : ℤ := 16777216
local instance primeMod (i : Bool) : Fact (p i).Prime := ⟨by cases i <;> decide⟩
private instance nonzeroMod (i : Bool) : NeZero (p i) := ⟨(primeMod i).out.ne_zero⟩
private def ch (i : Bool) (n : ℕ) : ℤ := legendreSym (p i) n
private def table (i : Bool) (r : ZMod (p i)) : ℤ :=
  if r=0 then 0 else if r^(p i/2)=1 then 1 else -1
private lemma tabEq (i : Bool) (n : ℕ) : ch i n=table i n := by
  simp only [ch,legendreSym,Int.cast_natCast]
  by_cases h : (n:ZMod (p i))=0
  · rw [h,quadraticChar_zero]; simp [table]
  · rw [quadraticChar_eq_pow_of_char_ne_two (by
      rw [ZMod.ringChar_zmod_n]; cases i <;> decide +kernel) h]
    simp [table,h]
private def cumul (i : Bool) (n : ℕ) := ∑ k ∈ range n,ch i (k+1)
private lemma periodic (i : Bool) (n : ℕ) : cumul i (p i+n)=cumul i n := by
  simp only [cumul,sum_range_add,tabEq,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add]
  have e : (∑ k ∈ range (p i),table i ((k:ZMod (p i))+1))=0 := by cases i <;> decide +kernel
  rw [e,zero_add]
private lemma reduce (i : Bool) (n : ℕ) : cumul i n=cumul i (n%p i) := by
  have eq (k : ℕ) : ∀ r,cumul i (p i*k+r)=cumul i r := by
    induction k with
    | zero => simp
    | succ k ih => intro r; rw [Nat.mul_succ,show p i*k+p i+r=p i+(p i*k+r) by omega,periodic,ih]
  conv_lhs => rw [←Nat.mod_add_div n (p i),add_comm]; exact eq ..
private lemma maxPrefix (i : Bool) (n : ℕ) : |cumul i n|≤M i := by
  rw [reduce]; have h : ∀ r : Fin (p i), |cumul i r.val|≤M i := by
    simp only [cumul,tabEq]; cases i <;> decide +kernel
  exact h ⟨_,Nat.mod_lt _ (NeZero.pos _)⟩
private lemma atN (i : Bool) : cumul i (N i)=0 := by rw [reduce]; simp [N,cumul]
private lemma lower (i : Bool) : (numerator i:ℝ)/(Q:ℝ)≤∑ k ∈ range (N i),(ch i (k+1):ℝ)/(k+1) := by
  let term (k : ℕ) := (Q*ch i (k+1))/((k+1:ℕ):ℤ)
  have e : (∑ k ∈ range (N i),term k)=numerator i := by
    simp only [term,tabEq]; cases i <;> decide +kernel
  rw [←e,Int.cast_sum,Finset.sum_div]; apply Finset.sum_le_sum; intro k _
  have d := Int.ediv_mul_le (Q*ch i (k+1)) (show ((k+1:ℕ):ℤ)≠0 by positivity)
  have hd : ((term k:ℤ):ℝ)*((k:ℝ)+1)≤(Q:ℝ)*(ch i (k+1):ℝ) := by exact_mod_cast d
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
private noncomputable def f (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^(-s)
private noncomputable def partSum (i : Bool) (s : ℂ) (n : ℕ) :=
  ∑ k ∈ range n, f s (k+1)*(ch i (k+1):ℂ)

private lemma logBound {x : ℝ} (hx : 1 ≤ x) (h : x ≤ 652) : Real.log x≤7 := by
  apply (Real.log_le_iff_le_exp (by linarith)).mpr
  calc x ≤ 652 := h
       _ ≤ (2.7:ℝ)^7 := by norm_num
       _ ≤ (Real.exp 1)^7 := by gcongr; linarith [Real.exp_one_gt_d9]
       _ = Real.exp 7 := by rw [←Real.exp_nat_mul]; norm_num
private lemma variation (i : Bool) (s : ℂ) (hs : ‖s - 1‖ ≤ 1 / 4096) :
    ‖partSum i s (N i)-partSum i 1 (N i)‖≤1/64 := by
  have bb (n : ℕ) : ‖(ch i n:ℂ)‖≤1 := by
    simp only [tabEq,table]; split_ifs <;> norm_num
  have term (x : ℝ) (hx : 1≤x) (bound : x≤652) : ‖f s x-f 1 x‖≤(8/4096)/x := by
    have px : 0<x := by linarith
    let z : ℂ := Real.log x*(1-s)
    have Z : ‖z‖≤7/4096 := by
      rw [show ‖z‖=(Real.log x)*‖s-1‖ by simp [z,norm_sub_rev,Real.log_nonneg hx]]
      exact (mul_le_mul (logBound hx bound) hs (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have E := Complex.norm_exp_sub_one_sub_id_le (x:=z) (by linarith)
    have e : ‖Complex.exp z-1‖≤8/4096 := by
      have v := norm_add_le (Complex.exp z-1-z) z; rw [sub_add_cancel] at v
      nlinarith [sq_le_sq₀ (norm_nonneg z) (by norm_num : (0:ℝ)≤7/4096) |>.mpr Z]
    have expr : f s x-f 1 x=(Complex.exp z-1)/(x:ℂ) := by
      have nz : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr px.ne'
      rw [f, f, show -s=(1-s)+(-1) by ring,Complex.cpow_add _ _ nz]
      simp [Complex.cpow_def_of_ne_zero nz,Complex.ofReal_log px.le,z,div_eq_mul_inv,
        mul_comm,Complex.exp_neg,Complex.exp_log nz]; ring
    rw [expr,norm_div,Complex.norm_of_nonneg px.le]; gcongr
  have harm : (∑ k ∈ range (N i),(1:ℝ)/(k+1))≤8 := by
    have e : (∑ k ∈ range (N i),(1:ℚ)/(k+1))≤8 := by cases i <;> decide +kernel
    have ee : (((∑ k ∈ range (N i),(1:ℚ)/(k+1)):ℚ):ℝ)≤(8:ℝ) := by exact_mod_cast e
    push_cast at ee; exact ee
  unfold partSum; rw [←sum_sub_distrib]; apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ k ∈ range (N i), (8/4096:ℝ)*(1/(k+1)) := by
         apply sum_le_sum; intro k hk; rw [←sub_mul,norm_mul]
         have B : (k:ℝ)+1≤652 := by
           have := mem_range.mp hk
           have nb : N i≤652 := by cases i <;> decide
           exact_mod_cast (show k+1≤652 by omega)
         have T := term ((k:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) B
         simpa only [mul_one,div_eq_mul_inv,one_mul] using
           mul_le_mul T (bb (k+1)) (norm_nonneg _) (by positivity)
       _ ≤ 1/64 := by rw [←Finset.mul_sum]; linarith
private def c (i : Bool) (k : ℕ) : ℂ := if k≤N i then 0 else ch i k
private noncomputable def cs (i : Bool) (n : ℕ) : ℂ := ∑ k ∈ Icc 0 n,c i k
private lemma csE (i : Bool) (n : ℕ) : cs i n=if n≤N i then 0 else (cumul i n:ℂ) := by
  induction n with
  | zero => simp [cs,c]
  | succ n ih =>
    rw [cs,sum_Icc_succ_top (Nat.zero_le (n+1)),←cs,ih,c,
      show cumul i (n+1)=cumul i n+ch i (n+1) by apply sum_range_succ]
    by_cases h : n<N i
    · simp [h.le,show n+1≤N i by omega]
    · rcases eq_or_lt_of_le (le_of_not_gt h) with rfl|lt
      · simp [atN]
      · simp [show ¬n≤N i by omega,show ¬n+1≤N i by omega]
private lemma cb (i : Bool) (n : ℕ) : ‖cs i n‖≤(M i:ℝ) := by
  rw [csE]; split_ifs
  · simp
  · simpa only [Complex.norm_intCast,Int.cast_abs] using
      (show ((|cumul i n|:ℤ):ℝ)≤M i by exact_mod_cast maxPrefix i n)
private lemma appendSum (i : Bool) (s : ℂ) {n : ℕ} (hn : N i ≤ n) :
    partSum i s n=partSum i s (N i)+∑ k ∈ Icc 0 n,f s k*c i k := by
  induction n,hn using Nat.le_induction with
  | base =>
    symm; apply add_eq_left.mpr; apply Finset.sum_eq_zero; intro k hk; simp [c,(mem_Icc.mp hk).2]
  | succ n hn ih =>
    rw [partSum,sum_range_succ,←partSum,ih,sum_Icc_succ_top (Nat.zero_le (n+1)),add_assoc]
    simp [c,show ¬n+1≤N i by omega]
private lemma tailBound (i : Bool) (s : ℂ) (hs : ‖s - 1‖ ≤ 1 / 4096) :
    ∃ z : ℂ,Tendsto (partSum i s) atTop (𝓝 (partSum i s (N i)+z)) ∧ ‖z‖≤2*M i/N i := by
  have reB := Complex.abs_re_le_norm (s-1); rw [Complex.sub_re,Complex.one_re] at reB
  have sr : 4095/4096≤s.re := by linarith [(abs_le.mp (reB.trans hs)).1]
  have sp : 0<s.re := by linarith
  have normB : ‖s‖≤4097/4096 := by
    have := norm_add_le (s-1) 1; rw [sub_add_cancel,norm_one] at this; linarith
  have posN : 1≤(N i:ℝ) := by cases i <;> norm_num [N,p]
  have upperN : (N i:ℝ)≤652 := by cases i <;> norm_num [N,p]
  let g (t : ℝ) := deriv (f s) t*cs i ⌊t⌋₊
  have derivB (t : ℝ) (ht : 0<t) : ‖g t‖≤(‖s‖*M i)*t^(-s.re-1) := by
    change ‖deriv (fun x : ℝ => (x:ℂ)^(-s)) t*cs i ⌊t⌋₊‖≤_
    rw [Complex.deriv_ofReal_cpow_const _ ht.ne',norm_mul,norm_mul,norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.neg_re,Complex.one_re]
    grw [cb]; ring_nf; exact le_rfl
  have tend : Tendsto (fun n : ℕ => ∑ k ∈ Icc 0 n,f s k*c i k) atTop
      (𝓝 (0-∫ t in Set.Ioi 1,g t)) := by
    refine tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (c i) (f:=f s)
      (g:=fun t : ℝ => t^(-s.re-1)) (by simp [c]) ?_ ?_ ?_ ?_ ?_
    · intro t ht; exact differentiableAt_id.ofReal_cpow_const (-s) (zero_lt_one.trans_le ht).ne'
    · exact ((integrableOn_Ici_iff_integrableOn_Ioi (μ:=volume)).mpr
      (integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one (by simpa using sp))).locallyIntegrableOn
    · apply squeeze_zero_norm' (a:=fun n : ℕ => (n:ℝ)^(-s.re)*(M i:ℝ))
      · filter_upwards [eventually_ge_atTop 1] with n hn; rw [norm_mul]
        change ‖((n:ℝ):ℂ)^(-s)‖*‖cs i n‖≤_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn : (0:ℝ)<n),Complex.neg_re]
        exact mul_le_mul_of_nonneg_left (cb i n) (by positivity)
      · simpa using (((tendsto_rpow_neg_atTop sp).comp tendsto_natCast_atTop_atTop).mul_const
        (M i:ℝ))
    · apply Asymptotics.IsBigO.of_bound (‖s‖*M i)
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      change ‖g t‖≤_*‖t^(-s.re-1)‖
      simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ht _)] using derivB t ht
    · apply integrableAtFilter_rpow_atTop_iff.mpr; linarith
  refine ⟨_,(tendsto_congr' (eventually_ge_atTop (N i) |>.mono fun n hn => appendSum i s hn)).mpr
    (tendsto_const_nhds.add tend),?_⟩
  rw [zero_sub,norm_neg,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi posN) (fun t ht => by
    have le : t≤N i := le_of_not_gt ht.2; simp [g,csE,Nat.floor_le_of_le le])]
  have int : IntegrableOn (fun t : ℝ => t^(-s.re-1)) (Set.Ioi (N i:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)
  apply (norm_integral_le_of_norm_le (int.const_mul (‖s‖*M i))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht =>
      derivB t (lt_trans (by linarith : (0:ℝ)<N i) ht)))).trans
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) (by linarith),sub_add_cancel]
  have powB : (N i:ℝ)^(1-s.re)≤3/2 := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have e : Real.log (N i)*(1-s.re)≤7/4096 := by
      calc _ ≤ Real.log (N i)*(1/4096) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.log_nonneg posN)
           _ ≤ _ := by linarith [logBound posN upperN]
    exact (Real.exp_le_exp.mpr e).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num : (7:ℝ)/4096<1)).trans
        (by norm_num))
  have id : (N i:ℝ)^(-s.re)*(N i:ℝ)=(N i:ℝ)^(1-s.re) := by
    rw [←Real.rpow_add_one (by linarith)]; ring_nf
  rw [le_div_iff₀ (by linarith : 0<(N i:ℝ))]; field_simp
  have H := mul_le_mul_of_nonneg_left (id ▸ powB) (by positivity : 0≤‖s‖)
  have hh : ‖s‖*((N i:ℝ)^(-s.re)*(N i:ℝ))≤2*s.re := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ)≤M i)]

private def minSum (i : Bool) : ℤ := if i then -6 else -3
private lemma extrema (i : Bool) : (∀ k : Fin (p i),minSum i≤cumul i k ∧ cumul i k≤M i) ∧
    (∃ k : Fin (p i),cumul i k=minSum i) ∧ (∃ k : Fin (p i),cumul i k=M i) := by
  simp only [cumul,tabEq]; cases i <;> decide +kernel

/-- The ordered partial sums of a quadratic Dirichlet series, starting at one. -/
public noncomputable def sums (p : ℕ) [Fact p.Prime] (s : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range n,(((k:ℝ)+1:ℝ):ℂ)^(-s)*(legendreSym p ((k+1:ℕ):ℤ):ℤ)
private lemma conclude (i : Bool) (s : ℂ) (hs : ‖s - 1‖ ≤ 1 / 4096) :
    let A := if i then (1/5:ℝ) else 3/10
    ∃ L : ℂ,Tendsto (partSum i s) atTop (𝓝 L) ∧ ‖L-partSum i s (N i)‖≤2*M i/N i ∧
      ‖partSum i s (N i)-partSum i 1 (N i)‖≤1/64 ∧ A<L.re := by
  obtain ⟨z,H,tail⟩ := tailBound i s hs; have V := variation i s hs
  have re₁ : (partSum i 1 (N i)).re=∑ k ∈ range (N i),(ch i (k+1):ℝ)/(k+1) := by
    unfold partSum f; rw [Complex.re_sum]; apply sum_congr rfl; intro k _
    rw [Complex.cpow_neg_one,←Complex.ofReal_inv]
    let x : ℝ := k+1; let y : ℝ := ch i (k+1)
    change (((x⁻¹:ℝ):ℂ)*(y:ℂ)).re=y/x
    rw [←Complex.ofReal_mul,Complex.ofReal_re,div_eq_mul_inv,mul_comm]
  have good := lower i; rw [←re₁] at good
  have ev := (Complex.abs_re_le_norm (partSum i s (N i)-partSum i 1 (N i))).trans V
  have ez := (Complex.abs_re_le_norm z).trans tail
  refine ⟨_,H,by simpa using tail,V,?_⟩
  rw [Complex.sub_re] at ev; rw [Complex.add_re]
  have a := (abs_le.mp ev).1; have b := (abs_le.mp ez).1
  cases i <;> norm_num [N,M,p,numerator] at good a b ⊢ <;> linarith

/-- **Two certified zero-free disks at one for the characters of 67 and 163.**
Let p be 67 or 163 and χ its Legendre character, extended by zero on multiples of p. For every
complex s in the closed disk |s−1|≤1/4096 the ordered series with terms χ(n)n⁻ˢ converges to a
value with real part above 3/10 or 1/5, respectively. In particular, that value cannot vanish.
Only the proved finite bounds and the partial-summation tail estimate are used. At N=4p the
dyadic lower numerators at one, with denominator 2²⁴, are 6376906 and 4102569. The change of
the first N terms across the disk is at most 1/64. The remaining tail has absolute value at
most 2M/N, with M=6 and 9 respectively, using cancellation over a full character period.
There is no claim about zeros outside these disks.

Source: Noam Elkies, *Primes in arithmetic progressions: Dirichlet characters and L-functions*, [partial summation and the two examples, p. 6](https://people.math.harvard.edu/~elkies/M229.20/dirichlet.pdf#page=6).
The handout asks about nonvanishing at one; the radii and explicit bounds are deductions here. -/
public theorem
    _root_.MetaMathlibExt.two_certified_zero_free_disks_at_one_for_the_characters_of_67_and_163
    (q : ℕ) [Fact q.Prime] (hq : q = 67 ∨ q = 163) :
    let N := 4*q; let M : ℕ := if q=67 then 6 else 9
    let b : ℤ := if q=67 then 6376906 else 4102569
    (∑ k ∈ range N,(16777216*legendreSym q (k+1))/((k+1:ℕ):ℤ))=b ∧
    (∀ n : ℕ, |∑ k ∈ range n,legendreSym q (k+1)|≤M) ∧
    (let C (j : Fin q) := ∑ k ∈ range j.val,legendreSym q (k+1)
     let m : ℤ := if q=67 then -3 else -6
     (∀ j,m≤C j ∧ C j≤M) ∧ (∃ j,C j=m) ∧ (∃ j,C j=M)) ∧
    ∀ s : ℂ,‖s-1‖≤1/4096 → ∃ L : ℂ,Tendsto (sums q s) atTop (𝓝 L) ∧
      ‖L-sums q s N‖≤2*M/N ∧ ‖sums q s N-sums q 1 N‖≤1/64 ∧
      (if q=67 then (3/10:ℝ) else 1/5)<L.re := by
  have e (i : Bool) : (∑ k ∈ range (N i),Q*ch i (k+1)/((k+1:ℕ):ℤ))=numerator i := by
    simp only [tabEq]; cases i <;> decide +kernel
  rcases hq with rfl|rfl
  · exact ⟨e false,maxPrefix false,extrema false,conclude false⟩
  · exact ⟨e true,maxPrefix true,extrema true,conclude true⟩

end CharacterDisks
end MetaMathlibExt
