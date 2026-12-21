/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

private lemma geometric_quadratic (s x d : ℝ) (hs : 0 < s) (h : s < 1) :
    (∑' n : ℕ, (1-s)*s^n*(x+d*n)^2) = (x+d*s/(1-s))^2+d^2*s/(1-s)^2 := by
  have norm : ‖s‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_pos hs]
  have zero := hasSum_geometric_of_lt_one hs.le h
  have one := hasSum_coe_mul_geometric_of_norm_lt_one norm
  have two := hasSum_pow_mul_geometric_of_norm_lt_one 2 norm
  norm_num [sum_range_succ,Nat.stirlingSecond,Nat.factorial] at two
  have sum := (((zero.mul_left (x^2)).add (one.mul_left (2*x*d))).add
    (two.mul_left (d^2))).mul_left (1-s)
  convert sum.tsum_eq using 1
  · congr 1; funext n; ring
  · field_simp [(sub_pos.mpr h).ne']; ring

/-- **For geometric cell weights, a saturating register beats a residue register of equal size.**
Fix $0<q<1$ and $m=k+2\ge2$. `M f` sums, over the residues $i<m$ with weights
$w_i=(1-q)q^i/(1-q^m)$, the geometric series in the errors $i+mj-f(i)$ with ratio $q^m$; `S f`
sums $(1-q)q^i(i-f(i))^2$ over $i\le k$ and adds $q^{k+1}$ times the geometric series in the
errors $k+1+j-f(k+1)$ with ratio $q$. The least values of `M` and `S` are $m^2q^m/(1-q^m)^2$
and $q^m/(1-q)^2$, respectively. The latter is strictly smaller. The formulas include the
excess squared error of an arbitrary reconstruction at each readout.

Read with a geometric count $\Pr[X=n]=(1-q)q^n$ reported as $X\bmod m$ or saturated at $m-1$,
`M` and `S` are the squared risks of the two registers; the theorem proves the stated formulas
for `M` and `S`, not this identification.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.4, p. 175 (geometric law), and §24.1 (scalar quantization).
Proved here: the least values of these sums, optimal reconstructions and strict comparison.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem geometric_counter_readout (q : ℝ) (hq : 0 < q) (hq' : q < 1) (k : ℕ) :
    let m := k+2
    let z := q^m
    let w := fun i : ℕ => (1-q)*q^i/(1-z)
    let G := fun s x d : ℝ => ∑' n : ℕ, (1-s)*s^n*(x+d*n)^2
    let M := fun f : ℕ → ℝ => ∑ i ∈ range m,w i*G z (i-f i) m
    let S := fun f : ℕ → ℝ => (∑ i ∈ range (k+1),(1-q)*q^i*((i:ℝ)-f i)^2)+
      q^(k+1)*G q ((k+1:ℕ)-f (k+1)) 1
    let r := (m:ℝ)^2*z/(1-z)^2
    let s := z/(1-q)^2
    (∀ f, M f=r+∑ i ∈ range m,w i*(i+(m:ℝ)*z/(1-z)-f i)^2) ∧
      (∀ f, S f=s+(∑ i ∈ range (k+1),(1-q)*q^i*((i:ℝ)-f i)^2)+
        q^(k+1)*((k+1:ℕ)+q/(1-q)-f (k+1))^2) ∧
      IsLeast (Set.range M) r ∧ IsLeast (Set.range S) s ∧ s<r := by
  intro m z w G M S r s
  have zp : 0 < z := pow_pos hq _
  have zl : z < 1 := pow_lt_one₀ hq.le hq' (by dsimp [m]; omega)
  have den := sub_pos.mpr zl; have d := sub_pos.mpr hq'
  have mass : ∑ i ∈ range m,w i=1 := by
    dsimp only [w]; rw [←sum_div,←mul_sum]; apply (div_eq_iff den.ne').mpr
    have h := geom_sum_mul q m
    dsimp only [z]; linarith only [h]
  have MV f : M f=r+∑ i ∈ range m,w i*(i+(m:ℝ)*z/(1-z)-f i)^2 := by
    dsimp only [M,G]; simp_rw [geometric_quadratic _ _ _ zp zl,mul_add,sum_add_distrib]
    rw [←sum_mul,mass,one_mul,add_comm]; congr 1
    apply sum_congr rfl; intro i _; congr 2; ring
  have SV f : S f=s+(∑ i ∈ range (k+1),(1-q)*q^i*((i:ℝ)-f i)^2)+
        q^(k+1)*((k+1:ℕ)+q/(1-q)-f (k+1))^2 := by
    dsimp only [S,G,s,z,m]; rw [geometric_quadratic _ _ _ hq hq',pow_succ q (k+1)]; ring
  refine ⟨MV,SV,⟨⟨fun i => i+(m:ℝ)*z/(1-z),?_⟩,?_⟩,
    ⟨⟨fun i => if i=k+1 then i+q/(1-q) else i,?_⟩,?_⟩,?_⟩
  · rw [MV]; simp
  · rintro _ ⟨f,rfl⟩; rw [MV]; exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (mul_nonneg d.le (pow_nonneg hq.le _)) den.le) (sq_nonneg _))
  · rw [SV]; simp only [ite_true,sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero]
    have zero := sum_eq_zero (s:=range (k+1)) (f:=fun i => (1-q)*q^i*
      ((i:ℝ)-(if i=k+1 then i+q/(1-q) else i))^2) fun i hi => by
        rw [ite_eq_right (Nat.ne_of_lt (mem_range.mp hi)),sub_self]; ring
    rw [zero,add_zero]
  · rintro _ ⟨f,rfl⟩; rw [SV]; have nn := sum_nonneg (s:=range (k+1)) fun i _ =>
      mul_nonneg (mul_nonneg d.le (pow_nonneg hq.le i)) (sq_nonneg ((i:ℝ)-f i))
    linarith only [nn,mul_nonneg (pow_nonneg hq.le (k+1)) (sq_nonneg ((k+1:ℕ)+q/(1-q)-f (k+1)))]
  · have strict (j : ℕ) : 1-q^(j+2) < (j+2:ℕ)*(1-q) := by
      induction j with
      | zero => push_cast; nlinarith only [sq_pos_of_ne_zero d.ne']
      | succ j ih =>
        rw [pow_succ q (j+2)]; push_cast at ih ⊢
        nlinarith only [ih,mul_pos d (sub_pos.mpr (pow_lt_one₀ hq.le hq' (by omega : j+2≠0)))]
    have h : 1-z < (m:ℝ)*(1-q) := strict k
    have ratio := (div_lt_div_iff₀ d den).mpr (show 1*(1-z) < (m:ℝ)*(1-q) by simpa using h)
    have sq := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ratio (by positivity) (by decide : 2≠0)) zp
    simpa only [r,s,div_pow,one_pow,div_mul_eq_mul_div,mul_one,one_mul] using sq

end InformationTheory
