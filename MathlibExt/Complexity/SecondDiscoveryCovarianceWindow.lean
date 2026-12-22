/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Second-draw and late discoveries

Motivation (not formalized here): take independent draws from a finite roster with
probabilities $p_i$. Compare the event that draw two differs from draw one with the event that
draw $n+3$ is a name not seen before. A hand computation (condition on the last name, which the
first pair and the $n$ intervening draws must avoid) gives their covariance as the closed form
$C_n$ of `second_discovery_covariance_window`. For one name of mass one half and $m$ equally
likely names sharing the other half, the same computation gives $G(m, n)$. Read this way, the
theorem says that a nonpositive covariance never turns positive again, and that no lag
independent of the distribution bounds the positive phase. This concerns novelty against the
growing history, not two independent probes of a frozen training set.
-/

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Filter Topology

/-- **Once the discovery closed form $C_n$ is nonpositive, it stays strictly negative.**
Let $I$ be a finite type and $p : I \to \mathbb{R}$ with $0 < p_i < 1$ for every $i$ and
$\sum_i p_i = 1$. Put $S = \sum_i p_i^2$ and, for a natural number $n$,
$C_n = \sum_i p_i (1-p_i)^n \left((1-p_i)^2 - (S - p_i^2) - (1-p_i)^2 (1-S)\right)$.
If $n < k$ and $C_n \le 0$, then $C_k < 0$. Moreover, for natural numbers $m$ and $n$ put
$r = 1/(2m)$, $s = 1/4 + m r^2$, $f_n(x) = x^2 (1-x)^n ((1+s)x - 2s)$ and
$G(m, n) = f_n(1/2) + m f_n(r)$. For every $n$ there is a natural number $m > 3$ with
$G(m, n) > 0$ and $G(m, k) < 0$ for all sufficiently large $k$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent label draws. The sign
properties of the closed forms $C_n$ and $G$ are proved here; their reading as covariances of
independent draws is not formalized. -/
theorem second_discovery_covariance_window :
    let C := fun {I : Type} [Fintype I] (p : I → ℝ) (n : ℕ) =>
      let S := ∑ i,(p i)^2
      ∑ i,p i*(1-p i)^n*((1-p i)^2-(S-(p i)^2)-(1-p i)^2*(1-S))
    let G := fun (m n : ℕ) => let r := 1/(2*(m:ℝ)); let s := 1/4+(m:ℝ)*r^2
      let f := fun x : ℝ => x^2*(1-x)^n*((1+s)*x-2*s)
      f (1/2)+(m:ℝ)*f r
    (∀ {I : Type} [Fintype I] (p : I → ℝ),(∀ i,p i∈Ioo (0:ℝ) 1) → (∑ i,p i)=1 →
      ∀ n k,n<k → C p n≤0 → C p k<0) ∧ ∀ n,∃ m : ℕ,3<m ∧ 0<G m n ∧ ∀ᶠ k in atTop,G m k<0 := by
  intro C G; constructor
  · intro I inst p box total
    let S := ∑ i,(p i)^2; let t := 2*S/(1+S)
    have posS : 0≤S := sum_nonneg (fun _ _ => sq_nonneg _)
    have den : 0<1+S := by linarith
    have id : t*(1+S)=2*S := div_mul_cancel₀ _ den.ne'
    have nz : Nonempty I := by by_contra! none; simp [Finset.univ_eq_empty] at total
    let i := Classical.choice nz
    have small : S<1 := by
      rw [←total]; apply sum_lt_sum
      · intro j _; nlinarith only [mul_pos (box j).1 (sub_pos.mpr (box j).2)]
      · exact ⟨i,mem_univ _,by nlinarith only [mul_pos (box i).1 (sub_pos.mpr (box i).2)]⟩
    have tu : t<1 := (div_lt_one den).mpr (by linarith)
    have ts : S<t := (lt_div_iff₀ den).mpr (by
      have pS : 0<S := sum_pos' (fun j _ => sq_nonneg _)
        ⟨i,Finset.mem_univ _,sq_pos_of_pos (box i).1⟩
      nlinarith only [mul_pos pS (sub_pos.mpr small)])
    have ex : ∃ j,p j<t := by
      by_contra! all
      have h := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (all j) (box j).1.le)
      rw [←sum_mul,total,one_mul] at h; change t≤∑ j,p j*p j at h
      simp_rw [←sq] at h; exact ts.not_ge h
    obtain ⟨j,light⟩ := ex
    let f := fun i k => (p i)^2*(1-p i)^k*((1+S)*p i-2*S)
    have form n : C p n=∑ i,f i n := by
      apply sum_congr rfl; intro x _; change p x*(1-p x)^n*((1-p x)^2-(S-(p x)^2)-(1-p x)^2*(1-S))=_
      dsimp only [f]; ring
    have step n : C p (n+1)<(1-t)*C p n := by
      rw [form,form,mul_sum]
      have diff x : (1-t)*f x n-f x (n+1)=(p x)^2*(1-p x)^n*(1+S)*(p x-t)^2 := by
        dsimp only [f]; rw [pow_succ]; linear_combination (p x)^2*(1-p x)^n*(p x-t)*id
      have pm x : 0<(p x)^2*(1-p x)^n*(1+S) :=
        mul_pos (mul_pos (sq_pos_of_pos (box x).1) (pow_pos (sub_pos.mpr (box x).2) _)) den
      apply sum_lt_sum
      · intro x _; exact sub_nonneg.mp ((diff x) ▸ mul_nonneg (pm x).le (sq_nonneg _))
      · exact ⟨j,mem_univ _,sub_pos.mp ((diff j) ▸ mul_pos (pm j)
          (sq_pos_of_ne_zero (sub_ne_zero.mpr light.ne)))⟩
    intro n k nk h; induction k,nk using Nat.le_induction with
    | base => exact (step n).trans_le (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr tu).le h)
    | succ k _ ih =>
      exact (step k).trans_le (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr tu).le ih.le)
  · intro n; let m : ℕ := 4*2^n+4; let M : ℝ := m; let r := 1/(2*M)
    have many : 3<m := by dsimp [m]; omega
    have pm : 0<M := by dsimp only [M]; exact_mod_cast (show 0<m by omega)
    have big : (3:ℝ)<M := by dsimp only [M]; exact_mod_cast many
    have A := show 0<(M-3)/(32*M) from div_pos (sub_pos.mpr big) (by positivity)
    have B := show 0<(4*M^2-M-1)/(32*M^3) from
      div_pos (by nlinarith only [big,sq_nonneg (M-1)]) (by positivity)
    let a := (M-3)/(32*M); let b := (4*M^2-M-1)/(32*M^3)
    have pr : 0<r := div_pos zero_lt_one (by positivity)
    have lr : r<1/2 := by dsimp [r]; apply (div_lt_iff₀ (by positivity : 0<2*M)).mpr; linarith
    have v k : G m k=(1/2:ℝ)^k*a-(1-r)^k*b := by
      dsimp only [G]; change _+(M:ℝ)*(r^2*(1-r)^k*((1+(1/4+M*r^2))*r-2*(1/4+M*r^2)))=_
      rw [show (1-(1/2:ℝ))=1/2 by norm_num]; dsimp only [a,b,r]; field_simp [pm.ne']; ring
    have cmp : b*(2:ℝ)^n<a := by
      have val : M=4*(2:ℝ)^n+4 := by dsimp [M,m]; push_cast; ring
      have t : (2:ℝ)^n=(M-4)/4 := by linarith
      rw [t]; dsimp only [b,a]; field_simp [pm.ne']; nlinarith only [sq_nonneg M,big]
    refine ⟨m,many,?_,?_⟩
    · rw [v]; have l : (1-r)^n≤1 := pow_le_one₀ (by linarith) (by linarith)
      have q : 0<(1/2:ℝ)^n := by positivity
      have cancel : (1/2:ℝ)^n*(2:ℝ)^n=1 := by rw [←mul_pow]; norm_num
      nlinarith only [mul_pos q (sub_pos.mpr cmp),mul_nonneg B.le (sub_nonneg.mpr l),
        congrArg (fun z => z*b) cancel]
    · let t := (1/2)/(1-r); have pt : 0<t := div_pos (by norm_num) (by linarith)
      have ut : t<1 := (div_lt_one (by linarith : 0<1-r)).mpr (by linarith)
      have lim := tendsto_pow_atTop_nhds_zero_of_lt_one pt.le ut
      filter_upwards [lim.eventually_lt_const (div_pos B A)] with k hk
      have denom : 0<(1-r)^k := pow_pos (by linarith) _
      change ((1/2:ℝ)/(1-r))^k<b/a at hk; rw [div_pow] at hk; rw [v]
      have e := (div_lt_div_iff₀ denom A).mp hk; linarith only [e]

end MathlibExt.Probability
