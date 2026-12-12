/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Nonnegative unbiased Brier loss from repeated noisy binary-label observations.**
For two strictly positive finite observation laws $p,q$, take $n>0$ conditionally iid
readings. Let $l,h$ be letters of smallest and largest likelihood ratio, with these
ratios different. A nonnegative payment on the observed word can have conditional means
$u,v>0$ precisely when $v/u$ lies between the $n$th powers of those two ratios. Hence
nonnegative unbiased Brier losses are possible for every prediction in
$[e,1-e]$, $0<e<1/2$, exactly when that interval’s smallest and largest squared loss
ratios meet the bounds. Payments need not be bounded above by one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes full-support finite product laws. The
nonnegative unbiased loss criterion for repeated observations under two such laws is proved
here. -/
theorem nonnegative_noisy_brier {I : Type*} [Fintype I] (p q : I → ℝ)
    (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) (l h : I) (n : ℕ) (pn : 0 < n)
    (low : ∀ i, q l / p l ≤ q i / p i) (high : ∀ i, q i / p i ≤ q h / p h)
    (gap : q l / p l < q h / p h) (e : ℝ) (he : 0 < e) (half : e < 1 / 2) :
    let P := fun x : Fin n → I => ∏ j,p (x j)
    let Q := fun x : Fin n → I => ∏ j,q (x j)
    let A := (q l/p l)^n; let B := (q h/p h)^n
    let fit := fun u v : ℝ => ∃ f : (Fin n → I) → ℝ,(∀ x,0≤f x) ∧
      (∑ x,P x*f x)=u ∧ (∑ x,Q x*f x)=v
    (∀ u>0,∀ v>0,fit u v ↔ v/u∈Set.Icc A B) ∧
      ((∀ z∈Set.Icc e (1-e),fit (z^2) ((1-z)^2)) ↔
        A≤(e/(1-e))^2 ∧ ((1-e)/e)^2≤B) := by
  classical
  intro P Q A B fit
  let R := fun i => q i/p i
  have pos i : 0<R i := div_pos (pq _) (pp _)
  have pP x : 0<P x := prod_pos (fun j _ => pp _)
  have ab : A<B := pow_lt_pow_left₀ gap (pos _).le pn.ne'
  have ratio x : Q x/P x=∏ j,R (x j) := by dsimp only [P,Q,R]; rw [prod_div_distrib]
  have band x : Q x/P x∈Set.Icc A B := by
    rw [ratio]; constructor
    · rw [show A=∏ _j : Fin n,R l by simp [A,R,div_pow]]
      exact prod_le_prod₀ (fun _ _ => (pos _).le) (fun j _ => low (x j))
    · rw [show B=∏ _j : Fin n,R h by simp [B,R,div_pow]]
      exact prod_le_prod₀ (fun j _ => (pos _).le) (fun j _ => high (x j))
  have pure i : Q (fun _ => i)/P (fun _ => i)=(R i)^n := by simp [ratio]
  have iff' u (pu : 0<u) v (_pv : 0<v) : fit u v ↔ v/u∈Set.Icc A B := by
    constructor
    · rintro ⟨f,nf,ex,ey⟩; constructor
      · apply (le_div_iff₀ pu).mpr; rw [←ex,←ey,mul_sum]; apply sum_le_sum; intro x _
        have z := (le_div_iff₀ (pP x)).mp (band x).1
        exact (by nlinarith only [mul_le_mul_of_nonneg_right z (nf x)] : A*(P x*f x)≤Q x*f x)
      · apply (div_le_iff₀ pu).mpr; rw [←ex,←ey,mul_sum]; apply sum_le_sum; intro x _
        have z := (div_le_iff₀ (pP x)).mp (band x).2
        nlinarith only [mul_le_mul_of_nonneg_right z (nf x)]
    · intro b; let t := (v/u-A)/(B-A)
      have pt : 0≤t := div_nonneg (sub_nonneg.mpr b.1) (sub_pos.mpr ab).le
      have tu : t≤1 := (div_le_one (sub_pos.mpr ab)).mpr (by linarith only [b.2])
      let L : Fin n → I := fun _ => l; let H : Fin n → I := fun _ => h
      let f := fun x => (if x=L then u*(1-t)/P L else 0)+(if x=H then u*t/P H else 0)
      have cL := div_nonneg (mul_nonneg pu.le (sub_nonneg.mpr tu)) (pP L).le
      have cH := div_nonneg (mul_nonneg pu.le pt) (pP H).le
      refine ⟨f,fun x => by dsimp only [f]; split_ifs <;> linarith only [cL,cH],?_,?_⟩
      · dsimp only [f]; simp_rw [mul_add,sum_add_distrib,mul_ite,mul_zero]
        simp only [sum_ite_eq',mem_univ,ite_true]
        field_simp [(pP L).ne',(pP H).ne']; ring
      · have a := (div_eq_iff (pP L).ne').mp (pure l); have d := (div_eq_iff (pP H).ne').mp (pure h)
        change Q L=A*P L at a; change Q H=B*P H at d
        dsimp only [f]; simp_rw [mul_add,sum_add_distrib,mul_ite,mul_zero]
        simp only [sum_ite_eq',mem_univ,ite_true]
        rw [a,d]; have z : t*(B-A)=v/u-A := div_mul_cancel₀ _ (sub_pos.mpr ab).ne'
        field_simp [pu.ne'] at z; field_simp [(pP L).ne',(pP H).ne']; linarith only [z]
  refine ⟨iff',?_⟩; let s := fun z : ℝ => ((1-z)/z)^2
  have hi : e<1-e := by linarith
  have sides z (hz : z∈Set.Icc e (1-e)) : 0<z ∧ z<1 := ⟨he.trans_le hz.1,by linarith only [hz.2,he]⟩
  have char z (hz : z∈Set.Icc e (1-e)) := iff' (z^2) (sq_pos_of_pos (sides z hz).1)
    ((1-z)^2) (sq_pos_of_pos (sub_pos.mpr (sides z hz).2))
  have anti : AntitoneOn s (Set.Icc e (1-e)) := by
    intro x hx y hy le
    apply pow_le_pow_left₀ (div_nonneg (sub_pos.mpr (sides y hy).2).le (sides y hy).1.le)
    rw [div_le_div_iff₀ (sides y hy).1 (sides x hx).1]; linarith only [le]
  have f z (hz : z∈Set.Icc e (1-e)) : fit (z^2) ((1-z)^2) ↔ s z∈Set.Icc A B := by
    dsimp only [s]; rw [div_pow]; exact char z hz
  have left : e∈Set.Icc e (1-e) := ⟨le_rfl,hi.le⟩
  have right : 1-e∈Set.Icc e (1-e) := ⟨hi.le,le_rfl⟩
  have se : s (1-e)=(e/(1-e))^2 := by simp [s]
  constructor
  · intro all; exact ⟨se ▸ ((f _ right).mp (all _ right)).1,((f _ left).mp (all _ left)).2⟩
  · rintro ⟨lower,upper⟩ z hz; apply (f _ hz).mpr; rw [←se] at lower
    exact ⟨lower.trans (anti hz right hz.2),(anti left hz hz.1).trans upper⟩

end MathlibExt.Probability
