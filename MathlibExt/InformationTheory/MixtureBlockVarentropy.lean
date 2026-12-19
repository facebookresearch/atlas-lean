/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

universe u

namespace InformationTheory
open Finset Real

private noncomputable def wt {A : Type*} (p : A → ℝ) {n : ℕ} (w : Fin n → A) := ∏ i,p (w i)
private noncomputable def info {A : Type*} (p : A → ℝ) {n : ℕ} (w : Fin n → A) := -log (wt p w)

private lemma split_mean {A : Type*} [Fintype A] (p : A → ℝ) (n : ℕ)
    (f : (Fin (n + 1) → A) → ℝ) :
    (∑ w, wt p w * f w) = ∑ a, p a * ∑ v, wt p v * f (Fin.cons a v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).sum_comp (fun w => wt p w * f w),
    Fintype.sum_prod_type]; simp only [Fin.consEquiv_apply, mul_sum]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro v _
  dsimp only [wt]; rw [Fin.prod_univ_succ]; simp [mul_assoc]

private lemma iid_moments {A : Type*} [Fintype A] (p : A → ℝ) (hp : ∀ a, 0 < p a)
    (pn : ∑ a, p a = 1) (n : ℕ) :
    let H := ∑ a, p a*(-log (p a))
    let V := ∑ a, p a*(-log (p a)-H)^2
    (∑ w : Fin n → A, wt p w) = 1 ∧
    (∑ w : Fin n → A, wt p w*(info p w - (n:ℝ)*H)) = 0 ∧
    (∑ w : Fin n → A, wt p w*(info p w - (n:ℝ)*H)^2) = (n:ℝ)*V := by
  intro H V
  have center : ∑ a, p a*(-log (p a)-H) = 0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,pn]; ring
  induction n with
  | zero => simp [wt,info]
  | succ n ih =>
    obtain ⟨norm,mean,var⟩ := ih
    have wpos (v : Fin n → A) : 0 < wt p v := prod_pos (fun i _ => hp (v i))
    have step (a : A) (v : Fin n → A) : info p (Fin.cons a v) - ((n+1:ℕ):ℝ)*H =
        (info p v - (n:ℝ)*H) + (-log (p a) - H) := by
      dsimp only [info,wt]; rw [Fin.prod_univ_succ]; simp only [Fin.cons_succ,Fin.cons_zero,
        log_mul (hp _).ne' (show (∏ j, p (v j)) ≠ 0 from (wpos v).ne'),Nat.cast_succ]; ring
    have shift (c : ℝ) : (∑ w : Fin n → A, wt p w*((info p w - (n:ℝ)*H)+c)^2) = (n:ℝ)*V+c^2 := by
      have atom (w : Fin n → A) : wt p w*((info p w-(n:ℝ)*H)+c)^2 =
          wt p w*(info p w-(n:ℝ)*H)^2 + (wt p w*(info p w-(n:ℝ)*H))*(2*c) + wt p w*c^2 := by ring
      simp_rw [atom]; rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,var,mean,norm]; ring
    refine ⟨?_,?_,?_⟩
    · have e := split_mean p n (fun _ => (1:ℝ)); simpa [norm,pn] using e
    · rw [split_mean]; simp_rw [step,mul_add,sum_add_distrib,mean,←sum_mul,norm,zero_add,one_mul]
      exact center
    · rw [split_mean]; simp_rw [step,shift,mul_add,sum_add_distrib,←sum_mul,pn,one_mul]
      change _ + V = _; push_cast; ring

/-- **A persistent mixture can produce a quadratic term in block varentropy.**
Let $p$ and $q$ be probability vectors with all entries strictly positive on two finite
alphabets, let $0<a<1$ and let $n \ge 0$ be a block length. The tagged block law gives a block
$x$ from the first alphabet the weight $a\prod_i p(x_i)$ and a block $y$ from the second the
weight $(1-a)\prod_i q(y_i)$, so the source tag stays visible. With natural logarithms, write
$H_p=-\sum_x p(x)\log p(x)$ and $V_p=\sum_x p(x)(-\log p(x)-H_p)^2$ for the letter entropy
and varentropy, and likewise $H_q, V_q$. Then the tagged weights sum to one, the mean block
surprisal is $\mu=a(nH_p-\log a)+(1-a)(nH_q-\log(1-a))$, and the variance of the block
surprisal is $n[aV_p+(1-a)V_q]$ plus $a(1-a)[n(H_p-H_q)+\log((1-a)/a)]^2$. For $n=0$ only the
tag remains.

Source: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024 (§6.3, Example 6.2(b), p. 110; Exercise II.2, p. 265)](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf)
study a selector fixed across a source block. The exact finite variance decomposition for
tagged iid sources is derived here; no untagged information-spectrum limit is claimed. -/
public theorem mixture_block_varentropy {X Y : Type u} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (pn : ∑ x, p x = 1) (qn : ∑ y, q y = 1) (a : ℝ) (ha : a ∈ Set.Ioo 0 1) (n : ℕ) :
    let H := fun {Z : Type u} [Fintype Z] (v : Z → ℝ) => ∑ i,v i*(-log (v i))
    let V := fun {Z : Type u} [Fintype Z] (v : Z → ℝ) => ∑ i,v i*(-log (v i)-H v)^2
    let b := 1-a
    let W : (Fin n → X) ⊕ (Fin n → Y) → ℝ := Sum.elim
      (fun x => a*∏ i,p (x i)) (fun y => b*∏ i,q (y i))
    let μ := a*((n:ℝ)*H p-log a) + b*((n:ℝ)*H q-log b)
    (∑ z, W z) = 1 ∧ (∑ z, W z*(-log (W z))) = μ ∧
      (∑ z, W z*(-log (W z)-μ)^2) =
        (n:ℝ)*(a*V p+b*V q) + a*b*((n:ℝ)*(H p-H q)+log (b/a))^2 := by
  intro H V b W μ
  have hb : 0 < b := sub_pos.mpr ha.2
  have row {Z : Type u} [Fintype Z] (v : Z → ℝ) (hv : ∀ i, 0<v i) (vn : ∑ i,v i=1)
      (t : ℝ) (ht : 0<t) :
      (∑ w : Fin n → Z,t*wt v w) = t ∧
      (∑ w : Fin n → Z,t*wt v w*(-log (t*wt v w))) = t*((n:ℝ)*H v-log t) ∧
      (∑ w : Fin n → Z,t*wt v w*(-log (t*wt v w)-μ)^2) =
        t*((n:ℝ)*V v+((n:ℝ)*H v-log t-μ)^2) := by
    obtain ⟨norm,mean,var⟩ := iid_moments v hv vn n
    change (∑ w : Fin n → Z, wt v w*(info v w - (n:ℝ)*H v))=0 at mean
    change (∑ w : Fin n → Z, wt v w*(info v w - (n:ℝ)*H v)^2)=(n:ℝ)*V v at var
    let c := (n:ℝ)*H v - log t - μ
    have eq (w : Fin n → Z) : -log (t*wt v w)-μ = (info v w-(n:ℝ)*H v)+c := by
      rw [log_mul ht.ne' (show wt v w ≠ 0 from (prod_pos (fun i _ => hv (w i))).ne')]
      dsimp only [info,c]; ring
    have m (w : Fin n → Z) : t*wt v w*(-log (t*wt v w)) =
        t*(wt v w*(info v w-(n:ℝ)*H v)) + (t*((n:ℝ)*H v-log t))*wt v w := by
      have h := eq w; dsimp only [c] at h; linear_combination t*wt v w*h
    have s (w : Fin n → Z) : t*wt v w*(-log (t*wt v w)-μ)^2 =
        t*(wt v w*(info v w-(n:ℝ)*H v)^2) + (2*t*c)*(wt v w*(info v w-(n:ℝ)*H v)) +
          (t*c^2)*wt v w := by rw [eq]; ring
    simp_rw [m,s]; simp only [sum_add_distrib,←mul_sum,norm,var,mean]; simp [c]; ring
  obtain ⟨p₀,p₁,p₂⟩ := row p hp pn a ha.1
  obtain ⟨q₀,q₁,q₂⟩ := row q hq qn b hb
  simp only [Fintype.sum_sum_type, W, Sum.elim_inl, Sum.elim_inr]
  change _ ∧ _ ∧ _
  dsimp only [wt] at p₀ p₁ p₂ q₀ q₁ q₂
  rw [p₀,p₁,p₂,q₀,q₁,q₂]; dsimp only [μ,b]; rw [log_div hb.ne' ha.1.ne']; constructor
  · ring
  · exact ⟨rfl,by ring⟩

end InformationTheory
