/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **One fixed-margin test works against every increased success-odds ratio.**
For $i=0,\dots,k$ let $W_i=\binom ni\binom m{k-i}$, $T_i=W_i\theta^i$ and
$U_i=W_i(u\theta)^iu^{k-i}$, where $u>0$ and $\theta\ge1$. Then $U_i/\sum_jU_j=T_i/\sum_jT_j$ for
every $i$. Let $h$ reject when $i>c$ and randomize with probability $\gamma\in[0,1]$ at $i=c$.
Among all randomized tests $g$ with $\sum_iW_ig_i\le\sum_iW_ih_i$, none has larger
$\sum_iT_ig_i/\sum_iT_i$ than $h$. Size is compared without the common null normalizer. The
alternative normalizer $\sum_iT_i$ is assumed positive. Read probabilistically, $U$ is
proportional to the joint masses of two independent binomial counts with group sizes $n,m$ and
success odds $u\theta,u$ that total $k$, so the conditional law of the first count given the
total does not depend on $u$; the theorem proves the identity, not this model.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.1, pp. 276–277, formulates testing with one error constrained;
Theorem 14.11 (Neyman–Pearson Lemma), §14.4, p. 284, gives the most-powerful property of the
randomized likelihood-ratio test at each fixed odds ratio, since the likelihood ratio
$\theta^i$ is nondecreasing in $i$. The conditional identity and the fact that one test serves
every $\theta\ge1$ are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fixed_margin_odds_test (n m k : ℕ) (u θ γ : ℝ) (hu : 0 < u) (hθ : 1 ≤ θ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (c : ℕ) :
    let W := fun i : Fin (k+1) => ((n.choose i.val : ℕ) : ℝ) * (m.choose (k-i.val) : ℕ)
    let T := fun i : Fin (k+1) => W i * θ^i.val
    let U := fun i : Fin (k+1) => W i * (u*θ)^i.val * u^(k-i.val)
    let h := fun i : Fin (k+1) => if c < i.val then (1:ℝ) else if i.val = c then γ else 0
    let E := fun (v f : Fin (k+1) → ℝ) => ∑ i, v i*f i
    0 < ∑ i, T i → (∀ i, U i / (∑ j, U j) = T i / (∑ j, T j)) ∧
      IsGreatest {z : ℝ | ∃ g : Fin (k+1) → ℝ, (∀ i, g i ∈ Set.Icc 0 1) ∧
        E W g ≤ E W h ∧ E T g / (∑ i, T i) = z} (E T h / (∑ i, T i)) := by
  classical
  intro W T U h E norm
  have pos i : 0 ≤ W i := by dsimp only [W]; positivity
  have shape i : U i = u^k*T i := by
    have e : i.val+(k-i.val)=k := by omega
    have powu : u^k = u^i.val * u^(k-i.val) := by rw [←pow_add,e]
    dsimp only [U,T]; rw [mul_pow,powu]; ring
  have sum : ∑ i, U i = u^k*∑ i,T i := by simp_rw [shape,←mul_sum]
  have good i : h i ∈ Set.Icc (0:ℝ) 1 := by
    dsimp only [h]; split
    · exact ⟨zero_le_one,le_rfl⟩
    · split <;> first | exact hγ | exact ⟨le_rfl,zero_le_one⟩
  refine ⟨fun i => by rw [shape,sum]; field_simp [hu.ne',norm.ne'],⟨⟨h,good,le_rfl,rfl⟩,?_⟩⟩
  rintro _ ⟨g,hg,size,rfl⟩; apply div_le_div_of_nonneg_right _ norm.le
  have point (i : Fin (k+1)) : 0 ≤ W i*((h i-g i)*(θ^i.val-θ^c)) := by
    apply mul_nonneg (pos i); rcases lt_trichotomy i.val c with low|equal|high
    · have z : h i = 0 := by simp [h,low.ne,not_lt_of_ge low.le]
      rw [z]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hg i).1])
        (sub_nonpos.mpr (pow_le_pow_right₀ hθ low.le))
    · simp [equal]
    · have z : h i = 1 := by simp [h,high]
      rw [z]; exact mul_nonneg (sub_nonneg.mpr (hg i).2)
         (sub_nonneg.mpr (pow_le_pow_right₀ hθ high.le))
  have diff : E T h-E T g = θ^c*(E W h-E W g) + ∑ i,W i*((h i-g i)*(θ^i.val-θ^c)) := by
    dsimp only [E,T]; rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  apply sub_nonneg.mp; rw [diff]; exact add_nonneg
    (mul_nonneg (pow_nonneg (zero_le_one.trans hθ) _) (sub_nonneg.mpr size))
    (sum_nonneg fun i _ => point i)

end InformationTheory
