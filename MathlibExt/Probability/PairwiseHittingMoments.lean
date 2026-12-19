/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Integer second-moment bounds for hitting samplers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problems 3.7(2) and 3.9(2), pp. 76–77. The problems ask for a variance bound and an improved
asymptotic sample count.

The two-moment bound at the optimal integer parameter, the choice of that parameter and its
attainment on counts $0$, $j$, $j+1$ are the Dawson–Sankoff inequality: D. Dawson and
D. Sankoff, *An inequality for probabilities*, Proc. Amer. Math. Soc. 18 (1967), 504–507
(not read; unverified).
The first clause of `miss` is the second-moment (Cauchy–Schwarz) bound. The inequality for every
integer $j\ge1$, the exact equality criterion, the tolerance corollary and the concrete finite
example are derived here.
-/

@[expose] public section
namespace ProbabilityTheory.HittingMoments
open Finset
variable {S I : Type*} [Fintype S] [Fintype I]

/-- **Weighted mean on a finite seed set.** Sum the products of the values and their seed
weights. Nonnegative weights of sum one give the usual expectation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problems 3.7 and 3.9, pp. 76–77, concern samples and hitting probabilities. The finite
weighted notation is defined here. -/
def mean (w f : S → ℝ) : ℝ := ∑ s, w s * f s

/-- **Integer hit count on a seed.** For finitely many slots indexed by $I$, let the Boolean
test of each slot record whether it lands in a chosen target. Count true entries, including
separate slots even when two queries return the same sampled point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77, asks for hitting samplers; this finite integer count is defined here.
-/
def count (b : I → S → Bool) (s : S) : ℕ := (univ.filter (fun i ↦ b i s)).card

/-- **A discrete two-moment lower bound.** For a natural-valued count on finitely many seeds
of nonnegative weight, write $H$ for the total weight having positive count, $m$ for the
weighted mean count and $v$ for the weighted mean of $C(C-1)$. For every integer $j\ge1$,
$H\ge(2jm-v)/(j(j+1))$. Equality holds exactly when each positive-weight count is one of
$0,j,j+1$. The same inequality applies before normalization of the seed weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problems 3.7 and 3.9, pp. 76–77, ask for pairwise-independent sampling bounds. At the
optimal $j$ the bound, and its attainment on counts $0$, $j$, $j+1$, are the Dawson–Sankoff
inequality: D. Dawson and D. Sankoff, *An inequality for probabilities*,
Proc. Amer. Math. Soc. 18 (1967), 504–507 (not read; unverified). The inequality for every
integer $j\ge1$ and the exact equality criterion are derived here. -/
theorem discrete_bound (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (C : S → ℕ) (j : ℕ) (hj : 0 < j) :
    let H := mean w (fun s ↦ if C s = 0 then 0 else 1)
    let m := mean w (fun s ↦ C s)
    let v := mean w (fun s ↦ (C s : ℝ) * (C s - 1 : ℝ))
    let B := (2*j*m-v) / ((j:ℝ)*(j+1))
    B ≤ H ∧ (B = H ↔ ∀ s, 0 < w s → C s = 0 ∨ C s = j ∨ C s = j+1) := by
  intro H m v B
  let g (c : ℕ) := if c = 0 then 0 else ((c:ℝ)-j)*(c-j-1)
  have nonneg (c : ℕ) : 0 ≤ g c := by
    by_cases z : c = 0
    · simp [g,z]
    · dsimp only [g]; rw [ite_eq_right z]; rcases le_or_gt c j with h | h
      · have hh : (c:ℝ) ≤ j := by exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hh : (j:ℝ)+1 ≤ c := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
  have vanish (c : ℕ) : g c = 0 ↔ c = 0 ∨ c = j ∨ c = j+1 := by
    by_cases z : c = 0
    · simp [z,g]
    · have aux : (c:ℝ) - j - 1 = 0 ↔ c = j+1 := by
        constructor
        · intro eq; exact_mod_cast (by linarith : (c:ℝ) = j+1)
        · rintro rfl; push_cast; ring
      simp [g,z,mul_eq_zero,sub_eq_zero,aux]
  have iden : (j:ℝ)*(j+1)*H - (2*j*m-v) = ∑ s, w s * g (C s) := by
    dsimp only [H,m,v,mean]; rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro s _
    by_cases z : C s = 0 <;> simp [g,z]; ring
  have pos : 0 < (j:ℝ)*(j+1) := by positivity
  have NN := sum_nonneg (s := (univ : Finset S)) (fun s _ ↦ mul_nonneg (hw s) (nonneg (C s)))
  refine ⟨(div_le_iff₀ pos).mpr (by linarith [iden,NN]), ?_⟩
  constructor
  · intro eq s hs; have zero : (∑ s, w s * g (C s)) = 0 := by
      rw [← iden]; apply sub_eq_zero.mpr; have hx := (div_eq_iff pos.ne').mp eq
      linarith [hx]
    have each := (sum_eq_zero_iff_of_nonneg (fun s _ ↦ mul_nonneg (hw s) (nonneg (C s)))).mp zero
    exact (vanish _).mp ((mul_eq_zero.mp (each s (mem_univ _))).resolve_left hs.ne')
  · intro h; apply (div_eq_iff pos.ne').mpr
    have zz : (∑ s, w s * g (C s)) = 0 := sum_eq_zero (fun s _ ↦ by
      by_cases z : w s = 0
      · rw [z,zero_mul]
      · rw [(vanish _).mpr (h s (lt_of_le_of_ne (hw s) (Ne.symm z))), mul_zero])
    linarith [iden,zz]

/-- **Best integer parameter for the bound.** For mean count $m\ge0$ and second factorial
moment $v$, any positive integer $j$ with $(j-1)m\le v\le jm$ maximizes the lower bound
$(2km-v)/(k(k+1))$ among positive integer parameters $k$. At a shared endpoint either
adjacent choice gives the same bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9(2), p. 77, asks for a sample-size improvement. The optimal choice of the integer
parameter is part of the Dawson–Sankoff inequality: D. Dawson and D. Sankoff, *An inequality
for probabilities*, Proc. Amer. Math. Soc. 18 (1967), 504–507 (not read; unverified). -/
theorem best_parameter {m v : ℝ} (hm : 0 ≤ m) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (lo : ((j : ℝ) - 1) * m ≤ v) (hi : v ≤ j * m) :
    (2*k*m-v) / ((k:ℝ)*(k+1)) ≤ (2*j*m-v) / ((j:ℝ)*(j+1)) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have iden : (2*j*m-v)*(k*(k+1):ℝ) - (2*k*m-v)*(j*(j+1):ℝ) =
      ((k:ℝ)-j)*(2*j*k*m - v*(k+j+1)) := by ring
  rcases lt_trichotomy k j with less | eq | more
  · have h : (k:ℝ)+1 ≤ j := by exact_mod_cast less
    have hmul := mul_le_mul_of_nonneg_right lo (by positivity : (0:ℝ) ≤ k+j+1)
    have h2 := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ j+1) hm)
      (by linarith : 0 ≤ (j:ℝ)-k-1)
    have hn : 2*j*k*m ≤ v*(k+j+1) := by nlinarith only [hmul,h2]
    nlinarith only [iden, mul_nonneg_of_nonpos_of_nonpos
      (by linarith : (k:ℝ)-j ≤ 0) (sub_nonpos.mpr hn)]
  · subst k; rfl
  · have h : (j:ℝ)+1 ≤ k := by exact_mod_cast more
    have hmul := mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ k+j+1)
    have h2 := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ j) hm) (by linarith : 0 ≤ (k:ℝ)-j-1)
    have hn : v*(k+j+1) ≤ 2*j*k*m := by nlinarith only [hmul,h2]
    nlinarith only [iden,mul_nonneg (by linarith : 0 ≤ (k:ℝ)-j) (sub_nonneg.mpr hn)]

private def bit (a : Bool) : ℝ := if a then 1 else 0
omit [Fintype S] in
private lemma bit_count (b : I → S → Bool) (s : S) :
    (count b s : ℝ) = ∑ i, bit (b i s) := by
  simp only [count,bit,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

private theorem factorial_moments (w : S → ℝ) (b : I → S → Bool) (p : ℝ)
    (marg : ∀ i, mean w (fun s ↦ if b i s then 1 else 0) = p)
    (pair : ∀ i j, i ≠ j → mean w (fun s ↦ if b i s && b j s then 1 else 0) = p ^ 2)
    : let t := (Fintype.card I : ℝ)
      mean w (fun s ↦ (count b s : ℝ)) = t*p ∧
      mean w (fun s ↦ (count b s : ℝ)*(count b s - 1 : ℝ)) = t*(t-1)*p^2 := by
  classical
  intro t
  have h₁ : mean w (fun s ↦ (count b s : ℝ)) = t*p := by
    have hm (i : I) : (∑ s, w s * bit (b i s)) = p := marg i
    unfold mean; simp_rw [bit_count b, mul_sum]; rw [sum_comm]; simp_rw [hm]; simp [t]
  have h₂ : mean w (fun s ↦ (count b s : ℝ) * (count b s - 1 : ℝ)) = t*(t-1)*p^2 := by
    have mixed (i k : I) : (∑ s, w s * (bit (b i s)*bit (b k s))) =
        (if k=i then p else p^2) := by
      by_cases e : k=i
      · subst k; have B (s : S) : bit (b i s)*bit (b i s) = bit (b i s) := by
          cases b i s <;> simp [bit]
        simp only [B,ite_true]; exact (show mean w (fun s ↦ bit (b i s)) = p from marg i)
      · rw [ite_eq_right e]
        have B (s : S) : bit (b i s)*bit (b k s) = (if b i s && b k s then 1 else 0 : ℝ) := by
          cases b i s <;> cases b k s <;> simp [bit]
        simp only [B]; exact pair i k (Ne.symm e)
    have hitrow (i : I) : (∑ k, if k=i then p else p^2) = t*p^2+(p-p^2) := by
      have eq (k : I) : (if k=i then p else p^2) = p^2+(if k=i then p-p^2 else 0) := by
        split <;> ring
      simp_rw [eq]; simp [sum_add_distrib,t]
    have sqr : (∑ s, w s*((count b s:ℝ)*(count b s:ℝ))) = t*(t*p^2+(p-p^2)) := by
      simp_rw [bit_count b, sum_mul, mul_sum]; rw [sum_comm]
      have sw (i : I) : (∑ s, ∑ k, w s * (bit (b i s) * bit (b k s))) =
          ∑ k, ∑ s, w s * (bit (b i s) * bit (b k s)) := sum_comm
      simp_rw [sw,mixed,hitrow]; simp [t, mul_add]
    unfold mean at h₁ ⊢
    simp_rw [mul_sub, mul_one, sum_sub_distrib]; rw [sqr,h₁]; ring
  exact ⟨h₁,h₂⟩

/-- **Pairwise hitting bound with its equality case.** On a finite seed space with
nonnegative weights, let $t$ Boolean hit indicators each have hit mass $p$, with joint hit mass
$p^2$ for every pair of distinct slots, and let $j\ge1$ be an integer. Write $H$ for the total
weight of the seeds with at least one hit and $B=(2jtp-t(t-1)p^2)/(j(j+1))$. Then $B\le H$, and
$B=H$ exactly when every seed of positive weight has hit count $0$, $j$ or $j+1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problems 3.7(2) and 3.9(2), pp. 76–77, ask for improved tails and hitting samplers. At the
optimal $j$ the bound is the Dawson–Sankoff inequality: D. Dawson and D. Sankoff, *An inequality
for probabilities*, Proc. Amer. Math. Soc. 18 (1967), 504–507 (not read; unverified). The bound
for every integer $j\ge1$ and the equality criterion are derived here. -/
theorem sampler (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (b : I → S → Bool) (p : ℝ)
    (marg : ∀ i, mean w (fun s ↦ if b i s then 1 else 0) = p)
    (pair : ∀ i j, i ≠ j → mean w (fun s ↦ if b i s && b j s then 1 else 0) = p ^ 2)
    (j : ℕ) (hj : 0 < j) :
    let t := (Fintype.card I : ℝ)
    let B := (2*j*t*p-t*(t-1)*p^2) / ((j:ℝ)*(j+1))
    let H := mean w (fun s ↦ if count b s = 0 then 0 else 1)
    B ≤ H ∧ (B = H ↔ ∀ s, 0 < w s → count b s = 0 ∨ count b s = j ∨ count b s = j+1) := by
  classical
  intro t B H
  obtain ⟨h₁,h₂⟩ := factorial_moments w b p marg pair
  have h := discrete_bound w hw (count b) j hj
  rw [h₁,h₂] at h
  simpa [B,H,mul_assoc,mul_left_comm,mul_comm] using h


/-- **Miss probability with only pairwise hit independence.** On a finite probability space,
suppose $t>0$ sample slots each hit a given target with probability $0<p\le1$, and every
distinct pair hits it together with probability $p^2$. The chance that all miss is at most
$(1-p)/(1+(t-1)p)$. Consequently, a nonnegative tolerance $d$ with $1-p\le dtp$ suffices to
make the probability of missing at most $d$. No joint independence of the slots is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9(2), p. 77, asks for a pairwise hitting sampler with an asymptotic sample count.
The first bound is the second-moment (Cauchy–Schwarz) bound
$\Pr[C>0]\ge(\mathbb{E}C)^2/\mathbb{E}[C^2]$ for the hit count $C$; see J. Yang, F. Alajaji and
G. Takahara, *A short survey on bounding the union probability using partial information*,
arXiv:1710.07576, §2.1.1, eq. (18) (not read; unverified). The tolerance corollary is derived
here. -/
theorem miss [Nonempty I] (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (mass : ∑ s, w s = 1)
    (b : I → S → Bool) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (marg : ∀ i, mean w (fun s ↦ if b i s then 1 else 0) = p)
    (pair : ∀ i j, i ≠ j → mean w (fun s ↦ if b i s && b j s then 1 else 0) = p ^ 2) :
    let t := (Fintype.card I : ℝ)
    let P := mean w (fun s ↦ if count b s = 0 then 1 else 0)
    P ≤ (1-p)/(1+(t-1)*p) ∧ (∀ d ≥ 0, 1-p ≤ d*t*p → P ≤ d) := by
  intro t P
  have ht : 1 ≤ t := by dsimp [t]; exact_mod_cast (Fintype.card_pos (α := I) : 1 ≤ Fintype.card I)
  let k := 1+(t-1)*p
  have hk : 0 < k := by dsimp [k]; positivity [sub_nonneg.mpr ht]
  obtain ⟨h₁,h₂⟩ := factorial_moments w b p marg pair
  change (∑ s, w s * (count b s : ℝ)) = t*p at h₁
  change (∑ s, w s * ((count b s : ℝ)*(count b s - 1 : ℝ))) = t*(t-1)*p^2 at h₂
  let H := mean w (fun s ↦ if count b s = 0 then 0 else 1)
  have prob : P+H=1 := by
    dsimp [P,H,mean]; rw [← sum_add_distrib,← mass]; apply sum_congr rfl; intro s _
    by_cases z : count b s=0 <;> simp [z,mass]
  have sqr (s : S) : 0 ≤ w s*((count b s:ℝ)*(count b s-1:ℝ)) + (1-2*k)*(w s*count b s) +
      k^2 * (w s*(if count b s = 0 then 0 else 1)) := by
    by_cases z : count b s = 0
    · simp [z]
    · rw [ite_eq_right z,mul_one]; nlinarith only [mul_nonneg (hw s) (sq_nonneg ((count b s:ℝ)-k))]
  have E := sum_nonneg (s := (univ : Finset S)) (fun s _ ↦ sqr s)
  simp only [sum_add_distrib,← mul_sum,h₁,h₂] at E
  change 0 ≤ t*(t-1)*p^2+(1-2*k)*(t*p)+k^2*H at E
  have small : t*p ≤ k*H := by
    apply le_of_mul_le_mul_left (a := k) _ hk
    dsimp only [k] at E ⊢; nlinarith only [E]
  have missBound : P*k ≤ 1-p := by
    have hh := congrArg (fun x : ℝ ↦ k*x) prob
    change k*(P+H)=k*1 at hh; dsimp only [k] at hh small ⊢; nlinarith only [hh,small]
  refine ⟨(le_div_iff₀ hk).mpr missBound, fun d hd h ↦ ?_⟩
  apply (mul_le_mul_iff_left₀ hk).mp
  exact missBound.trans (h.trans (by
    dsimp [k]; nlinarith only [mul_nonneg hd (sub_nonneg.mpr hp')]))

end ProbabilityTheory.HittingMoments
