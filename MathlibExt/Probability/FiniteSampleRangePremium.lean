/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Span gain from sampling distinct observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan samples independent uniform
oracle inputs. The comparison of the two explicit gap sums below is proved here; reading them as
expected spans under two sampling schemes is not formalized.
-/

@[expose] public section
namespace MathlibExt.Probability.FiniteSampleRangePremium
open Finset

/-- **Falling-factorial ratio.** `side N a k` is $\prod_{j<k}(a-j)/(N-j)$, where the natural
subtractions are truncated at zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan draws independent uniform
oracle inputs. This product is defined here. -/
noncomputable def side (N a : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => side N a k*(((a-k:ℕ):ℝ)/(N-k:ℕ))

/-- **Comparison of two weighted gap sums.** Let $0<k\le N$, and for each index $i$ let
$0<a_i<N$ and $g_i\ge0$. Then `side N b k` equals $\binom bk/\binom Nk$ for every $b$, and
$\sum_i g_i\bigl(1-(a_i/N)^k-((N-a_i)/N)^k\bigr)$ is at most
$\sum_i g_i\bigl(1-\mathrm{side}(N,a_i,k)-\mathrm{side}(N,N-a_i,k)\bigr)$. For $k\ge2$ the two
sums are equal exactly when every $g_i$ is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan uses independent uniform
samples for oracle averaging. The comparison and its equality criterion are proved here. -/
theorem premium {I : Type*} [Fintype I] (N k : ℕ) (positive : 0 < k) (cap : k ≤ N)
    (a : I → ℕ) (g : I → ℝ) (interior : ∀ i, 0 < a i ∧ a i < N) (nn : ∀ i, 0 ≤ g i) :
    let iid := fun b : ℕ ↦ ((b:ℝ)/N)^k; let cross := fun (f : ℕ → ℝ) i ↦ 1-f (a i)-f (N-a i)
    (∀ b,side N b k=(b.choose k:ℝ)/N.choose k) ∧
      (∑ i,g i*cross iid i) ≤ ∑ i,g i*cross (fun b ↦ side N b k) i ∧
      (2 ≤ k → ((∑ i,g i*cross iid i)=(∑ i,g i*cross (fun b ↦ side N b k) i) ↔ ∀ i,g i=0)) := by
  intro iid cross
  have np : (0:ℝ)<N := by exact_mod_cast (positive.trans_le cap)
  have dif b j (stop : j≤N) : side N b j=(b.descFactorial j:ℝ)/N.descFactorial j := by
    induction j with
    | zero => simp [side]
    | succ j ih => rw [side,ih (by omega)]; simp only [Nat.descFactorial_succ,Nat.cast_mul]; ring
  have formula b : side N b k=(b.choose k:ℝ)/N.choose k := by
    rw [dif b k cap,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; have fac : (k.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  have factor b (lo : 0<b) (hi : b<N) j (h : j<N) :
      (((b-j:ℕ):ℝ)/(N-j:ℕ)) ≤ (b:ℝ)/N ∧ (0<j → (((b-j:ℕ):ℝ)/(N-j:ℕ)) < (b:ℝ)/N) := by
    have den : (0:ℝ)<(N-j:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h
    have bp : (0:ℝ)<b := by exact_mod_cast lo
    by_cases cut : b≤j
    · simp only [Nat.sub_eq_zero_of_le cut,Nat.cast_zero,zero_div]
      exact ⟨(div_pos bp np).le,fun _ ↦ div_pos bp np⟩
    · have bj : j≤b := by omega
      have hb : (b:ℝ)<N := by exact_mod_cast hi
      rw [div_le_div_iff₀ den np]; push_cast [Nat.cast_sub bj,Nat.cast_sub h.le]; constructor
      · nlinarith [mul_nonneg (show (0:ℝ)≤j by positivity) (sub_nonneg.mpr hb.le)]
      · intro jp; apply (div_lt_div_iff₀ (sub_pos.mpr (show (j:ℝ)<N by exact_mod_cast h)) np).mpr
        have jpos : (0:ℝ)<j := by exact_mod_cast jp
        nlinarith [mul_pos jpos (sub_pos.mpr hb)]
  have bound b (lo : 0<b) (hi : b<N) j (stop : j≤N) :
      side N b j ≤ ((b:ℝ)/N)^j ∧ (2≤j → side N b j < ((b:ℝ)/N)^j) := by
    induction j with
    | zero => simp [side]
    | succ j ih =>
      rw [side,pow_succ]; have f := factor b lo hi j (by omega); have prev := (ih (by omega)).1
      have mid := mul_le_mul_of_nonneg_right prev (show 0 ≤ ((b-j:ℕ):ℝ)/(N-j:ℕ) by positivity)
      have pw : 0 < ((b:ℝ)/N)^j := pow_pos (div_pos (by exact_mod_cast lo) np) _
      exact ⟨mid.trans (mul_le_mul_of_nonneg_left f.1 pw.le),
        fun ok ↦ mid.trans_lt (mul_lt_mul_of_pos_left (f.2 (by omega)) pw)⟩
  have gap i : 0 ≤ cross (fun b ↦ side N b k) i-cross iid i ∧
      (2≤k → 0 < cross (fun b ↦ side N b k) i-cross iid i) := by
    obtain ⟨lo,hi⟩ := interior i; have l := bound (a i) lo hi k cap
    have r := bound (N-a i) (by omega) (by omega) k cap
    dsimp [cross,iid]; exact ⟨by linarith [l.1,r.1],fun z ↦ by linarith [l.2 z,r.1]⟩
  have non i := mul_nonneg (nn i) (gap i).1
  refine ⟨formula,sum_le_sum (fun i _ ↦ by have := non i; nlinarith),?_⟩; intro two; constructor
  · intro eq i; have zero : (∑ i,g i*(cross (fun b ↦ side N b k) i-cross iid i))=0 := by
      simp_rw [mul_sub,sum_sub_distrib,← eq,sub_self]
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ non j)).mp zero i (mem_univ _)
    exact (mul_eq_zero.mp z).resolve_right ((gap i).2 two).ne'
  · intro zero; simp [zero]

end MathlibExt.Probability.FiniteSampleRangePremium
