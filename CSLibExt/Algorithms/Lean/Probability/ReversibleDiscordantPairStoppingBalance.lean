/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Order
import Mathlib.Tactic

/-! # Discordant pairs in one uninterrupted reversible run -/

@[expose] public section
namespace PairStop
open Finset
variable {I : Type*} [Fintype I]

/-- **An unsuccessful equal pair transfers surviving mass to the start of the next pair.**
On a finite site roster the first pair starts with masses $p$. Each failed pair at site $i$
uses a self-transition there, then one ordinary transition to the next starting site.
The register gives the unnormalized starting masses after the specified number of failures.
It is defined on rational tables without assuming positivity or normalization.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies probabilistic
transitions. The disjoint-pair scan is local. Defined here. -/
def survivors (K : I → I → ℚ) (p : I → ℚ) : ℕ → I → ℚ
  | 0 => p
  | n+1 => fun j => ∑ i, survivors K p n i * K i i * K i j

/-- **The oriented output table pools the first discordant pair through the given horizon.**
The finite transition table and initial masses are rational. Only the first pair with two
different sites is returned, in chronological order. The horizon counts disjoint pairs, with
no restart between pairs. The table is unnormalized; its diagonal is zero, including when
no pair is tried.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies probabilistic
transitions. The truncated output register is local. Defined here. -/
def output [DecidableEq I] (K : I → I → ℚ) (p : I → ℚ) (n : ℕ) (i j : I) : ℚ :=
  if i = j then 0 else (∑ b ∈ range n, survivors K p b i) * K i j

private def step (K : I → I → ℚ) (v : I → ℚ) (j : I) := ∑ i, K j i * K i i * v i
private def iter (K : I → I → ℚ) (v : I → ℚ) : ℕ → I → ℚ
  | 0 => v
  | n+1 => step K (iter K v n)
private def pool (K : I → I → ℚ) (v : I → ℚ) (n : ℕ) (j : I) := ∑ k ∈ range n, iter K v k j

private theorem densities (K : I → I → ℚ) (p : I → ℚ) (rev : ∀ i j, p i * K i j = p j * K j i)
    (n : ℕ) (i : I) : survivors K p n i = p i * iter K (fun _ => 1) n i := by
  induction n generalizing i with
  | zero => simp [survivors,iter]
  | succ n ih =>
    simp only [survivors,iter,step,mul_sum]; apply sum_congr rfl; intro j _
    rw [ih]; linear_combination K j j * iter K (fun _ => 1) n j * rev j i

private theorem shifted (K : I → I → ℚ) (v : I → ℚ) (n : ℕ) :
    iter K (step K v) n = iter K v (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step K) ih

private theorem commute (K : I → I → ℚ) (v : I → ℚ) (n : ℕ) :
    pool K (step K v) n = step K (pool K v n) := by
  funext j; unfold pool step; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl
  intro k _; exact congrFun (shifted K v k) j

private theorem bounded (K : I → I → ℚ) (pos : ∀ i j, 0 < K i j) (v : I → ℚ)
    (M : ℚ) (lim : ∀ i, v i ≤ M) (n : ℕ) (i : I) :
    iter K v n i ≤ M * iter K (fun _ => 1) n i := by
  induction n generalizing i with
  | zero => simpa [iter] using lim i
  | succ n ih =>
    simp only [iter,step,mul_sum]; apply sum_le_sum; intro j _
    simpa only [mul_left_comm M] using
      mul_le_mul_of_nonneg_left (ih j) (mul_nonneg (pos i j).le (pos j j).le)

/-- **Reversal balance at one pooled horizon forces balance at every stopping depth.**
Start a finite nonempty rational Markov chain in positive stationary masses satisfying
detailed balance. All transitions are strictly positive. Row normalization is not needed for the
algebraic statement.
For any horizon of at least two disjoint pairs, the pooled first-discordance table is
symmetric exactly when the one-step average of the next site's holding probability is
constant across starting sites. Under that condition, after each failure count the surviving
start law is a scalar multiple of the initial masses, with scalar the corresponding power of
that common average. The masses may be unnormalized; the output comparison uses their raw scale.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transitions, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies probabilistic
transitions. The pooled-to-all-depth balance theorem is local. Proved here. -/
theorem balance [Nonempty I] [DecidableEq I] (K : I → I → ℚ) (p : I → ℚ) (hp : ∀ i, 0 < p i)
    (pos : ∀ i j, 0 < K i j) (rev : ∀ i j, p i * K i j = p j * K j i) (n : ℕ) (two : 2 ≤ n) :
    (∀ i j, output K p n i j = output K p n j i) ↔
      ∃ c : ℚ, (∀ i, (∑ j, K i j * K j j) = c) ∧ ∀ b i, survivors K p b i = p i * c^b := by
  classical
  let one : I → ℚ := fun _ => 1
  let v:=step K one
  have bill i j (ne : i≠j) : output K p n i j = (p i * K i j) * pool K one n i := by
    unfold output; rw [ite_eq_right ne]; simp_rw [densities K p rev]
    rw [←mul_sum]; unfold pool; ring
  constructor
  · intro fair
    have fixed (i j : I) : pool K one n i = pool K one n j := by
      by_cases h : i = j; · exact h ▸ rfl
      have u:=fair i j; rw [bill i j h,bill j i (Ne.symm h),←rev] at u
      exact mul_left_cancel₀ (mul_pos (hp j) (pos j i)).ne' u
    obtain ⟨m,hm⟩:=Finite.exists_max v
    refine ⟨v m,?_,?_⟩
    all_goals
      have flat (j : I) : v j = v m := by
        by_contra ne
        have low : v j < v m := lt_of_le_of_ne (hm j) ne
        have gap : iter K v 1 m < v m * iter K one 1 m := by
          change (∑ i, K m i * K i i * v i) < v m * (∑ i, K m i * K i i * 1)
          rw [mul_sum]; apply sum_lt_sum
          · intro i _; have a:=mul_le_mul_of_nonneg_left (hm i) (mul_pos (pos m i) (pos i i)).le
            simpa [mul_comm, mul_left_comm] using a
          · refine ⟨j,mem_univ _,?_⟩
            have a:=mul_lt_mul_of_pos_left low (mul_pos (pos m j) (pos j j))
            simpa [mul_comm,mul_left_comm] using a
        have strict : pool K v n m < v m * pool K one n m := by
          unfold pool; rw [mul_sum]; exact sum_lt_sum (fun k _ => bounded K pos v _ hm k m)
            ⟨1,mem_range.mpr (by omega),gap⟩
        have eq : pool K v n m = v m * pool K one n m := by
          change pool K (step K one) n m = _; rw [commute]; unfold step; dsimp [v,step,one]
          rw [sum_mul]; apply sum_congr rfl; intro i _; rw [fixed i m]; ring
        exact strict.ne eq
    · intro i; simpa [v,step,one] using flat i
    · intro b i; rw [densities K p rev]; congr 1
      change iter K one b i = v m^b
      induction b generalizing i with
      | zero => simp [iter,one]
      | succ b ih =>
        simp only [iter,step,ih,←sum_mul]; have e : (∑ j, K i j * K j j) = v m := by
          simpa [v,step,one] using flat i
        rw [e,pow_succ]; ring
  · rintro ⟨c,_,law⟩ i j; by_cases ne : i = j
    · subst j; rfl
    · rw [output,ite_eq_right ne,output,ite_eq_right (Ne.symm ne)]; simp_rw [law,←mul_sum]
      linear_combination (∑ b ∈ range n,c^b) * rev i j

end PairStop
