/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Variance of a random permutation matching

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance expansion, pp. 68–69; §4.1.3, Lemma 4.15, pp. 89–90. Vadhan expands sampling
variance and compares bipartite edge counts. This experiment samples a perfect assignment rather
than independent edges or a rectangular vertex set.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PermutedEdgeScoreVariance
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Score of an assignment.** Sum one real edge weight per left vertex and use every
right endpoint once, according to a permutation of a finite common index set. The law in
the variance theorem is uniform on all bijections, not independent column selection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance expansion, pp. 68–69; §4.1.3, Lemma 4.15, pp. 89–90. Vadhan counts edges between
vertex sets. This statistic selects a perfect matching in a square weighted table. -/
noncomputable def score (w : I → I → ℝ) (σ : Equiv.Perm I) := ∑ i,w i (σ i)

private def total (f : Equiv.Perm I → ℝ) := ∑ σ,f σ

private theorem swapSum (f : Equiv.Perm I → ℝ) (a b : I) :
    total (fun σ ↦ f (σ*Equiv.swap a b))=total f := Equiv.sum_comp (Equiv.mulRight _) f

private theorem one (i : I) (f : I → ℝ) :
    (Fintype.card I:ℝ)*total (fun σ ↦ f (σ i))=(Fintype.card (Equiv.Perm I):ℝ)*∑ j,f j := by
  have same (j : I) : total (fun σ ↦ f (σ j))=total (fun σ ↦ f (σ i)) := by
    simpa only [Equiv.Perm.mul_apply,Equiv.swap_apply_left] using swapSum (fun σ ↦ f (σ i)) i j
  calc _ = ∑ j : I,total (fun σ ↦ f (σ j)) := by simp_rw [same,sum_const,card_univ,nsmul_eq_mul]
       _ = _ := by
         unfold total; rw [sum_comm]; simp_rw [fun σ : Equiv.Perm I ↦ Equiv.sum_comp σ f]
         simp [nsmul_eq_mul]

/-- **Variance after removing row and column effects.** In a square finite table of
size at least two, separate any additive row and column terms and a residual whose row and
column sums all vanish. The mean assignment score is the sum of the additive terms. Its
variance under a uniform permutation is the residual squared norm divided by one less than
the table size. In particular the score is constant exactly when the residual vanishes.
Counts are kept unnormalized on both sides. All weights may be signed and the given
centered residual may be obtained by subtracting the row and column means and returning
the grand mean once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance expansion, pp. 68–69; §4.1.3, Lemma 4.15, pp. 89–90. Vadhan expands the variance
of sampled real scores. A random assignment forbids repeated columns; the finite-population
factor and additive equality criterion are derived for that constraint. -/
theorem assignment (w d : I → I → ℝ) (a b : I → ℝ) (size : 2 ≤ Fintype.card I)
    (parts : ∀ i j, w i j = a i + b j + d i j) (row : ∀ i, (∑ j, d i j) = 0)
    (col : ∀ j, (∑ i, d i j) = 0) :
    let N : ℝ := Fintype.card I; let M : ℝ := Fintype.card (Equiv.Perm I)
    let μ := (∑ i,a i)+(∑ j,b j)
    (∑ σ : Equiv.Perm I,score w σ)=M*μ ∧
      (N-1)*(∑ σ : Equiv.Perm I,(score w σ-μ)^2)=M*(∑ i,∑ j,(d i j)^2) ∧
      ((∀ σ,score w σ=μ) ↔ ∀ i j,d i j=0) := by
  classical
  intro N M μ
  have sub σ : score w σ=μ+score d σ := by
    unfold score; simp_rw [parts,sum_add_distrib]; rw [Equiv.sum_comp]
  have npos : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < Fintype.card I)
  have mp : 0 < M := by dsimp [M]; positivity
  have m0 i : total (fun σ ↦ d i (σ i))=0 := by
    have h := one i (d i); rw [row,mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left npos.ne'
  have mean : (∑ σ : Equiv.Perm I,score w σ)=M*μ := by
    simp_rw [sub,score,sum_add_distrib]
    rw [sum_comm (s := (univ : Finset (Equiv.Perm I))) (t := univ)]
    change _+(∑ i,total (fun σ ↦ d i (σ i)))=_; simp [m0,M,nsmul_eq_mul]
  let A := fun (i k j : I) ↦ total (fun σ ↦ d i (σ i)*d k (σ j))
  have sumA i k : (∑ j,A i k j)=0 := by
    dsimp [A,total]; rw [sum_comm]; apply sum_eq_zero; intro σ _
    rw [← mul_sum,Equiv.sum_comp,row,mul_zero]
  have cross (i k : I) (ne : k ≠ i) : (N-1)*A i k k= -A i k i := by
    have equal j (nj : j ≠ i) : A i k j=A i k k := by
      simpa only [A,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne
        (Ne.symm ne) (Ne.symm nj)] using swapSum (fun σ ↦ d i (σ i)*d k (σ k)) k j
    have h := sum_erase_add univ (A i k) (mem_univ i)
    rw [sumA] at h; rw [sum_congr rfl (fun j hj ↦ equal j (mem_erase.mp hj).1),sum_const,
      card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,
      Nat.cast_sub (by omega),Nat.cast_one] at h
    dsimp [N]; linarith
  have crossAll i k : (N-1)*A i k k=(if k=i then N*A i i i else 0)-A i k i := by
    by_cases e : k=i
    · subst k; simp only [ite_true]; ring
    · rw [ite_eq_right e,zero_sub]; exact cross i k e
  have vanish i : (∑ k,A i k i)=0 := by
    dsimp [A,total]; rw [sum_comm]; apply sum_eq_zero; intro σ _; rw [← mul_sum,col,mul_zero]
  have sqr σ : (score w σ-μ)^2=∑ i,∑ k,d i (σ i)*d k (σ k) := by
    rw [sub,add_sub_cancel_left]; unfold score; simp_rw [sq,sum_mul,mul_sum]
  have var : (N-1)*(∑ σ : Equiv.Perm I,(score w σ-μ)^2)=M*(∑ i,∑ j,(d i j)^2) := by
    simp_rw [sqr]; rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (Equiv.Perm I))) (t := univ)]
    change (N-1)*(∑ i,∑ k,A i k k)=_; rw [mul_sum,mul_sum]; apply sum_congr rfl; intro i _
    simp_rw [mul_sum,crossAll,sum_sub_distrib,vanish,sub_zero]
    simp only [sum_ite_eq',mem_univ,ite_true]
    simpa only [A,N,M,← sq,mul_sum] using one i (fun j ↦ (d i j)^2)
  refine ⟨mean,var,⟨?_,?_⟩⟩
  · intro all i j; simp [all] at var
    have z : (∑ i,∑ j,(d i j)^2)=0 := var.resolve_left mp.ne'
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ sq_nonneg (d i j)))).mp
      z i (mem_univ _)
    exact sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (d i j))).mp h j (mem_univ _))
  · intro all σ; rw [sub]; simp [score,all]

end MathlibExt.Combinatorics.PermutedEdgeScoreVariance
