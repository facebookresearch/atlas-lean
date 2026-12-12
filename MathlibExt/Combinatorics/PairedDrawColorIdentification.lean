/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identifying paired color counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut indicators, pp. 31–32; §4.1.1, random bipartite graphs, pp. 82–83. Vadhan uses
two-color cuts and discusses random bipartite graphs. The paired draws without replacement and
their inverse moment law are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairedDrawColorIdentification
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Ordered distinct-draw color sum.** Assign each member of a finite population
a sign. Add the product of both signs over all ordered pairs of different individuals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut indicators, pp. 31–32; §4.1.1, random bipartite graphs, pp. 82–83. Vadhan discusses
two-color partitions in a cut. Here colors are recorded as real signs. -/
noncomputable def distinctSum (x : I → ℝ) := ∑ i,∑ j,if j=i then 0 else x i*x j

/-- **Paired color observations identify the two population imbalances.** From each
of two populations of the same size $n\ge2$ draw an ordered pair without replacement,
independently between populations. Multiply the signs in each matched position. Record
the expected first product and the expected product of both matched signs. These two
moments agree for two experiments exactly when their signed totals agree up to exchanging
populations and negating both totals together. A zero imbalance is allowed. Neither
individual labels nor the arbitrary naming of the two colors are inferred.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut indicators, pp. 31–32; §4.1.1, random bipartite graphs, pp. 82–83. Vadhan uses cut
colors and random bipartite graphs. The without-replacement pairing experiment and its inverse
moment formula are proved here. -/
theorem identify (x y u v : I → ℝ) (size : 2 ≤ Fintype.card I)
    (binary : ∀ i, (x i) ^ 2 = 1 ∧ (y i) ^ 2 = 1 ∧ (u i) ^ 2 = 1 ∧ (v i) ^ 2 = 1) :
    let n : ℝ := Fintype.card I; let tot := fun (f : I → ℝ) ↦ ∑ i,f i
    let first := fun (f g : I → ℝ) ↦ (∑ i,∑ j,f i*g j)/n^2
    let second := fun (f g : I → ℝ) ↦ distinctSum f*distinctSum g/(n*(n-1))^2
    let A := tot x; let B := tot y; let C := tot u; let D := tot v
    first x y=A*B/n^2 ∧ second x y=(A^2-n)*(B^2-n)/(n*(n-1))^2 ∧
      ((first x y=first u v ∧ second x y=second u v) ↔
        (A=C ∧ B=D) ∨ (A=D ∧ B=C) ∨ (A= -C ∧ B= -D) ∨ (A= -D ∧ B= -C)) := by
  classical
  intro n tot first second A B C D
  have base : (2:ℝ)≤n := by dsimp [n]; exact_mod_cast size
  have nz : n≠0 := by linarith
  have nz1 : n-1≠0 := by linarith
  have dsum (a : I → ℝ) (sg : ∀ i,(a i)^2=1) : distinctSum a=(tot a)^2-n := by
    have cell i j : (if j=i then 0 else a i*a j)=a i*a j-(if j=i then 1 else 0) := by
      by_cases eq : j=i
      · subst j; have h := sg i; rw [sq] at h; simp [h]
      · simp [eq]
    dsimp only [distinctSum,tot]; simp_rw [cell,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
      ← mul_sum,← sum_mul,sum_const,card_univ,nsmul_eq_mul]; dsimp [n]; ring
  have mulsum (a b : I → ℝ) : first a b=tot a*tot b/n^2 := by
    dsimp [first,tot]; simp_rw [← mul_sum,← sum_mul]
  have pair (a b : I → ℝ) (sa : ∀ i,(a i)^2=1) (sb : ∀ i,(b i)^2=1) :
      second a b=((tot a)^2-n)*((tot b)^2-n)/(n*(n-1))^2 := by
    dsimp [second]; rw [dsum a sa,dsum b sb]
  have id1 : second x y=(A^2-n)*(B^2-n)/(n*(n-1))^2 :=
    pair x y (fun i ↦ (binary i).1) (fun i ↦ (binary i).2.1)
  have id2 : second u v=(C^2-n)*(D^2-n)/(n*(n-1))^2 :=
    pair u v (fun i ↦ (binary i).2.2.1) (fun i ↦ (binary i).2.2.2)
  refine ⟨mulsum x y,id1,?_⟩; rw [mulsum,mulsum,id1,id2]
  change (A*B/n^2=C*D/n^2 ∧ _=_) ↔ _
  constructor
  · rintro ⟨firstM,secondM⟩
    have prod : A*B=C*D := (div_left_inj₀ (pow_ne_zero 2 nz)).mp firstM
    have eq : (A^2-n)*(B^2-n)=(C^2-n)*(D^2-n) :=
      (div_left_inj₀ (pow_ne_zero 2 (mul_ne_zero nz nz1))).mp secondM
    have quad : n*((A^2+B^2)-(C^2+D^2))=0 := by
      linear_combination -eq + (A*B+C*D)*prod
    have ss := sub_eq_zero.mp ((mul_eq_zero.mp quad).resolve_left nz)
    have plus : (A+B)^2=(C+D)^2 := by nlinarith [ss,prod]
    have minus : (A-B)^2=(C-D)^2 := by nlinarith [ss,prod]
    have split (a b : ℝ) (h : a^2=b^2) : a=b ∨ a= -b := by
      have f : (a-b)*(a+b)=0 := by nlinarith
      rcases mul_eq_zero.mp f with z|z <;> first | left; linarith | right; linarith
    rcases split _ _ plus with h|h <;> rcases split _ _ minus with g|g <;>
      first | left; constructor <;> linarith | right; left; constructor <;> linarith
            | right; right; left; constructor <;> linarith
            | right; right; right; constructor <;> linarith
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩) <;> rw [a,b] <;> constructor <;> ring

end MathlibExt.Combinatorics.PairedDrawColorIdentification
