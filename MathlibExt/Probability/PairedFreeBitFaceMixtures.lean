/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Paired observations from hidden bit-fixing faces

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, oblivious bit-fixing and flat sources, pp. 171–173. Vadhan describes uniform free bits
among fixed bits. The mixture model and signed two-word reconstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedFreeBitFaceMixtures
open Finset

/-- **Ternary coordinate report from two samples on a bit-fixing face.** The hidden
coordinate is fixed zero, fixed one, or free, in this order. The observed pair is two zeros,
two ones, or unequal, in the same indexing convention. Two independent fair bits give the
third row; the two possible orientations of a disagreement are not distinguished.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, oblivious bit-fixing and flat sources, pp. 171–173. Vadhan describes fixed and free
coordinates. The three-outcome paired report is defined here. -/
noncomputable def channel (a b : Fin 3) : ℝ :=
  if a=2 then (if b=2 then 1/2 else 1/4) else (if a=b then 1 else 0)

/-- **A signed product statistic recovers arbitrary mixtures of bit-fixing faces.**
For a finite coordinate set, choose one latent ternary face, then draw two words from that
face independently, with independent fair bits at its free sites. There is no independence
assumption on the hidden face coordinates. The law of the coordinatewise ternary reports
recovers the weight of every face. One fair free bit and an equal mixture of the fixed
zero and fixed one faces instead agree on all single-word observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, oblivious bit-fixing and flat sources, pp. 171–173. Vadhan discusses oblivious bit-fixing
sources. The inverse for mixtures from paired words and the single-word ambiguity are proved
here. -/
theorem recover {I : Type*} [Fintype I] [DecidableEq I] (w : (I → Fin 3) → ℝ) :
    let dual := fun b a : Fin 3 ↦ if b=2 then (if a=2 then (2:ℝ) else -1/2)
      else if a=b then 1 else 0
    let read := fun (w : (I → Fin 3) → ℝ) (y : I → Fin 3) ↦ ∑ x,w x*∏ i,channel (x i) (y i)
    (∀ a,(∑ y,read w y*∏ i,dual (y i) (a i))=w a) ∧
      (∀ v,read w=read v ↔ w=v) ∧
      (∀ b : Bool,(if b then (1:ℝ) else 0)/2+(if b then 0 else 1)/2=1/2) := by
  classical
  intro dual read
  have localInv (x a : Fin 3) : (∑ b,channel x b*dual b a)=if x=a then 1 else 0 := by
    fin_cases x <;> fin_cases a <;> norm_num [channel,dual,Fin.sum_univ_succ]
  have inv (z : (I → Fin 3) → ℝ) (a : I → Fin 3) : (∑ y,read z y*∏ i,dual (y i) (a i))=z a := by
    dsimp only [read]; simp_rw [sum_mul]; rw [sum_comm]
    have row x : (∑ y : I → Fin 3,(z x*∏ i,channel (x i) (y i))*(∏ i,dual (y i) (a i)))=
        if x=a then z x else 0 := by
      simp_rw [mul_assoc,← prod_mul_distrib]; rw [← mul_sum,
        ← Fintype.prod_sum (fun i b ↦ channel (x i) b*dual b (a i))]
      simp_rw [localInv]; rw [prod_boole]; simp only [mem_univ,true_implies]
      by_cases eq : x=a
      · subst x; simp
      · have no : ¬∀ i,x i=a i := fun e ↦ eq (funext e); simp [eq,no]
    simp_rw [row]; simp
  refine ⟨inv w,?_,?_⟩
  · intro v; constructor
    · intro same; funext a; rw [← inv w a,same,inv]
    · rintro rfl; rfl
  · intro b; cases b <;> norm_num

end MathlibExt.Probability.PairedFreeBitFaceMixtures
