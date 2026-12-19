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
# Affine seed weights from unpaired key histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan constructs affine hash maps over
a finite field. The inverse for unknown seed weights from separate key observations is proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AffineKeyMarginalBackprojection
open Finset
variable {F : Type*} [Field F] [Fintype F]

/-- **Mass at an output of one affine key query.** For a specified input and
output, each slope permits one intercept. The seed table need not factor into independent
slope and intercept laws. No simultaneous observations at two keys are used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan uses slope and intercept seeds
over finite fields. The unpaired single-key observation operator is defined here. -/
def obs (w : F → F → ℝ) (x y : F) := ∑ a,w a (y-a*x)

/-- **Separate key histograms recover the centered mass in every slope row.**
Let $F$ be a finite field. For seed tables with the same total weight, all single-key output
histograms agree exactly when their difference is constant along each slope row with constants
summing to zero.
Summing the observed masses along the graph of one candidate affine function gives the
explicit inversion below. If the slope masses are supplied too, the full seed table is unique.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan proves pairwise independence
for the uniform affine family. The backprojection formula and invisible directions for nonuniform
tables are proved here. -/
theorem fibers (u v : F → F → ℝ) (total : (∑ a, ∑ b, u a b) = ∑ a, ∑ b, v a b) :
    let row := fun (w : F → F → ℝ) a ↦ ∑ b,w a b; let q : ℝ := Fintype.card F
    (∀ a b,(∑ x,obs u x (a*x+b))=q*u a b+(∑ c,row u c)-row u a) ∧
      (obs u=obs v ↔ ∃ c : F → ℝ,(∑ a,c a)=0 ∧ ∀ a b,u a b-v a b=c a) ∧
      (obs u=obs v → row u=row v → u=v) := by
  classical
  intro row q
  have nz : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have back (w : F → F → ℝ) a b : (∑ x,obs w x (a*x+b))=q*w a b+(∑ c,row w c)-row w a := by
    dsimp only [obs]; rw [sum_comm,← sum_erase_add _ _ (mem_univ a)]
    have diag x : a*x+b-a*x=b := by ring
    simp_rw [diag]; rw [sum_const,card_univ,nsmul_eq_mul]
    have off c (mem : c∈univ.erase a) : (∑ x,w c (a*x+b-c*x))=row w c := by
      have ne := sub_ne_zero.mpr (mem_erase.mp mem).1.symm
      have bij : Function.Bijective (fun x : F ↦ a*x+b-c*x) := by
        constructor
        · intro i j e; apply mul_left_cancel₀ ne; dsimp at e; linear_combination e
        · intro y; refine ⟨(y-b)/(a-c),?_⟩; field_simp; ring
      exact bij.sum_comp (w c)
    rw [sum_congr rfl off]; have e := sum_erase_add univ (row w) (mem_univ a)
    dsimp only [q]; linarith only [e]
  have diff (h : obs u=obs v) a b : q*(u a b-v a b)=row u a-row v a := by
    have e := back u a b; rw [h] at e; have f := back v a b
    change (∑ c,row u c)=∑ c,row v c at total; linarith only [e,f,total]
  refine ⟨back u,⟨?_,?_⟩,?_⟩
  · intro h; refine ⟨fun a ↦ (row u a-row v a)/q,?_,?_⟩
    · rw [← sum_div,sum_sub_distrib]; change ((∑ a,∑ b,u a b)-(∑ a,∑ b,v a b))/q=0
      rw [total,sub_self,zero_div]
    · intro a b; apply (eq_div_iff nz).mpr; rw [mul_comm]; exact diff h a b
  · rintro ⟨c,zero,eq⟩; funext x y; apply sub_eq_zero.mp
    dsimp only [obs]; rw [← sum_sub_distrib]; simpa only [eq] using zero
  · intro h r; funext a b; have e := diff h a b; rw [r,sub_self] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz)

end MathlibExt.Combinatorics.AffineKeyMarginalBackprojection
