/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

/-!
# Recognizing a pair-cut value table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines graph cut size and
asks for its maximum. The inverse recognition and coefficient formula for a signed cut table are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairCutOracleSpectrum
open BooleanCube Finset

/-- **Weighted pair-cut value at a bit coloring.** Each two-element coordinate set
indexes one undirected edge. Its contribution is its weight if its two bits disagree and
zero otherwise. Entries of the weight table at other coordinate sets are ignored.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines cuts by crossing
edges. This real-valued pair table permits signed weights. -/
noncomputable def cut {n : ℕ} (w : Finset (Fin n) → ℝ) (x : BoolCube n) := ∑ S,
  if S.card=2 then w S*(1-cubeChi n S x)/2 else 0

/-- **Fourier recognition of a pair-cut oracle.** A real table on a finite Boolean
cube is a signed pair-cut function exactly when it vanishes on the all-equal true
coloring and has no nonconstant Fourier coefficient except at pairs. Each representing
pair weight is forced to be minus twice the corresponding coefficient. Nonnegative
weights are possible precisely when those coefficients are nonpositive in addition to
the two recognition conditions. Weights on nonpairs are irrelevant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines the ordinary cut of
a graph. The signed representation criterion and its nonnegative variant are proved here. -/
theorem recognize {n : ℕ} (f : BoolCube n → ℝ) :
    let F := boolFourierCoeff n f
    let ok := f (fun _ ↦ true)=0 ∧ ∀ S : Finset (Fin n),S ≠ ∅ → S.card ≠ 2 → F S=0
    ((∃ w,cut w=f) ↔ ok) ∧ (∀ w,cut w=f → ∀ S : Finset (Fin n),S.card=2 → w S= -2*F S) ∧
      ((∃ w,(∀ S,0 ≤ w S) ∧ cut w=f) ↔ ok ∧ ∀ S : Finset (Fin n),S.card=2 → F S ≤ 0) := by
  classical
  intro F ok
  let tot := fun w : Finset (Fin n) → ℝ ↦ ∑ T,if T.card=2 then w T/2 else 0
  let coeff := fun (w : Finset (Fin n) → ℝ) (S : Finset (Fin n)) ↦
    if S=∅ then tot w else if S.card=2 then -w S/2 else 0
  have spec w x : cut w x=∑ S,coeff w S*cubeChi n S x := by
    dsimp only [coeff]; have term (S : Finset (Fin n)) :
        (if S=∅ then tot w else if S.card=2 then -w S/2 else 0)*cubeChi n S x=
        (if S=∅ then tot w else 0)+(if S.card=2 then -(w S*cubeChi n S x)/2 else 0) := by
      by_cases e : S=∅
      · subst S; simp [cubeChi]
      · by_cases c : S.card=2 <;> simp [e,c]; ring
    simp_rw [term,sum_add_distrib]; simp only [sum_ite_eq',mem_univ,ite_true]; dsimp [tot,cut]
    rw [← sum_add_distrib]; apply sum_congr rfl; intro S _; split_ifs <;> ring
  have fc w (S : Finset (Fin n)) : boolFourierCoeff n (cut w) S=coeff w S := by
    rw [show cut w=(fun x ↦ ∑ S,coeff w S*cubeChi n S x) from funext (spec w)]
    exact boolFourierCoeff_sum_mul_cubeChi ..
  have base (w : Finset (Fin n) → ℝ) : cut w (fun _ ↦ true)=0 := by simp [cut,cubeChi,cubeVal]
  have necessary w (eq : cut w=f) : ok := by
    refine ⟨eq ▸ base w,?_⟩; intro S ne size
    change boolFourierCoeff n f S=0; rw [← eq,fc]; simp [coeff,ne,size]
  let weight := fun S : Finset (Fin n) ↦ if S.card=2 then -2*F S else 0
  have forced w (eq : cut w=f) (S : Finset (Fin n)) (two : S.card=2) : w S= -2*F S := by
    have ne : S ≠ ∅ := by intro e; simp [e] at two
    have co := fc w S; rw [eq] at co; change F S=_ at co
    simp only [coeff,ite_eq_right ne,ite_eq_left two] at co; linarith
  have realizes (h : ok) : cut weight=f := by
    have nonconst (S : Finset (Fin n)) (ne : S ≠ ∅) : coeff weight S=F S := by
      by_cases two : S.card=2
      · simp [coeff,weight,ne,two]
      · simp [coeff,ne,two,h.2 S ne two]
    have point (x : BoolCube n) : cut weight x-f x=coeff weight ∅-F ∅ := by
      rw [spec,← sum_boolFourierCoeff_mul_cubeChi f x,← sum_sub_distrib]
      rw [sum_eq_single ∅]; · simp [cubeChi,F]
      · intro S _ ne; rw [nonconst S ne]; exact sub_self _
      · simp
    have z := point (fun _ ↦ true); rw [base,h.1] at z; funext x; linarith [point x]
  refine ⟨⟨fun ⟨w,h⟩ ↦ necessary w h,fun h ↦ ⟨weight,realizes h⟩⟩,forced,⟨?_,?_⟩⟩
  · rintro ⟨w,nn,eq⟩; refine ⟨necessary w eq,?_⟩; intro S two; linarith [forced w eq S two,nn S]
  · rintro ⟨ok,sign⟩; refine ⟨weight,?_,realizes ok⟩; intro S; dsimp [weight]; split_ifs with h
    · linarith [sign S h]
    · rfl

end MathlibExt.Combinatorics.PairCutOracleSpectrum
