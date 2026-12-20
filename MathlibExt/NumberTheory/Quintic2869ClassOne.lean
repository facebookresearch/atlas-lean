/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The stem field of $X^5-X+1$ has class number one

The proof computes the degree and the field discriminant $2869$ from the power basis,
bounds Minkowski's constant strictly below four, and excludes ideals of norm two or three,
since reducing the generator would give a root of $X^5-X+1$ in the field of two or three
elements.

## References

* J. S. Milne, *Algebraic Number Theory*, Example 4.8.
-/

open Module Polynomial NumberField.InfinitePlace
open scoped NumberField Real nonZeroDivisors
namespace NumberField

private def companion (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
  if j.val+1=n then (if i.val=0 then -1 else if i.val=1 then 1 else 0)
  else if i.val=j.val+1 then 1 else 0

private lemma hankel (n : ℕ) (hn : n = 5) :
    (Matrix.of (fun i j : Fin n => Matrix.trace (companion n ^ (i.val+j.val)))).det=2869 := by
  subst n; decide +kernel

private lemma fieldDisc {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (gen : Algebra.adjoin ℤ {a} = ⊤) (m : minpoly ℤ a = X ^ 5 - X + 1) :
    finrank ℚ K=5 ∧ discr K=2869 := by
  classical
  let b := PowerBasis.ofAdjoinEqTop' a.isIntegral gen
  have bg : b.gen=a := by simp [b]
  have deg : b.dim=5 := by rw [←b.natDegree_minpoly,bg,m]; compute_degree!
  have cm : Algebra.leftMulMatrix b.basis b.gen=companion b.dim := by
    rw [b.leftMulMatrix,b.minpolyGen_eq,bg,m]; ext i j
    simp only [companion,Matrix.of_apply,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_one]
    have hi := i.isLt; have hi5 : i.val ≠ 5 := by omega
    split_ifs <;> omega
  refine ⟨?_,?_⟩
  · rw [←RingOfIntegers.rank,PowerBasis.finrank b,deg]
  · rw [←discr_eq_discr K b.basis,Algebra.discr_def]
    convert hankel b.dim deg using 2; ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,b.basis_eq_pow,b.basis_eq_pow,←pow_add,
      Algebra.trace_eq_matrix_trace b.basis,map_pow,cm]; rfl

private lemma notSmall {T : Type*} [CommRing T] (x : T) (hx : x ^ 5 - x + 1 = 0)
    {p : ℕ} (hp : p.Prime) (h : ∀ z : ZMod p, z^5-z+1≠0) : Nat.card T ≠ p := by
  intro card; let := Nat.finite_of_card_ne_zero (card ▸ hp.ne_zero)
  let := Fintype.ofFinite T
  let e := (ZMod.ringEquivOfPrime T hp (by simpa [Nat.card_eq_fintype_card] using card)).symm
  exact h (e x) (by simpa only [map_add,map_sub,map_pow,map_one,map_zero] using congrArg e hx)

/-- **The stem field of $X^5-X+1$ has class number one.**
Let $K$ be a number field and $a$ an algebraic integer of $K$ whose minimal polynomial over
$\mathbb Z$ is $X^5-X+1$ and such that $\mathbb Z[a]$ is the whole ring of integers of $K$. Then
the ring of integers of $K$ is a principal ideal domain, and the class number of $K$ is one.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Example 4.8, p. 72. Negating the generator gives the polynomial of Example 2.39. -/
public theorem quintic_2869_minkowski_class_number_one {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K) (gen : Algebra.adjoin ℤ {a} = ⊤) (m : minpoly ℤ a = X ^ 5 - X + 1) :
    IsPrincipalIdealRing (𝓞 K) ∧ classNumber K=1 := by
  classical
  obtain ⟨deg,disc⟩ := fieldDisc a gen m
  have r := minpoly.aeval ℤ a; rw [m] at r
  have eq : a^5-a+1=0 := by simpa using r
  have nc := card_add_two_mul_card_eq_rank K; rw [deg] at nc
  have h2 : nrComplexPlaces K≤2 := by omega
  have hb : (4/Real.pi)^(nrComplexPlaces K)*
      ((Nat.factorial (finrank ℚ K):ℝ)/(finrank ℚ K)^(finrank ℚ K)*Real.sqrt |(discr K:ℝ)|)<4 := by
    rw [deg,disc]
    norm_num only [Nat.factorial,Nat.cast_ofNat,Int.cast_ofNat,
      abs_of_pos (by norm_num : (0:ℝ)<2869)]
    have root : Real.sqrt 2869<54 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h : 4/Real.pi≤4/3 := by gcongr; exact Real.pi_gt_three.le
    have pa : (4/Real.pi)^nrComplexPlaces K≤(4/3:ℝ)^2 :=
      (pow_le_pow_left₀ (by positivity) h _).trans (pow_le_pow_right₀ (by norm_num) h2)
    grw [pa,root.le]; norm_num
  have pid : IsPrincipalIdealRing (𝓞 K) := by
    apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le (K := K)
    intro I hi
    have lim : (Ideal.absNorm (I:Ideal (𝓞 K)):ℝ)<4 := hi.trans_lt hb
    have small : Ideal.absNorm (I:Ideal (𝓞 K))<4 := by exact_mod_cast lim
    have pos := Ideal.absNorm_pos_of_nonZeroDivisors I
    by_cases one : Ideal.absNorm (I:Ideal (𝓞 K))=1
    · rw [Ideal.absNorm_eq_one_iff.mp one]; infer_instance
    exfalso; have h : Ideal.absNorm (I:Ideal (𝓞 K))=2 ∨ Ideal.absNorm (I:Ideal (𝓞 K))=3 := by omega
    let x := Ideal.Quotient.mk (I : Ideal (𝓞 K)) a
    have hx : x ^ 5 - x + 1 = 0 := by
      simpa only [map_add,map_sub,map_pow,map_one,map_zero]
        using congrArg (Ideal.Quotient.mk (I : Ideal (𝓞 K))) eq
    rw [Ideal.absNorm_eq_natCard] at h
    rcases h with two|three
    · exact notSmall x hx Nat.prime_two (by decide +kernel) two
    · exact notSmall x hx Nat.prime_three (by decide +kernel) three
  exact ⟨pid,(classNumber_eq_one_iff (K := K)).mpr pid⟩

end NumberField
