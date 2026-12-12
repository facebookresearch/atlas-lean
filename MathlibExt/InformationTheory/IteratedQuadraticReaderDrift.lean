/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Quadratic self-evaluation with shared drift

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan gives an evaluation encoding for polynomials. The blind
iterated reader and its calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.IteratedQuadraticReaderDrift
open Polynomial Finset

/-- **Pass-count readout for a quadratic acting repeatedly on its own output.** For
positive pass counts evaluate the iterate at the named key. The detector has one global
gain and one unknown additive offset per key, independent of the pass number.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents polynomial messages by evaluations. This
iterative quadratic readout with a shared background is defined here. -/
def report (a b c g : ℝ) (d : ℕ → ℝ) (i n : ℕ) :=
  g * ((fun x : ℝ ↦ a*x^2+b*x+c)^[n] (i:ℝ))+d i

private noncomputable def poly (a b c : ℝ) : ℝ[X] := C a*X^2+C b*X+C c

private theorem props (a b c : ℝ) (ha : a ≠ 0) : (poly a b c).natDegree=2 ∧
    (poly a b c).leadingCoeff=a := by
  have deg : (poly a b c).natDegree=2 := by dsimp [poly]; compute_degree!
  refine ⟨deg,?_⟩; rw [leadingCoeff,deg]; simp [poly,coeff_C_mul,coeff_X_pow]

/-- **Nine sites and three pass counts identify the message and blind detector.** Both
messages are genuinely quadratic over the reals and both detector gains are positive.
At integer sites zero through eight, read the first, second and third iterates. Equal
reports imply equality of the coefficients, gains, and offsets on those nine sites,
and these conditions suffice. The offsets away from those sites are not identified.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses evaluation sites to encode a polynomial. The joint
calibration of an iterated quadratic, scale and sampled offsets is proved here. -/
theorem identify (a b c g A B C' G : ℝ) (d D : ℕ → ℝ) (ha : a ≠ 0) (hA : A ≠ 0)
    (hg : 0 < g) (hG : 0 < G) :
    (∀ i<9,∀ n∈[1,2,3],report a b c g d i n=report A B C' G D i n) ↔
      a=A ∧ b=B ∧ c=C' ∧ g=G ∧ ∀ i<9,d i=D i := by
  constructor
  · intro obs
    let P := poly a b c; let Q := poly A B C'
    let two := fun F : ℝ[X] ↦ F.comp F; let three := fun F : ℝ[X] ↦ F.comp (two F)
    have legs (a b c g : ℝ) (d : ℕ → ℝ) i :
        let f := poly a b c
        report a b c g d i 1=g*f.eval (i:ℝ)+d i ∧ report a b c g d i 2=g*(two f).eval (i:ℝ)+d i ∧
          report a b c g d i 3=g*(three f).eval (i:ℝ)+d i := by simp [report,poly,two,three]
    have shapes (F : ℝ[X]) (a : ℝ) (nat : F.natDegree=2) (lead : F.leadingCoeff=a) :
        (two F).natDegree=4 ∧ (three F).natDegree=8 ∧ (two F).leadingCoeff=a^3 ∧
          (three F).leadingCoeff=a^7 := by
      dsimp only [two,three]; simp [natDegree_comp,nat,leadingCoeff_comp,lead]; constructor <;> ring
    obtain ⟨d1,h1⟩ := props a b c ha; obtain ⟨d2,h2⟩ := props A B C' hA
    change P.natDegree=2 at d1; change Q.natDegree=2 at d2
    obtain ⟨d4,d8,l4,l8⟩ := shapes P _ d1 h1; obtain ⟨D4,D8,L4,L8⟩ := shapes Q _ d2 h2
    let X := fun (g : ℝ) (F : ℝ[X]) ↦ Polynomial.C g*F
    have readP (i : ℕ) (hi : i<9) :
        (X g (two P-P)).eval (i:ℝ)=(X G (two Q-Q)).eval (i:ℝ) ∧
        (X g (three P-P)).eval (i:ℝ)=(X G (three Q-Q)).eval (i:ℝ) := by
      obtain ⟨u,v,w⟩ := legs a b c g d i; obtain ⟨U,V,W⟩ := legs A B C' G D i
      have l := obs i hi 1 (by simp); have m := obs i hi 2 (by simp); have n := obs i hi 3 (by simp)
      rw [u,U] at l; rw [v,V] at m; rw [w,W] at n
      simp only [X,eval_mul,eval_C,eval_sub]
      constructor <;> first | linear_combination m-l | linear_combination n-l
    have ext (p q : ℝ[X]) (h : p.natDegree≤8 ∧ q.natDegree≤8)
        (obs : ∀ i : ℕ,i<9 → p.eval (i:ℝ)=q.eval (i:ℝ)) : p=q := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin 9 ↦ (i.val:ℝ))
        (fun i j e ↦ Fin.ext (Nat.cast_injective e)) (fun i ↦ obs i i.isLt)
      simp only [Fintype.card_fin]; omega
    have degP (g : ℝ) (F H : ℝ[X]) (fg : F.natDegree≤8) (fh : H.natDegree≤8) :
        (X g (F-H)).natDegree≤8 :=
      (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (max_le fg fh))
    have first := ext _ _ ⟨degP _ _ _ (by omega : (two P).natDegree≤8) (by omega : P.natDegree≤8),
      degP _ _ _ (by omega : (two Q).natDegree≤8) (by omega : Q.natDegree≤8)⟩
      (fun i h ↦ (readP i h).1)
    have second := ext _ _ ⟨degP _ _ _ d8.le (by omega : P.natDegree≤8),
      degP _ _ _ D8.le (by omega : Q.natDegree≤8)⟩ (fun i h ↦ (readP i h).2)
    have LC (g : ℝ) (F H : ℝ[X]) (l : H.natDegree<F.natDegree) :
        (X g (F-H)).leadingCoeff=g*F.leadingCoeff := by
      simp only [X,leadingCoeff_mul,leadingCoeff_C,
        leadingCoeff_sub_of_degree_lt (degree_lt_degree l)]
    have v := congrArg Polynomial.leadingCoeff first
    have w := congrArg Polynomial.leadingCoeff second
    rw [LC _ _ _ (by omega),LC _ _ _ (by omega),l4,L4] at v
    rw [LC _ _ _ (by omega),LC _ _ _ (by omega),l8,L8] at w
    have pow : a^4=A^4 := by
      apply mul_left_cancel₀ (mul_ne_zero hg.ne' (pow_ne_zero 3 ha)); linear_combination w-A^4*v
    have eqA : a=A := by
      have nz : a^2+A^2≠0 := (add_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hA)).ne'
      have fct : (a-A)*(a+A)=0 := by
        apply mul_right_cancel₀ nz; linear_combination pow
      rcases mul_eq_zero.mp fct with e|e
      · exact sub_eq_zero.mp e
      · have neg : a= -A := by linarith only [e]
        rw [neg] at v; exfalso; apply (mul_ne_zero (add_pos hg hG).ne' (pow_ne_zero 3 hA))
        linear_combination -v
    subst A; have eqG := mul_right_cancel₀ (pow_ne_zero 3 ha) v; subst G
    have inc (i : ℕ) (hi : i<9) :
        let f := fun x : ℝ ↦ a*x^2+b*x+c; let h := fun x : ℝ ↦ a*x^2+B*x+C'
        f (f i)-f i=h (h i)-h i := by
      have z := mul_left_cancel₀ hg.ne' (show
         g*((two P).eval (i:ℝ)-P.eval (i:ℝ))=g*((two Q).eval (i:ℝ)-Q.eval (i:ℝ)) by
        simpa only [X,eval_mul,eval_C,eval_sub] using (readP i hi).1)
      simpa only [two,P,Q,poly,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_pow] using z
    have z := inc 0 (by decide); have j := inc 1 (by decide); have t := inc 2 (by decide)
    have l := inc 3 (by decide)
    norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at z j t l
    have bb : b=B := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ha); linear_combination (l-3*t+3*j-z)/12
    subst B; have cc : c=C' := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ha); linear_combination (t-2*j+z)/4
    subst C'; refine ⟨rfl,rfl,rfl,rfl,fun i hi ↦ ?_⟩
    exact add_left_cancel (obs i hi 1 (by simp))
  · rintro ⟨rfl,rfl,rfl,rfl,e⟩ i hi n _; simp only [report,e i hi]

end MathlibExt.InformationTheory.IteratedQuadraticReaderDrift
