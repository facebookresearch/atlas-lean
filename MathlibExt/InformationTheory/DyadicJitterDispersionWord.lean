/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Tactic

/-!
# Two-span dispersion of polynomial evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes by polynomial evaluations over finite fields. The
real-address jitter and variance-only inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DyadicJitterDispersionWord
open Polynomial

/-- **Scaled dispersion of a symbol observed at a displaced real address.**
A fair selector reads the word at either $x+h$ or $x-h$. Four times the variance
is the squared difference of these symbols; an independent additive output noise
contributes its own constant floor, in the same units. No mean is reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates polynomial messages at field addresses. This
real-address jitter channel and its dispersion measure are defined here. -/
noncomputable def dispersion (p : ℝ[X]) (h v x : ℝ) := (p.eval (x+h)-p.eval (x-h))^2+v

private noncomputable def gap (p : ℝ[X]) (h : ℝ) := taylor h p-taylor (-h) p
private theorem derivT (p : ℝ[X]) (h : ℝ) : (taylor h p).derivative=taylor h p.derivative := by
  simp [taylor_apply,derivative_comp]
private theorem derivG (p : ℝ[X]) (h : ℝ) : (gap p h).derivative=gap p.derivative h := by
  simp [gap,derivT]

private theorem rigid (p : ℝ[X]) (a b : ℝ) (ne : a ≠ b)
    (e : taylor a p = taylor b p) : p.derivative = 0 := by
  let s := a-b
  have nz : s≠0 := sub_ne_zero.mpr ne
  have eq x : p.eval (x+s)=p.eval x := by
    have z := congrArg (eval (x-b)) e; simp only [taylor_eval] at z
    simpa only [sub_add_cancel,show x-b+a=x+s by dsimp [s]; ring] using z
  have orbit (n : ℕ) : p.eval ((n:ℝ)*s)=p.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,eq,ih]
  have inj : Function.Injective (fun n : ℕ ↦ (n:ℝ)*s) := fun i j h ↦ by
    exact_mod_cast mul_right_cancel₀ nz h
  have same := p.eq_of_infinite_eval_eq (C (p.eval 0)) (by
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩; simpa using orbit n)
  rw [same,derivative_C]

private theorem sumLive (p : ℝ[X]) (nz : p ≠ 0) (h : ℝ) : taylor h p+taylor (-h) p≠0 := by
  intro eq; have e := congrArg (fun q : ℝ[X] ↦ q.coeff p.natDegree) eq
  simp only [coeff_add,coeff_taylor_natDegree,coeff_zero] at e
  exact (leadingCoeff_ne_zero.mpr nz) (by linarith only [e])

private theorem splitSquare (u v : ℝ[X]) (a b : ℝ) (live : u.derivative ≠ 0)
    (e : u ^ 2 + C a = v ^ 2 + C b) : a=b ∧ (u=v ∨ u= -v) := by
  have prod : (u-v)*(u+v)=C (b-a) := by rw [map_sub]; linear_combination e
  have eq : a=b := by
    by_contra ne
    have unit : IsUnit ((u-v)*(u+v)) := by
      rw [prod]; exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ne))).map C
    have deriv (p : ℝ[X]) (hu : IsUnit p) : p.derivative=0 := by
      rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu),derivative_C]
    have l := deriv _ (isUnit_of_mul_isUnit_left unit)
    have r := deriv _ (isUnit_of_mul_isUnit_right unit)
    simp only [map_sub,map_add] at l r
    apply live; ext n; have a := congrArg (fun w : ℝ[X] ↦ w.coeff n) l
    have b := congrArg (fun w : ℝ[X] ↦ w.coeff n) r
    simp only [coeff_sub,coeff_add,coeff_zero] at a b ⊢; linarith only [a,b]
  refine ⟨eq,?_⟩; rw [eq,sub_self,map_zero] at prod
  rcases mul_eq_zero.mp prod with l|r
  · exact Or.inl (sub_eq_zero.mp l)
  · exact Or.inr (eq_neg_of_add_eq_zero_left r)

private theorem twice (p : ℝ[X]) (h : ℝ) :
    gap p (2*h)=taylor h (gap p h)+taylor (-h) (gap p h) := by
  simp only [gap,map_sub,taylor_taylor,add_neg_cancel,neg_add_cancel,taylor_zero]
  rw [show h+h=2*h by ring,show -h+-h= -(2*h) by ring]; ring

/-- **Two dispersion channels locate the unknown positive stride and both noise floors.**
The reference real polynomial has nonzero third derivative, so has degree at
least three. Both candidate strides are positive; each fit has an arbitrary
constant floor for each channel. Equality at all real addresses, at the stride
and at twice that stride, fixes the stride and the floors. Only adding a constant
or changing the sign of the entire word remains invisible. At degree two even
unequal positive strides can give the same two complete dispersion curves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs codes by evaluating polynomials. This two-span
real dispersion inverse and its quadratic exception are proved here. -/
theorem identify (p q : ℝ[X]) (h H a A b B : ℝ) (ph : 0 < h) (pH : 0 < H)
    (deg : p.derivative.derivative.derivative ≠ 0) :
    ((∀ x,dispersion p h a x=dispersion q H A x ∧ dispersion p (2*h) b x=dispersion q (2*H) B x) ↔
      h=H ∧ a=A ∧ b=B ∧ ∃ c : ℝ,q=C c+p ∨ q=C c-p) ∧
      ∀ x k : ℝ,k∈[(1:ℝ),2] → dispersion (X^2) k 0 x=dispersion (C (1/2)*X^2) (2*k) 0 x := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro obs; let d := gap p h; let f := gap q H
    have hot : d.derivative.derivative≠0 := by
      intro z; change (gap p h).derivative.derivative=0 at z
      rw [derivG,derivG] at z
      dsimp only [gap] at z
      exact deg (rigid _ h (-h) (by linarith only [ph]) (sub_eq_zero.mp z))
    have live : d.derivative≠0 := fun z ↦ hot (by rw [z,map_zero])
    have live2 : (gap p (2*h)).derivative≠0 := by
      rw [twice,map_add,derivT,derivT]; exact sumLive _ live _
    have get (x y v V : ℝ) (o : ∀ r,dispersion p x v r=dispersion q y V r) :
        (gap p x)^2+C v=(gap q y)^2+C V := by
      apply Polynomial.funext; intro r; simpa [gap,taylor_eval,dispersion,sub_eq_add_neg] using o r
    obtain ⟨aa,one⟩ := splitSquare d f a A live (get _ _ _ _ fun x ↦ (obs x).1)
    obtain ⟨bb,two⟩ := splitSquare _ _ b B live2 (get _ _ _ _ fun x ↦ (obs x).2)
    rw [twice,twice] at two
    change _=taylor H f+taylor (-H) f ∨ _= -(taylor H f+taylor (-H) f) at two
    have same : taylor h d+taylor (-h) d=taylor H d+taylor (-H) d := by
      have impossible : taylor h d+taylor (-h) d≠ -(taylor H d+taylor (-H) d) := by
        intro e; have z := congrArg (fun w : ℝ[X] ↦ w.coeff d.natDegree) e
        simp only [coeff_add,coeff_neg,coeff_taylor_natDegree] at z
        have dz : d≠0 := fun z ↦ live (by rw [z,map_zero])
        exact (leadingCoeff_ne_zero.mpr dz) (by linarith)
      rcases one with z|z
      · change _=taylor H f+taylor (-H) f ∨ _= -(taylor H f+taylor (-H) f) at two
        rw [←z] at two; exact two.resolve_right impossible
      · have z' : f= -d := by rw [z,neg_neg]
        rw [z',map_neg,map_neg,←neg_add] at two
        rw [neg_neg] at two; exact two.resolve_left impossible
    have len : h=H := by
      by_contra ne; let v := taylor h d-taylor H d
      have fixed : taylor (h+H) v=taylor 0 v := by
        have v' : v=taylor (-H) d-taylor (-h) d := by dsimp [v]; linear_combination same
        rw [taylor_zero,v',map_sub,taylor_taylor,taylor_taylor,
          show h+H+-H=h by ring,show h+H+-h=H by ring,←v']
      have z := rigid v _ _ (add_pos ph pH).ne' fixed
      simp only [v,map_sub,derivT] at z; exact hot (rigid _ h H ne (sub_eq_zero.mp z))
    subst H; refine ⟨rfl,aa,bb,?_⟩
    have constant (v : ℝ[X]) (z : gap v h=0) :=
      eq_C_of_derivative_eq_zero (rigid v h (-h) (by linarith only [ph]) (sub_eq_zero.mp z))
    rcases one with z|z
    · have c := constant (q-p) (by
        dsimp only [d,f,gap] at z ⊢; simp only [map_sub]; linear_combination -z)
      exact ⟨_,Or.inl (by linear_combination c)⟩
    · have c := constant (q+p) (by
        dsimp only [d,f,gap] at z ⊢; simp only [map_add]; linear_combination z)
      exact ⟨_,Or.inr (by linear_combination c)⟩
  · rintro ⟨rfl,rfl,rfl,c,rfl|rfl⟩ x <;> constructor <;> simp [dispersion] <;> ring
  · intro x k _; simp [dispersion]; ring

end MathlibExt.InformationTheory.DyadicJitterDispersionWord
