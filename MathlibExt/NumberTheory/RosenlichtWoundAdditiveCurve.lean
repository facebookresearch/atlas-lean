/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic

namespace MetaMathlibExt
open Polynomial
variable (p : ℕ) [Fact p.Prime]

/-- Points of Rosenlicht's additive curve, with the coordinatewise group law. -/
public def rosenlichtPoints {R : Type*} [CommRing R] [CharP R p] (a : R) : AddSubgroup (R × R) where
  carrier := {z | z.2^p=z.1-a*z.1^p}
  zero_mem' := by simp [(Fact.out : p.Prime).ne_zero]
  add_mem' := by
    intro x y hx hy; change (x.2+y.2)^p=x.1+y.1-a*(x.1+y.1)^p
    rw [add_pow_char,add_pow_char,hx,hy]; ring
  neg_mem' := by
    intro x hx; change (-x.2)^p= -x.1-a*(-x.1)^p
    have neg (r : R) : (-r)^p= -(r^p) := map_neg (frobenius R p) r
    rw [neg,neg,hx]; ring

private def split {R : Type*} [CommRing R] [CharP R p] (a b : R) (h : b ^ p = a) :
    rosenlichtPoints p a ≃+ R where
  toFun z := z.val.2+b*z.val.1
  invFun s := ⟨(s^p,s-b*s^p),by
    change (s-b*s^p)^p=s^p-a*(s^p)^p; rw [sub_pow_char,mul_pow,h]⟩
  left_inv z := by
    have eq := z.2; change z.val.2^p=z.val.1-a*z.val.1^p at eq
    have P : (z.val.2+b*z.val.1)^p=z.val.1 := by rw [add_pow_char,mul_pow,h,eq]; ring
    apply Subtype.ext; apply Prod.ext
    · exact P
    · change _-b*(z.val.2+b*z.val.1)^p=z.val.2; rw [P]; ring
  right_inv s := by change s-b*s^p+b*s^p=s; ring
  map_add' x y := by change x.val.2+y.val.2+b*(x.val.1+y.val.1)=_; ring

/-- **Rosenlicht's wound additive curve splits over a purely inseparable extension.**
Let $k$ be a field of characteristic $p$, $a\in k\setminus k^p$, and $U=\{(x,y):y^p=x-ax^p\}$, a
subgroup of $\mathbb G_a^2$. Polynomial maps from the affine line over $k$ to $U$ are constant. As
soon as a $p$th root $b$ of $a$ is adjoined, $s=y+bx$ identifies $U$ with the additive line on *all*
algebras over the new field, not just on its field-valued points.

Source: Brian Conrad, *Structure of solvable groups over fields*, Math 249B, Example 1.4
(Rosenlicht), p. 2, and Example 2.4, p. 7,
<https://math.stanford.edu/~conrad/249BW16Page/handouts/solvgp.pdf#page=2>; for the first
conjunct, Lemma 1.11 with its proof, pp. 3–4, and Example 2.5, pp. 7–8, of the same handout. The
explicit inverse formulas are derived here. -/
public theorem rosenlicht_wound_additive_curve {k : Type*} [Field k] [CharP k p] (a : k)
    (ha : ∀ b : k, b^p ≠ a) :
    (∀ x y : k[X], y^p=x-C a*x^p → ∃ u v : k, x=C u ∧ y=C v) ∧
    ∀ (R : Type*) [CommRing R] [Algebra k R] [CharP R p] (b : R) (_ : b ^ p = algebraMap k R a),
      ∃ e : rosenlichtPoints p (algebraMap k R a) ≃+ R,
        (∀ z, e z=z.val.2+b*z.val.1) ∧ ∀ s, (e.symm s).val=(s^p,s-b*s^p) := by
  refine ⟨?_,fun R _ _ _ b hb ↦ ⟨split p _ b hb,fun _ ↦ rfl,fun _ ↦ rfl⟩⟩
  intro x y eq
  have pp := (Fact.out : p.Prime).one_lt
  have a0 : a≠0 := fun h ↦ ha 0 (by rw [h,zero_pow (Fact.out : p.Prime).ne_zero])
  have dx : x.natDegree=0 := by
    by_contra nz
    have lt : x.natDegree<(C a*x^p).natDegree := by
      rw [natDegree_C_mul a0,natDegree_pow]
      simpa using Nat.mul_lt_mul_of_pos_right pp (Nat.pos_of_ne_zero nz)
    have e := congrArg Polynomial.leadingCoeff eq
    rw [leadingCoeff_pow,leadingCoeff_sub_of_degree_lt' (degree_lt_degree lt),leadingCoeff_mul,
      leadingCoeff_C,leadingCoeff_pow] at e
    have lc : x.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero nz))
    apply ha (-(y.leadingCoeff/x.leadingCoeff))
    change (frobenius k p) (-(y.leadingCoeff/x.leadingCoeff))=a
    rw [map_neg]; change -(y.leadingCoeff/x.leadingCoeff)^p=a
    rw [div_pow,e]; field_simp
  have dy : y.natDegree=0 := by
    have bound := natDegree_sub_le x (C a*x^p)
    rw [←eq,natDegree_C_mul a0,natDegree_pow,natDegree_pow,dx] at bound
    simpa [(Fact.out : p.Prime).ne_zero] using bound
  exact ⟨_,_,eq_C_of_natDegree_eq_zero dx,eq_C_of_natDegree_eq_zero dy⟩

end MetaMathlibExt
