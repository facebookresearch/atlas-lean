/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CBMSDyadic
open Polynomial Matrix
public abbrev V (A : Type*) := (A × A) × (A × A)
public def U {A : Type*} [CommRing A] (v : V A) : V A := let ((a,b),(c,d)):=v
  ((-2*a+b,-2*a+c),(d,0))
public def C {A : Type*} [CommRing A] (v : A × A) : A × A := (-2*v.1+v.2,-2*v.1)
public def M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks !![-2,1;-2,0] !![0,0;1,0] 0 !![0,1;0,0]
private lemma cp : M.charpoly=X^2*(X^2+2*X+2) := by
  rw [M,Matrix.charpoly_fromBlocks_zero₂₁,Matrix.charpoly_fin_two,Matrix.charpoly_fin_two]
  simp [Matrix.trace,Matrix.det_fin_two,Fin.sum_univ_two]; ring
public def running {A : Type*} [CommRing A] (j : ℕ) (v : V A) := U^[j] v
private lemma rel (v : V ℤ) : running 4 v + (2:ℤ) • running 3 v + (2:ℤ) • running 2 v=0 := by
  obtain ⟨⟨a,b⟩,c,d⟩:=v; ext <;> simp [running,Function.iterate_succ_apply,U]; ring
public def lastBasis : V ℤ := ((0,0),(0,1))
private lemma cyclic (a b c d : ℤ) : a • lastBasis+b • running 1 lastBasis+c • running 2 lastBasis+
    d • running 3 lastBasis=((d,c),(b,a)) := by
  ext <;> simp [lastBasis,running,Function.iterate_succ_apply,U]
public def subA (v : V ℤ) := running 2 v=0
public def subB (v : V ℤ) := running 2 v+(2:ℤ) • U v+(2:ℤ) • v=0
private lemma a_mem (v : V ℤ) : subA v ↔ v.2=(2*v.1.2-2*v.1.1,2*v.1.2-4*v.1.1) := by
  rcases v with ⟨⟨a,b⟩,c,d⟩; simp [subA,running,Function.iterate_succ_apply,U,Prod.mk.injEq]; omega
private lemma b_mem (v : V ℤ) : subB v ↔ v.2=0 := by
  rcases v with ⟨⟨a,b⟩,c,d⟩; simp [subB,running,Function.iterate_succ_apply,U]; omega
public def defect (v : V ℤ) : ZMod 2 × ZMod 2 := ((v.2.1:ZMod 2),(v.2.2:ZMod 2))
private lemma sumKer (v : V ℤ) : defect v=0 ↔ ∃ x y,subA x ∧ subB y ∧ v=x+y := by
  rcases v with ⟨⟨a,b⟩,c,d⟩
  change ((c:ZMod 2),(d:ZMod 2))=(0,0) ↔ _
  rw [Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨⟨r,rfl⟩,⟨s,rfl⟩⟩
    refine ⟨((r-s,2*r-s),(2*r,2*s)),((a-(r-s),b-(2*r-s)),(0,0)),(a_mem _).mpr ?_,
      (b_mem _).mpr rfl,?_⟩
    all_goals ext <;> dsimp <;> ring
  · rintro ⟨⟨⟨i,j⟩,k,l⟩,⟨⟨i',j'⟩,k',l'⟩,h,g,e⟩
    replace h:=(a_mem _).mp h; replace g:=(b_mem _).mp g
    change (k',l')=(0,0) at g
    simp only [Prod.mk.injEq,Prod.mk_add_mk] at e h g
    exact ⟨⟨j-i,by omega⟩,⟨j-2*i,by omega⟩⟩
private def step2 {A : Type*} [CommRing A] (v : V A) := (2*v.1.1-2*v.1.2+v.2.1,
    4*v.1.1-2*v.1.2+v.2.2)
private lemma steps {A : Type*} [CommRing A] (j : ℕ) (v : V A) :
    running (j+2) v=((C^[j]) (step2 v),0) := by
  induction j with
  | zero => rcases v with ⟨⟨a,b⟩,c,d⟩; ext <;> dsimp [U,running,step2] <;> ring
  | succ j ih =>
    change running ((j+2)+1) v=_
    rw [running,Function.iterate_succ_apply']; change U (running (j+2) v)=_
    rw [ih,Function.iterate_succ_apply']; simp [U,C]
public noncomputable def size (k j : ℕ) := Nat.card {v : V (ZMod (2^k)) // running j v=0}
private lemma largeCount (k j : ℕ) : size k (j+2)=2^(2*k)*(Finset.univ.filter fun z :
    ZMod (2^k) × ZMod (2^k) => (C^[j]) z=0).card := by
  let R:=ZMod (2^k); let S:= {z : R×R // C^[j] z=0}
  let e : {v : V R // running (j+2) v=0} ≃ ((R×R) × S) := {
    toFun:=fun v => ⟨v.1.1,step2 v.1,by have h:=v.2; rw [steps] at h; exact congrArg Prod.fst h⟩
    invFun:=fun ⟨⟨a,b⟩,z⟩ => ⟨((a,b),(z.1.1-2*a+2*b,z.1.2-4*a+2*b)),by
      rw [steps]; have h : step2 ((a,b),(z.1.1-2*a+2*b,z.1.2-4*a+2*b))=z.1 := by
        ext <;> dsimp [step2] <;> ring
      rw [h,z.2]; rfl⟩
    left_inv:=fun ⟨⟨⟨a,b⟩,c,d⟩,h⟩ => Subtype.ext (by ext <;> dsimp [step2] <;> ring)
    right_inv:=fun ⟨⟨a,b⟩,⟨⟨c,d⟩,h⟩⟩ => by ext <;> dsimp [step2] <;> ring }
  rw [size,Nat.card_congr e,Nat.card_prod,Nat.card_prod]
  simp [S,R,Nat.card_eq_fintype_card,Fintype.card_subtype,ZMod.card,pow_mul,pow_two,mul_comm]
private lemma smallCount (k : ℕ) : size k 0=1 ∧ size k 1=2^k := by
  classical
  let R:=ZMod (2^k)
  let h : {v : V R // running 1 v=0} ≃ R := {
    toFun:=fun v => v.1.1.1
    invFun:=fun a => ⟨((a,2*a),(2*a,0)),by ext <;> dsimp [U,running] <;> ring⟩
    left_inv:=by
      rintro ⟨⟨⟨a,b⟩,c,d⟩,e⟩; change ((-2*a+b,-2*a+c),(d,0))=((0,0),(0,0)) at e
      simp only [Prod.mk.injEq] at e; apply Subtype.ext
      ext <;> dsimp <;> first | linear_combination -e.1.1 | linear_combination -e.1.2 |
        linear_combination -e.2.1
    right_inv:=fun _ => rfl }
  refine ⟨?_,?_⟩
  · simp [size,running,Nat.card_eq_fintype_card]
  · rw [size,Nat.card_congr h,Nat.card_eq_fintype_card,ZMod.card]
private lemma stable1 (j : ℕ) (v : ZMod 2 × ZMod 2) (h : 2 ≤ j) : C^[j] v=0 := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h; rw [Nat.add_comm,Function.iterate_add_apply]
  rw [(by decide +kernel : ∀ v : ZMod 2×ZMod 2, C^[2] v=0) v]
  exact Function.iterate_fixed (by simp [C] : C (0:ZMod 2×ZMod 2)=0) d
private lemma profile1 (j : ℕ) : size 1 (j+2)=2^(min 4 (2+j)) := by
  rw [largeCount]; by_cases h : j<2
  · exact (by decide +kernel : ∀ i : Fin 2, 4*(Finset.univ.filter fun z : ZMod 2×ZMod 2 =>
    C^[i.val] z=0).card=2^(min 4 (2+i.val))) ⟨j,h⟩
  · have hh : 2≤j := by omega
    have z := stable1 j; simp [fun v => z v hh,ZMod.card,min_eq_left (by omega : 4≤2+j)]
private lemma stable2 (j : ℕ) (v : ZMod 4 × ZMod 4) (h : 4 ≤ j) : C^[j] v=0 := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h; rw [Nat.add_comm,Function.iterate_add_apply]
  rw [(by decide +kernel : ∀ v : ZMod 4×ZMod 4, C^[4] v=0) v]
  exact Function.iterate_fixed (by simp [C] : C (0:ZMod 4×ZMod 4)=0) d
private lemma profile2 (j : ℕ) : size 2 (j+2)=2^(min 8 (4+j)) := by
  rw [largeCount]; by_cases h : j<4
  · exact (by decide +kernel : ∀ i : Fin 4, 16*(Finset.univ.filter fun z : ZMod 4×ZMod 4 =>
    C^[i.val] z=0).card=2^(min 8 (4+i.val))) ⟨j,h⟩
  · have hh : 4≤j := by omega
    have z := stable2 j; simp [fun v => z v hh,ZMod.card,min_eq_left (by omega : 8≤4+j)]
private lemma stable3 (j : ℕ) (v : ZMod 8 × ZMod 8) (h : 6 ≤ j) : C^[j] v=0 := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h; rw [Nat.add_comm,Function.iterate_add_apply]
  rw [(by decide +kernel : ∀ v : ZMod 8×ZMod 8, C^[6] v=0) v]
  exact Function.iterate_fixed (by simp [C] : C (0:ZMod 8×ZMod 8)=0) d
private lemma profile3 (j : ℕ) : size 3 (j+2)=2^(min 12 (6+j)) := by
  rw [largeCount]; by_cases h : j<6
  · exact (by decide +kernel : ∀ i : Fin 6, 64*(Finset.univ.filter fun z : ZMod 8×ZMod 8 =>
    C^[i.val] z=0).card=2^(min 12 (6+i.val))) ⟨j,h⟩
  · have hh : 6≤j := by omega
    have z := stable3 j; simp [fun v => z v hh,ZMod.card,min_eq_left (by omega : 12≤6+j)]
private lemma stable4 (j : ℕ) (v : ZMod 16 × ZMod 16) (h : 8 ≤ j) : C^[j] v=0 := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h; rw [Nat.add_comm,Function.iterate_add_apply]
  rw [(by decide +kernel : ∀ v : ZMod 16×ZMod 16, C^[8] v=0) v]
  exact Function.iterate_fixed (by simp [C] : C (0:ZMod 16×ZMod 16)=0) d
private lemma profile4 (j : ℕ) : size 4 (j+2)=2^(min 16 (8+j)) := by
  rw [largeCount]; by_cases h : j<8
  · exact (by decide +kernel : ∀ i : Fin 8, 256*(Finset.univ.filter fun z : ZMod 16×ZMod
    16 => C^[i.val] z=0).card=2^(min 16 (8+i.val))) ⟨j,h⟩
  · have hh : 8≤j := by omega
    have z := stable4 j; simp [fun v => z v hh,ZMod.card,min_eq_left (by omega : 16≤8+j)]
end CBMSDyadic
open CBMSDyadic

/-- **The dyadic Hecke operator on four oldforms at level eighty-eight.**
Let $f$ be the normalized weight-two form of $y^2+y=x^3-x^2-10x-20$. The curve has five
points over $\mathbb F_2$, giving $a_2=-2$ under the modularity correspondence. On the
oldforms $f(q),f(q^2),f(q^4),f(q^8)$ of level 88 the coefficient recurrence gives
$U(a,b,c,d)=(-2a+b,-2a+c,d,0)$. Its characteristic and minimal polynomials both equal
$T^2(T^2+2T+2)$: the first four iterates starting from the last basis vector are a basis.
The two integral kernels of $U^2$ and $U^2+2U+2$ have sum of index four, with quotient
$(\mathbb Z/2)^2$ measured by the last two coordinates. Modulo $2^k$, for $1\le k\le4$,
$|\ker U^j|$ is 1 for $j=0$, $2^k$ for $j=1$, and $2^{\min(4k,2k+j-2)}$ for $j\ge2$.
The first vanishing power is $2k+2$.

Source: Henri Darmon, *Rational points on modular elliptic curves*,
[§2.2, p. 14; posed as an exercise in Chapter 2, Exercise 7, p. 27](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=37). -/
public theorem the_dyadic_hecke_operator_on_four_oldforms_at_level_eighty_eight :
    M.charpoly=Polynomial.X^2*(Polynomial.X^2+2*Polynomial.X+2) ∧
    (∀ v : V ℤ,running 4 v+(2:ℤ) • running 3 v+(2:ℤ) • running 2 v=0) ∧
    (∀ a b c d : ℤ,a • lastBasis+b • running 1 lastBasis+c • running 2 lastBasis+d • running
      3 lastBasis=((d,c),(b,a))) ∧
    (∀ v,subA v ↔ v.2=(2*v.1.2-2*v.1.1,2*v.1.2-4*v.1.1)) ∧ (∀ v,subB v ↔ v.2=0) ∧
    (∀ v,defect v=0 ↔ ∃ x y,subA x ∧ subB y ∧ v=x+y) ∧ Function.Surjective defect ∧
    (∀ k,size k 0=1 ∧ size k 1=2^k) ∧
    (∀ k,1≤k → k≤4 → ∀ j,size k (j+2)=2^(min (4*k) (2*k+j))) := by
  refine ⟨cp,rel,cyclic,a_mem,b_mem,sumKer,?_,smallCount,?_⟩
  · rintro ⟨x,y⟩; exact ⟨((0,0),(x.val,y.val)),by simp [defect]⟩
  · intro k lo hi j
    interval_cases k <;> first | exact profile1 j | exact profile2 j | exact profile3 j |
      exact profile4 j
end MetaMathlibExt
