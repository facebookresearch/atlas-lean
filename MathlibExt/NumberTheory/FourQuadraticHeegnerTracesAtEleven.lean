/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FourHeegnerTraces
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
/-- Four distinct fundamental discriminants in the level-eleven trace calculation. -/
public def D : Fin 4→ℤ := ![-139,-211,-259,-1003]
public abbrev K (i : Fin 4) := QuadraticAlgebra ℚ ((D i:ℤ):ℚ) 0
public local instance noRoot (i : Fin 4) : Fact (∀ t : ℚ,t^2≠(D i:ℚ)+0*t) := ⟨by
  intro t; rw [zero_mul,add_zero]; have h : (D i:ℚ)<0 := by fin_cases i <;> decide +kernel
  nlinarith [sq_nonneg t]⟩
/-- The Weierstrass model over an arbitrary coefficient ring. -/
@[expose] public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0,-1,1,-10,-20⟩
public abbrev E (i : Fin 4) := (W (K i)).toAffine
private local instance good (i : Fin 4) : (E i).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by fin_cases i <;> decide +kernel))
/-- A finite residue-curve count, including the identity at infinity. -/
public def count (p : ℕ) [NeZero p] := 1 + (Finset.univ.filter (fun z : ZMod p×ZMod p =>
  z.2^2+(W (ZMod p)).a₁*z.1*z.2+(W (ZMod p)).a₃*z.2=z.1^3+(W (ZMod p)).a₂*z.1^2+(W
    (ZMod p)).a₄*z.1+(W (ZMod p)).a₆)).card
/-- Good reduction on torsion at split odd primes in the quadratic field. -/
public def GoodReduction (i : Fin 4) := ∀ (p : ℕ) [NeZero p], p.Prime → 2 < p → (W (ZMod p)).Δ ≠ 0 →
  (∃ z : ZMod p, z ^ 2 = (D i : ZMod p) ∧ z ≠ 0) → ∀ v : (E i).Point, IsOfFinAddOrder v →
    addOrderOf v ∣ count p
/-- The abscissa in the four trace calculations. -/
public def x (i : Fin 4) : K i := ⟨(![(-3182352/1957201), (-36342577392/29444844025),
    (-2458030017103/992886694969), (-1053181310754386354274847/219167070502034515453609)]:Fin
      4→ℚ) i,
    (![(-208838/1957201), (-11055756376/29444844025), (64238721198/992886694969),
      (-24209041615561516569638/219167070502034515453609)]:Fin 4→ℚ) i⟩
/-- The chosen value of twice the ordinate plus one. -/
public def z (i : Fin 4) : K i := ⟨(![(1264057751/2738124199),
    (133540755555018661/5052588010469875), (3824320295841101935/989349039674825453),
      (2503707559411530674367647334396719961/102603683892220397527015829927932523)]:Fin 4→ℚ) i,
    (![(505387960/2738124199), (4695468178938208/5052588010469875),
      (405818742315070092/989349039674825453),
        (-52620977701406922237391194487861796/102603683892220397527015829927932523)]:Fin 4→ℚ) i⟩
private def y (i : Fin 4) : K i := (z i-1)/2
private def make (i : Fin 4) (a b : K i) (h : (E i).Equation a b) : (E i).Point :=
    Point.some a b (equation_iff_nonsingular.mp h)
private lemma on (i : Fin 4) : (E i).Equation (x i) (y i) := by
  rw [equation_iff]; fin_cases i <;> decide +kernel
/-- The point with the chosen ordinate. -/
public def P (i : Fin 4) := make i (x i) (y i) (on i)
/-- Its conjugate by the nonidentity field automorphism. -/
public def barP (i : Fin 4) := make i (star (x i)) (star (y i))
    (by rw [equation_iff]; fin_cases i <;> decide +kernel)
/-- The rational generator used to express the four further traces. -/
public def T (i : Fin 4) := make i 5 5 (by rw [equation_iff]; fin_cases i <;> decide +kernel)
public def multiple : Fin 4→ℤ := ![1,-1,2,2]
public def size : Fin 4→ℕ := ![3,3,4,4]
private lemma onlyY (i : Fin 4) (w : K i) : (E i).Equation (x i) w ↔ 2*w+1=z i ∨ 2*w+1= -z i := by
  have eq : (z i)^2=1+4*((x i)^3-(x i)^2-10*(x i)-20) := by fin_cases i <;> decide +kernel
  rw [←sq_eq_sq_iff_eq_or_eq_neg,equation_iff]
  change w^2+0*x i*w+1*w=(x i)^3+(-1)*(x i)^2+(-10)*x i+(-20) ↔ _
  rw [eq]; constructor <;> intro h
  · linear_combination 4*h
  · linear_combination h/4
private lemma inf (i : Fin 4) (H : GoodReduction i) : ¬IsOfFinAddOrder (P i) := by
  intro hv; have nz : 5 • P i≠0 := by fin_cases i <;> decide +kernel
  apply nz; apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  fin_cases i
  · have h0 := H 5 (by decide) (by decide) (by decide +kernel) ⟨1,by decide +kernel,
    by decide +kernel⟩ _ hv
    exact h0
  · have h0 := H 5 (by decide) (by decide) (by decide +kernel) ⟨2,by decide +kernel,
    by decide +kernel⟩ _ hv
    exact h0
  · have h0 := H 5 (by decide) (by decide) (by decide +kernel) ⟨1,by decide +kernel,
    by decide +kernel⟩ _ hv
    exact h0
  · have h0 := H 19 (by decide) (by decide) (by decide +kernel) ⟨2,by decide +kernel,
    by decide +kernel⟩ _ hv
    have h1 := H 23 (by decide) (by decide) (by decide +kernel) ⟨3,by decide +kernel,
      by decide +kernel⟩ _ hv
    exact Nat.dvd_gcd (show addOrderOf _ ∣ 20 from h0) (show addOrderOf _ ∣ 25 from h1)
public abbrev Form := ℤ×ℤ×ℤ
/-- The four sets of reduced forms in discriminant order. -/
public def reduced : Fin 4→Finset Form := ![{(1,1,35),(5,-1,7),(5,1,7)},
    {(1,1,53),(5,-3,11),(5,3,11)},
    {(1,1,65),(5,-1,13),(5,1,13),(7,7,11)},
    {(1,1,251),(11,-3,23),(11,3,23),(17,17,19)}]
private lemma enumeration (i : Fin 4) : reducedFormsOfDiscriminant (D i)=reduced i := by
  unfold reducedFormsOfDiscriminant; rw [Finset.filter_biUnion]; fin_cases i <;> decide +kernel
private lemma gSize (i : Fin 4) : gaussClassNumber (D i)=size i := by
  unfold gaussClassNumber; rw [enumeration]; fin_cases i <;> decide +kernel
/-- Inversion of a reduced class; the unique boundary convention keeps ambiguous forms fixed. -/
public def conjugate (q : ℤ × ℤ × ℤ) := if |q.2.1| = q.1 ∨ q.1 = q.2.2 then q else
    (q.1, -q.2.1, q.2.2)
private lemma cyclic (i : Fin 4) (G : Type*) [Group G] (e : G ≃ ↥(reducedFormsOfDiscriminant (D i)))
    (act : ∀ g, (e g⁻¹).val = conjugate (e g).val) : IsCyclic G := by
  let : Finite G := Finite.of_equiv _ e.symm
  have card : Nat.card G=size i := by
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,enumeration]
    fin_cases i <;> decide +kernel
  let q : Form := (if i=3 then (11,-3,23) else if i=1 then (5,-3,11) else if i=2 then (5,-1,
    13) else (5,-1,7))
  have mem : q∈reducedFormsOfDiscriminant (D i) := by
    rw [enumeration]; fin_cases i <;> decide +kernel
  have nq : conjugate q≠q := by fin_cases i <;> decide +kernel
  let g := e.symm ⟨q,mem⟩; have v : (e g).val=q := congrArg Subtype.val (e.apply_symm_apply _)
  have ne : g⁻¹≠g := fun h => nq (by rw [←v,←act,h])
  have nd : ¬addOrderOf (Additive.ofMul g) ∣ 2 := by
    intro k; apply ne; apply inv_eq_iff_mul_eq_one.mpr
    change orderOf g ∣ 2 at k; simpa only [pow_two] using orderOf_dvd_iff_pow_eq_one.mp k
  change ¬orderOf g ∣ 2 at nd; have div := orderOf_dvd_natCard g; rw [card] at div
  apply isCyclic_of_orderOf_eq_card g; rw [card]
  have small : size i=3 ∨ size i=4 := by fin_cases i <;> decide +kernel
  rcases small with sq|sq <;> rw [sq] at div ⊢
  · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp div with h|h
    · exact False.elim (nd (h ▸ one_dvd _))
    · exact h
  · have e := (Nat.dvd_prime_pow (by decide : Nat.Prime 2) (m:=2)).mp div
    obtain ⟨k,h,p⟩ := e; interval_cases k <;> simp_all
end
end FourHeegnerTraces
open FourHeegnerTraces
attribute [local instance] FourHeegnerTraces.noRoot

/-- **Four quadratic Heegner traces on the conductor-eleven curve.**
For E: y²+y=x³−x²−10x−20, let s²=D. Start with the predicted abscissa of the Heegner trace
from the Hilbert class field to ℚ(s); this identification is the analytic input. Write
x=(a+bs)/c and 2y+1=(A+Bs)/C. For D=−139,−211,−259,−1003 in that order the coefficients are:

D=−139: (a,b,c)=(−3182352,−208838,1957201);
(A,B,C)=(1264057751,505387960,2738124199).

D=−211: (a,b,c)=(−36342577392,−11055756376,29444844025);
(A,B,C)=(133540755555018661,4695468178938208,5052588010469875).

D=−259: (a,b,c)=(−2458030017103,64238721198,992886694969);
(A,B,C)=(3824320295841101935,405818742315070092,989349039674825453).

D=−1003: (a,b,c)=(−1053181310754386354274847,−24209041615561516569638,219167070502034515453609);
(A,B,C)=(2503707559411530674367647334396719961,−52620977701406922237391194487861796,
  102603683892220397527015829927932523).

Above each abscissa the other ordinate is −1−y. For the sign given, P plus its conjugate is
T, −T, 2T, 2T respectively, with T=(5,5) of order five. All four points have infinite order:
5P is finite, and injectivity on torsion at split good primes bounds torsion order by five
(use 5 in the first three cases and 19,23 in the last). The reduced ideal classes form cyclic
groups of orders 3,3,4,4 by the usual reduced-form correspondence. In both size-four cases
inversion exchanges two of the reduced forms. No absolute canonical height is asserted.

Source: H. Darmon, *Heegner points, Stark-Heegner points, and values of L-series*,
[§2.3, p. 9](https://www.math.mcgill.ca/darmon/pub/Articles/Research/45.ICM-lecture/paper.pdf#page=9), gives the four abscissas. The ordinates and rational traces follow
from the curve equation and the elliptic group law. -/
public theorem four_quadratic_heegner_traces_on_the_conductor_eleven_curve (i : Fin 4) :
    (∀ w : K i,(E i).Equation (x i) w ↔ 2*w+1=z i ∨ 2*w+1= -z i) ∧
    P i+barP i=multiple i • T i ∧ addOrderOf (T i)=5 ∧ 5 • P i≠0 ∧
    (GoodReduction i → ¬IsOfFinAddOrder (P i)) ∧ gaussClassNumber (D i)=size i ∧
    reducedFormsOfDiscriminant (D i)=reduced i ∧ (∃ u : ZMod 11,u^2=(D i:ZMod 11) ∧ u≠0) ∧
    (∀ (G : Type) [Group G] (e : G ≃ ↥(reducedFormsOfDiscriminant (D i))),
      (∀ g,(e g⁻¹).val=conjugate (e g).val) → IsCyclic G) := by
  have h : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨onlyY i,?_,addOrderOf_eq_prime ?_ ?_,?_,inf i,gSize i,enumeration i,?_,
    fun G _ e k => cyclic i G e k⟩ <;>
    fin_cases i <;> decide +kernel
end MetaMathlibExt
