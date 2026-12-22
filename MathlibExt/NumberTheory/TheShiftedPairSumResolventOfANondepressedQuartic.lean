/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Tactic

/-! # Two conjugacy degrees among the six signed pair sums of a nondepressed quartic -/

namespace MetaMathlibExt
open Polynomial
private abbrev q {R : Type*} [Ring R] (x : R) := x^2-2*x-4
private abbrev g {R : Type*} [Ring R] (x : R) := x^4-4*x^3-4*x^2+16*x-4
private abbrev r {R : Type*} [Ring R] (x : R) := x^3+6*x^2-8*x-32
private abbrev s {R : Type*} [Ring R] (x : R) := x^6-6*x^5+40*x^3-20*x^2-56*x+16
private lemma irreducibles : Irreducible (q (X:ℚ[X])) ∧ Irreducible (g (X:ℚ[X])) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have work (f : ℤ[X]) (hm : f.Monic) (hpos : 0<f.natDegree) (hc : ¬(25:ℤ)∣f.coeff 0)
      (H : ∀ j<f.natDegree, (5:ℤ)∣f.coeff j) : Irreducible (f.map (algebraMap ℤ ℚ)) := by
    apply (hm.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
    apply Polynomial.IsEisensteinAt.irreducible (𝓟:=Ideal.span {(5:ℤ)}) _
      (Int.ideal_span_isMaximal_of_prime 5).isPrime hm.isPrimitive hpos
    rw [isEisensteinAt_iff,hm.leadingCoeff,Ideal.span_singleton_pow]
    exact ⟨fun h ↦ (by decide : ¬(5:ℤ)∣1) (Ideal.mem_span_singleton.mp h),
      fun {i} h ↦ Ideal.mem_span_singleton.mpr (H i h),fun h ↦ hc (Ideal.mem_span_singleton.mp h)⟩
  let a : ℤ[X] := X^2-5; let b : ℤ[X] := X^4-10*X^2+5
  have da : a.natDegree=2 := by dsimp [a]; compute_degree!
  have db : b.natDegree=4 := by dsimp [b]; compute_degree!
  have A := work a (by dsimp [a]; monicity!) (by omega) (by norm_num [a,coeff_zero_eq_eval_zero])
    (by rw [da]; intro j hj; interval_cases j <;>
      norm_num [a,← C_ofNat,coeff_sub,coeff_X_pow,coeff_C])
  have B := work b (by dsimp [b]; monicity!) (by omega) (by norm_num [b,coeff_zero_eq_eval_zero])
    (by rw [db]; intro j hj; interval_cases j <;> norm_num [b,← C_ofNat,coeff_add,coeff_sub,
      coeff_C_mul_X_pow,coeff_X_pow,coeff_C])
  apply And.intro <;> apply (MulEquiv.irreducible_iff (algEquivAevalXAddC (1:ℚ))).mp
  · convert A using 1; simp [algEquivAevalXAddC_apply,a,q,map_ofNat]; ring
  · convert B using 1; simp [algEquivAevalXAddC_apply,b,g,map_ofNat]; ring
private lemma pairprod {K : Type*} [CommRing K] (a b c d : K)
    (h : (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      (X ^ 4 + 2 * X ^ 3 - 6 * X ^ 2 - 2 * X + 1 : K[X])) :
    (X+C (a+b))*(X+C (c+d))*(X+C (a+c))*(X+C (b+d))*(X+C (a+d))*(X+C (b+c))=s X := by
  have coeff : (X-C a)*(X-C b)*(X-C c)*(X-C d) = X^4-C (a+b+c+d)*X^3+
      C (a*b+a*c+a*d+b*c+b*d+c*d)*X^2-C (a*b*c+a*b*d+a*c*d+b*c*d)*X+C (a*b*c*d) := by
    simp only [map_add,map_mul]; ring
  rw [coeff] at h
  have h1 : a+b+c+d= -2 := by
    have e := congrArg (fun F : K[X] ↦ F.coeff 3) h
    simp only [← C_ofNat,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,
      coeff_C,coeff_one] at e; norm_num at e
    linear_combination -e
  have h2 : a*b+a*c+a*d+b*c+b*d+c*d= -6 := by
    have e := congrArg (fun F : K[X] ↦ F.coeff 2) h
    simp only [← C_ofNat,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,
      coeff_C,coeff_one] at e; norm_num at e
    exact e
  have h3 : a*b*c+a*b*d+a*c*d+b*c*d=2 := by
    have e := congrArg (fun F : K[X] ↦ F.coeff 1) h
    simp only [← C_ofNat,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,
      coeff_C,coeff_one] at e; norm_num at e
    linear_combination -e
  have h4 : a*b*c*d=1 := by
    simpa [coeff_zero_eq_eval_zero] using congrArg (fun F : K[X] ↦ F.coeff 0) h
  let u := a*b+c*d; let v := a*c+b*d; let w := a*d+b*c
  have H1 : u+v+w= -6 := by dsimp [u,v,w]; linear_combination h2
  have H2 : u*v+v*w+w*u= -8 := by
    dsimp [u,v,w]; linear_combination
      (a*b*c+a*b*d+a*c*d+b*c*d)*h1-2*h3-4*h4
  have H3 : u*v*w=32 := by
    dsimp [u,v,w]; linear_combination
      (a*b*c*d)*(a+b+c+d-2)*h1+(a*b*c+a*b*d+a*c*d+b*c*d+2)*h3-
      4*(a*b*c*d)*h2+28*h4
  let Y : K[X] := X^2-2*X-6
  have triple : (Y-C u)*(Y-C v)*(Y-C w)=r Y := by
    calc
      _ = Y^3-C (u+v+w)*Y^2+C (u*v+v*w+w*u)*Y-C (u*v*w) := by simp only [map_add,map_mul]; ring
      _ = _ := by rw [H1,H2,H3]; simp [r,map_ofNat,sub_eq_add_neg]
  have pair (x y l : K) (hs : x+y= -2) (hp : x*y= -6-l) : (X+C x)*(X+C y)=Y-C l := by
    calc
      _ = X^2+C (x+y)*X+C (x*y) := by simp only [map_add,map_mul]; ring
      _ = _ := by rw [hs,hp]; simp [Y,map_ofNat]; ring
  have p1 := pair (a+b) (c+d) u (by linear_combination h1) (by dsimp [u]; linear_combination h2)
  have p2 := pair (a+c) (b+d) v (by linear_combination h1) (by dsimp [v]; linear_combination h2)
  have p3 := pair (a+d) (b+c) w (by linear_combination h1) (by dsimp [w]; linear_combination h2)
  rw [p1, mul_assoc (Y-C u),p2,mul_assoc ((Y-C u)*(Y-C v)),p3,triple]; dsimp [Y,r,s]; ring

/-- **The six signed pair sums of a nondepressed quartic have two different conjugacy degrees.**
Let $f=X^4+2X^3-6X^2-2X+1$, with cubic resolvent $R(Y)=Y^3+6Y^2-8Y-32$, and put
$S(T)=T^6-6T^5+40T^3-20T^2-56T+16$. Then $S=R(T^2-2T-6)$, $S\ne R(T^2)$ as polynomials, and
$S=(T^2-2T-4)(T^4-4T^3-4T^2+16T-4)$. In any field of characteristic zero where $f$ splits as
$(X-a)(X-b)(X-c)(X-d)$, the six negated pair sums $-(a+b),\dots,-(b+c)$ are distinct and are
exactly the roots of $S$; each has minimal polynomial over $\mathbb Q$ equal to
$T^2-2T-4$ or $T^4-4T^3-4T^2+16T-4$; and the field has exactly two elements with the first
minimal polynomial and exactly four with the second.

Source: K. Conrad, [*Galois groups of cubics and quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf),
last worked example following Example A.2, p. 18. The exhaustive minimal-polynomial counts
are derived here from the stated substitution and factorization. -/
public theorem the_shifted_pair_sum_resolvent_of_a_nondepressed_quartic
    {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (h : (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      X ^ 4 + 2 * X ^ 3 - 6 * X ^ 2 - 2 * X + 1) :
    let V : Fin 6 → K := ![-(a+b),-(c+d),-(a+c),-(b+d),-(a+d),-(b+c)]
    let Q : ℚ[X] := X^2-2*X-4; let G : ℚ[X] := X^4-4*X^3-4*X^2+16*X-4
    let R : ℚ[X] := X^3+6*X^2-8*X-32; let S : ℚ[X] := X^6-6*X^5+40*X^3-20*X^2-56*X+16
    S=R.comp (X^2-2*X-6) ∧ S≠R.comp (X^2) ∧ S=Q*G ∧ Function.Injective V ∧
      Set.range V=S.rootSet K ∧ {x : K | minpoly ℚ x=Q}.ncard=2 ∧
      {x : K | minpoly ℚ x=G}.ncard=4 ∧ ∀ i, minpoly ℚ (V i)=Q ∨ minpoly ℚ (V i)=G := by
  classical
  let V : Fin 6 → K := ![-(a+b),-(c+d),-(a+c),-(b+d),-(a+d),-(b+c)]
  let Q := q (X:ℚ[X]); let G := g (X:ℚ[X]); let S := s (X:ℚ[X])
  have F : S=Q*G := by dsimp [S,Q,G,q,g,s]; ring
  obtain ⟨iQ,iG⟩ := irreducibles
  have dQ : Q.natDegree=2 := by dsimp [Q,q]; compute_degree!
  have dG : G.natDegree=4 := by dsimp [G,g]; compute_degree!
  have dS : S.natDegree=6 := by dsimp [S,s]; compute_degree!
  have sep : S.Separable := by
    rw [F]; apply iQ.separable.mul iG.separable; apply iQ.coprime_iff_not_dvd.mpr; intro divis
    have e := (iQ.associated_of_dvd iG divis).dvd'
    have L : G.natDegree≤Q.natDegree := natDegree_le_of_dvd e iQ.ne_zero; omega
  have prod : S.map (algebraMap ℚ K)=∏ i, (X-C (V i)) := by
    have z := pairprod a b c d h
    convert z.symm using 1
    · simp [S,s]
    · simp [V,Fin.prod_univ_succ]; ring
  have sp : (S.map (algebraMap ℚ K)).Splits := by
    rw [prod]; exact Splits.prod fun i _ ↦ Splits.X_sub_C _
  have sm : S≠0 := by intro z; simp [z] at dS
  have ra : Set.range V=S.rootSet K := by
    ext x; rw [mem_rootSet_of_ne sm]; rw [← eval_map_algebraMap]
    rw [prod]; simp [V,Fin.prod_univ_succ,sub_eq_zero]; tauto
  have card : Fintype.card (Set.range V)=6 := by
    rw [← Nat.card_eq_fintype_card,ra,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree sep sp,dS]
  have inj : Function.Injective V := by
    have bij := (Fintype.bijective_iff_surjective_and_card (Set.rangeFactorization V)).mpr
      ⟨Set.rangeFactorization_surjective,by rw [card]; rfl⟩
    intro i j H; apply bij.injective; exact Subtype.ext H
  have cnt (P : ℚ[X]) (iP : Irreducible P) (mP : P.Monic) (dvd : P∣S) :
      {x : K | minpoly ℚ x=P}=P.rootSet K ∧ (P.rootSet K).ncard=P.natDegree := by
    constructor
    · ext x; rw [mem_rootSet_of_ne iP.ne_zero]; exact ⟨fun eq ↦ eq ▸ minpoly.aeval ℚ x,
        fun eq ↦ (minpoly.eq_of_irreducible_of_monic iP eq mP).symm⟩
    · rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree iP.separable
        (sp.of_dvd (map_ne_zero sm) (map_dvd _ dvd))]
  have qC := cnt Q iQ (by dsimp [Q,q]; monicity!) (F ▸ dvd_mul_right ..)
  have gC := cnt G iG (by dsimp [G,g]; monicity!) (F ▸ dvd_mul_left ..)
  refine ⟨by simp [sub_comp,add_comp,pow_comp,mul_comp,ofNat_comp]; ring,?_,F,inj,ra,
    qC.1 ▸ qC.2.trans dQ,gC.1 ▸ gC.2.trans dG,?_⟩
  · intro eq; have H := congrArg (Polynomial.eval 0) eq; norm_num at H
  · intro i; have H := ra ▸ Set.mem_range_self (f:=V) i; rw [mem_rootSet_of_ne sm,F,map_mul,
      mul_eq_zero] at H; exact H.imp (fun x ↦ (minpoly.eq_of_irreducible_of_monic iQ x (by
      dsimp [Q,q]; monicity!)).symm) (fun x ↦ (minpoly.eq_of_irreducible_of_monic iG x (by
      dsimp [G,g]; monicity!)).symm)

end MetaMathlibExt
