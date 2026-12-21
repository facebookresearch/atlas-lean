/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Period power orders of conductors thirty-one and forty-three -/

namespace MetaMathlibExt
open Polynomial
private abbrev cub {R : Type*} [CommRing R] (b c : ℤ) (T : R) := T^3+T^2+(b:R)*T+(c:R)
private noncomputable abbrev pol {R : Type*} [CommRing R] (b c : ℤ) : R[X] := cub b c X
private noncomputable def period {K : Type*} [Field K] (u : K) (p k : ℕ) : K :=
  (((List.range p).filter fun j ↦ j^((p-1)/3)%p=k).map (u^·)).sum

private lemma irr (b c : ℤ) (test : ∀ s : ZMod 3, cub b c s≠0) : Irreducible (pol (R:=ℚ) b c) := by
  have dg : (pol (R:=ℚ) b c).natDegree=3 := by dsimp [pol,cub]; compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [dg]; decide
  · intro q Q; change (pol b c).eval q=0 at Q
    have E : cub b c q=0 := by simpa [pol,cub] using Q
    have I : IsIntegral ℤ q := by
      refine ⟨pol b c,?_,?_⟩
      · dsimp [pol,cub]; monicity!
      · change (aeval q) (pol b c)=0
        simpa only [pol,cub,map_add,map_pow,map_mul,aeval_X,map_intCast] using E
    obtain ⟨a,A⟩ := IsIntegrallyClosed.isIntegral_iff.mp I; rw [eq_intCast] at A; rw [← A] at E
    have H : cub b c a=0 := by dsimp [cub] at E ⊢; exact_mod_cast E
    have J := congrArg (fun z : ℤ ↦ (z:ZMod 3)) H; dsimp [cub] at J; push_cast at J
    exact test a J

private lemma index {K : Type*} [Field K] [CharZero K] {x y z : K} {b c D A : ℤ}
    (M : minpoly ℚ x = pol b c) (E : cub b c x = 0) (X2 : x ^ 2 = D + A * x + 2 * y)
    (Z : z = -1 - x - y) :
    (Algebra.adjoin ℤ {x}).toSubring.toAddSubgroup ≤ AddSubgroup.closure {x,y,z} ∧
    (Algebra.adjoin ℤ {x}).toSubring.toAddSubgroup.relIndex (AddSubgroup.closure {x,y,z})=2 := by
  let H := Algebra.adjoin ℤ ({x}:Set K)
  let B := AddSubgroup.closure ({x,y,z}:Set K)
  have xH : x∈H := Algebra.subset_adjoin (by simp)
  have yB : y∈B := AddSubgroup.subset_closure (by simp)
  have repr {v : K} (V : v∈H) : ∃ a b c : ℤ, v=a+b*x+c*x^2 := by
    rw [show H=(Algebra.adjoin ℤ {x}) by rfl,Algebra.adjoin_singleton_eq_range_aeval] at V
    obtain ⟨h,rfl⟩ := V
    let P : ℤ[X] := pol b c
    have mon : P.Monic := by dsimp [P,pol,cub]; monicity!
    have deg : P.natDegree=3 := by dsimp [P,pol,cub]; compute_degree!
    have ne : P≠1 := by intro L; rw [L,natDegree_one] at deg; contradiction
    let r := h %ₘ P
    have rd := natDegree_modByMonic_lt h mon ne; rw [deg] at rd
    have root : aeval x P=0 := by simpa [P,pol,cub] using E
    refine ⟨r.coeff 0,r.coeff 1,r.coeff 2,?_⟩
    change (aeval x) h=_
    rw [← aeval_modByMonic_eq_self_of_root (p:=h) root]
    change r.eval₂ (algebraMap ℤ K) x=_
    rw [eval₂_eq_sum_range' _ rd]; simp [Finset.sum_range_succ,eq_intCast,r]
  have non : y∉H := by
    intro Y; obtain ⟨a,b',c',h⟩ := repr Y
    let Q : ℚ[X] := C ((2*c'-1:ℤ):ℚ)*X^2+C ((2*b'+A:ℤ):ℚ)*X+C ((2*a+D:ℤ):ℚ)
    have V : aeval x Q=0 := by simp [Q,eq_ratCast]; linear_combination -2*h-X2
    have qd : Q.natDegree≤2 := by dsimp [Q]; compute_degree
    have q0 : Q=0 := by
      by_contra q; have ds := natDegree_le_of_dvd (minpoly.dvd ℚ x V) q; rw [M] at ds
      have d3 : (pol (R:=ℚ) b c).natDegree=3 := by dsimp [pol,cub]; compute_degree!
      omega
    have C2 := congrArg (fun P : ℚ[X] ↦ P.coeff 2) q0
    simp only [Q,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at C2
    norm_num at C2
    have I : (2*c'-1:ℤ)=0 := by exact_mod_cast C2
    omega
  constructor
  · intro v V; obtain ⟨a,b',c',rfl⟩ := repr V
    have xB : x∈B := AddSubgroup.subset_closure (by simp)
    have zB : z∈B := AddSubgroup.subset_closure (by simp)
    have one : (1:K)∈B := by
      rw [show (1:K)= -(x+y+z) by linear_combination Z]
      exact B.neg_mem (B.add_mem (B.add_mem xB yB) zB)
    have scale (a : ℤ) {v : K} (h : v∈B) : (a:K)*v∈B := by
      simpa only [zsmul_eq_mul] using B.zsmul_mem h a
    have ints (a : ℤ) : (a:K)∈B := by simpa using scale a one
    have sq : x^2∈B := by
      rw [X2]; exact B.add_mem (B.add_mem (ints D) (scale A xB)) (by exact_mod_cast scale 2 yB)
    exact B.add_mem (B.add_mem (ints a) (scale b' xB)) (scale c' sq)
  apply AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
  refine ⟨y,yB,non,?_⟩; intro v V
  have any : ∃ a b c : ℤ, v=a+b*x+c*y := by
    induction V using AddSubgroup.closure_induction with
    | mem v h =>
      rcases h with rfl|rfl|h
      · exact ⟨0,1,0,by simp⟩
      · exact ⟨0,0,1,by simp⟩
      · obtain rfl := Set.mem_singleton_iff.mp h; exact ⟨-1,-1,-1,by simp; linear_combination Z⟩
    | zero => exact ⟨0,0,0,by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨a,b,c,rfl⟩ := hv; obtain ⟨d,e,f,rfl⟩ := hw
      exact ⟨a+d,b+e,c+f,by push_cast; ring⟩
    | neg v _ hv => obtain ⟨a,b,c,rfl⟩ := hv; exact ⟨-a,-b,-c,by push_cast; ring⟩
  obtain ⟨a,b',c',rfl⟩ := any
  have even (k : ℤ) : (a:K)+b'*x+((2*k:ℤ):K)*y∈H := by
    have U : (2:K)*y=x^2-D-A*x := by linear_combination -X2
    have V : ((2*k:ℤ):K)*y=k*(x^2-D-A*x) := by push_cast; rw [← U]; ring
    rw [V]; exact H.add_mem (H.add_mem (H.intCast_mem a) (H.mul_mem (H.intCast_mem _) xH))
      (H.mul_mem (H.intCast_mem _) (H.sub_mem (H.sub_mem (H.pow_mem xH 2) (H.intCast_mem _))
        (H.mul_mem (H.intCast_mem _) xH)))
  by_cases parity : c'%2=0
  · right; exact (show 2*(c'/2)=c' by omega) ▸ even (c'/2)
  · left; have k : 2*((c'+1)/2)=c'+1 := by omega
    have J := even ((c'+1)/2); rw [k] at J
    change (a:K)+b'*x+c'*y+y∈H
    convert J using 1; push_cast; ring

private lemma periods31 {K : Type*} [Field K] {u : K} (P : IsPrimitiveRoot u 31) :
    let x := period u 31 1; let y := period u 31 25; let z := period u 31 5
    x^2=(8:ℤ)+(1:ℤ)*x+2*y ∧ cub (-10) (-8) x=0 ∧ z= -1-x-y := by
  dsimp only
  let x := period u 31 1; let y := period u 31 25; let z := period u 31 5
  have powU := P.pow_eq_one
  have ne : u-1≠0 := sub_ne_zero.mpr (P.ne_one (by decide))
  have xE : x =
    u + u^2 + u^4 + u^8 + u^15 + u^16 + u^23 + u^27 + u^29 + u^30 := by
    have T : ((List.range 31).filter fun j ↦ j^(10:ℕ)%31=1)=
        [1,2,4,8,15,16,23,27,29,30] := by decide +kernel
    change (((List.range 31).filter _).map (u^·)).sum=_; rw [show (List.range 31).filter _=_ from T]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
  have yE : y =
    u^3 + u^6 + u^7 + u^12 + u^14 + u^17 + u^19 + u^24 + u^25 + u^28 := by
    have T : ((List.range 31).filter fun j ↦ j^(10:ℕ)%31=25)=
        [3,6,7,12,14,17,19,24,25,28] := by decide +kernel
    change (((List.range 31).filter _).map (u^·)).sum=_; rw [show (List.range 31).filter _=_ from T]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
  have zE : z =
    u^5 + u^9 + u^10 + u^11 + u^13 + u^18 + u^20 + u^21 + u^22 + u^26 := by
    have T : ((List.range 31).filter fun j ↦ j^(10:ℕ)%31=5)=
        [5,9,10,11,13,18,20,21,22,26] := by decide +kernel
    change (((List.range 31).filter _).map (u^·)).sum=_; rw [show (List.range 31).filter _=_ from T]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
  have xx : x^2=(8:ℤ)+(1:ℤ)*x+2*y := by
    apply sub_eq_zero.mp; apply (mul_eq_zero.mp ?_).resolve_right ne
    rw [xE,yE]
    linear_combination (norm := ring)
      (- 8 + 7*u + u^2 + 2*u^5 - 2*u^6 - 2*u^7 + 2*u^8 + 2*u^9 - 2*u^11 - 2*u^14 + u^15 +
        3*u^16 - 2*u^19 + 2*u^20 - 2*u^21 + u^23 + u^24 - 2*u^25 + u^27 - u^28 + u^29 +
        u^30) * powU
  have xy : x*y= -4-2*y := by
    apply sub_eq_zero.mp; apply (mul_eq_zero.mp ?_).resolve_right ne
    rw [xE,yE]
    linear_combination (norm := ring)
      (4 - 4*u + 2*u^3 - u^4 + u^6 + 2*u^7 - 2*u^8 - u^9 + u^11 - u^13 + 3*u^14 - 2*u^15 +
        u^18 + u^19 - 2*u^20 + u^21 - u^23 + 2*u^25 - u^26 + u^28) * powU
  have zz : z= -1-x-y := by
    apply sub_eq_zero.mp; apply (mul_eq_zero.mp ?_).resolve_right ne
    rw [zE,xE,yE]
    linear_combination (norm := ring)
      (1) * powU
  refine ⟨xx,?_,zz⟩
  dsimp [cub]; norm_num at xx ⊢
  linear_combination x*xx+2*xx+2*xy

private lemma periods43 {K : Type*} [Field K] {u : K} (P : IsPrimitiveRoot u 43) :
    let x := period u 43 1; let y := period u 43 36; let z := period u 43 6
    x^2=(10:ℤ)+(-1:ℤ)*x+2*y ∧ cub (-14) (8) x=0 ∧ z= -1-x-y := by
  dsimp only
  let x := period u 43 1; let y := period u 43 36; let z := period u 43 6
  have powU := P.pow_eq_one
  have ne : u-1≠0 := sub_ne_zero.mpr (P.ne_one (by decide))
  have xE : x =
    u + u^2 + u^4 + u^8 + u^11 + u^16 + u^21 + u^22 + u^27 + u^32 + u^35 + u^39 + u^41 +
      u^42 := by
    have T : ((List.range 43).filter fun j ↦ j^(14:ℕ)%43=1)=
        [1,2,4,8,11,16,21,22,27,32,35,39,41,42] := by decide +kernel
    change (((List.range 43).filter _).map (u^·)).sum=_; rw [show (List.range 43).filter _=_ from T]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
  have yE : y =
    u^3 + u^5 + u^6 + u^10 + u^12 + u^19 + u^20 + u^23 + u^24 + u^31 + u^33 + u^37 + u^38 +
      u^40 := by
    have T : ((List.range 43).filter fun j ↦ j^(14:ℕ)%43=36)=
        [3,5,6,10,12,19,20,23,24,31,33,37,38,40] := by decide +kernel
    change (((List.range 43).filter _).map (u^·)).sum=_; rw [show (List.range 43).filter _=_ from T]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
  have zE : z =
    u^7 + u^9 + u^13 + u^14 + u^15 + u^17 + u^18 + u^25 + u^26 + u^28 + u^29 + u^30 + u^34 +
      u^36 := by
    have T : ((List.range 43).filter fun j ↦ j^(14:ℕ)%43=6)=
        [7,9,13,14,15,17,18,25,26,28,29,30,34,36] := by decide +kernel
    change (((List.range 43).filter _).map (u^·)).sum=_; rw [show (List.range 43).filter _=_ from T]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
  have xx : x^2=(10:ℤ)+(-1:ℤ)*x+2*y := by
    apply sub_eq_zero.mp; apply (mul_eq_zero.mp ?_).resolve_right ne
    rw [xE,yE]
    linear_combination (norm := ring)
      (- 10 + 11*u + u^2 - 2*u^3 + 2*u^4 - 2*u^5 + 2*u^8 - 2*u^10 + u^11 + u^12 - 2*u^14 +
        2*u^15 - 2*u^19 + u^21 + 3*u^22 - 2*u^23 + u^27 - u^28 + 2*u^29 - 2*u^30 - 2*u^31 +
        4*u^32 - 2*u^33 + u^35 + u^36 - 2*u^37 + u^39 - u^40 + u^41 + u^42) * powU
  have xy : x*y= -4+2*x := by
    apply sub_eq_zero.mp; apply (mul_eq_zero.mp ?_).resolve_right ne
    rw [xE,yE]
    linear_combination (norm := ring)
      (4 - 6*u + 2*u^3 - u^4 + 2*u^5 + 2*u^7 - 4*u^8 + 2*u^9 - u^11 + u^12 + u^13 + 2*u^14
        - 4*u^15 + u^17 + u^20 - 2*u^22 + 2*u^23 + u^24 - u^27 + 2*u^28 - 4*u^29 + 2*u^30 +
        u^31 - u^32 + u^33 - 2*u^36 + 2*u^37 + u^40) * powU
  have zz : z= -1-x-y := by
    apply sub_eq_zero.mp; apply (mul_eq_zero.mp ?_).resolve_right ne
    rw [zE,xE,yE]
    linear_combination (norm := ring)
      (1) * powU
  refine ⟨xx,?_,zz⟩
  dsimp [cub]; norm_num at xx ⊢
  linear_combination x*xx+2*xy

/-- **The cubic periods of conductors thirty-one and forty-three have power-order index two.**
Let $u$ be a primitive $p$th root of unity in a field of characteristic zero, with $p=31$ or
$p=43$. Let $x$ be the sum of $u^j$ over $0\le j<p$ with $j^{(p-1)/3}\equiv1\pmod p$ (the
nonzero cubes), and let $y$ and $z$ be the same sums over the $j$ with
$j^{(p-1)/3}\equiv25$ and $5\pmod{31}$, respectively $36$ and $6\pmod{43}$. For $p=31,43$ the
minimal polynomial of $x$ over $\mathbb Q$ is respectively $T^3+T^2-10T-8$ and
$T^3+T^2-14T+8$. In either case the ring $\mathbb Z[x]$ is contained in the additive group
$\mathbb Zx+\mathbb Zy+\mathbb Zz$ with index two.

Source: K. Conrad, [*Rings of integers without a power basis*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/nopowerbasis.pdf),
Theorems 2.3–2.4, pp. 4–5 (Theorem 2.3: the periods span the ring of integers), equation (2.6)
and p. 6 (index 2 for $p=31,43$), and Examples 2.6–2.7, p. 7 (the minimal polynomials). The
Lean proof checks the period relations by explicit polynomial identities in a primitive root
instead of using discriminants. -/
public theorem cubic_period_orders_at_thirty_one_and_forty_three {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : p = 31 ∨ p = 43) {u : K} (hu : IsPrimitiveRoot u p) :
    let η (r : ℕ) := (((List.range p).filter fun j ↦ j^((p-1)/3)%p=r).map (u^·)).sum
    let x := η 1; let y := η (if p=31 then 25 else 36); let z := η (if p=31 then 5 else 6)
    minpoly ℚ x = (if p=31 then X^3+X^2-10*X-8 else X^3+X^2-14*X+8) ∧
    (Algebra.adjoin ℤ {x}).toSubring.toAddSubgroup ≤ AddSubgroup.closure {x,y,z} ∧
    (Algebra.adjoin ℤ {x}).toSubring.toAddSubgroup.relIndex (AddSubgroup.closure {x,y,z})=2 := by
  rcases hp with rfl|rfl
  · obtain ⟨xx,rt,zz⟩ := periods31 hu
    let x := period u 31 1
    have H : minpoly ℚ x = pol (-10) (-8) := by
      apply (minpoly.eq_of_irreducible_of_monic (irr _ _ (by decide +kernel)) _ _).symm
      · simpa only [pol,cub,map_add,map_mul,map_pow,aeval_X,map_intCast,x] using rt
      · dsimp [pol,cub]; monicity!
    refine ⟨?_,index H rt xx zz⟩
    change minpoly ℚ x = _; rw [H]; dsimp [pol,cub]; norm_num; ring
  · obtain ⟨xx,rt,zz⟩ := periods43 hu
    let x := period u 43 1
    have H : minpoly ℚ x = pol (-14) (8) := by
      apply (minpoly.eq_of_irreducible_of_monic (irr _ _ (by decide +kernel)) _ _).symm
      · simpa only [pol,cub,map_add,map_mul,map_pow,aeval_X,map_intCast,x] using rt
      · dsimp [pol,cub]; monicity!
    refine ⟨?_,index H rt xx zz⟩
    change minpoly ℚ x = _; rw [H]; dsimp [pol,cub]; norm_num; ring

end MetaMathlibExt
