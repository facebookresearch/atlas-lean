/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace HeptagonTrace
open Polynomial Matrix
public abbrev ZV := Fin 3 → ℤ
public abbrev QV := Fin 3 → ℚ
public abbrev FV := Fin 3 → ZMod 7
public noncomputable def cubic (R : Type*) [CommRing R] : R[X] := X^3+X^2-2*X-1
private lemma irr : Irreducible (cubic ℚ) := by
  have m : (cubic ℤ).Monic := by unfold cubic; monicity!
  have h : Irreducible (cubic (ZMod 2)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have d : (cubic (ZMod 2)).natDegree=3 := by unfold cubic; compute_degree!
      rw [d]; decide
    · intro x; change Polynomial.eval x _≠0;
      simp only [cubic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat]
      revert x; decide +kernel
  have iz : Irreducible (cubic ℤ) := by
    apply m.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    simpa [cubic,map_ofNat] using h
  simpa [cubic,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    m.isPrimitive).mp iz
public def second {R : Type*} [CommRing R] (x : R) := x^2-2
public def third {R : Type*} [CommRing R] (x : R) := 1-x-x^2
private lemma rel {K : Type*} [Field K] (z : K) (h : IsPrimitiveRoot z 7) :
    (z+z⁻¹)^3+(z+z⁻¹)^2-2*(z+z⁻¹)-1=0 := by
  have e := h.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one] at e
  field_simp [h.ne_zero]; linear_combination e
private lemma cycle {K : Type*} [Field K] (x : K) (h : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) : second
    (second x)=third x ∧ second (third x)=x := by
  dsimp [second,third]; constructor
  · linear_combination (x-1)*h
  · linear_combination (x+1)*h
private lemma factors {K : Type*} [Field K] (x y : K) (h : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) :
    (y-x)*(y-second x)*(y-third x)=y^3+y^2-2*y-1 := by
  unfold second third; linear_combination (x^2-1-x*y)*h
/-- The trace pairing of the three conjugates on 1,t,t². -/
public def G (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![3,-1,5;-1,5,-4;5,-4,13]
private lemma gram {K : Type*} [Field K] (x : K) (h : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) (i j : Fin 3) :
    x^(i.val+j.val)+(second x)^(i.val+j.val)+(third x)^(i.val+j.val)=G K i j := by
  let y := second x; let z := third x
  have e : x+y+z= -1 := by dsimp [y,z,second,third]; ring
  have f : x*y+x*z+y*z= -2 := by dsimp [y,z,second,third]; linear_combination -x*h
  have s0 : x^0+y^0+z^0=3 := by norm_num
  have s2 : x^2+y^2+z^2=5 := by linear_combination (x+y+z-1)*e-2*f
  have fy : y^3+y^2-2*y-1=0 := by simpa [y] using (factors x (second x) h).symm
  have fz : z^3+z^2-2*z-1=0 := by simpa [z] using (factors x (third x) h).symm
  have s3 : x^3+y^3+z^3= -4 := by linear_combination h+fy+fz-s2+2*e
  have s4 : x^4+y^4+z^4=13 := by linear_combination x*h+y*fy+z*fz-s3+2*s2+e
  change x^_+y^_+z^_=_
  fin_cases i <;> fin_cases j <;> first | exact s0 | exact s2 | exact s3 | exact s4 |
    (change x^1+y^1+z^1= -1; simpa using e)
/-- Multiplication by the trace Gram matrix. -/
public def g {R : Type*} [CommRing R] (v : Fin 3 → R) : Fin 3 → R :=
  ![3*v 0-v 1+5*v 2,-v 0+5*v 1-4*v 2,5*v 0-4*v 1+13*v 2]
private def h {R : Type*} [CommRing R] (v : Fin 3 → R) : Fin 3 → R :=
  ![7*v 0-v 1-3*v 2,-v 0+2*v 1+v 2,-3*v 0+v 1+2*v 2]
private lemma inverses {R : Type*} [CommRing R] (v : Fin 3 → R) :
    h (g v)=(fun i => 7*v i) ∧ g (h v)=(fun i => 7*v i) := by
  constructor <;> funext i <;> fin_cases i <;> dsimp [g,h] <;> ring
public def lattice (x : QV) := ∃ u : ZV,∀ i,x i=u i
public def dual (x : QV) := lattice (g x)
public def frac (v : ZV) : QV := fun i => v i/7
public def red (v : ZV) : FV := fun i => v i
public def kernel : Finset FV := Finset.univ.filter fun v => g v=0
private lemma dualSpec (x : QV) : dual x ↔ ∃ v : ZV,red v∈kernel ∧ x=frac v := by
  constructor
  · rintro ⟨u,hu⟩; refine ⟨h u,?_,?_⟩
    · simp only [kernel,Finset.mem_filter,Finset.mem_univ,true_and]
      have e : g (red (h u))=red (g (h u)) := by funext i; fin_cases i <;> simp [g,h,red]
      rw [e,(inverses u).2]; funext i; change ((7*u i:ℤ):ZMod 7)=0; push_cast
      rw [show (7:ZMod 7)=0 by decide +kernel,zero_mul]
    · have e := (inverses x).1; funext i; change x i=↑(h u i)/7
      apply (eq_div_iff (by norm_num : (7:ℚ)≠0)).mpr; rw [mul_comm,←congrFun e i]
      fin_cases i <;> dsimp only [h] <;> simp [hu]
  · rintro ⟨v,hv,rfl⟩; have he := (Finset.mem_filter.mp hv).2
    have e : g (red v)=red (g v) := by funext i; fin_cases i <;> simp [g,red]
    rw [e] at he
    have dv (i) : (7:ℤ) ∣ g v i := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun he i)
    refine ⟨fun i => g v i/7,fun i => ?_⟩; have z : ((g v i/7:ℤ):ℚ)*7=g v i := by
      exact_mod_cast Int.ediv_mul_cancel (dv i)
    apply (mul_left_inj' (by norm_num : (7:ℚ)≠0)).mp; rw [z]; fin_cases i <;> simp [g,frac] <;> ring
private lemma same (u v : ZV) : lattice (frac u-frac v) ↔ red u=red v := by
  constructor
  · rintro ⟨c,hc⟩; funext i; apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr; refine ⟨-c i,?_⟩
    have e := hc i; change (u i:ℚ)/7-v i/7=c i at e
    exact_mod_cast (show (v i:ℚ)-u i=7*(-c i:ℚ) by linarith)
  · intro eq
    have d (i) : (7:ℤ)∣v i-u i := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (congrFun eq i)
    choose a ha using d; refine ⟨fun i => -a i,fun i => ?_⟩; have e : (v i:ℚ)-u i=7*a i := by
      exact_mod_cast ha i
    change (u i:ℚ)/7-v i/7=(-a i:ℤ); push_cast; linarith
/-- The action induced by squaring the primitive seventh root. -/
public def act {R : Type*} [CommRing R] (v : Fin 3 → R) : Fin 3 → R := ![v 0-2*v 1+3*v 2,-v 2,
    v 1-v 2]
private lemma induced {K : Type*} [Field K]
    (x : K) (r : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) (v : Fin 3 → K) :
    v 0+v 1*second x+v 2*(second x)^2=act v 0+act v 1*x+act v 2*x^2 := by
  dsimp [act,second]; linear_combination v 2*(x-1)*r
public def orbit (u : FV) : Finset FV := {u,act u,act (act u)}
private lemma exercise : kernel.card=49 ∧ (∀ v∈kernel,act v∈kernel ∧ act (act (act v))=v ∧
    (act v=v ↔ v=0)) ∧ ((kernel.erase 0).image orbit).card=16 ∧ ∀ v∈kernel.erase 0,
      (orbit v).card=3 := by decide +kernel
end HeptagonTrace
open HeptagonTrace

/-- **Sixteen nontrivial Galois orbits in the heptagon trace-dual quotient.**
For a primitive seventh root z, let t=z+1/z. Its irreducible equation is t³+t²−2t−1=0.
Writing u=−t−1/3 gives u³−7u/3+7/27=0. Squaring z sends t to t²−2, then to 1−t−t², then back
to t. On 1,t,t² in L=ℤ[t] the trace Gram matrix and seven times its inverse are respectively
$\begin{pmatrix}3&-1&5\\-1&5&-4\\5&-4&13\end{pmatrix}$ and
$\begin{pmatrix}7&-1&-3\\-1&2&1\\-3&1&2\end{pmatrix}$. The determinant of the first is 49.
The dual consists of the vectors v/7 with v integral and Gv≡0 modulo seven. Two such vectors
define the same class precisely when their numerators agree modulo seven. The Galois action
on this plane of order 49 sends (a,b,c) to (a−2b+3c,−c,b−c). Only zero is fixed; the other
48 classes split into sixteen orbits of size three.

Source: Barry Mazur, *Algebraic Numbers*,
[pp. 14–17](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Algebraic-Numbers.pdf#page=14).
The heptagon construction and trace pairing motivate the explicit quotient calculation. -/
public theorem sixteen_nontrivial_galois_orbits_in_the_heptagon_trace_dual_quotient :
    Irreducible (cubic ℚ) ∧ (∀ z : ℂ,IsPrimitiveRoot z 7 → let x:=z+z⁻¹; x^3+x^2-2*x-1=0 ∧
      second x=z^2+(z^2)⁻¹ ∧ (-x-1/3)^3-7*(-x-1/3)/3+7/27=0 ∧ second (second x)=third x ∧
        second (third x)=x ∧ (∀ i j : Fin 3,x^(i.val+j.val)+(second x)^(i.val+j.val)+(third
          x)^(i.val+j.val)=G ℂ i j) ∧ ∀ v : Fin 3→ℂ,v 0+v 1*second x+v 2*(second x)^2=act v
          0+act v 1*x+act v 2*x^2) ∧
    (G ℤ).det=49 ∧ (∀ x,dual x ↔ ∃ v : ZV,red v∈kernel ∧ x=frac v) ∧ (∀ u v,lattice
      (frac u-frac v) ↔ red u=red v) ∧
    kernel.card=49 ∧ (∀ v∈kernel,act v∈kernel ∧ act (act (act v))=v ∧ (act v=v ↔ v=0)) ∧
      ((kernel.erase 0).image orbit).card=16 ∧ ∀ v∈kernel.erase 0,(orbit v).card=3 := by
  refine ⟨irr,?_,by decide +kernel,dualSpec,same,exercise⟩
  intro z h; let x:=z+z⁻¹; have r := rel z h; have first : second x=z^2+(z^2)⁻¹ := by
    unfold second x; field_simp [h.ne_zero]; ring
  have dep : (-x-1/3)^3-7*(-x-1/3)/3+7/27=0 := by linear_combination -r
  exact ⟨r,first,dep,(cycle x r).1,(cycle x r).2,gram x r,induced x r⟩
end MetaMathlibExt
