/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace OnoPeriods
open Polynomial Finset
/-- The index type of the three primes $23,47,71$. -/
public abbrev I := Fin 3
/-- The three primes: `p 0 = 23`, `p 1 = 47`, `p 2 = 71`. -/
public def p : I → ℕ := ![23,47,71]
/-- Each `p i` is prime. -/
public instance primeFact (i : I) : Fact (p i).Prime := ⟨(by decide +kernel : ∀ i:I,(p i).Prime) i⟩
/-- The residues modulo `p i`, the field $\mathbb F_{p_i}$. -/
public abbrev R (i : I) := ZMod (p i)
/-- Half of $p_i-1$, the number of nonzero squares modulo $p_i$. -/
public def half (i : I) := (p i-1)/2
/-- The nonzero squares modulo `p i`. -/
public def residues (i : I) := (Finset.univ.erase (0 : R i)).image (fun a:R i => a^2)
/-- `set i false` is the set of nonzero squares modulo `p i`, and `set i true` the set of
nonsquares (the nonzero residues that are not squares). -/
public def set (i : I) (bar : Bool) :=
  if bar then (Finset.univ.erase 0) \ residues i else residues i
/-- `ch i z a` is $z^a$, with the residue $a$ represented by its value in $[0,p_i)$. -/
public def ch (i : I) (z : ℂ) (a : R i) := z^a.val
private lemma addC (i : I) (z : ℂ) (h : IsPrimitiveRoot z (p i)) (a b : R i) : ch i z
    (a+b)=ch i z a*ch i z b := by
  unfold ch; rw [ZMod.val_add,←pow_add]
  have e:=congrArg (fun n:ℕ => z^n) (Nat.mod_add_div (a.val+b.val) (p i))
  simpa only [pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one] using e
private lemma zeroC (i : I) (z : ℂ) : ch i z 0=1 := by simp [ch]
private lemma nzC (i : I) (z : ℂ) (h : IsPrimitiveRoot z (p i)) (r : R i) : ch i z r≠0 :=
  pow_ne_zero _ (h.ne_zero (Fact.out : (p i).Prime).ne_zero)
private lemma inject (i : I) (z : ℂ) (h : IsPrimitiveRoot z (p i)) : Function.Injective (ch i z) :=
  fun _ _ e => ZMod.val_injective _ (h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e)
private lemma powers (i : I) (z : ℂ) (h : IsPrimitiveRoot z (p i)) (r : R i) (j : ℕ) : ch i z
    ((j:R i)*r)=ch i z r^j := by
  induction j with
  | zero => simp [zeroC]
  | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,addC _ _ h,ih,pow_succ]
private lemma allSum (i : I) (z : ℂ) (h : IsPrimitiveRoot z (p i)) : ∑ t:R i,ch i z t=0 := by
  have e:=h.geom_sum_eq_zero (Fact.out : (p i).Prime).one_lt
  rw [←Fin.sum_univ_eq_sum_range] at e
  fin_cases i <;> exact e
private def ind (i : I) (t : R i) : ℤ := if t∈residues i then 1 else 0
private noncomputable def ev (i : I) (z : ℂ) (v : R i → ℤ) := ∑ t:R i,(v t:ℂ)*ch i z t
/-- The quadratic period $\theta=\sum_{r}z^r$, the sum over the nonzero squares $r$ modulo
`p i`. -/
public noncomputable def theta (i : I) (z : ℂ) := ∑ t∈residues i,ch i z t
private lemma lin (i : I) (z : ℂ) (x y : ℤ) : ev i z (fun t => (if t=0 then x else 0)+y*ind i
    t)=(x:ℂ)+y*theta i z := by
  simp only [ev,Int.cast_add,Int.cast_mul,Int.cast_ite,Int.cast_zero,add_mul,
    Finset.sum_add_distrib,ind]
  simp [ite_mul,mul_ite,theta,Finset.mul_sum,zeroC]
private lemma shift (i : I) (z : ℂ) (h : IsPrimitiveRoot z (p i)) (v : R i → ℤ) (a : R i) :
    ev i z (fun t => v (t-a))=ev i z v*ch i z a := by
  unfold ev; rw [Finset.sum_mul]; symm
  apply Fintype.sum_equiv (Equiv.addRight a); intro t; simp [addC i z h,mul_assoc]
private lemma unif (i : I) (z : ℂ) (h : IsPrimitiveRoot z (p i)) (v : R i → ℤ) (hv : ∀ t,
    v t = v 0) : ev i z v=0 := by
  unfold ev; simp_rw [hv]; rw [←Finset.mul_sum,allSum _ _ h,mul_zero]
/-- The constant $(p_i+1)/4$ of the quadratic equation satisfied by `theta`. -/
public def c (i : I) := (p i+1)/4
private lemma thetaEq (i : I) (z : ℂ)
    (h : IsPrimitiveRoot z (p i)) : theta i z^2+theta i z+c i=0 := by
  let v (t:R i) : ℤ := (∑ a∈residues i,ind i (t-a)) + ((if t=0 then (c i:ℤ) else 0)+1*ind i t)
  have con : ∀ t,v t=v 0 := (by decide +kernel : ∀ (i:I) (t:R i), (∑ a∈residues i,ind i
    (t-a)) + ((if t=0 then (c i:ℤ) else 0)+1*ind i t)=(∑ a∈residues i,ind i (0-a)) + ((if
      (0:R i)=0 then (c i:ℤ) else 0)+1*ind i 0)) i
  have e:=unif i z h v con
  have lin0 : ev i z (ind i)=theta i z := by simpa using lin i z 0 1
  have sum (v w:R i → ℤ) : ev i z (fun t => v t+w t)=ev i z v+ev i z w := by
    simp [ev,add_mul,Finset.sum_add_distrib]
  have g:ev i z (fun t => ∑ a∈residues i,ind i (t-a))=∑ a∈residues i,ev i z (fun t => ind i
    (t-a)) := by
    simp only [ev,Int.cast_sum,Finset.sum_mul]; rw [Finset.sum_comm]
  unfold v at e; rw [sum,g,lin] at e; simp_rw [shift i z h,lin0] at e
  rw [←Finset.mul_sum] at e; change _ at e; simp only [Int.cast_natCast,Int.cast_one,one_mul] at e
  change theta i z*theta i z+((c i:ℂ)+theta i z)=0 at e; linear_combination e
private def row23 : Array (ℤ×ℤ) := #[(1,0),(1,1),(-2,1),(-4,0),(-4,-1),(-3,-2),(1,-2),(3,-1),
    (4,0),(3,1),(0,1),(-1,0)]
private def row47 : Array (ℤ×ℤ) := #[(1,0),(1,1),(-5,1),(-9,-1),(-6,-3),(1,-4),(13,-3),(19,1),
    (12,4),(1,4),(-7,2),(-6,-1),
    (5,-1),(9,2),(3,4),(-8,4),(-18,1),(-16,-3),(-5,-4),(3,-3),(8,-1),(6,1),(0,1),(-1,0)]
private def row71 : Array (ℤ×ℤ) := #[(1,0),(1,1),(-8,1),(-14,-2),(-5,-5),(13,-5),(28,-2),(33,
    2),(33,6),(22,11),(-8,13),
    (-40,9),(-52,2),(-47,-3),(-38,-6),(-26,-8),(-12,-8),(-5,-7),(-2,-7),(4,-8),(18,-8),
    (32,-6),(44,-3),(54,2),(49,9),(21,13),(-11,11),(-27,6),(-31,2),(-30,-2),(-18,-5),
    (0,-5),(12,-2),(9,1),(0,1),(-1,0)]
/-- The table of coordinate pairs $(x_j,y_j)$ of the coefficients on $1,\theta$, for
$j\le$ `half i` (zero beyond the table). -/
public def coeffs (i : I) (j : ℕ) := ((![row23,row47,row71]:I → Array (ℤ×ℤ)) i).getD j (0,0)
private def xy (i : I) (bar : Bool) (j : ℕ) := let (x,y):=coeffs i j
  if bar then (x-y,-y) else (x,y)
/-- The candidate polynomial $\sum_{j\le h}(x_j+y_j\theta)X^j$, with $h$ = `half i` and
$(x_j,y_j)$ from `coeffs`; for `bar = true` the pair is replaced by its conjugate
$(x_j-y_j,-y_j)$, the image under $\theta\mapsto-1-\theta$. -/
public noncomputable def candidate (i : I) (z : ℂ) (bar : Bool) : ℂ[X] := ∑ j∈range (half i+1),
  C (((xy i bar j).1:ℂ)+(xy i bar j).2*theta i z)*X^j
/-- The product $\prod_r(1-z^{-r}X)$ over `set i bar`: the nonzero squares for
`bar = false` and the nonsquares for `bar = true`. -/
public noncomputable def factor
    (i : I) (z : ℂ) (bar : Bool) : ℂ[X] := ∏ r∈set i bar,(1-C (ch i z (-r))*X)
private def vbase (i : I) (b : Bool) (j : ℕ) (t : R i) := (if t=0 then (xy i b j).1 else 0)+(xy i b
    j).2*ind i t
private def mass (i : I) (b : Bool) (r t : R i) := ∑ j∈range (half i+1),vbase i b j (t-(j:R i)*r)
private def rep (i : I) (b : Bool) : R i := if b then -1 else 1
private def tag (i : I) (t : R i) : Bool := ((![#[false,true,true,true,true,false,true,false,true,
    true,false,false,true,true,false,
    false,true,false,true,false,false,false,false],#[false,true,true,true,true,false,true,
      true,true,true,false,false,true,false,true,false,
    true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,
    false,true,false,true,false,true,true,false,false,false,false,true,false,false,false,
    false],#[false,true,true,true,true,true,true,false,true,true,true,false,true,false,false,true,
    true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,
    false,true,false,false,false,true,true,true,false,true,false,false,true,false,true,
    false,false,true,true,true,false,false,false,true,false,false,true,true,false,true,
    false,false,false,true,false,false,false,false,false,false]]:I → Array Bool) i).getD t.val false
private lemma isRes (i : I) (t : R i) : t∈residues i ↔ tag i t=true :=
  (by decide +kernel : ∀ (i:I) (t:R i),t∈residues i ↔ tag i t=true) i t
set_option maxHeartbeats 1500000 in
-- Check residue actions and centered coefficient sums for each of the three primes.
private lemma sameMass (i : I) (b : Bool) (r : R i) (hr : r ∈ set i b) (t : R i) :
    mass i b r t = mass i b r 0 := by
  let u:=r*rep i b
  have law : u≠0 ∧ u*rep i b=r ∧ ∀ a:R i,tag i (u*a)=tag i a :=
    (by decide +kernel : ∀ (i:I) (b:Bool) (r:R i),r∈set i b → let u:=r*rep i b
      u≠0 ∧ u*rep i b=r ∧ ∀ a:R i,tag i (u*a)=tag i a) i b r hr
  have scale (v:R i) : mass i b r (u*v)=mass i b (rep i b) v := by
    unfold mass; apply sum_congr rfl; intro j _
    have e:u*v-(j:R i)*r=u*(v-(j:R i)*rep i b) := by rw [←law.2.1]; ring
    rw [e]; unfold vbase ind; simp only [mul_eq_zero,law.1,false_or,isRes,law.2.2]
  have base : ∀ a:R i,mass i b (rep i b) a=mass i b (rep i b) 0 :=
    (by decide +kernel : ∀ (i:I) (b:Bool) (a:R i),mass i b (rep i b) a=mass i b (rep i b) 0) i b
  have v:=scale (t/u); rw [mul_div_cancel₀ t law.1] at v
  exact v.trans ((base _).trans (by simpa using (scale 0).symm))
private lemma root (i : I) (z : ℂ)
    (h : IsPrimitiveRoot z (p i)) (b : Bool) (r : R i) (hr : r ∈ set i b) :
    (candidate i z b).eval (ch i z r)=0 := by
  have con:=sameMass i b r hr
  have e:=unif i z h (mass i b r) con; unfold candidate; rw [eval_finsetSum]; rw [←e]
  unfold mass ev
  simp only [Int.cast_sum,Finset.sum_mul]; rw [Finset.sum_comm]; apply sum_congr rfl; intro j hj
  change _=ev i z (fun t => vbase i b j (t-(j:R i)*r)); rw [shift _ _ h,powers _ _ h]
  simp only [eval_mul,eval_C,eval_pow,eval_X]; unfold vbase; rw [lin]
private lemma factorRoot (i : I) (z : ℂ) (h : IsPrimitiveRoot z (p i)) (b : Bool) (r : R i)
    (hr : r ∈ set i b) : (factor i z b).eval (ch i z r) = 0 := by
  unfold factor; rw [eval_prod]; apply prod_eq_zero hr
  simp only [eval_sub,eval_one,eval_mul,eval_C,eval_X,←addC _ _ h,neg_add_cancel,zeroC,sub_self]
private lemma baseZero (i : I) (z : ℂ) (b : Bool) : (candidate i z b).eval 0=1 := by
  unfold candidate; rw [eval_finsetSum,sum_eq_single 0]
  · have e:xy i b 0=(1,0) := (by decide +kernel : ∀ (i:I) (b:Bool),xy i b 0=(1,0)) i b
    simp [e]
  · intro j _ hj; simp [zero_pow hj]
  · simp
private lemma split (i : I) (z : ℂ)
    (h : IsPrimitiveRoot z (p i)) (b : Bool) : factor i z b=candidate
    i z b := by
  classical
  let T:=(set i b).image (ch i z)
  have no:(0:ℂ)∉T := by rintro hz; obtain ⟨a,_,e⟩:=mem_image.mp hz; exact nzC _ _ h a e
  have card:(set i b).card=half i := (by decide +kernel : ∀ (i:I) (b:Bool),
    (set i b).card=half i) i b
  have num:(insert 0 T).card=half i+1 := by
    rw [card_insert_of_notMem no,show T.card=(set i b).card from card_image_of_injective _
      (inject _ _ h),card]
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 0 T)
  · intro x hx; rcases mem_insert.mp hx with rfl|hx
    · simp [factor,eval_prod,baseZero]
    · obtain ⟨a,ha,rfl⟩:=mem_image.mp hx; rw [factorRoot _ _ h _ _ ha,root _ _ h _ _ ha]
  · rw [num]; apply Nat.lt_succ_of_le; apply max_le
    · apply (natDegree_prod_le ..).trans
      calc
        _ ≤ ∑ _∈set i b,1 := by
          apply sum_le_sum; intro r _; apply (natDegree_sub_le ..).trans; apply max_le
          · simp
          · calc
              _ ≤ (C (ch i z (-r))).natDegree+X.natDegree := natDegree_mul_le
              _ ≤ 1 := by simp
        _ = _ := by simp [card]
    · apply natDegree_sum_le_of_forall_le; intro j hj
      exact (natDegree_C_mul_X_pow_le _ _).trans (by have:=mem_range.mp hj; omega)
private lemma degreeFactor (i : I) (z : ℂ) (b : Bool) : (candidate i z b).natDegree≤half i := by
  apply natDegree_sum_le_of_forall_le; intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj; omega)
set_option maxHeartbeats 800000 in
-- Interpolate the norm at all nontrivial roots and at zero.
private lemma norm (i : I) (z : ℂ) (h : IsPrimitiveRoot z (p i)) : factor i z false * factor i z
    true=∑ j∈range (p i),X^j := by
  rw [split _ _ h,split _ _ h]; classical
  let E:=(univ : Finset (R i)).image (ch i z); let T:=insert (0:ℂ) (E.erase 1)
  have no: (0:ℂ)∉E := by intro hz; obtain ⟨a,_,e⟩:=mem_image.mp hz; exact nzC _ _ h a e
  have has:(1:ℂ)∈E := mem_image.mpr ⟨0,mem_univ _,zeroC _ _⟩
  have tcard:T.card=p i := by
    have c:E.card=p i := by
      rw [show E.card=(univ : Finset (R i)).card from card_image_of_injective _
        (inject _ _ h),card_univ,ZMod.card]
    dsimp only [T]
    rw [card_insert_of_notMem (fun hz => no (mem_of_mem_erase hz)),card_erase_of_mem has,c]
    have:= (Fact.out : (p i).Prime).pos; omega
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ T
  · intro x hx; rcases mem_insert.mp hx with rfl|hx
    · rw [eval_mul,baseZero,baseZero,eval_finsetSum,sum_eq_single 0]
      · simp
      · intro y _ hy; simp [zero_pow hy]
      · simp [(Fact.out : (p i).Prime).pos]
    · obtain ⟨ne,hx⟩:=mem_erase.mp hx; obtain ⟨a,_,rfl⟩:=mem_image.mp hx
      have ha:a≠0 := fun u => ne (u ▸ zeroC _ _)
      have ha' : a∈set i false ∨ a∈set i true := by
        by_cases e:a∈residues i
        · left; exact e
        · right; exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha,mem_univ _⟩,e⟩
      have van : (candidate i z false*candidate i z true).eval (ch i z a)=0 := by
        rw [eval_mul]; rcases ha' with h1|h2
        · rw [root _ _ h _ _ h1,zero_mul]
        · rw [root _ _ h _ _ h2,mul_zero]
      rw [van,eval_finsetSum]; simp only [eval_pow,eval_X]; symm
      have pow : (ch i z a)^(p i)=1 := by
        unfold ch; rw [←pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
      have v:=geom_sum_mul (ch i z a) (p i); rw [pow,sub_self] at v
      exact (mul_eq_zero.mp v).resolve_right (sub_ne_zero.mpr ne)
  · rw [tcard]; apply max_lt
    · apply lt_of_le_of_lt natDegree_mul_le; have := degreeFactor i z false
      have := degreeFactor i z true
      have bound:half i+half i<p i := (by decide +kernel : ∀ i:I, half i+half i<p i) i; omega
    · have L : p i-1<p i := by have := (Fact.out : (p i).Prime).pos; omega
      apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) L
      intro j hj; simp only [natDegree_X_pow]; have:=mem_range.mp hj; omega
/-- The maximal absolute coordinates `4`, `19`, `54` of the three tables. -/
public def height : I → ℕ := ![4,19,54]
end OnoPeriods
open OnoPeriods Polynomial

/-- **Quadratic period factors at twenty-three, forty-seven and seventy-one.**
For $p=23,47,71$, let $z$ be a primitive $p$th root of unity, $R$ the nonzero square
residues, and $\theta=\sum_{r\in R}z^r$. The numerator of the quadratic character
factor is $A_p=\prod_{r\in R}(1-z^{-r}X)$. Its coefficients are determined on $1,\theta$;
the maximum absolute coordinates are respectively $4,19,54$. The nonsquare factor
has the conjugate coordinates, replacing $\theta$ by $-1-\theta$, where
$\theta^2+\theta+(p+1)/4=0$. Their product is $1+X+\cdots+X^{p-1}$.

Source: Ken Ono, *The Last Words of a Genius*, Notices of the AMS 57(11), December 2010,
[Borcherds Products, eq. (2.18), p. 1417](https://uva.theopenscholar.com/files/ken-ono/files/127_7.pdf#page=8). -/
public theorem quadratic_period_factors_at_twenty_three_forty_seven_and_seventy_one :
    ∀ (i:I) (z:ℂ),IsPrimitiveRoot z (p i) → theta i z^2+theta i z+c i=0 ∧
    (∀ b:Bool,factor i z b=candidate i z b) ∧ factor i z false*factor i z true=∑
      j∈Finset.range (p i),X^j ∧
    (∀ j:Fin (half i+1), max (coeffs i j.val).1.natAbs (coeffs i j.val).2.natAbs≤height i) ∧
    (∃ j:Fin (half i+1), max (coeffs i j.val).1.natAbs (coeffs i j.val).2.natAbs=height i) := by
  intro i z h; refine ⟨thetaEq _ _ h,split _ _ h,norm _ _ h,?_,?_⟩
  · exact (by decide +kernel : ∀ (i:I) (j:Fin (half i+1)), max (coeffs i j.val).1.natAbs
    (coeffs i j.val).2.natAbs≤height i) i
  · exact (by decide +kernel : ∀ i:I,∃ j:Fin (half i+1), max (coeffs i j.val).1.natAbs
    (coeffs i j.val).2.natAbs=height i) i
end MetaMathlibExt
