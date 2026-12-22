/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GreenbergCubic
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
noncomputable section
public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨1,0,0,(-3),1⟩
public abbrev E (R : Type*) [CommRing R] := (W R).toAffine
private def pt {R : Type*} [Field R] [(E R).IsElliptic] (x y : R)
    (h : y ^ 2 + x * y = x ^ 3 + (-3) * x + 1) : (E R).Point := Point.some x y
      (equation_iff_nonsingular.mp
      ((equation_iff ..).mpr (by
  change y^2+1*x*y+0*y=x^3+0*x^2+(-3)*x+1; linear_combination h)))
public def count (p : ℕ) [NeZero p] := 1 + (Finset.univ.filter fun v:ZMod p×ZMod p =>
    v.2^2+v.1*v.2=v.1^3+(-3)*v.1+1).card
public def f (R : Type*) [CommRing R] : R[X] := X^3-3*X+1
private lemma smallIrr : Irreducible (f ℚ) := by
  have mo : (f ℤ).Monic := by unfold f; monicity!
  have mod : Irreducible (f (ZMod 2)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have deg : (f (ZMod 2)).natDegree=3 := by unfold f; compute_degree!
      rw [deg]; decide
    · intro x; change Polynomial.eval x _≠0
      simp only [f,eval_add,eval_sub,eval_mul,eval_ofNat,eval_pow,eval_X,eval_one]
      revert x; decide +kernel
  have iz : Irreducible (f ℤ) := by
    apply mo.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    simpa [f,map_ofNat] using mod
  simpa [f,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    mo.isPrimitive).mp iz
public local instance polyIrr : Fact (Irreducible (f ℚ)) := ⟨smallIrr⟩
public abbrev K := AdjoinRoot (f ℚ)
public def t : K := AdjoinRoot.root _
public def g {R : Type*} [CommRing R] (x : R) := x^2-2
private lemma rel : t^3-3*t+1=0 := by
  have e:=AdjoinRoot.mk_self (f:=f ℚ); change (AdjoinRoot.mk (f ℚ)) (X^3-3*X+1)=0 at e
  simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_one,AdjoinRoot.mk_X,t] using e
private lemma next {R : Type*} [CommRing R] (z : R)
    (h : z ^ 3 - 3 * z + 1 = 0) : (g z) ^ 3 - 3 * g z + 1 = 0 := by
  unfold g; linear_combination (z^3-3*z-1)*h
private lemma second : g (g t)=2-t-t^2 := by unfold g; linear_combination t*rel
private lemma third : g (g (g t))=t := by rw [second]; unfold g; linear_combination (t+2)*rel
public def sigma : K →ₐ[ℚ] K := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ K) (g t)
    (by simpa [f] using next t rel)
private lemma sig : sigma t=g t := AdjoinRoot.liftAlgHom_root ..
private lemma distinct : t≠g t := by
  intro e; have h : t^2-t-2=0 := by unfold g at e; linear_combination -e
  have zz : (t-2)*(t+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp zz with u|u
  · have eq:=sub_eq_zero.mp u; have k:=rel; rw [eq] at k; norm_num at k
  · have eq : t= -1 := by linear_combination u
    have k:=rel; rw [eq] at k; norm_num at k
private local instance smoothK : (E K).IsElliptic := by
  apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr
  norm_num [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
private local instance eqK : DecidableEq K := Classical.decEq K
private def point (z : K) (h : z ^ 3 - 3 * z + 1 = 0) := pt z (-z) (by linear_combination - h)
public def p0 := point t rel
public def p1 := point (g t) (next _ rel)
public def p2 := point (g (g t)) (next _ (next _ rel))
private lemma trace : p0+p1+p2=0 := by
  rw [add_eq_zero_iff_eq_neg]; change Point.some _ _ _+Point.some _ _ _= -Point.some _ _ _
  rw [Point.add_some (fun h => distinct h.1),Point.neg_some,Point.some.injEq,slope_of_X_ne distinct]
  have m : (-t-(-(g t)))/(t-g t)= -1 := by apply (div_eq_iff (sub_ne_zero.mpr distinct)).mpr; ring
  rw [m,second]; constructor <;> dsimp [addX,addY,negAddY,negY,g]
  all_goals rw [show (E K).a₁=1 from rfl,show (E K).a₂=0 from rfl]
  all_goals try rw [show (E K).a₃=0 from rfl]
  all_goals ring
public local instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩
private local instance smooth19 : (E (ZMod 19)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def roots19 : Fin 3→ZMod 19 := ![3,7,9]
private lemma valid19 : ∀ i, let z:=roots19 i; (-z)^2+z*(-z)=z^3+(-3)*z+1 := by decide +kernel
public def point19 (i : Fin 3) := pt (roots19 i) (-(roots19 i)) (valid19 i)
public def logs19 : Fin 3→ℕ := ![1,9,2]
private lemma logeq19 : ∀ i,point19 i=logs19 i • point19 0 := by decide +kernel
private lemma orders19 (i : Fin 3) : addOrderOf (point19 i)=(![12,4,6]:Fin 3→ℕ) i := by
  apply (addOrderOf_eq_iff ((by decide +kernel : ∀ j : Fin 3,0<(![12,4,6]:Fin 3→ℕ) j) i)).mpr
  refine ⟨(by decide +kernel : ∀ j : Fin 3,(![12,4,6]:Fin 3→ℕ) j • point19 j=0) i,?_⟩
  intro m hm mp
  have small : m<12 := lt_of_lt_of_le hm ((by decide +kernel : ∀ j : Fin 3,(![12,4,
    6]:Fin 3→ℕ) j≤12) i)
  exact (by decide +kernel : ∀ (j : Fin 3) (q : Fin 12), q.val<(![12,4,6]:Fin 3→ℕ) j →
    0<q.val → q.val • point19 j≠0) i ⟨m,small⟩ hm mp
public def vanish19 (a b : ℕ) := ∀ i : Fin 3,a • point19 i+b • point19 (i+1)=0
private abbrev cond19 (a b : ℕ) := ∀ i : Fin 3,12 ∣ logs19 i*a+logs19 (i+1)*b
private lemma translate19 (a b : ℕ) : vanish19 a b ↔ cond19 a b := by
  unfold vanish19 cond19; apply forall_congr'; intro i
  rw [logeq19 i,logeq19 (i+1),←mul_nsmul,←mul_nsmul,←add_nsmul,
    ←addOrderOf_dvd_iff_nsmul_eq_zero,orders19]; rfl
public local instance prime37 : Fact (Nat.Prime 37) := ⟨by decide⟩
private local instance smooth37 : (E (ZMod 37)).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
public def roots37 : Fin 3→ZMod 37 := ![5,23,9]
private lemma valid37 : ∀ i, let z:=roots37 i; (-z)^2+z*(-z)=z^3+(-3)*z+1 := by decide +kernel
public def point37 (i : Fin 3) := pt (roots37 i) (-(roots37 i)) (valid37 i)
public def logs37 : Fin 3→ℕ := ![1,18,2]
private lemma logeq37 : ∀ i,point37 i=logs37 i • point37 0 := by decide +kernel
private lemma orders37 (i : Fin 3) : addOrderOf (point37 i)=(![21,7,21]:Fin 3→ℕ) i := by
  apply (addOrderOf_eq_iff ((by decide +kernel : ∀ j : Fin 3,0<(![21,7,21]:Fin 3→ℕ) j) i)).mpr
  refine ⟨(by decide +kernel : ∀ j : Fin 3,(![21,7,21]:Fin 3→ℕ) j • point37 j=0) i,?_⟩
  intro m hm mp
  have small : m<21 := lt_of_lt_of_le hm ((by decide +kernel : ∀ j : Fin 3,(![21,7,
    21]:Fin 3→ℕ) j≤21) i)
  exact (by decide +kernel : ∀ (j : Fin 3) (q : Fin 21), q.val<(![21,7,21]:Fin 3→ℕ) j →
    0<q.val → q.val • point37 j≠0) i ⟨m,small⟩ hm mp
public def vanish37 (a b : ℕ) := ∀ i : Fin 3,a • point37 i+b • point37 (i+1)=0
private abbrev cond37 (a b : ℕ) := ∀ i : Fin 3,21 ∣ logs37 i*a+logs37 (i+1)*b
private lemma translate37 (a b : ℕ) : vanish37 a b ↔ cond37 a b := by
  unfold vanish37 cond37; apply forall_congr'; intro i
  rw [logeq37 i,logeq37 (i+1),←mul_nsmul,←mul_nsmul,←add_nsmul,
    ←addOrderOf_dvd_iff_nsmul_eq_zero,orders37]; rfl
public def seven : Finset (ZMod 84×ZMod 84) := Finset.univ.image (fun k:Fin 7 => (12*k.val,
    60*k.val))
public def key (v : ZMod 84 × ZMod 84) : ZMod 12×ZMod 84 := (v.1.val, v.2 - 5 * v.1)
end
end GreenbergCubic
open GreenbergCubic
attribute [local instance] GreenbergCubic.polyIrr GreenbergCubic.eqK GreenbergCubic.prime19
  GreenbergCubic.prime37

/-- **Three conjugate points and their reduction relations at conductor thirty-four.**
On y²+xy=x³−3x+1 let t³−3t+1=0, σ(t)=t²−2 and P=(t,−t). Its three distinct conjugates
on y=−x have sum zero. At 19 the cyclically ordered roots 3,7,9 give point orders 12,4,6
and multiples 1,9,2 of the first point. At 37 the roots 5,23,9 give orders 21,7,21 and
multiples 1,18,2. The two reduced curves have 24 and 42 points.

For aP+bσP, vanishing at all three roots at 19 requires a=b=0 modulo 12. At 37 the
coefficient pairs modulo 21 form the subgroup generated by (3,15). For simultaneous
vanishing the pairs modulo 84 are the seven multiples of (12,60), equivalently
a=0 modulo 12 and b=5a modulo 84. The joint image has factors 12 and 84 and order 1008.

Source: Ralph Greenberg, *Introduction to Iwasawa Theory for Elliptic Curves*,
[Chapter 1, example (1), pp. 9–10](https://sites.math.washington.edu/~greenber/Park.ps#page=13). -/
public theorem three_conjugate_points_and_their_reduction_relations_at_conductor_thirty_four :
    Irreducible (f ℚ) ∧ sigma t=g t ∧ sigma (sigma (sigma t))=t ∧ t≠g t ∧ p0+p1+p2=0 ∧
    count 19=24 ∧ count 37=42 ∧
    (∀ i,g (roots19 i)=roots19 (i+1) ∧ point19 i=logs19 i • point19 0) ∧
    (∀ i,addOrderOf (point19 i)=(![12,4,6]:Fin 3→ℕ) i) ∧
    (∀ i,g (roots37 i)=roots37 (i+1) ∧ point37 i=logs37 i • point37 0) ∧
    (∀ i,addOrderOf (point37 i)=(![21,7,21]:Fin 3→ℕ) i) ∧
    (∀ a b : ZMod 12,vanish19 a.val b.val ↔ a=0 ∧ b=0) ∧
    (∀ a b : ZMod 21,vanish37 a.val b.val ↔ ∃ k:Fin 7,a=3*k.val ∧ b=15*k.val) ∧
    (∀ v : ZMod 84×ZMod 84,vanish19 v.1.val v.2.val ∧ vanish37 v.1.val v.2.val ↔ v∈seven) ∧
    (∀ v,v∈seven ↔ key v=0) ∧ seven.card=7 ∧ Function.Surjective key ∧ Fintype.card
      (ZMod 12×ZMod 84)=1008 := by
  refine ⟨smallIrr,sig,?_,distinct,trace,by decide +kernel,by decide +kernel,
    by decide +kernel,orders19,by decide +kernel,orders37,?_,?_,?_,?_,by decide +kernel,?_,
      by decide +kernel⟩
  · simp only [sig,g,map_sub,map_pow,map_ofNat]; exact third
  · simp only [translate19]; decide +kernel
  · simp only [translate37]; decide +kernel
  · rintro ⟨a,b⟩; simp only [translate19,translate37]; revert b a; decide +kernel
  · rintro ⟨a,b⟩; revert b a; decide +kernel
  · rintro ⟨a,b⟩; refine ⟨(a.val,b+5*a.val),?_⟩; apply Prod.ext
    · exact (by decide +kernel : ∀ a : ZMod 12,(key ((a.val:ZMod 84),0)).1=a) a
    · change b+5*(a.val:ZMod 84)-5*a.val=b; abel
end MetaMathlibExt
