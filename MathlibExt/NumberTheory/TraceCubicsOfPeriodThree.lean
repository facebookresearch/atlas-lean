/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import MathlibExt.Dynamics.Preperiodic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CubicOrbit
open Function Polynomial
/-- The quadratic map with constant term c. -/
@[expose] public def f {K : Type*} [CommRing K] (c x : K) := x^2+c
/-- The map parameter corresponding to a trace s. -/
@[expose] public def par {K : Type*} [CommRing K] (s : K) := -(s^2+s+2)
private def lin {K : Type*} [CommRing K] (s : K) := -(s^2+2*s+3)
/-- The constant coefficient of the trace cubic. -/
@[expose] public def con {K : Type*} [CommRing K] (s : K) := s^3+2*s^2+3*s+1
/-- The monic trace cubic evaluated at x. -/
public def cubic {K : Type*} [CommRing K] (s x : K) := x^3-s*x^2+lin s*x+con s
/-- The trace cubic as a polynomial. -/
public noncomputable def pol {K : Type*} [CommRing K] (s : K) : K[X] := cubic (C s) X
private lemma ev {K : Type*} [CommRing K] (s x : K) : (pol s).eval x=cubic s x := by
  simp [pol,cubic,lin,con,eval_ofNat]
private lemma factor {K : Type*} [CommRing K] (s x : K) :
    (f (par s))^[3] x-x=(f (par s) x-x)*cubic s x*cubic (-1-s) x := by
  change f _ (f _ (f _ x))-x=_; unfold f par cubic lin con; ring
private lemma sums {K : Type*} [Field K] [CharZero K] (s x : K) (hx : cubic s x = 0) :
    let g := f (par s); let u := g x; let v := g u
    g v=x ∧ x+u+v=s ∧ x*u+x*v+u*v=lin s ∧ x*u*v= -con s := by
  dsimp only; let g := f (par s); let u := g x; let v := g u
  have gv : g v=x := sub_eq_zero.mp ((factor s x).trans (by rw [hx]; ring))
  have sum : x+u+v=s := by
    dsimp only [v,u,g,f,par]; unfold cubic lin con at hx; linear_combination (x+s)*hx
  have sqx : x^2=u-par s := by dsimp [u,g,f]; ring
  have squ : u^2=v-par s := by dsimp [v,g,f]; ring
  have sqv : v^2=x-par s := by change v^2+par s=x at gv; linear_combination gv
  have pair : x*u+x*v+u*v=lin s := by
    unfold lin; unfold par at sqx squ sqv
    linear_combination ((x+u+v+s)*sum-sqx-squ-sqv-sum)/2
  have prod : x*u*v= -con s := by
    change x^3-s*x^2+lin s*x+con s=0 at hx; linear_combination hx-x^2*sum+x*pair
  exact ⟨gv,sum,pair,prod⟩
private lemma factors {K : Type*} [Field K] [CharZero K] (s x y : K) (hx : cubic s x = 0) :
    let g := f (par s); cubic s y=(y-x)*(y-g x)*(y-g (g x)) := by
  obtain ⟨_,sum,pair,prod⟩ := sums s x hx; dsimp only; unfold cubic
  linear_combination y^2*sum-y*pair+prod
private lemma exactThree {K : Type*} [Field K] [CharZero K] (s x : K) (hx : cubic s x = 0)
    (non : 4 * s ^ 2 + 6 * s + 9 ≠ 0) : minimalPeriod (f (par s)) x = 3 := by
  let g := f (par s); obtain ⟨v,sum,_,_⟩ := sums s x hx
  have p : IsPeriodicPt g 3 x := v
  have not1 : ¬IsPeriodicPt g 1 x := by
    intro h; have eq : g x=x := h; change x+g x+g (g x)=s at sum; rw [eq,eq] at sum
    apply non; change x^2+par s=x at eq; unfold par at eq
    linear_combination -9*eq/2+(3*x+s-3)*sum/2
  rcases (Nat.dvd_prime Nat.prime_three).mp p.minimalPeriod_dvd with a|a
  · exact (not1 (a ▸ isPeriodicPt_minimalPeriod g x)).elim
  · exact a
private noncomputable def thirdInt (b : Bool) : ℤ[X] := if b then X^3+X^2-9*X-1 else X^3+X^2-41*X+23
/-- The two scaled irreducible cubics Y³+Y²−41Y+23 and Y³+Y²−9Y−1. -/
public noncomputable def third (b : Bool) : ℚ[X] := (thirdInt b).map (Int.castRingHom ℚ)
private local instance p3 : Fact (Nat.Prime 3) := ⟨by decide⟩
private lemma irr (b : Bool) : Irreducible (third b) := by
  have mon : (thirdInt b).Monic := by cases b <;> dsimp [thirdInt] <;> monicity!
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ mon
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (thirdInt b).natDegree=3 := by cases b <;> dsimp [thirdInt] <;> compute_degree!
    rw [mon.natDegree_map,deg]; decide
  · intro x; cases b <;> change ¬Polynomial.eval x _=0 <;>
      simp only [thirdInt,Bool.false_eq_true,ite_true,ite_false,Polynomial.map_add,
        Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_ofNat,
        Polynomial.map_one,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one] <;>
      fin_cases x <;> decide +kernel
private lemma thirdDeg (b : Bool) : (third b).natDegree=3 := by
  rw [third,natDegree_map_eq_of_injective (Int.cast_injective (α:=ℚ))]
  cases b <;> dsimp [thirdInt] <;> compute_degree!
/-- The cyclic cubic field of the other orbit at c=−29/16, or of the collision at c=−7/4. -/
public abbrev L (b : Bool) := AdjoinRoot (third b)
public local instance factIrr (b : Bool) : Fact (Irreducible (third b)) := ⟨irr b⟩
private def den {K : Type*} [Field K] (b : Bool) : K := if b then 2 else 4
private def tr {K : Type*} [Field K] (b : Bool) : K := if b then -1/2 else -1/4
private lemma scaled {K : Type*} [Field K] [CharZero K] (b : Bool) (y : K) :
    (third b).aeval y=(den b:K)^3*cubic (tr b) (y/den b) := by
  cases b <;> simp [third,thirdInt,tr,den,cubic,lin,con,aeval_def,eval₂_ofNat] <;> ring
private lemma galois (b : Bool) : Module.finrank ℚ (L b)=3 ∧ IsGalois ℚ (L b) ∧
    IsCyclic ((L b) ≃ₐ[ℚ] (L b)) := by
  let K := L b
  let cz : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let r := AdjoinRoot.root (third b)
  let d := den (K:=K) b
  let s := tr (K:=K) b
  let inf : Infinite K := Infinite.of_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  let x := r/d; let g := f (par s); have nd : d≠0 := by cases b <;> norm_num [d,den]
  have r0 : (third b).aeval r=0 := by
    change @Polynomial.aeval ℚ (L b) _ _ (AdjoinRoot.instAlgebra _) _ _=0
    exact (AdjoinRoot.aeval_eq (third b)).trans AdjoinRoot.mk_self
  have hx : cubic s x=0 := by
    rw [scaled] at r0; exact (mul_eq_zero.mp r0).resolve_left (pow_ne_zero _ nd)
  have fac : (third b).map (algebraMap ℚ K)=(X-C r)*(X-C (d*g x))*(X-C (d*g (g x))) := by
    apply Polynomial.funext; intro z; rw [eval_map_algebraMap,scaled,factors s x _ hx]
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    change d^3*((z/d-x)*(z/d-g x)*(z/d-g (g x)))=_; dsimp only [x]; field_simp
  have split : IsSplittingField ℚ K (third b) :=
    ⟨fac ▸ ((Splits.X_sub_C r).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _),by
      apply top_unique; exact (AdjoinRoot.adjoinRoot_eq_top (f:=third b)) ▸ Algebra.adjoin_mono (by
      apply Set.singleton_subset_iff.mpr; exact mem_rootSet.mpr ⟨(irr b).ne_zero,r0⟩)⟩
  have gal := IsGalois.of_separable_splitting_field (E:=K) (irr b).separable
  have d3 : Module.finrank ℚ K=3 := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis ((irr b).ne_zero)).basis,
      Fintype.card_fin,AdjoinRoot.powerBasis_dim,thirdDeg]
  exact ⟨d3,gal,isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank ℚ K).trans d3)⟩

private lemma exactIff {K : Type*} [Field K] [CharZero K] (s x : K)
    (a : 4 * s ^ 2 + 6 * s + 9 ≠ 0) (b : 4 * (-1 - s) ^ 2 + 6 * (-1 - s) + 9 ≠ 0) :
    minimalPeriod (f (par s)) x=3 ↔ cubic s x=0 ∨ cubic (-1-s) x=0 := by
  have param : par (-1-s)=par s := by unfold par; ring
  constructor
  · intro it; have per := isPeriodicPt_minimalPeriod (f (par s)) x; rw [it] at per
    have eq := factor s x; rw [show (f (par s))^[3] x=x from per,sub_self] at eq
    have nf : f (par s) x-x≠0 := fun e => (by decide : (3:ℕ)≠1)
      (it.symm.trans (minimalPeriod_eq_one_iff_isFixedPt.mpr (sub_eq_zero.mp e)))
    rcases mul_eq_zero.mp eq.symm with z|z
    · exact Or.inl ((mul_eq_zero.mp z).resolve_left nf)
    · exact Or.inr z
  · rintro (z|z)
    · exact exactThree s x z a
    · rw [←param]; exact exactThree _ x z b
private lemma countCubic {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (s : K)
    (a : 4 * s ^ 2 + 6 * s + 9 ≠ 0) : Nat.card {x : K // cubic s x = 0} = 3 := by
  classical
  have deg : (pol s).natDegree=3 := by unfold pol cubic lin con; compute_degree!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (pol s)
    (degree_ne_of_natDegree_ne (show (pol s).natDegree≠0 by omega))
  have h : cubic s x=0 := (ev s x) ▸ hx
  let g := f (par s); let S : Finset K := {x,g x,g (g x)}
  have per : minimalPeriod g x=3 := exactThree _ _ h a
  have inj : Function.Injective (fun i : Fin 3 => g^[i.val] x) := by
    intro i j e
    have hi : i.val < minimalPeriod g x := by rw [per]; exact i.isLt
    have hj : j.val < minimalPeriod g x := by rw [per]; exact j.isLt
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp e)
  have d01 : x≠g x := fun e => (by decide : (0:Fin 3)≠1) (inj (a₁:=0) (a₂:=1) e)
  have d02 : x≠g (g x) := fun e => (by decide : (0:Fin 3)≠2) (inj (a₁:=0) (a₂:=2) e)
  have d12 : g x≠g (g x) := fun e => (by decide : (1:Fin 3)≠2) (inj (a₁:=1) (a₂:=2) e)
  have pred (y : K) : cubic s y=0 ↔ y∈S := by
    rw [factors s x y h]; simp [S,g,mul_eq_zero,sub_eq_zero,or_assoc]
  rw [Nat.card_congr (Equiv.subtypeEquivRight pred),Nat.card_eq_fintype_card,Fintype.card_coe]
  simp [S,d01,d02,d12]
private lemma rational (x : ℚ) : minimalPeriod (f (-29/16)) x=3 ↔ x= -1/4 ∨ x= -7/4 ∨ x=5/4 := by
  have e := exactIff (-3/4:ℚ) x (by norm_num) (by norm_num)
  rw [show par (-3/4:ℚ)= -29/16 by norm_num [par],show (-1:ℚ)-(-3/4)= -1/4 by norm_num] at e; rw [e]
  have eq : cubic (-3/4) x=(x+1/4)*(x+7/4)*(x-5/4) := by unfold cubic lin con; ring
  have nr : cubic (-1/4) x≠0 := by
    intro z; have ev := scaled (K:=ℚ) false (4*x)
    change (third false).aeval (4*x)=4^3*cubic (-1/4) (4*x/4) at ev
    rw [show 4*x/4=x by ring,z,mul_zero] at ev
    have zz : (third false).IsRoot (4*x) := by simpa [Polynomial.IsRoot] using ev
    have deg := thirdDeg false
    have noRoots := (irreducible_iff_roots_eq_zero_of_degree_le_three
      (show 2≤(third false).natDegree by omega) (by omega)).mp (irr false)
    exact (Multiset.eq_zero_iff_forall_notMem.mp noRoots _) ((mem_roots (irr false).ne_zero).mpr zz)
  rw [eq]; simp only [nr,or_false,mul_eq_zero,add_eq_zero_iff_eq_neg,sub_eq_zero,or_assoc]; norm_num
private lemma collision {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    Nat.card {x : K // minimalPeriod (f (-7/4)) x=3}=3 := by
  have pred (x : K) : minimalPeriod (f (-7/4)) x=3 ↔ cubic (-1/2) x=0 := by
    have h := exactIff (-1/2) x (by norm_num) (by norm_num)
    rw [show par (-1/2:K)= -7/4 by unfold par; ring,show (-1:K)-(-1/2)= -1/2 by ring,or_self] at h
    exact h
  rw [Nat.card_congr (Equiv.subtypeEquivRight pred)]; exact countCubic _ (by norm_num)
/-- The cubic with trace s, in coefficient form. -/
public def form {K : Type*} [CommRing K] (s : K) : Cubic K := ⟨1,-s,lin s,con s⟩
end CubicOrbit
open CubicOrbit Function Polynomial
attribute [local instance] factIrr

/-- **The two trace cubics and a collision of period-three cycles.**
Write f(x)=x²+c, c=−(s²+s+2), s′=−1−s. The polynomial
Fₛ(X)=X³−sX²−(s²+2s+3)X+s³+2s²+3s+1 satisfies
f³(X)−X=(f(X)−X)Fₛ(X)Fₛ′(X). Thus the third dynatomic polynomial is FₛFₛ′.
The discriminant of Fₛ is (4s²+6s+9)². For a root x in characteristic zero,
its orbit has trace x+f(x)+f²(x)=s and multiplier 8x f(x) f²(x)=−8(s³+2s²+3s+1).
If the discriminant is nonzero, these three points are distinct and are all the roots of Fₛ.
For c=−29/16 the rational cycle is −1/4→−7/4→5/4→−1/4. With Y=4X the two monic cubics are
(Y+1)(Y+7)(Y−5) and Y³+Y²−41Y+23. The second is irreducible and splits in a cyclic cubic
field. The two multipliers are 35/8 and −23/8. For c=−7/4 both traces equal −1/2;
with Y=2X the factor Y³+Y²−9Y−1 occurs twice. It too is irreducible, but now there are only
three distinct geometric points of exact period three, all on one cycle with multiplier one.

Source: J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School 2010,
[§5.3, Theorem 19(a) and Exercise M, p. 16](https://swc-math.github.io/aws/2010/2010SilvermanNotes.pdf#page=16).
The trace factorization and the two specializations are calculations for the period-three case. -/
public theorem the_two_trace_cubics_and_a_collision_of_period_three_cycles :
    (∀ (K : Type) [Field K] [CharZero K] (s x : K),
      (f (par s))^[3] x-x=(f (par s) x-x)*cubic s x*cubic (-1-s) x ∧
      (form s).discr=(4*s^2+6*s+9)^2 ∧ (cubic s x=0 →
        let g := f (par s); x+g x+g (g x)=s ∧ 8*x*g x*g (g x)= -8*(s^3+2*s^2+3*s+1) ∧
          (∀ y,cubic s y=(y-x)*(y-g x)*(y-g (g x))) ∧
          (4*s^2+6*s+9≠0 → minimalPeriod g x=3))) ∧
    (∀ b,Irreducible (third b) ∧ Module.finrank ℚ (L b)=3 ∧ IsGalois ℚ (L b) ∧
      IsCyclic ((L b) ≃ₐ[ℚ] (L b))) ∧
    (∀ x : ℚ,minimalPeriod (f (-29/16)) x=3 ↔ x= -1/4 ∨ x= -7/4 ∨ x=5/4) ∧
    (f (-29/16:ℚ) (-1/4)= -7/4 ∧ f (-29/16:ℚ) (-7/4)=5/4 ∧ f (-29/16:ℚ) (5/4)= -1/4) ∧
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      Nat.card {x : K // minimalPeriod (f (-7/4)) x=3}=3) ∧
    (∀ x : ℚ,64*cubic (-3/4) (x/4)=(x+1)*(x+7)*(x-5) ∧
      64*cubic (-1/4) (x/4)=x^3+x^2-41*x+23 ∧ 8*cubic (-1/2) (x/2)=x^3+x^2-9*x-1) ∧
    (-8*con (-3/4:ℚ)=35/8 ∧ -8*con (-1/4:ℚ)= -23/8 ∧ -8*con (-1/2:ℚ)=1) := by
  refine ⟨?_,fun b => ⟨irr b,galois b⟩,rational,by decide +kernel,
    fun K _ _ _ => collision,?_,by decide +kernel⟩
  · intro K _ _ s x; refine ⟨factor s x,?_,?_⟩
    · unfold form Cubic.discr lin con; ring
    · intro h; obtain ⟨_,sum,_,prod⟩ := sums s x h
      exact ⟨sum,by unfold con at prod; linear_combination 8*prod,
        fun y => factors s x y h,exactThree s x h⟩
  · intro x; unfold cubic lin con; exact ⟨by ring,by ring,by ring⟩
end MetaMathlibExt
