/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Elkies113
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
noncomputable section
public abbrev k := ZMod 113
public local instance prime113 : Fact (Nat.Prime 113) := ⟨by decide⟩
public def f : k[X] := X^3+99*X^2+17*X+77
public def g : k[X] := X^3+81*X^2+28*X+74
private lemma irrs : Irreducible f ∧ Irreducible g := by
  constructor <;> apply irreducible_of_degree_le_three_of_not_isRoot
  · have d : f.natDegree=3 := by unfold f; compute_degree!
    rw [d]; decide
  · intro x; simp only [IsRoot.def,f,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]; revert x
    decide +kernel
  · have d : g.natDegree=3 := by unfold g; compute_degree!
    rw [d]; decide
  · intro x; simp only [IsRoot.def,g,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]; revert x
    decide +kernel
public local instance irreducibleF : Fact (Irreducible f) := ⟨irrs.1⟩
public abbrev K := AdjoinRoot f
public def t : K := AdjoinRoot.root f
private lemma rel : t^3+99*t^2+17*t+77=0 := by
  have h := AdjoinRoot.mk_self (f:=f); change (AdjoinRoot.mk f) (X^3+99*X^2+17*X+77)=0 at h
  simpa only [map_add,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X,t] using h
public abbrev V := Fin 3 → k
private def ev (v : V) : K := AdjoinRoot.of f (v 0)+AdjoinRoot.of f (v 1)*t+AdjoinRoot.of f
    (v 2)*t^2
public def con (a : k) : V := ![a,0,0]
private def M (a b : V) : V :=
  let d := a 1*b 2+a 2*b 1; let e := a 2*b 2; let h := d-99*e
  ![a 0*b 0-77*h,a 0*b 1+a 1*b 0-17*h-77*e,a 0*b 2+a 1*b 1+a 2*b 0-99*h-17*e]
private lemma evM (a b : V) : ev (M a b)=ev a*ev b := by
  dsimp [M,ev]; simp only [map_add,map_sub,map_mul,map_ofNat]
  linear_combination -(AdjoinRoot.of f (a 1)*AdjoinRoot.of f (b 2)+AdjoinRoot.of f
    (a 2)*AdjoinRoot.of f (b 1)+(t-99)*AdjoinRoot.of f (a 2)*AdjoinRoot.of f (b 2))*rel
private lemma evA (a b : V) : ev (a+b)=ev a+ev b := by simp [ev]; ring
private lemma evN (a : V) : ev (-a)= -ev a := by simp [ev]; ring
private lemma evS (a b : V) : ev (a-b)=ev a-ev b := by simp [ev]; ring
private lemma evC (x : k) : ev (con x)=AdjoinRoot.of f x := by simp [ev,con]
private def power (u : V) : ℕ → V | 0 => con 1 | n+1 => M (power u n) u
private lemma evPow (x : V) (n : ℕ) : ev (power x n)=(ev x)^n := by
  induction n with
  | zero => simp [power,evC]
  | succ n ih => rw [power,evM,ih,pow_succ]
private lemma valInj : Function.Injective ev := by
  suffices zero : ∀ a : V,ev a=0 → a=0 by
    intro a b h; exact sub_eq_zero.mp (zero _ (by rw [evS,h,sub_self]))
  intro a h; let q : k[X] := C (a 0)+C (a 1)*X+C (a 2)*X^2
  have eq : (AdjoinRoot.mk f) q=ev a := by simp [q,ev,t]
  have dv := AdjoinRoot.mk_eq_zero.mp (eq.trans h)
  have nq : q.natDegree≤2 := by dsimp [q]; compute_degree!
  have nf : f.natDegree=3 := by unfold f; compute_degree!
  have z : q=0 := by by_contra n; have := natDegree_le_of_dvd dv n; omega
  funext i; fin_cases i
  · simpa [q,coeff_add,coeff_C_mul] using congrArg (fun p : k[X] => p.coeff 0) z
  · simpa [q,coeff_add,coeff_C_mul] using congrArg (fun p : k[X] => p.coeff 1) z
  · simpa [q,coeff_add,coeff_C_mul] using congrArg (fun p : k[X] => p.coeff 2) z
public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0,0,0,105,70⟩
public abbrev E := (W K).toAffine
public local instance eqK : DecidableEq K := Classical.decEq _
private local instance good : E.IsElliptic := by
  apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr
  have h : (algebraMap k K) ((W k).Δ)=(W K).Δ := by
    simp [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
      WeierstrassCurve.b₈,map_ofNat]
  rw [←h]; intro zero
  have zz : (W k).Δ=0 := (algebraMap k K).injective (zero.trans (map_zero _).symm)
  exact (by decide +kernel : (W k).Δ≠0) zz
private abbrev on (p : V × V) := M p.2 p.2 = power p.1 3 + M (con 105) p.1 + con 70
private def point (p : V × V) (h : on p) : E.Point := Point.some (ev p.1) (ev p.2) <|
  equation_iff_nonsingular.mp ((equation_iff ..).mpr (by
    have z := congrArg ev h; rw [evM,evA,evA,evPow,evM,evC,evC,map_ofNat,map_ofNat] at z
    change (ev p.2)^2+0*ev p.1*ev p.2+0*ev p.2=(ev p.1)^3+0*(ev p.1)^2+105*ev p.1+70
    linear_combination z))
private def data (b : Bool) : Fin 6 → V×V := if b then ![(![7,2,55],![42,69,33]),
    (![79,54,98],![40,55,104]),
    (![59,57,73],![85,11,24]),
    (![59,57,73],![28,102,89]),
    (![79,54,98],![73,58,9]),
    (![7,2,55],![71,44,80])] else ![(![0,1,0],![28,50,0]),
    (![69,83,30],![88,82,31]),
    (![58,29,83],![10,19,31]),
    (![58,29,83],![103,94,82]),
    (![69,83,30],![25,31,82]),
    (![0,1,0],![85,63,0])]
private def slopes (b : Bool) : Fin 5 → V := if b then ![![59,36,41],![91,0,0],![3,97,104],
    ![91,0,0],![59,36,41]] else ![![87,112,79],![50,0,0],![102,82,80],![50,0,0],![87,112,79]]
private lemma goodPts : ∀ b j,on (data b j) := by decide +kernel
private def pt (b : Bool) (j : Fin 6) := point (data b j) (goodPts b j)
public def P := pt false 0
public def Q := pt true 0
private lemma step (b : Bool) (j : Fin 5) : pt b j.castSucc + pt b 0=pt b j.succ := by
  let X := (data b j.castSucc).1; let Y := (data b j.castSucc).2
  let U := (data b 0).1; let V := (data b 0).2
  let l := slopes b j
  have info : ((X=U ∧ Y=V ∧ Y≠ -V ∧ M l (Y+V)=M (con 3) (power X 2)+con 105) ∨ (X≠U ∧ M l
    (X-U)=Y-V)) ∧ M l l-X-U=(data b j.succ).1 ∧ M l (X-(data b j.succ).1)-Y=(data b j.succ).2 := by
      revert j b; decide +kernel
  have den : ¬(ev X=ev U ∧ ev Y=E.negY (ev U) (ev V)) := by
    rintro ⟨h,e⟩; have e' : Y= -V := valInj (by rw [evN]; simpa [negY,W] using e)
    rcases info.1 with a|a
    · exact a.2.2.1 e'
    · exact a.1 (valInj h)
  have slopeEq : E.slope (ev X) (ev U) (ev Y) (ev V)=ev l := by
    rcases info.1 with a|a
    · have same := congrArg ev a.1; have ny : ev Y≠E.negY (ev U) (ev V) := fun e => den ⟨same,e⟩
      have ss := congrArg ev a.2.1
      rw [slope_of_Y_ne same ny]; rw [←same,←ss] at ny; apply (div_eq_iff (sub_ne_zero.mpr ny)).mpr
      have e := congrArg ev a.2.2.2; rw [evM,evA,evA,evM,evC,evPow,evC,map_ofNat,map_ofNat] at e
      rw [←ss] at e; simp [W,negY] at ny ⊢; linear_combination -e
    · have nx := valInj.ne a.1; rw [slope_of_X_ne nx]; apply (div_eq_iff (sub_ne_zero.mpr nx)).mpr
      have e := congrArg ev a.2; rw [evM,evS,evS] at e; exact e.symm
  change Point.some _ _ _ + Point.some _ _ _=Point.some _ _ _
  rw [Point.add_some den,Point.some.injEq,slopeEq]
  have x := congrArg ev info.2.1; rw [evS,evS,evM] at x
  have y := congrArg ev info.2.2; rw [evS,evM,evS] at y
  have x' : E.addX (ev X) (ev U) (ev l)=ev (data b j.succ).1 := by
    change (ev l)^2+0*ev l-0-ev X-ev U=_; linear_combination x
  refine ⟨x',?_⟩; unfold addY negAddY; rw [x']
  change -(ev l*(ev (data b j.succ).1-ev X)+ev Y)-0*_ -0=_; linear_combination y
private lemma six (b : Bool) : ∀ j : Fin 6,(j.val+1) • pt b 0=pt b j := by
  intro j; induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    change (j.val+1) • pt b 0=pt b j.castSucc at ih
    rw [Fin.val_succ,succ_nsmul,ih,step]
private lemma ord (b : Bool) : 7 • pt b 0=0 := by
  rw [show 7=6+1 by decide,succ_nsmul,show 6 • pt b 0=pt b 5 from six b 5]
  have e : pt b 5= -pt b 0 := by
    have z : ∀ t,data t 5=((data t 0).1,-(data t 0).2) := by decide +kernel
    change Point.some _ _ _= -Point.some _ _ _; rw [Point.neg_some,Point.some.injEq]; constructor
    · have e := congrArg Prod.fst (z b); exact congrArg ev e
    · have h := congrArg ev (congrArg Prod.snd (z b)); rw [evN] at h; simpa [negY,W] using h
  rw [e,neg_add_cancel]
public def grid (z : ZMod 7 × ZMod 7) := z.1.val • P + z.2.val • Q
public def xy : E.Point → Option (K×K) | .zero => none | .some x y _ => some (x,y)
public def frob (p : E.Point) := (xy p).map fun z => (z.1^113,z.2^113)
private lemma eqFrob (b : Bool) (j : Fin 6)
    (h : (power (data b 0).1 113, power (data b 0).2 113) = data b j) : frob (pt b 0) = xy
      (pt b j) := by
  change some ((ev (data b 0).1)^113,(ev (data b 0).2)^113)=some (ev (data b j).1,ev (data b j).2)
  exact congrArg some (Prod.ext ((evPow _ 113).symm.trans (congrArg ev (congrArg Prod.fst
    h))) ((evPow _ 113).symm.trans (congrArg ev (congrArg Prod.snd h))))
private lemma eigenP : frob P=xy (2 • P) := (eqFrob false 1 (by decide +kernel)).trans
    (congrArg xy (six false 1)).symm
private lemma eigenQ : frob Q=xy (4 • Q) := (eqFrob true 3 (by decide +kernel)).trans
    (congrArg xy (six true 3)).symm
private def hom (b : Bool) : ZMod 7 →+ E.Point := ZMod.lift 7 ⟨zmultiplesHom _ (pt b 0),
    by rw [zmultiplesHom_apply,natCast_zsmul]; exact ord b⟩
private lemma hm (b : Bool) (i : ZMod 7) : hom b i=i.val • pt b 0 := by
  calc
    _ = hom b ((i.val:ℤ):ZMod 7) := congrArg _ (by simp)
    _ = (i.val:ℤ) • pt b 0 := ZMod.lift_coe ..
    _ = _ := natCast_zsmul ..
private def joint := (hom false).coprod (hom true)
private lemma jointGrid (z : ZMod 7 × ZMod 7) : joint z = grid z := by
  rw [joint,AddMonoidHom.coprod_apply,hm,hm]; rfl
private lemma indep : Function.Injective grid := by
  have nz (b : Bool) (i : Fin 6) : pt b i≠0 := Point.some_ne_zero _
  have key (z : ZMod 7×ZMod 7) (h : joint z=0) : z=0 := by
    rw [jointGrid,grid] at h; rcases z with ⟨i,j⟩; dsimp only at h
    have t (b : Bool) (m : ZMod 7) (e : m≠0) : ∃ k : Fin 6,m.val • pt b 0=pt b k := by
      have k := m.val_lt; have pos : m.val≠0 := e ∘ (ZMod.val_eq_zero m).mp
      refine ⟨⟨m.val-1,by omega⟩,?_⟩; have eq := six b ⟨m.val-1,by omega⟩
      simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero pos)] using eq
    by_cases hi : i=0
    · subst i; simp only [ZMod.val_zero,zero_nsmul,zero_add] at h; by_contra z
      obtain ⟨v,hv⟩ := t true j (by intro e; subst j; exact z rfl); exact nz _ v (hv.symm.trans h)
    · obtain ⟨v,hv⟩ := t false i hi; apply False.elim
      by_cases hj : j=0
      · subst j; simp only [ZMod.val_zero,zero_nsmul,add_zero] at h; exact nz _ v (hv.symm.trans h)
      · obtain ⟨w,hw⟩ := t true j hj; change i.val • pt false 0+j.val • pt true 0=0 at h
        rw [hv,hw,add_eq_zero_iff_eq_neg] at h; apply_fun xy at h
        have e : ev (data false v).1=ev (data true w).1 := congrArg Prod.fst (Option.some.inj h)
        exact (by decide +kernel : ∀ v w : Fin 6,(data false v).1≠(data true w).1) v w (valInj e)
  intro x y h; apply sub_eq_zero.mp; apply key; rw [map_sub,jointGrid,jointGrid,h,sub_self]
public def card (a b : k) := 1 + (Finset.univ.filter
    (fun z : k×k => z.2 ^ 2 = z.1 ^ 3 + a * z.1 + b)).card
public def powers (b : Bool) (n : ℕ) := power (data b 0).1 n+power (data b 1).1 n+power
    (data b 2).1 n
public def aQuot (b : Bool) : k := 105-10*(3*powers b 2 0+3*105)
public def bQuot (b : Bool) : k := 70-14*(5*powers b 3 0+3*105*powers b 1 0+6*70)
public def j (a b : k) := 1728*(4*a^3)/(4*a^3+27*b^2)
/-- Abscissas of the three pairs of opposite nonzero points on each line. -/
public def abscissa (b : Bool) (i : Fin 3) : K := ev (data b ⟨i.val,by omega⟩).1
private lemma polys (b : Bool) (i : Fin 3) :
    let x:=abscissa b i; x^3+(if b then 81 else 99)*x^2+(if b then 28 else 17)*x+(if b then
      74 else 77)=0 := by
  let z:V := (data b ⟨i.val,by omega⟩).1
  have e : power z 3+M (con (if b then 81 else 99)) (power z 2)+M (con (if b then 28 else
    17)) z+con (if b then 74 else 77)=con 0 := by
    dsimp [z]; revert i b; decide +kernel
  have j := congrArg ev e
  change (ev z)^3+(if b then 81 else 99)*(ev z)^2+(if b then 28 else 17)*ev z+(if b then 74
    else 77)=0
  cases b <;> simpa only [evA,evM,evPow,evC,Bool.false_eq_true,ite_false,ite_true,map_ofNat,
    map_zero] using j
end
end Elkies113
open Elkies113 Polynomial
attribute [local instance] Elkies113.prime113 Elkies113.irreducibleF Elkies113.eqK

/-- **Two cubic kernel polynomials and their Frobenius eigenvalues at 113.**
Reduce y²=x³+105x+78153 at 113 to get E: y²=x³+105x+70, with 108 points and j=98.
Take t³+99t²+17t+77=0 and s=7+2t+55t², so s³+81s²+28s+74=0. Both cubics are irreducible.
On E the points P=(t,28+50t) and Q=(s,83+91s) generate 49 distinct points. Frobenius
π(x,y)=(x¹¹³,y¹¹³) satisfies π(P)=2P and π(Q)=4Q, including the ordinate signs. Thus these
are the two eigenlines; we use the usual size of geometric seven-torsion in characteristic 113.
The trace satisfies 2+113/2≡4+113/4≡6 modulo seven.

For the three distinct abscissas on each line, the first three power sums (S₁,S₂,S₃) are
(14,49,104) and (32,64,26). Newton’s identities recover the two cubics. The short Vélu
quotients have A′=105−10(3S₂+3·105), B′=70−14(5S₃+3·105S₁+6·70) in y²=x³+A′x+B′.
They give y²=x³+5x+89 and y²=x³+7x+71, of invariants 38 and 52; both have 108 points.

Source: René Schoof, *Counting points on elliptic curves over finite fields*,
[§§5,7–8, pp. 233–234,242–243,249–253](https://reneschoof.github.io/ctg.pdf#page=24). The explicit kernels and the quotient computations specialize the method. -/
public theorem two_cubic_kernel_polynomials_and_their_frobenius_eigenvalues_at_113 :
    Irreducible f ∧ Irreducible g ∧ 7 • P=0 ∧ 7 • Q=0 ∧ Function.Injective grid ∧
    (∀ b i,let x:=abscissa b i; x^3+(if b then 81 else 99)*x^2+(if b then 28 else 17)*x+(if b
      then 74 else 77)=0) ∧
    frob P=xy (2 • P) ∧ frob Q=xy (4 • Q) ∧ card 105 70=108 ∧ j 105 70=98 ∧
    (∀ b : Bool,powers b 1=con (if b then 32 else 14) ∧ powers b 2=con (if b then 64 else 49) ∧
      powers b 3=con (if b then 26 else 104)) ∧
    (aQuot false,bQuot false)=(5,89) ∧ (aQuot true,bQuot true)=(7,71) ∧
    j 5 89=38 ∧ j 7 71=52 ∧ card 5 89=108 ∧ card 7 71=108 :=
  ⟨irrs.1,irrs.2,ord false,ord true,indep,polys,eigenP,eigenQ,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
