/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace MetaMathlibExt
namespace OcticTree
open Polynomial Function
/-- The level polynomial of the map x ↦ x² + c, with initial polynomial X. -/
public noncomputable def T {R : Type*} [CommRing R] (c : R) : ℕ → R[X]
  | 0 => X
  | n+1 => (T c n)^2+C c
/-- The quadratic map with constant term two. -/
public def f {R : Type*} [CommRing R] (x : R) := x^2+2
private lemma evalT {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (T (2:R) n).eval x=f^[n] x := by
  induction n with
  | zero => simp [T]
  | succ n ih => rw [T,eval_add,eval_pow,eval_C,ih,iterate_succ_apply']; rfl
private lemma aevalT {K : Type*} [Field K] [CharZero K] (x : K) (n : ℕ) :
    (T (2:ℚ) n).aeval x=f^[n] x := by
  induction n with
  | zero => simp [T]
  | succ n ih => rw [T,map_add,map_pow,aeval_C,ih,iterate_succ_apply']; simp [f]
private lemma degMon {R : Type*} [CommRing R] [IsDomain R] (c : R) (n : ℕ) :
    (T c n).Monic ∧ (T c n).natDegree=2^n := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    have d : 0<((T c n)^2).natDegree := by rw [natDegree_pow,ih.2]; positivity
    rw [T]; exact ⟨(ih.1.pow 2).add_of_left (degree_lt_degree <| by simpa using d),by
      rw [natDegree_add_C,natDegree_pow,ih.2,pow_succ,Nat.mul_comm]⟩
private lemma eisen {c : ℤ} (hc : Prime c) (k : Fin 3)
    (low : ∀ i : Fin (2^(k.val+1)),c ∣ (T c (k.val+1)).coeff i)
    (val : ¬c^2 ∣ (T c (k.val+1)).coeff 0) : Irreducible (T (c:ℚ) (k.val+1)) := by
  let F := T c (k.val+1); have mon : F.Monic := (degMon ..).1
  have dg : F.natDegree=2^(k.val+1) := (degMon ..).2
  have eis : F.IsEisensteinAt (Ideal.span {c}) := by
    refine ⟨?_,fun {n} hn => Ideal.mem_span_singleton.mpr (low ⟨n,dg ▸ hn⟩),?_⟩
    · rw [mon.leadingCoeff,Ideal.mem_span_singleton]; exact hc.not_dvd_one
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]; exact val
  have ir := eis.irreducible ((Ideal.span_singleton_prime hc.ne_zero).mpr hc)
    mon.isPrimitive (dg ▸ by positivity)
  have shift (n : ℕ) : (T c n).map (Int.castRingHom ℚ)=T (c:ℚ) n := by
    induction n with
    | zero => simp [T]
    | succ n ih => simp [T,ih]
  rw [←shift]; exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp ir
private lemma irr (k : Fin 3) : Irreducible (T (2:ℚ) (k.val+1)) := by
  change Irreducible (T ((2:ℤ):ℚ) (k.val+1)); apply eisen (c:=2) (by norm_num) k
  · have modp (n : ℕ) : (T (2:ℤ) n).map (Int.castRingHom (ZMod 2))=X^(2^n) := by
      induction n with
      | zero => simp [T]
      | succ n ih =>
        rw [T,Polynomial.map_add,Polynomial.map_pow,ih,map_C,pow_succ (2:ℕ) n, pow_mul]
        simp [show (2:ZMod 2)=0 by decide]
    intro i; apply (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).mp
    have e := congrArg (fun q : (ZMod 2)[X] => q.coeff i) (modp (k.val+1))
    simpa [coeff_map,coeff_X_pow,i.isLt.ne] using e
  · fin_cases k <;> norm_num [T,coeff_zero_eq_eval_zero]
private abbrev Z := ℤ[X]
private noncomputable abbrev A : Z := T (2:ℤ) 1
private noncomputable abbrev B : Z := T (2:ℤ) 2
private noncomputable abbrev H : Z := T (2:ℤ) 3
private lemma resStep (p q v : Z) (a : ℤ) (n m : ℕ) (deg : q.natDegree = n) (mon : q.Monic)
    (hv : v.natDegree + n ≤ m) (hv' : p = C a + q * v) :
    p.resultant q m n=(-1)^(m*n)*a^n := by
  rw [hv',resultant_add_mul_left _ _ _ _ _ hv deg.le,resultant_C_left,←deg,
    coeff_natDegree,mon.leadingCoeff,one_pow,mul_one]
private lemma discriminants : A.discr= -8 ∧ B.discr=6144 ∧ H.discr=367219703808 := by
  have dg (n : ℕ) : (T (2:ℤ) n).natDegree=2^n := (degMon ..).2
  have mA : A.Monic := (degMon ..).1; have mB : B.Monic := (degMon ..).1
  have der (n : ℕ) : (T (2:ℤ) (n+1)).derivative=C 2*(T (2:ℤ) n)*(T (2:ℤ) n).derivative := by
    simp [T,derivative_pow]
  have dA : A.derivative=C 2*X := by rw [der]; simp [T]
  have dB : B.derivative=C 4*(X*A) := by rw [der,dA]; norm_num [map_ofNat]; ring
  have dH : H.derivative=C 8*((X*A)*B) := by rw [der,dB]; norm_num [map_ofNat]; ring
  have degA : A.natDegree=2 := dg 1; have degB : B.natDegree=4 := dg 2
  have degH : H.natDegree=8 := dg 3
  have degXA : ((X:Z)*A).natDegree=3 := by rw [natDegree_mul X_ne_zero mA.ne_zero,natDegree_X,degA]
  have XA : (X:Z)*A≠0 := mul_ne_zero X_ne_zero mA.ne_zero
  have rBA : B.resultant A 4 2=4 := (resStep B A A 2 2 4 degA mA (by omega)
    (by change A^2+C 2=_; ring)).trans (by decide)
  have rHB : H.resultant B 8 4=16 := (resStep H B B 2 4 8 degB mB (by omega)
    (by change B^2+C 2=_; ring)).trans (by decide)
  have rHA : H.resultant A 8 2=36 := by
    let v := A^3+4*A; have dv : v.natDegree≤6 := by dsimp [v]; compute_degree!; omega
    exact (resStep _ _ v 6 2 8 degA mA (by omega)
      (by change (A^2+C 2)^2+C 2=C 6+A*(A^3+4*A)
          norm_num [map_ofNat]; ring)).trans (by decide)
  have fact (p : Z) (d : ℕ) (eq : p.natDegree=d) (pos : 0<d) (mon : p.Monic) :=
    resultant_deriv (f:=p) (natDegree_pos_iff_degree_pos.mp (eq ▸ pos))
  have reduce (p : Z) (d : ℕ) (hp : p.natDegree≤d) : p.resultant X d 1=(-1)^d*p.coeff 0 := by
    have e := resultant_X_sub_C_right p d 0 hp
    rw [show (X-C (0:ℤ):Z)=X by simp,←coeff_zero_eq_eval_zero] at e; exact e
  have a := fact A 2 degA (by decide) mA; have b := fact B 4 degB (by decide) mB
  have h := fact H 8 degH (by decide) (degMon ..).1
  rw [degA,mA.leadingCoeff,dA,resultant_C_mul_right,reduce _ _ degA.le] at a
  rw [degB,mB.leadingCoeff,dB,resultant_C_mul_right,
    show 4-1= (X:Z).natDegree+A.natDegree by rw [natDegree_X,degA],
    resultant_mul_right _ _ _ _ degB.le,natDegree_X,degA,rBA,reduce _ _ degB.le] at b
  rw [degH,(degMon (2:ℤ) 3).1.leadingCoeff,dH,resultant_C_mul_right,
    show 8-1=((X:Z)*A).natDegree+B.natDegree by rw [degXA,degB],
    resultant_mul_right _ _ _ _ degH.le,degB,rHB,degXA,
    show 3=(X:Z).natDegree+A.natDegree by rw [natDegree_X,degA],
    resultant_mul_right _ _ _ _ degH.le,natDegree_X,degA,rHA,reduce _ _ degH.le] at h
  have c0 (n : ℕ) : (T (2:ℤ) n).coeff 0=f^[n] 0 := (coeff_zero_eq_eval_zero _).trans (evalT 0 n)
  rw [c0] at a b h
  norm_num [Function.iterate_succ_apply,f] at a b h
  exact ⟨by omega,b.symm,h.symm⟩

/-- The successive choices of a child on a path from the root. -/
@[expose] public def Path : ℕ → Type
  | 0 => Unit
  | n+1 => Path n × Bool
/-- Independent exchanges of the two children at internal vertices. -/
@[expose] public def Moves : ℕ → Type
  | 0 => Unit
  | n+1 => Moves n × (Path n → Bool)
public local instance pathEq : (n : ℕ) → DecidableEq (Path n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => let _inst := pathEq n; inferInstanceAs (DecidableEq (Path n × Bool))
public local instance pathFin : (n : ℕ) → Fintype (Path n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => let _inst := pathFin n; inferInstanceAs (Fintype (Path n × Bool))
public local instance movesFin : (n : ℕ) → Fintype (Moves n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => let _inst := movesFin n; inferInstanceAs (Fintype (Moves n × (Path n → Bool)))
/-- The action of the child exchanges on the leaves. -/
@[expose] public def act : (n : ℕ) → Moves n → Path n → Path n
  | 0,_,x => x
  | n+1,g,x => (act n g.1 x.1,x.2 ^^ g.2 x.1)
private lemma pathInh : (n : ℕ) → Nonempty (Path n)
  | 0 => ⟨()⟩
  | n+1 => (pathInh n).elim fun i => ⟨i,false⟩
private abbrev E := AlgebraicClosure ℚ
private noncomputable def sqrtE (a : E) :=
  (IsAlgClosed.exists_pow_nat_eq a (by decide : 0<2)).choose
private lemma sqrtSq (a : E) : sqrtE a^2=a :=
  (IsAlgClosed.exists_pow_nat_eq a (by decide : 0<2)).choose_spec
private def sgn {K : Type*} [Neg K] (s : Bool) (x : K) := if s then -x else x
private noncomputable def point : (n : ℕ) → Path n → E
  | 0,_ => 0
  | n+1,x => sgn x.2 (sqrtE (point n x.1-2))
private lemma parent (n : ℕ) (i : Path n) (b : Bool) : f (point (n+1) (i,b))=point n i := by
  cases b <;> simp [point,f,sgn,sqrtSq]
private lemma allRoots (n : ℕ) (x : E) : f^[n] x=0 ↔ ∃ i,point n i=x := by
  induction n generalizing x with
  | zero => change x=0 ↔ ∃ i : Unit,(0:E)=x; simp [eq_comm]
  | succ n ih =>
    rw [iterate_succ_apply,ih]; constructor
    · rintro ⟨i,h⟩; have e : x^2=(sqrtE (point n i-2))^2 := by rw [sqrtSq,h]; simp [f]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
      · exact ⟨(i,false),h.symm⟩
      · exact ⟨(i,true),h.symm⟩
    · rintro ⟨⟨i,b⟩,rfl⟩; exact ⟨i,(parent n i b).symm⟩
private lemma noCritical (n : ℕ) : f^[n] (2:E)≠0 := by
  have pos : ∀ k : ℕ,0<f^[k] (2:ℚ) := by
    intro k; induction k with
    | zero => norm_num
    | succ k ih => rw [iterate_succ_apply']; unfold f; positivity
  have e : ∀ k : ℕ,((f^[k] (2:ℚ):ℚ):E)=f^[k] (2:E) := by
    intro k; induction k with
    | zero => norm_num
    | succ k ih => rw [iterate_succ_apply',iterate_succ_apply']; simp [f,ih]
  rw [←e]; exact_mod_cast (pos n).ne'
private lemma injPoint : ∀ n,Injective (point n) := by
  intro n; induction n with
  | zero => exact fun a b _ => Subsingleton.elim (α:=Unit) a b
  | succ n ih =>
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have e := congrArg f h; rw [parent,parent] at e; obtain rfl := ih e
    have nz : sqrtE (point n i-2)≠0 := by
      intro z; have e := sqrtSq (point n i-2); rw [z,zero_pow (by decide : 2≠0)] at e
      exact noCritical n ((allRoots n _).mpr ⟨i,sub_eq_zero.mp e.symm⟩)
    have ne : sqrtE (point n i-2)≠ -sqrtE (point n i-2) := by
      intro neg; apply nz; linear_combination neg/2
    cases b <;> cases c <;> first | rfl | exact (ne h).elim | exact (ne h.symm).elim
private noncomputable abbrev F (n : ℕ) := T (2:ℚ) n
private local instance split (n : ℕ) : Fact (((F n).map (algebraMap ℚ E)).Splits) :=
  ⟨IsAlgClosed.splits _⟩
private noncomputable def coord (n : ℕ) : Path n ≃ (F n).rootSet E :=
  Equiv.ofBijective (fun i => ⟨point n i,mem_rootSet.mpr ⟨(degMon ..).1.ne_zero,by
      rw [aevalT]; exact (allRoots n _).mpr ⟨i,rfl⟩⟩⟩)
    ⟨fun _ _ h => injPoint n (congrArg Subtype.val h),fun x => by
      obtain ⟨i,hi⟩ := (allRoots n _).mp ((aevalT x.val n) ▸ (mem_rootSet.mp x.prop).2)
      exact ⟨i,Subtype.ext hi⟩⟩
private noncomputable def move (n : ℕ) (σ : E ≃ₐ[ℚ] E) : Moves n := by
  classical
  induction n with
  | zero => exact ()
  | succ n g => exact (g,fun i => decide (σ (sqrtE (point n i-2))≠sqrtE (point n (act n g i)-2)))
private lemma realizes (σ : E ≃ₐ[ℚ] E) (n : ℕ) (x : Path n) :
    σ (point n x)=point n (act n (move n σ) x) := by
  classical
  induction n with
  | zero => simp [point]
  | succ n ih =>
    obtain ⟨i,b⟩ := x; let z := sqrtE (point n i-2); let v := sqrtE (point n (act n (move n σ) i)-2)
    have sq : (σ z)^2=v^2 := by rw [←map_pow]; simp [z,v,sqrtSq,ih,map_ofNat]
    change σ (sgn b z)=sgn (b ^^ decide (σ z≠v)) v
    by_cases e : σ z=v
    · cases b <;> simp [sgn,e]
    · have flip := (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left e
      cases b <;> simp [sgn,flip,show -v≠v from fun h => e (flip.trans h)]
private noncomputable def liftAut (n : ℕ) (σ : (F n).Gal) : E ≃ₐ[ℚ] E :=
  ((Gal.restrict_surjective (F n) E) σ).choose
private lemma agrees (n : ℕ) (σ : (F n).Gal) (x : Path n) :
    ((σ • coord n x : (F n).rootSet E):E)=point n (act n (move n (liftAut n σ)) x) := by
  have e : Gal.restrict (F n) E (liftAut n σ)=σ := ((Gal.restrict_surjective (F n) E) σ).choose_spec
  exact (e ▸ (Gal.restrict_smul (liftAut n σ) (coord n x))).trans (realizes _ n x)
private lemma injectMoves (n : ℕ) : Injective (fun σ : (F n).Gal => move n (liftAut n σ)) := by
  intro a b e; apply Gal.galActionHom_injective (F n) E; ext y
  obtain ⟨x,rfl⟩ := (coord n).surjective y
  change ((a • coord n x : (F n).rootSet E):E)=((b • coord n x : (F n).rootSet E):E)
  change move n (liftAut n a)=move n (liftAut n b) at e; rw [agrees,agrees,e]
/-- The number of leaves fixed by a system of child exchanges. -/
@[expose] public def fixed (n : ℕ) (g : Moves n) := (Finset.univ.filter fun i => act n g i=i).card
/-- Counts of tree symmetries with a specified number of fixed leaves. -/
@[expose] public def histogram (n k : ℕ) := (Finset.univ.filter fun g : Moves n => fixed n g=k).card
private lemma hist : ∀ j : Fin 3,∀ k : Fin 9,histogram (j.val+1) k=
    ((![![1,0,1,0,0,0,0,0,0],![5,0,2,0,1,0,0,0,0],
      ![89,0,20,0,14,0,4,0,1]]:Fin 3 → Fin 9 → ℕ) j k) := by decide +kernel

/-- The primitive odd prime criterion for a new radical layer, in absolute-degree form. -/
public def CriticalPrimeCriterion := ∀ (c : ℤ) (n p : ℕ), 0 < n → p.Prime → p ≠ 2 →
  Irreducible (T (c : ℚ) n) → Odd (((T c (n + 1)).eval 0).natAbs.factorization p) →
  (∀ i : ℕ, 0 < i → i ≤ n → ¬ (p:ℤ) ∣ (T c i).eval 0) →
  Module.finrank ℚ (T (c:ℚ) (n+1)).SplittingField=
    2^(2^n)*Module.finrank ℚ (T (c:ℚ) n).SplittingField
private lemma sizes (crit : CriticalPrimeCriterion) (k : Fin 3) :
    Module.finrank ℚ (F (k.val+1)).SplittingField=(![2,8,128]:Fin 3→ℕ) k := by
  have d1 : (F 1).natDegree=2 := (degMon ..).2
  have lo := Gal.prime_degree_dvd_card (p:=F 1) (irr 0) (d1.symm ▸ (by decide : Nat.Prime 2))
  rw [d1] at lo
  have hi := Nat.card_le_card_of_injective _ (injectMoves 1)
  have pos : 0<Nat.card (F 1).Gal := Nat.card_pos
  have moves : Nat.card (Moves 1)=2 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  rw [moves] at hi; have cardA : Nat.card (F 1).Gal=2 := by omega
  have a : Module.finrank ℚ (F 1).SplittingField=2 :=
    (Gal.card_of_separable (irr 0).separable).symm.trans cardA
  have exp (p : ℕ) (hp : p.Prime) (h2 : p≠2) : Odd ((2*p).factorization p) := by
    rw [Nat.factorization_mul (by decide) hp.ne_zero,Finsupp.add_apply,hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun dv => h2
        (((Nat.dvd_prime Nat.prime_two).mp dv).resolve_left hp.ne_one))]; decide
  have b := crit 2 1 3 (by decide) (by decide) (by decide) (irr 0)
    (by convert exp 3 (by decide) (by decide) using 2; norm_num [T])
    (by intro i h l; interval_cases i; norm_num [T])
  have c := crit 2 2 19 (by decide) (by decide) (by decide) (irr 1)
    (by convert exp 19 (by decide) (by decide) using 2; norm_num [T])
    (by intro i h l; interval_cases i <;> norm_num [T])
  change Module.finrank ℚ (F 2).SplittingField=_*Module.finrank ℚ (F 1).SplittingField at b
  change Module.finrank ℚ (F 3).SplittingField=_*Module.finrank ℚ (F 2).SplittingField at c
  rw [a] at b; rw [b] at c; fin_cases k
  · exact a
  · exact b
  · exact c
private noncomputable def complete (crit : CriticalPrimeCriterion) (k : Fin 3) :
    (F (k.val+1)).Gal ≃ Moves (k.val+1) :=
  Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card
    (f:=fun σ : (F (k.val+1)).Gal => move _ (liftAut _ σ))).mpr
    ⟨injectMoves _,by
    rw [Gal.card_of_separable (irr k).separable,sizes crit k,Nat.card_eq_fintype_card]
    fin_cases k <;> decide +kernel⟩)
/-- The multiplicities of fixed-leaf counts zero through eight, at the first three levels. -/
@[expose] public def table : Fin 3 → Fin 9 → ℕ :=
  ![![1,0,1,0,0,0,0,0,0],![5,0,2,0,1,0,0,0,0],![89,0,20,0,14,0,4,0,1]]
/-- The root coordinates and the full parent-preserving action at the first three levels. -/
public def Full (k : Fin 3) :=
  let n := k.val + 1
  ∃ (φ : Path n ≃ (F n).rootSet E) (ψ : (F n).Gal ≃ Moves n),
    (∀ σ i, σ • φ i = φ (act n (ψ σ) i)) ∧ ∀ t : Fin 9,
      Nat.card {σ : (F n).Gal // Nat.card {x : (F n).rootSet E // σ • x=x}=t.val}=table k t
private lemma full (crit : CriticalPrimeCriterion) (k : Fin 3) : Full k := by
  classical
  let n := k.val+1; let φ := coord n; let ψ := complete crit k
  have intertwine (σ : (F n).Gal) (i : Path n) : σ • φ i=φ (act n (ψ σ) i) :=
    Subtype.ext (agrees n σ i)
  refine ⟨φ,ψ,intertwine,?_⟩; intro t
  have count (σ : (F n).Gal) : Nat.card {x : (F n).rootSet E // σ • x=x}=fixed n (ψ σ) := by
    let e : {i : Path n // act n (ψ σ) i=i} ≃ {x : (F n).rootSet E // σ • x=x} :=
      Equiv.subtypeEquiv φ (fun i => by rw [intertwine,φ.injective.eq_iff])
    rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]; rfl
  let e := Equiv.subtypeEquiv ψ (p:=fun σ => Nat.card {x : (F n).rootSet E // σ • x=x}=t.val)
    (q:=fun g => fixed n g=t.val) (fun σ => by rw [count])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]; exact hist k t
end OcticTree
open OcticTree Polynomial

/-- **Three full preimage levels and fixed-root counts for the map x²+2.**
For f(X)=X²+2 over ℚ the first three iterates are X²+2, X⁴+4X²+6, and
X⁸+8X⁶+28X⁴+48X²+38. All are Eisenstein at 2 and have signed polynomial
discriminants −8, 6144=2¹¹·3, and 367219703808=2³¹·3²·19. Write Kₙ for the splitting
field of fⁿ. Assume the primitive critical prime criterion: for X²+c with c integral, if
its nth iterate is irreducible and an odd prime occurs to odd exponent in the next
critical value but divides none of the preceding nonzero-level values, then the new
splitting-field degree is multiplied by 2^(2ⁿ). Here f(0)=2, f²(0)=6 and f³(0)=38.
The primes 3 and 19 each occur just once and are new at their respective levels.
It follows that [K₁:ℚ]=2, [K₂:ℚ]=8 and [K₃:ℚ]=128, with successive multipliers 2,4,16.
The automorphisms realize all independent child exchanges in the three rooted trees.
Counting each automorphism by T raised to its number of fixed roots gives respectively
1+T², 5+2T²+T⁴, and 89+20T²+14T⁴+4T⁶+T⁸. Thus 39 of 128 automorphisms fix an octic
root. These are counts in finite Galois groups, not densities of primes.

Source: Rafe Jones, *Galois representations from pre-image trees: an arboreal survey*,
[§2.2, equation (9) and Theorem 2.6](https://arxiv.org/pdf/1402.6018#page=10) and
[§4, fixed-root proportions](https://arxiv.org/pdf/1402.6018#page=21). The criterion
is the stated input; the three discriminants and finite counts are computed here. -/
public theorem three_full_preimage_levels_and_fixed_root_counts_for_the_map_x_squared_plus_two :
    (∀ k : Fin 3,Irreducible (T (2:ℚ) (k.val+1))) ∧
    (T (2:ℤ) 1).discr= -8 ∧ (T (2:ℤ) 2).discr=6144 ∧ (T (2:ℤ) 3).discr=367219703808 ∧
    (CriticalPrimeCriterion → ∀ k : Fin 3,
      Module.finrank ℚ (T (2:ℚ) (k.val+1)).SplittingField=(![2,8,128]:Fin 3→ℕ) k ∧ Full k) :=
  ⟨irr,discriminants.1,discriminants.2.1,discriminants.2.2,fun h k => ⟨sizes h k,full h k⟩⟩
end MetaMathlibExt
