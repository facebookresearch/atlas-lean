/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import MathlibExt.AlgebraicGeometry.EllipticCurve.GaloisRepresentation
public import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ElevenTernary
open Matrix Polynomial WeierstrassCurve WeierstrassCurve.Affine
public abbrev F := ZMod 3
public abbrev Vec := Fin 2 → F
public abbrev Mat := Matrix (Fin 2) (Fin 2) F
public abbrev Units3 := Matˣ
/-- The four nonzero directions represented by (0,1), (1,0), (1,1), (1,2). -/
@[expose] public def rep : Fin 4 → Vec := ![![0,1],![1,0],![1,1],![1,2]]
private def which (v : Vec) : Fin 4 :=
  if v 0=0 then 0 else ⟨1+(v 1/v 0).val,by have h := ZMod.val_lt (v 1/v 0); omega⟩
private def line (M : Mat) (i : Fin 4) := which (M.mulVec (rep i))
private lemma normRep (v : Vec) (h : v ≠ 0) : ∃ c : F, c ≠ 0 ∧ v = c • rep (which v) :=
  (by decide +kernel : ∀ x : Vec,x≠0 → ∃ c : F,c≠0 ∧ x=c • rep (which x)) v h
private lemma scale (c : F) (h : c ≠ 0) (v : Vec) : which (c • v) = which v :=
  (by decide +kernel : ∀ a : F,a≠0 → ∀ v : Vec,which (a • v)=which v) c h v
private lemma nonzero (M : Units3) {v : Vec} (h : v ≠ 0) : M.val.mulVec v ≠ 0 := by
  intro z; apply h; have e := congrArg ((M⁻¹).val.mulVec) z
  simpa only [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] using e
private lemma comp (A B : Units3) (i : Fin 4) : line (A*B).val i=line A.val (line B.val i) := by
  have nz : rep i≠0 := (by decide +kernel : ∀ j : Fin 4,rep j≠0) i
  obtain ⟨c,nc,hc⟩ := normRep _ (nonzero B nz)
  change which ((A.val*B.val).mulVec (rep i))=_
  rw [←Matrix.mulVec_mulVec,hc,Matrix.mulVec_smul,scale c nc]
  rfl
private lemma idLine (i : Fin 4) : line (1:Mat) i=i := (by decide +kernel : ∀ j : Fin 4,line
    (1:Mat) j=j) i
/-- The permutation of the four one-dimensional subspaces induced by a matrix. -/
public def perm : Units3 →* Equiv.Perm (Fin 4) where
  toFun A := {toFun := line A.val, invFun := line (A⁻¹).val,
              left_inv := fun i => by rw [←comp,inv_mul_cancel]; exact idLine i,
              right_inv := fun i => by rw [←comp,mul_inv_cancel]; exact idLine i}
  map_one' := Equiv.ext idLine
  map_mul' A B := Equiv.ext (comp A B)
private lemma allEntries (M : Mat) : M=!![M 0 0,M 0 1;M 1 0,M 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma scalarKer (M : Units3) : perm M=1 ↔ M.val=1 ∨ M.val= -1 := by
  rw [Equiv.ext_iff]; change (∀ i,line M.val i=i) ↔ _
  obtain ⟨a,b,c,d,e⟩ : ∃ a b c d : F,M.val=!![a,b;c,d] := ⟨_,_,_,_,allEntries _⟩
  have h := (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit; rw [e,isUnit_iff_ne_zero] at h
  rw [e]; exact (by decide +kernel : ∀ a b c d : F,(!![a,b;c,d]:Mat).det≠0 →
    ((∀ i,line (!![a,b;c,d]:Mat) i=i) ↔ (!![a,b;c,d]:Mat)=1 ∨ (!![a,b;c,d]:Mat)= -1)) a b c d h
private def unitsEquiv : Units3 ≃ {M : Mat // M.det≠0} where
  toFun M := ⟨M.val,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit)⟩
  invFun M := Matrix.GeneralLinearGroup.mkOfDetNeZero M.val M.prop
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl
private lemma sz : Nat.card Units3=48 := by
  rw [Nat.card_congr unitsEquiv,Nat.card_eq_fintype_card]; decide +kernel
private def negI : Units3 := Matrix.GeneralLinearGroup.mkOfDetNeZero (-1) (by decide +kernel)
private lemma negI_ne : negI≠1 := fun h => (by decide +kernel : (-1:Mat)≠1) (congrArg Units.val h)
/-- The equation of the conductor-eleven curve. -/
@[expose] public def A : WeierstrassCurve ℚ := ⟨0,-1,1,0,0⟩
/-- The polynomial whose roots are the x-coordinates of the nonzero three-torsion points. -/
@[expose] public noncomputable def quart (R : Type*) [CommRing R] : R[X] :=
  3*X^4-4*X^3+3*X-1
private lemma division : A.Ψ₃=quart ℚ := by
  simp [A,WeierstrassCurve.Ψ₃,b₂,b₄,b₆,b₈,quart,map_ofNat]; ring

private lemma transitiveFour {α : Type*} [Fintype α] [DecidableEq α] (h4 : Fintype.card α = 4)
    (H : Subgroup (Equiv.Perm α)) (a b : H) (ha : (a.val).cycleType = {4})
      (hb : b.val.cycleType = {3}) : H = ⊤ := by
  have four : 4∣Nat.card H := (Equiv.Perm.dvd_of_mem_cycleType
    (ha ▸ Multiset.mem_singleton_self _)).trans
    ((Subgroup.orderOf_coe a) ▸ orderOf_dvd_natCard a)
  have three : 3∣Nat.card H := (Equiv.Perm.dvd_of_mem_cycleType
    (hb ▸ Multiset.mem_singleton_self _)).trans
    ((Subgroup.orderOf_coe b) ▸ orderOf_dvd_natCard b)
  have size := H.index_mul_card; rw [Nat.card_eq_fintype_card (α:=Equiv.Perm α),
    Fintype.card_perm,h4] at size
  change H.index*Nat.card H=24 at size; have pos := Nat.card_pos (α:=H)
  have idx : H.index=1 ∨ H.index=2 := by
    have h12 : 12∣Nat.card H := by omega
    have hdiv : Nat.card H∣24 := ⟨H.index,by rw [mul_comm,size]⟩
    have le := Nat.le_of_dvd (by decide : 0<24) hdiv
    have cases : Nat.card H=12 ∨ Nat.card H=24 := by omega
    rcases cases with h|h <;> rw [h] at size <;> omega
  rcases idx with h|h
  · exact Subgroup.index_eq_one.mp h
  · have mem : (a.val)∈alternatingGroup α :=
    (Equiv.Perm.eq_alternatingGroup_of_index_eq_two h).le a.prop
    rw [
      Equiv.Perm.mem_alternatingGroup,Equiv.Perm.sign_of_cycleType,ha] at mem; norm_num at mem


/-- A complete reduced factorization determines the cycles of arithmetic Frobenius on the
  torsion lines. -/
public def FrobeniusFactors {G : Type*} [Group G] (r : G →* Units3) := ∀ (p : ℕ) [Fact p.Prime],
  p ≠ 3 → p ≠ 11 → ∀ L : List (ZMod p)[X], 3 * L.prod = quart (ZMod p) →
  (∀ z∈L,z.Monic ∧ Irreducible z) → ∃ σ : G,(perm (r σ)).cycleType=↑((L.map natDegree).filter (1<·))
private noncomputable def smallPoly (R : Type*) [CommRing R] : R[X] := X^4+X+1
private def smallEval {R : Type*} [CommRing R] (x : R) := x^4+x+1
private lemma msmall {R : Type*} [CommRing R] [Nontrivial R] : (smallPoly R).Monic := by
  unfold smallPoly; monicity!
private lemma dsmall {R : Type*} [CommRing R] [Nontrivial R] : (smallPoly R).natDegree=4 := by
  unfold smallPoly; compute_degree!
private lemma evsmall {R : Type*} [CommRing R] (x : R) : (smallPoly R).eval x=smallEval x := by
  simp [smallPoly,smallEval]
private lemma quarticIrred : Irreducible (smallPoly (ZMod 2)) := by
  have hm := msmall (R:=ZMod 2)
  have hd := dsmall (R:=ZMod 2)
  apply hm.irreducible_iff_lt_natDegree_lt (by intro he; rw [he] at hd; simp at hd) |>.mpr
  intro q hq hsmall hdiv; rw [Finset.mem_Ioc,hd] at hsmall
  by_cases h₁ : q.natDegree=1
  · let x := -q.coeff 0; have hc : q.coeff 1=1 := h₁ ▸ hq.coeff_natDegree
    have root : q.eval x=0 := by
      rw [q.as_sum_range_C_mul_X_pow' (n:=2) (by omega)]
      simp [Finset.sum_range_succ,hc,x,show ∀ t : ZMod 2,t+t=0 by decide +kernel]
    have e := (Polynomial.evalRingHom x).map_dvd hdiv
    change q.eval x ∣ (smallPoly (ZMod 2)).eval x at e; rw [root,zero_dvd_iff,evsmall] at e
    exact (by decide +kernel : ∀ t : ZMod 2,smallEval t≠0) x e
  · have h₂ : q.natDegree=2 := by omega
    let a := q.coeff 1; let b := q.coeff 0
    let A := QuadraticAlgebra (ZMod 2) (-b) (-a); let w : A := QuadraticAlgebra.omega
    have hc : q.coeff 2=1 := (congrArg q.coeff h₂.symm).trans hq.coeff_natDegree
    have he : q=C b+C a*X+X^2 := by
      nth_rw 1 [q.as_sum_range_C_mul_X_pow' (n:=3) (by omega)]; simp [Finset.sum_range_succ,hc,a,b]
    have hz : aeval w q=0 := by
      rw [he]; simp only [map_add,map_mul,aeval_C,aeval_X,map_pow]
      change (⟨b,0⟩ : A)+⟨a,0⟩*⟨0,1⟩+(⟨0,1⟩ : A)^2=0
      apply QuadraticAlgebra.ext
      · change b+(a*0+(-b)*0*1)+(0*0+(-b)*1*1)=0; ring
      · change 0+(a*1+0*0+(-a)*0*1)+(0*1+1*0+(-a)*1*1)=0; ring
    have hh := (aeval w).toRingHom.map_dvd hdiv
    change aeval w q∣aeval w (smallPoly (ZMod 2)) at hh; rw [hz,zero_dvd_iff] at hh
    apply (by decide +kernel : ∀ a b : ZMod 2,
      smallEval (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 2) (-b) (-a))≠0) a b
    simpa [smallEval,smallPoly,map_ofNat] using hh

/-- Nontrivial cycle lengths in the five permutation types of four objects. -/
@[expose] public def cycs : Fin 5 → Multiset ℕ := ![0,{2},{2,2},{3},{4}]
private lemma permCount (j : Fin 5) : Nat.card {π : Equiv.Perm (Fin 4) // π.cycleType=cycs j}=
    (![1,6,3,8,6]:Fin 5→ℕ) j := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Equiv.Perm.card_of_cycleType]
  fin_cases j <;> decide +kernel
private lemma elements (M : Units3) (h : (perm M).cycleType = {4}) : M ^ 4 = negI := by
  have four : 4∣orderOf (perm M) := Equiv.Perm.dvd_of_mem_cycleType
    (h ▸ Multiset.mem_singleton_self _)
  let N := M.val
  have no (j : ℕ) (nj : ¬4∣j) : ¬∀ i,line (N^j) i=i := by
    intro w; have a : perm (M^j)=1 := Equiv.ext w
    rw [map_pow] at a; exact nj (four.trans (orderOf_dvd_of_pow_eq_one a))
  have h₄ : N^4= -1 := by
    obtain ⟨a,b,c,d,e⟩ : ∃ a b c d : F,N=!![a,b;c,d] := ⟨_,_,_,_,allEntries _⟩
    have de : N.det≠0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit)
    have test := (by decide +kernel : ∀ a b c d : F, let U : Mat := !![a,b;c,d]
      U.det≠0 → (∀ i,line (U^2) i=i) ∨ (∀ i,line (U^3) i=i) ∨ U^4= -1) a b c d
    rw [←e] at test
    exact ((test de).resolve_left (no 2 (by decide))).resolve_left (no 3 (by decide))
  exact Units.ext h₄
private noncomputable def factors7 : List (ZMod 7)[X] := [X+5,X^3+3*X^2+6*X+6]
private lemma fq7 : (3:(ZMod 7)[X])*factors7.prod=quart (ZMod 7) ∧
    ∀ z∈factors7,z.Monic ∧ Irreducible z := by
  let ip : Fact (Nat.Prime 7) := ⟨by decide⟩; constructor
  · simp only [factors7,List.prod_cons,List.prod_nil,mul_one,quart]
    have v : (7:(ZMod 7)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R:=ZMod 7)) (by decide :
        (7:ZMod 7)=0)
    linear_combination (4*X^3+9*X^2+15*X+13)*v
  · intro z h; simp only [factors7,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨by monicity!,by apply Polynomial.irreducible_of_degree_eq_one; compute_degree!⟩
    · refine ⟨by monicity!,irreducible_of_degree_le_three_of_not_isRoot ?_ ?_⟩
      · have d : (X^3+3*X^2+6*X+6:(ZMod 7)[X]).natDegree=3 := by compute_degree!
        rw [d,Finset.mem_Icc]; decide
      · intro z; simp only [IsRoot.def,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
        exact (by decide +kernel : ∀ z : ZMod 7,z^3+3*z^2+6*z+6≠0) z
private lemma actions {G : Type*} [Group G] (r : G →* Units3) (Frob : FrobeniusFactors r) :
    Function.Surjective r ∧ Function.Surjective (perm.comp r) := by
  have m2 : (3:(ZMod 2)[X])*[smallPoly (ZMod 2)].prod=quart (ZMod 2) := by
    simp only [List.prod_cons,List.prod_nil,mul_one,quart,smallPoly]
    have v : (2:(ZMod 2)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R:=ZMod 2)) (by decide :
        (2:ZMod 2)=0)
    linear_combination (2*X^3+2)*v
  have mi := And.intro (msmall (R:=ZMod 2)) quarticIrred
  obtain ⟨s,hs⟩ := Frob 2 (by decide) (by decide) _ m2 (by simpa using mi)
  let ip : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨t,ht⟩ := Frob 7 (by decide) (by decide) factors7 fq7.1 fq7.2
  have d1 : (X+5:(ZMod 7)[X]).natDegree=1 := by compute_degree!
  have d3 : (X^3+3*X^2+6*X+6:(ZMod 7)[X]).natDegree=3 := by compute_degree!
  have four : (perm (r s)).cycleType={4} := by simpa [dsmall] using hs
  have three : (perm (r t)).cycleType={3} := by simpa [factors7,d1,d3] using ht
  let π := perm.comp r
  have full : π.range=⊤ := transitiveFour (by decide : Fintype.card (Fin 4)=4) π.range
    ⟨_,s,rfl⟩ ⟨_,t,rfl⟩ four three
  have sur := MonoidHom.range_eq_top.mp full
  let H := r.range; let φ := perm.comp H.subtype
  have onto : Function.Surjective φ := fun π' => by obtain ⟨x,e⟩ := sur π'; exact ⟨⟨r x,x,rfl⟩,e⟩
  have ni : negI∈H := ⟨s^4,(map_pow ..).trans (elements _ four)⟩
  have k2 : 2≤Nat.card φ.ker := by
    let v : φ.ker := ⟨⟨negI,ni⟩,(scalarKer _).mpr (Or.inr rfl)⟩
    have nz : v≠1 := fun e => negI_ne (congrArg (fun k : φ.ker => k.val.val) e)
    let f (b : Bool) : φ.ker := if b then v else 1
    have inj : Function.Injective f := by intro a b eq; cases a <;> cases b <;> simp_all [f]
    simpa only [show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card]; decide]
      using Nat.card_le_card_of_injective f inj
  have mc := Subgroup.card_ker_mul_card_of_surjective onto
  have c24 : Nat.card (Equiv.Perm (Fin 4))=24 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm]; decide
  rw [c24] at mc; have div := H.index_mul_card; rw [sz] at div
  have le : Nat.card H≤48 := (sz ▸ H.card_le_card_group)
  have eq : Nat.card H=48 := by omega
  rw [eq] at div
  exact ⟨MonoidHom.range_eq_top.mp (Subgroup.index_eq_one.mp (by omega : H.index=1)),sur⟩

public abbrev K := AlgebraicClosure ℚ
public abbrev GG := Field.absoluteGaloisGroup ℚ
noncomputable local instance decClosure : DecidableEq K := Classical.decEq _
private abbrev Pt := (A⁄K).Point
public abbrev Coord := Vec ≃ₗ[F] torsionPts A 3
private def P (e : Coord) (v : Vec) : Pt := (e v).val
private lemma injP (e : Coord) : Function.Injective (P e) := fun _ _ h => e.injective
    (Subtype.ext h)
private lemma pnz (e : Coord) {v : Vec} (h : v ≠ 0) : P e v ≠ 0 := fun w => h ((injP e) (w.trans
    (congrArg Subtype.val (map_zero e)).symm))
private noncomputable def coordinate (b : Bool) : Pt → K
  | .zero => 0
  | .some x y _ => if b then y else x
private lemma xNeg (P : Pt) : coordinate false (-P)=coordinate false P := by cases P <;> rfl
private lemma cMap (b : Bool) (g : GG) (P : Pt) : coordinate b (galPointHom A g
    P)=galAlgEquiv g (coordinate b P) := by
  cases P with
  | zero => exact (map_zero (galAlgEquiv g)).symm
  | some x y h => cases b <;> rfl
private lemma sameXY {P Q : Pt} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : coordinate false P = coordinate false Q)
    (hy : coordinate true P = coordinate true Q) : P = Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h => cases Q with
    | zero => exact (hq rfl).elim
    | some X Y H => exact (Point.some.injEq ..).mpr ⟨hx,hy⟩
private lemma sameX {P Q : Pt} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : coordinate false P = coordinate false Q) :
    P=Q ∨ P= -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h => cases Q with
    | zero => exact (hq rfl).elim
    | some X Y H =>
      change x=X at hx; rcases Y_eq_of_X_eq h.1 H.1 hx with v|v
      · exact Or.inl ((Point.some.injEq ..).mpr ⟨hx,v⟩)
      · exact Or.inr (by rw [Point.neg_some,Point.some.injEq]; exact ⟨hx,v⟩)
/-- The abscissa of a point spanning each ternary torsion line. -/
public noncomputable def xr (e : Coord) (i : Fin 4) := coordinate false (P e (rep i))
private lemma lineInj (e : Coord) : Function.Injective (xr e) := by
  intro i j h
  have nz (k : Fin 4) : P e (rep k)≠0 := pnz e ((by decide +kernel : ∀ k : Fin 4,rep k≠0) k)
  have test := (by decide +kernel : ∀ i j : Fin 4,rep i=rep j ∨ rep i= -rep j → i=j) i j
  apply test; rcases sameX (nz i) (nz j) h with v|v
  · exact Or.inl (injP e v)
  · apply Or.inr; apply injP e; exact v.trans (congrArg Subtype.val (map_neg e (rep j))).symm
private lemma psiRoot (e : Coord) (i : Fin 4) : xr e i∈(quart ℚ).rootSet K := by
  have hdeg : (quart ℚ).natDegree=4 := by unfold quart; compute_degree!
  have neq : quart ℚ≠0 := fun z => by simp [z] at hdeg
  rw [mem_rootSet_of_ne neq]; let Q := P e (rep i); change aeval (coordinate false Q) _=0
  have nz : Q≠0 := pnz e ((by decide +kernel : ∀ k : Fin 4,rep k≠0) i)
  have hz : (3:ℕ) • Q=0 := (mem_torsionPts_iff A 3).mp (e (rep i)).prop
  revert nz hz; cases Q with
  | zero => intro nz; exact (nz rfl).elim
  | some x y h =>
    intro _ hz
    have elA : A.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (by decide +kernel))
    have hit : (3:ℤ) • Point.some x y h=0 := (natCast_zsmul (Point.some x y h) 3).trans hz
    have zeroPsi := (Point.smul_some_eq_zero_iff (A⁄K) h 3).mp hit
    have w := (A⁄K).evalEval_ψ_sq h.1 3
    rw [zeroPsi,zero_pow (by decide : 2≠0),WeierstrassCurve.ΨSq_three,eval_pow] at w
    have w := sq_eq_zero_iff.mp w.symm
    change aeval x (quart ℚ)=0; rw [←division,←eval_map_algebraMap,←WeierstrassCurve.map_Ψ₃]
    exact w
private lemma roots (e : Coord) : Set.range (xr e)=(quart ℚ).rootSet K := by
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨i,rfl⟩; exact psiRoot e i
  · rw [Set.ncard_range_of_injective (lineInj e),Nat.card_fin]
    exact (Polynomial.ncard_rootSet_le _ _).trans (by unfold quart; compute_degree!)
  · exact Set.toFinite _
/-- The action on the geometric torsion in the specified basis. -/
public def Compatible (e : Coord) (r : GG →* Units3) := ∀ g v,
  e ((r g).val.mulVec v)=galLinearMap A 3 g (e v)
private lemma xperm (r : GG →* Units3) (e : Coord) (compat : Compatible e r) (g : GG) (i : Fin 4) :
    galAlgEquiv g (xr e i)=xr e (perm (r g) i) := by
  have eq := congrArg Subtype.val (compat g (rep i)); rw [galLinearMap_apply] at eq
  have n := nonzero (r g) ((by decide +kernel : ∀ k : Fin 4,rep k≠0) i)
  have signs := (by decide +kernel : ∀ x : Vec,x≠0 → x=rep (which x) ∨ x= -rep (which x)) _ n
  change galAlgEquiv g (coordinate false (P e (rep i)))=_; rw [←cMap]
  change coordinate false ((galLinearMap A 3 g (e (rep i))).val)=_
  rw [←compat]; rcases signs with z|z
  · exact congrArg (fun v => coordinate false (P e v)) z
  · rw [z,map_neg]; exact xNeg _
/-- The field of all torsion coordinates in the algebraic closure. -/
public noncomputable def fullField (e : Coord) := IntermediateField.adjoin ℚ (Set.range
    (fun q : Bool×Vec => coordinate q.1 (P e q.2)))
/-- The splitting field within the algebraic closure generated by the roots of the division
  quartic. -/
public noncomputable def xField := IntermediateField.adjoin ℚ ((quart ℚ).rootSet K)
/-- The separable embedding formula counts distinct simultaneous conjugates of a finite
  family of generators. -/
public def OrbitDegree := ∀ {ι : Type} [Finite ι] (a : ι → K), Module.finrank ℚ
    (IntermediateField.adjoin ℚ (Set.range a)) = Nat.card (Set.range (fun g : GG => fun
      (i : ι) => galAlgEquiv g (a i)))
private lemma degrees (r : GG →* Units3) (e : Coord) (comp : Compatible e r) (deg : OrbitDegree)
    (full : Function.Surjective r) (proj : Function.Surjective (perm.comp r)) :
    Module.finrank ℚ (fullField e)=48 ∧ Module.finrank ℚ xField=24 := by
  classical
  let xy (M : Units3) (q : Bool×Vec) := coordinate q.1 (P e (M.val.mulVec q.2))
  have xyinj : Function.Injective xy := by
    intro a b h; apply Units.ext; apply Matrix.mulVec_injective; funext v; by_cases z : v=0
    · simp [z]
    · apply injP e; apply sameXY (pnz e (nonzero a z)) (pnz e (nonzero b z))
      · exact congrFun h (false,v)
      · exact congrFun h (true,v)
  let x (π : Equiv.Perm (Fin 4)) (i : Fin 4) := xr e (π i)
  have xinj : Function.Injective x := fun _ _ h => Equiv.ext (fun i => lineInj e (congrFun h i))
  constructor
  · rw [fullField,deg _]
    have eq : (fun (g : GG) (q : Bool×Vec) => galAlgEquiv g (coordinate q.1 (P e q.2)))=xy ∘ r := by
      funext g q; dsimp only [Function.comp_def,xy]; rw [←cMap]
      exact congrArg (coordinate q.1) (congrArg Subtype.val (comp g q.2)).symm
    rw [eq,full.range_comp,Nat.card_range_of_injective xyinj,sz]
  · rw [xField,←roots e,deg _]
    have eq : (fun (g : GG) (i : Fin 4) => galAlgEquiv g (xr e i))=x ∘ (perm.comp r) := by
      funext g i; exact xperm r e comp g i
    rw [eq,proj.range_comp,Nat.card_range_of_injective xinj,Nat.card_eq_fintype_card,
      Fintype.card_perm]; decide

private lemma histogram (onto : Function.Surjective perm) (j : Fin 5) :
    Nat.card {M : Units3 // (perm M).cycleType=cycs j}=(![2,12,6,16,12]:Fin 5→ℕ) j := by
  classical
  let X := {π : Equiv.Perm (Fin 4) // π.cycleType=cycs j}
  let Y := {M : Units3 // (perm M).cycleType=cycs j}
  let fibers (x : X) := {M : Units3 // perm M=x.val}
  let eq : Y ≃ Σ x : X,fibers x := {
    toFun := fun M => ⟨⟨perm M.val,M.prop⟩,M.val,rfl⟩
    invFun := fun ⟨π,M⟩ => ⟨M.val,M.prop.symm ▸ π.prop⟩
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨⟨π,h⟩,M,e⟩; change perm M=π at e; subst π; rfl }
  have fact := Subgroup.card_ker_mul_card_of_surjective onto
  have c24 : Nat.card (Equiv.Perm (Fin 4))=24 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm]; decide
  rw [c24,sz] at fact; have two : Nat.card perm.ker=2 := by omega
  have f (x : X) : Nat.card (fibers x)=2 := (Nat.card_congr
    (MonoidHom.fiberEquivKerOfSurjective onto x.val)).trans two
  have c := permCount j; change Nat.card X=_ at c
  change Nat.card Y=_; rw [Nat.card_congr eq,Nat.card_sigma]
  simp only [f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,c]
  fin_cases j <;> decide
private lemma liftOrder (M : Units3) (h : (perm M).cycleType = {4}) :
    orderOf M=8 ∧ (M^4).val= -1 := by
  have e := elements M h
  have sq : negI^2=1 := by apply Units.ext; decide +kernel
  have pw : M^8=1 := by rw [show 8=4*2 by decide,pow_mul,e,sq]
  have dv := orderOf_dvd_of_pow_eq_one pw
  have nd : ¬orderOf M∣4 := fun z => negI_ne (e.symm.trans (orderOf_dvd_iff_pow_eq_one.mp z))
  have le := Nat.le_of_dvd (by decide : 0<8) dv
  have only : ∀ n : Fin 9,n.val∣8 → ¬n.val∣4 → n.val=8 := by decide
  exact ⟨only ⟨orderOf M,Nat.lt_succ_of_le le⟩ dv nd,congrArg Units.val e⟩
end ElevenTernary
open ElevenTernary

/-- **The ternary division field and four torsion lines at conductor eleven.**
On A: y²+y=x³−x² the x-coordinates of the nonzero points of order 3 are precisely the
roots of 3X⁴−4X³+3X−1. There are four distinct roots: the nonzero points occur in pairs
P,−P, each spanning a line over 𝔽₃. At 2 the quartic reduces to the irreducible X⁴+X+1.
At 7 it becomes 3(X+5)(X³+3X²+6X+6), with irreducible cubic. Frobenius therefore gives
a four-cycle and a three-cycle, forcing S₄ on the lines. Frobenius at 2 has trace −2
and determinant 2, hence characteristic polynomial T²+2T+2. In GL₂(𝔽₃) a lift of the
four-cycle has fourth power −I. The image on all the points is the full group of order
48; its action on the four abscissas has kernel {I,−I}. The full three-division field
has degree 48 and the splitting field of the quartic has degree 24.

Among the 48 matrices the counts with permutation types 1⁴, 1²2, 2², 13 and 4 on the
lines are 2,12,6,16,12. These are counts in the finite group, not prime densities.
Inputs are coordinates on the geometric three-torsion, good-prime Frobenius on the
roots, and the separable embedding formula for the degree of a field of generators.
Modularity identifies the curve with the level-eleven newform; no residual image or
field degree is assumed.

Source: Kenneth Ribet, *Galois representations and modular forms*,
[§§5–6, pp. 10–13](https://arxiv.org/pdf/math/9503219#page=11). The ternary division
fields and the finite permutation counts here are derived from that example. -/
public theorem the_ternary_division_field_and_four_torsion_lines_at_conductor_eleven
    (e : Coord) (r : GG →* Units3) (comp : Compatible e r) (frob : FrobeniusFactors r)
    (deg : OrbitDegree) : Function.Surjective r ∧ Function.Surjective (perm.comp r) ∧
    Module.finrank ℚ (fullField e)=48 ∧ Module.finrank ℚ xField=24 ∧
    Set.range (xr e)=(quart ℚ).rootSet K ∧ Function.Injective (xr e) ∧
    (∀ M : Units3,(perm M).cycleType={4} → orderOf M=8 ∧ (M^4).val= -1) ∧
    (∀ M : Units3,perm M=1 ↔ M.val=1 ∨ M.val= -1) ∧
    ∀ j : Fin 5,Nat.card {M : Units3 // (perm M).cycleType=cycs j}=(![2,12,6,16,12]:Fin 5→ℕ) j := by
  obtain ⟨full,proj⟩ := actions r frob; obtain ⟨a,b⟩ := degrees r e comp deg full proj
  exact ⟨full,proj,a,b,roots e,lineInj e,liftOrder,scalarKer,
    histogram (fun y => by obtain ⟨s,v⟩ := proj y; exact ⟨r s,v⟩)⟩
end MetaMathlibExt
