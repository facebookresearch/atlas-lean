/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ChebyshevCensus
open Finset Function Polynomial
/-- The quadratic Chebyshev map in the trace normalization. -/
@[expose] public def T {F : Type*} [Ring F] (x : F) := x^2-2
/-- Trace coordinate on a nonzero element. -/
@[expose] public def tr {F : Type*} [Field F] (x : F) := x+x⁻¹
private lemma traceEq {F : Type*} [Field F] (u v : F) (un : u ≠ 0) (vn : v ≠ 0) :
    tr u=tr v ↔ u=v ∨ u=v⁻¹ := by
  constructor
  · intro eq; unfold tr at eq; field_simp [un,vn] at eq
    have h : (u-v)*(u*v-1)=0 := by linear_combination eq
    rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · right; apply mul_right_cancel₀ vn; rw [inv_mul_cancel₀ vn]; linear_combination h
  · rintro (rfl|rfl) <;> simp [tr,add_comm]
private lemma semiconj {F : Type*} [Field F] (u : F) (un : u ≠ 0) (n : ℕ) :
    T^[n] (tr u)=tr (u^(2^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,pow_succ, pow_mul]; unfold T tr
                 have nz := pow_ne_zero (2^n) un; field_simp; ring
/-- Returning after n preliminary steps and k further steps. -/
@[expose] public def Returns {F : Type*} [Field F] (x : F) (n k : ℕ) := T^[n+k] x=T^[n] x
/-- Least tail followed by least positive period. -/
public def Exact {F : Type*} [Field F] (x : F) (a k : ℕ) :=
  0<k ∧ Returns x a k ∧ (∀ n j,0<j → Returns x n j → a≤n) ∧
    ∀ j,0<j → Returns x a j → k≤j
private lemma powTest {F : Type*} [Field F] (u : F) (un : u ≠ 0) (n k : ℕ) :
    Returns (tr u) n k ↔ orderOf u∣2^n*(2^k-1) ∨ orderOf u∣2^n*(2^k+1) := by
  rw [Returns,semiconj u un,semiconj u un,traceEq _ _ (pow_ne_zero _ un) (pow_ne_zero _ un)]
  have h : 2^(n+k)=2^n*(2^k-1)+2^n := by
    have t : 2^k-1+1=2^k := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
    rw [pow_add,←Nat.mul_succ, Nat.succ_eq_add_one,t]
  constructor
  · rintro (e|e)
    · left; apply orderOf_dvd_of_pow_eq_one; rw [h,pow_add] at e
      exact mul_right_cancel₀ (pow_ne_zero _ un) (e.trans (one_mul _).symm)
    · right; apply orderOf_dvd_of_pow_eq_one
      rw [mul_add,mul_one,←pow_add,pow_add,e,inv_mul_cancel₀ (pow_ne_zero _ un)]
  · rintro (d|d)
    · rw [h,pow_add,orderOf_dvd_iff_pow_eq_one.mp d,one_mul]; exact Or.inl rfl
    · right; apply mul_right_cancel₀ (pow_ne_zero (2^n) un); rw [inv_mul_cancel₀ (pow_ne_zero _ un)]
      rw [←pow_add]; apply orderOf_dvd_iff_pow_eq_one.mp
      simpa only [mul_add,mul_one,pow_add] using d
/-- The odd part after removing every factor two. -/
@[expose] public def oddPart (m : ℕ) := m/2^(m.factorization 2)
/-- The two signed residue conditions for an odd part s. -/
@[expose] public def signs (s k : ℕ) := s∣2^k-1 ∨ s∣2^k+1
private lemma splitOrder {m : ℕ} (hm : m ≠ 0) :
    2^(m.factorization 2)*oddPart m=m ∧ (oddPart m).Coprime 2 := by
  exact ⟨Nat.mul_div_cancel' (Nat.ordProj_dvd m 2),(Nat.coprime_ordCompl Nat.prime_two hm).symm⟩
private lemma strip {a s n r : ℕ} (hs : s.Coprime 2) (hr : r.Coprime 2) :
    2^a*s∣2^n*r ↔ a≤n ∧ s∣r := by
  constructor
  · intro h; have p := (dvd_mul_right (2^a) s).trans h
    have e := (hr.symm.pow_left a).dvd_mul_right.mp p
    exact ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp e,
      (hs.pow_right n).dvd_mul_left.mp ((dvd_mul_left s (2^a)).trans h)⟩
  · rintro ⟨le,d⟩; exact Nat.mul_dvd_mul (pow_dvd_pow _ le) d
private lemma returnFormula {F : Type*} [Field F] (u : F) (un : u ≠ 0) (m : ℕ)
    (o : orderOf u = m) (hm : m ≠ 0) (n k : ℕ) (hk : 0 < k) :
    Returns (tr u) n k ↔ m.factorization 2≤n ∧ signs (oddPart m) k := by
  obtain ⟨eq,hs⟩ := splitOrder hm
  have even : 2∣2^k := dvd_pow_self _ hk.ne'
  have po : 0<2^k := by positivity
  have minus : (2^k-1).Coprime 2 := Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; omega)
  have plus : (2^k+1).Coprime 2 := Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; omega)
  have test (r : ℕ) (hr : r.Coprime 2) := strip (a:=m.factorization 2) (n:=n) hs hr
  rw [eq] at test
  rw [powTest u un,o,test _ minus,test _ plus]; unfold signs; tauto
private lemma existSign (s : ℕ) (hs : s.Coprime 2) : ∃ k, 0<k ∧ signs s k := by
  have nz : s≠0 := by rintro rfl; norm_num at hs
  have q := Nat.ModEq.pow_totient hs.symm
  refine ⟨s.totient,Nat.totient_pos.mpr (Nat.pos_of_ne_zero nz),Or.inl ?_⟩
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp q.symm
private instance decSigns (s k : ℕ) : Decidable (signs s k) := by unfold signs; infer_instance
/-- Least positive signed order of 2 for the odd part of m. -/
public noncomputable def length (m : ℕ) : ℕ :=
  if h : m=0 then 0 else Nat.find (existSign _ (splitOrder h).2)
private lemma lenSpec {m : ℕ} (nz : m ≠ 0) : 0<length m ∧ signs (oddPart m) (length m) := by
  rw [length,dite_eq_right nz]; exact Nat.find_spec (existSign _ (splitOrder nz).2)
private lemma lenMin {m : ℕ} (nz : m ≠ 0) {k : ℕ}
    (h : 0 < k ∧ signs (oddPart m) k) : length m ≤ k := by
  rw [length,dite_eq_right nz]; exact Nat.find_min' _ h
private lemma exactFormula {F : Type*} [Field F] (u : F) (un : u ≠ 0) (m : ℕ) (o : orderOf u = m)
    (nz : m ≠ 0) (a k : ℕ) : Exact (tr u) a k ↔ a = m.factorization 2 ∧ k = length m := by
  have l := lenSpec nz; have rf := returnFormula u un m o nz
  have ret := (rf _ _ l.1).mpr ⟨le_rfl,l.2⟩
  constructor
  · rintro ⟨pos,r,tail,per⟩; obtain ⟨lt,sg⟩ := (rf _ _ pos).mp r
    have e := le_antisymm (tail _ _ l.1 ret) lt; subst a
    exact ⟨rfl,le_antisymm (per _ l.1 ret) (lenMin nz ⟨pos,sg⟩)⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨l.1,ret,fun n j hj r => ((rf n j hj).mp r).1,
      fun j hj r => lenMin nz ⟨hj,((rf _ _ hj).mp r).2⟩⟩

/-- Distinct possible orders of nonzero elements above a trace in the base field. -/
@[expose] public def orders (q : ℕ) := (q-1).divisors ∪ (q+1).divisors
/-- Number of inversion orbits of elements of order m. -/
@[expose] public def weight (m : ℕ) := if m≤2 then 1 else m.totient/2
section Field
variable (K : Type*) [Field K] [Fintype K]
private abbrev L := AlgebraicClosure K
private noncomputable abbrev emb := algebraMap K (L K)
private lemma fixed (z : L K) : z^(Fintype.card K)=z ↔ ∃ x : K,emb K x=z := by
  classical
  let q := Fintype.card K; let P : K[X] := X^q-X
  have qp : 1<q := Fintype.one_lt_card
  have pn : P≠0 := X_pow_sub_X_ne_zero qp
  have split : P.Splits := by
    simpa [P,q] using (FiniteField.isSplittingField_sub K K).splits'
  have m := split.roots_map (emb K); have h : (P.map (emb K)).IsRoot z ↔ z^q=z := by
    simp [P,IsRoot,sub_eq_zero]
  rw [←h,←mem_roots (map_ne_zero pn),m,Multiset.mem_map]
  simp [P,q,FiniteField.roots_X_pow_card_sub_X]
private lemma frobTrace (u : L K) : (tr u)^(Fintype.card K)=tr (u^(Fintype.card K)) := by
  let F := FiniteField.frobeniusAlgHom K (L K)
  change F (u+u⁻¹)=F u+(F u)⁻¹; rw [map_add,map_inv₀]
private lemma eligible (u : L K) (un : u ≠ 0) :
    (∃ x : K,emb K x=tr u) ↔ orderOf u∈orders (Fintype.card K) := by
  have qp : 1<Fintype.card K := Fintype.one_lt_card
  have pred : Fintype.card K-1+1=Fintype.card K := Nat.sub_add_cancel qp.le
  rw [←fixed,frobTrace,traceEq _ _ (pow_ne_zero _ un) un]; unfold orders
  simp only [mem_union,Nat.mem_divisors,orderOf_dvd_iff_pow_eq_one]
  have e : u^(Fintype.card K)=u^(Fintype.card K-1)*u := by rw [←pow_succ,pred]
  constructor
  · rintro (h|h)
    · left; refine ⟨?_,by omega⟩; apply mul_right_cancel₀ un; rw [←e,h,one_mul]
    · right; refine ⟨?_,by omega⟩; rw [pow_succ,h,inv_mul_cancel₀ un]
  · rintro (h|h)
    · left; rw [e,h.1,one_mul]
    · right; apply mul_right_cancel₀ un; rw [←pow_succ,h.1,inv_mul_cancel₀ un]
omit [Fintype K] in
private lemma existsLift (x : K) : ∃ u : L K,u≠0 ∧ tr u=emb K x := by
  let P : (L K)[X] := X^2-C (emb K x)*X+1
  have deg : P.natDegree=2 := by unfold P; compute_degree!
  obtain ⟨u,h⟩ := IsAlgClosed.exists_root P
    (degree_ne_of_natDegree_ne (show P.natDegree≠0 by omega))
  have eq : u^2-emb K x*u+1=0 := by simpa [P,IsRoot] using h
  have nz : u≠0 := by intro e; simp [e] at eq
  refine ⟨u,nz,?_⟩; unfold tr; field_simp; linear_combination eq
private noncomputable def lift (x : K) := (existsLift K x).choose
omit [Fintype K] in
private lemma liftSpec (x : K) : lift K x≠0 ∧ tr (lift K x)=emb K x := (existsLift K x).choose_spec
/-- Multiplicative order of a root of U²−xU+1; inverse roots have the same order. -/
public noncomputable def index (x : K) := orderOf (lift K x)
omit [Fintype K] in
private lemma indexOf (x : K) (u : L K) (un : u ≠ 0)
    (h : tr u = emb K x) : index K x = orderOf u := by
  have eq := (traceEq _ _ (liftSpec K x).1 un).mp ((liftSpec K x).2.trans h.symm)
  unfold index; rcases eq with eq|eq
  · rw [eq]
  · rw [eq]; let v : (L K)ˣ := Units.mk0 u un
    exact (orderOf_units (y:=v⁻¹)).trans ((orderOf_inv v).trans (orderOf_units (y:=v)).symm)
private lemma indexMem (x : K) : index K x∈orders (Fintype.card K) :=
  (eligible K _ (liftSpec K x).1).mp ⟨x,(liftSpec K x).2.symm⟩
private lemma nzOrder (m : ℕ) (mem : m ∈ orders (Fintype.card K)) : m ≠ 0 ∧ (m:K) ≠ 0 := by
  let q := Fintype.card K; have qp : 1<q := Fintype.one_lt_card
  have cast : (q:K)=0 := FiniteField.cast_card_eq_zero K
  rcases mem_union.mp mem with a|a <;> obtain ⟨⟨j,e⟩,nz⟩ := Nat.mem_divisors.mp a
  · constructor
    · intro h; simp [h] at e; omega
    · have z := congrArg (Nat.cast : ℕ → K) e
      rw [Nat.cast_sub qp.le,Nat.cast_one,cast,Nat.cast_mul] at z
      intro h; simp [h] at z
  · constructor
    · intro h; simp [h] at e
    · have z := congrArg (Nat.cast : ℕ → K) e
      rw [Nat.cast_add_one,cast,Nat.cast_mul] at z; intro h; simp [h] at z
private lemma slice (m : ℕ) (mem : m ∈ orders (Fintype.card K)) :
    Nat.card {x : K // index K x=m}=weight m := by
  classical
  obtain ⟨mn,mc⟩ := nzOrder K m mem; let instNZ : NeZero (m:K) := ⟨mc⟩
  let P := primitiveRoots m (L K); let S := P.image tr
  have root (u : L K) : u∈P ↔ IsPrimitiveRoot u m := mem_primitiveRoots mn.bot_lt
  have eqS (z : L K) : z∈S ↔ ∃ x : K,index K x=m ∧ emb K x=z := by
    constructor
    · intro h; obtain ⟨u,hu,rfl⟩ := mem_image.mp h; have prim := (root u).mp hu
      have ne := prim.ne_zero mn; have ord := IsPrimitiveRoot.iff_orderOf.mp prim
      obtain ⟨x,e⟩ := (eligible K u ne).mpr (ord ▸ mem)
      exact ⟨x,(indexOf K x u ne e.symm).trans ord,e⟩
    · rintro ⟨x,h,rfl⟩
      exact mem_image.mpr ⟨lift K x,(root _).mpr (IsPrimitiveRoot.iff_orderOf.mpr h),
        (liftSpec K x).2⟩
  let e : {x : K // index K x=m} ≃ ↥S := Equiv.ofBijective
    (fun x => (⟨emb K x.val,(eqS _).mpr ⟨x.val,x.prop,rfl⟩⟩ : ↥S))
    ⟨fun _ _ h => Subtype.ext ((emb K).injective (congrArg Subtype.val h)),by
      rintro ⟨z,h⟩; obtain ⟨x,hx,rfl⟩ := (eqS z).mp h; exact ⟨⟨x,hx⟩,rfl⟩⟩
  have fiber (z : L K) (hz : z∈S) : (P.filter fun u => tr u=z).card=if m∣2 then 1 else 2 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz; have prim := (root u).mp hu; have un := prim.ne_zero mn
    have setEq : P.filter (fun w => tr w=tr u)={u,u⁻¹} := by
      ext w; simp only [mem_filter,mem_insert,mem_singleton]; constructor
      · rintro ⟨v,h⟩; exact (traceEq _ _ ((root w).mp v |>.ne_zero mn) un).mp h
      · rintro (rfl|rfl)
        · exact ⟨hu,rfl⟩
        · exact ⟨(root _).mpr prim.inv,by simp [tr,add_comm]⟩
    have invEq : u=u⁻¹ ↔ m∣2 := by
      rw [←IsPrimitiveRoot.iff_orderOf.mp prim,orderOf_dvd_iff_pow_eq_one,pow_two]
      constructor
      · intro h; conv_lhs => lhs; rw [h]
        exact inv_mul_cancel₀ un
      · intro h; apply mul_right_cancel₀ un; rw [h,inv_mul_cancel₀ un]
    rw [setEq]; by_cases h : m∣2
    · rw [ite_eq_left h,←invEq.mpr h]; simp
    · simp [h,mt invEq.mp h]
  have count := card_eq_sum_card_image tr P
  change P.card=∑ z∈S,(P.filter fun u => tr u=z).card at count
  rw [sum_congr rfl fiber] at count
  obtain ⟨v,hv⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (L K) m
  rw [show P.card=m.totient from hv.card_primitiveRoots,sum_const,nsmul_eq_mul] at count
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]; unfold weight
  by_cases h : m∣2
  · rw [ite_eq_left h] at count
    rcases (Nat.dvd_prime Nat.prime_two).mp h with rfl|rfl <;> simpa using count.symm
  · rw [ite_eq_right h] at count; have big : ¬m≤2 := by intro le; interval_cases m <;> simp_all
    rw [ite_eq_right big,count,Nat.mul_div_cancel _ (by decide)]; rfl

omit [Fintype K] in
private lemma liftExact [Finite K] (x : K) (a k : ℕ) : Exact x a k ↔
    a=(index K x).factorization 2 ∧ k=length (index K x) := by
  let fintype : Fintype K := Fintype.ofFinite K
  let u := lift K x; have sp := liftSpec K x
  have mapIter (n : ℕ) : (emb K) (T^[n] x)=T^[n] (emb K x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply']; simp [T,map_ofNat,ih]
  have ret (n j : ℕ) : Returns (tr u) n j ↔ Returns x n j := by
    unfold Returns; rw [sp.2,←mapIter,←mapIter]; exact (emb K).injective.eq_iff
  have ex : Exact (tr u) a k ↔ Exact x a k := by unfold Exact; simp only [ret]
  rw [←ex]; exact exactFormula u sp.1 _ rfl (nzOrder K _ (indexMem K x)).1 _ _
/-- The multiset of tail and period pairs, with one contribution per distinct order. -/
public noncomputable def census (q : ℕ) : Multiset (ℕ × ℕ) :=
  ∑ m∈orders q,Multiset.replicate (weight m) (m.factorization 2,length m)
private lemma sumCount (a k : ℕ) :
    Nat.card {x : K // Exact x a k}=(census (Fintype.card K)).count (a,k) := by
  classical
  let S := univ.filter fun x : K => Exact x a k
  have eq : Nat.card {x : K // Exact x a k}=S.card := by
    simp [S,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [eq,card_eq_sum_card_fiberwise (f:=index K) (t:=orders (Fintype.card K))
    (fun x _ => indexMem K x)]
  let cnt : Multiset (ℕ × ℕ) →+ ℕ := ⟨⟨Multiset.count (a,k),rfl⟩,Multiset.count_add _⟩
  change _=cnt (census _); rw [census,map_sum]; apply sum_congr rfl; intro m hm
  change _=Multiset.count _ (Multiset.replicate _ _); rw [Multiset.count_replicate]
  by_cases h : (m.factorization 2,length m)=(a,k)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; rw [ite_eq_left rfl]
    have eqS : S.filter (fun x => index K x=m)=univ.filter (fun x : K => index K x=m) := by
      ext x; simp only [S,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]; intro e
      exact (liftExact K ..).mpr ⟨e ▸ rfl,e ▸ rfl⟩
    rw [eqS]; simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using slice K m hm
  · rw [ite_eq_right h]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    intro x hx; obtain ⟨hx,e⟩ := mem_filter.mp hx
    have h' := (liftExact K ..).mp ((mem_filter.mp hx).2)
    exact h (Prod.ext (e ▸ h'.1.symm) (e ▸ h'.2.symm))
private lemma torus (u : L K) (odd : Odd (Fintype.card K)) :
    (u^(Fintype.card K-1)=1 ∧ u^(Fintype.card K+1)=1) ↔ u=1 ∨ u= -1 := by
  have eq : Fintype.card K+1=(Fintype.card K-1)+2 := by have le := Fintype.one_lt_card (α:=K); omega
  constructor
  · rintro ⟨a,b⟩; rw [eq,pow_add,a,one_mul] at b; exact sq_eq_one_iff.mp b
  · rintro (rfl|rfl)
    · simp
    · obtain ⟨m,hm⟩ := odd; rw [hm]
      simp [show 2*m+1-1=2*m by omega,show 2*m+1+1=2*(m+1) by omega,pow_mul]
private lemma torusSizes (q : ℕ) (hq : q = Fintype.card K) :
    Nat.card (rootsOfUnity (q-1) (L K))=q-1 ∧ Nat.card (rootsOfUnity (q+1) (L K))=q+1 := by
  have size (m : ℕ) (h : m∈orders (Fintype.card K)) : Nat.card (rootsOfUnity m (L K))=m := by
    obtain ⟨mn,cn⟩ := nzOrder K m h; let nm : NeZero m := ⟨mn⟩; let nc : NeZero (m:K) := ⟨cn⟩
    obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (L K) m
    exact hu.card_rootsOfUnity
  subst q; have two := Fintype.one_lt_card (α:=K); constructor <;> apply size
  · exact mem_union_left _ (Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)
  · exact mem_union_right _ (Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)
end Field
private def smallLen : Fin 19 → ℕ := ![0,1,1,1,1,2,1,3,1,3,2,5,1,6,3,4,1,4,3]
private lemma shortLen (m : Fin 19) : length m=smallLen m := by
  by_cases h : m.val=0
  · have e : m=0 := Fin.ext h; subst m; simp [length,smallLen]
  have c := (by decide +kernel : ∀ i : Fin 19,i.val≠0 → 0<smallLen i ∧
    signs (oddPart i.val) (smallLen i) ∧
    ∀ k : Fin (smallLen i),0<k.val → ¬signs (oddPart i.val) k.val) m h
  refine le_antisymm (lenMin h ⟨c.1,c.2.1⟩) (le_of_not_gt ?_); intro lt
  have sp := lenSpec h; exact c.2.2 ⟨length m,lt⟩ sp.1 sp.2
private def numerical (q : ℕ) :=
  ∑ m∈orders q,Multiset.replicate (weight m) (m.factorization 2,
    smallLen ⟨m%19,Nat.mod_lt _ (by decide)⟩)
private lemma compute (q : ℕ) (small : q ≤ 17) : census q = numerical q := by
  unfold census numerical; apply sum_congr rfl; intro m h
  have le : m<19 := by
    rcases mem_union.mp h with h|h <;> obtain ⟨d,n⟩ := Nat.mem_divisors.mp h <;>
      have e := Nat.le_of_dvd n.bot_lt d <;> omega
  have i : (⟨m%19,Nat.mod_lt _ (by decide)⟩ : Fin 19)=⟨m,le⟩ := Fin.ext (Nat.mod_eq_of_lt le)
  rw [i,←shortLen]
/-- The abstract census specialized to eleven or seventeen, including all nonzero multiplicities. -/
@[expose] public def sample (b : Bool) : Multiset (ℕ × ℕ) :=
  if b then Multiset.ofList [(0,1),(0,1),(0,3),(0,3),(0,3),(1,1),(1,1),(1,3),(1,3),(1,3),
    (2,1),(3,1),(3,1),(4,1),(4,1),(4,1),(4,1)]
  else Multiset.ofList [(0,1),(0,1),(0,2),(0,2),(1,1),(1,1),(1,2),(1,2),(2,1),(2,1),(2,1)]
end ChebyshevCensus
open ChebyshevCensus Function Finset

/-- **Exact tail lengths and periods of the quadratic Chebyshev map over finite fields.**
For T(x)=x²−2 over the finite field of odd order q, take a root u of U²−xU+1=0.
Then x=u+u⁻¹ and T(x)=u²+u⁻². Frobenius either fixes u or sends it to u⁻¹. Thus u lies in
the split group u^(q−1)=1 or the norm-one group u^(q+1)=1, in the quadratic extension.
Their orders are q−1 and q+1, and their intersection is {1,−1}. Each affine trace has just
the two inverse lifts, except when these coincide. If m is the order of u, write m=2ᵃs with
s odd, and let k be the least positive integer with s dividing 2ᵏ−1 or 2ᵏ+1. Then x has
exact tail a and exact period k. In particular k=1 for s=1. Each distinct divisor m of q−1
or q+1 contributes φ(m)/2 points when m>2 and one point when m=1 or 2.
At q=11 the pairs (0,1),(0,2),(1,1),(1,2),(2,1) have counts 2,2,2,2,3.
At q=17 the pairs (0,1),(0,3),(1,1),(1,3),(2,1),(3,1),(4,1) have counts 2,3,2,3,1,2,4.
These are affine counts; infinity supplies one more fixed point on the projective line.

Source: posed as an exercise in J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona
Winter School 2010,
[§3, Exercise G, p. 8](https://swc-math.github.io/aws/2010/2010SilvermanNotes.pdf#page=8) and
[Appendix A, Project I, p. 36](https://swc-math.github.io/aws/2010/2010SilvermanNotes.pdf#page=36).
The trace identity gives the finite-field counts here. -/
public theorem exact_tail_lengths_and_periods_of_the_quadratic_chebyshev_map_over_finite_fields :
    (∀ (K : Type) [Field K] [Fintype K],Odd (Fintype.card K) →
      let q := Fintype.card K; let L := AlgebraicClosure K
      (Nat.card (rootsOfUnity (q-1) L)=q-1 ∧ Nat.card (rootsOfUnity (q+1) L)=q+1) ∧
      (∀ u : L,(u^(q-1)=1 ∧ u^(q+1)=1) ↔ u=1 ∨ u= -1) ∧
      (∀ u v : L,u≠0 → v≠0 → (tr u=tr v ↔ u=v ∨ u=v⁻¹)) ∧
      (∀ x : K,∃ u : L,u≠0 ∧ tr u=algebraMap K L x ∧ orderOf u=index K x ∧
        (∀ n,T^[n] (tr u)=tr (u^(2^n)))) ∧
      (∀ x : K,index K x∈orders q) ∧
      (∀ m∈orders q,Nat.card {x : K // index K x=m}=weight m ∧
        0<length m ∧ signs (oddPart m) (length m) ∧ (∀ k,0<k → signs (oddPart m) k → length m≤k)) ∧
      (∀ (x : K) a k,Exact x a k ↔ a=(index K x).factorization 2 ∧ k=length (index K x)) ∧
      ∀ a k,Nat.card {x : K // Exact x a k}=(census q).count (a,k)) ∧
    census 11=sample false ∧ census 17=sample true := by
  refine ⟨?_,(compute 11 (by decide)).trans (by decide +kernel),
    (compute 17 (by decide)).trans (by decide +kernel)⟩
  intro K _ _ odd
  refine ⟨torusSizes K _ rfl,fun u => torus K u odd,traceEq,?_,indexMem K,?_,liftExact K,sumCount K⟩
  · intro x; obtain ⟨n,e⟩ := liftSpec K x; exact ⟨lift K x,n,e,rfl,semiconj _ n⟩
  · intro m mem; have nz := (nzOrder K m mem).1; obtain ⟨p,s⟩ := lenSpec nz
    exact ⟨slice K m mem,p,s,fun k pos sg => lenMin nz ⟨pos,sg⟩⟩
end MetaMathlibExt
