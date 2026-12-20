/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Sqrt
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace LeidenPrimeNorms
open Polynomial
/-- **Indices of the primes below 200.** There are 46 such primes. -/
public abbrev I := Fin 46
/-- **The primes below 200**, listed in increasing order and indexed by `I`. -/
public def primes : I → ℕ := ![2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,
    83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]
/-- **Each listed number is prime**, so that `ZMod (primes i)` is a field. -/
public instance primeAt (i : I) : Fact (primes i).Prime := ⟨(by decide +kernel : ∀ i:I,
    (primes i).Prime) i⟩
/-- **The prime field** $\mathbb F_p$ for the prime $p$ = `primes i`. -/
public abbrev K (i : I) := ZMod (primes i)
private def add {A : Type*} [Semiring A] : List A → List A → List A
  | [],l => l
  | a::l,[] => a::l
  | a::l,b::r => (a+b)::add l r
private def prod {A : Type*} [Semiring A] [DecidableEq A] : List A → List A → List A
  | [],_ => []
  | a::l,r => add (r.map (a*·)) (if l=[] then [] else 0::prod l r)
private noncomputable def pol {A : Type*} [CommRing A] : List A → A[X]
  | [] => 0
  | a::l => C a+X*pol l
private lemma pAdd {A : Type*} [CommRing A] (l r : List A) : pol (add l r)=pol l+pol r := by
  induction l generalizing r with
  | nil => simp [add,pol]
  | cons a l ih => cases r <;> simp [add,pol,ih]; ring
private lemma pScale {A : Type*} [CommRing A] (a : A) (l : List A) :
    pol (l.map (a*·))=C a*pol l := by
  induction l with
  | nil => simp [pol]
  | cons b l ih => simp [pol,ih]; ring
private lemma pProd {A : Type*} [CommRing A] [DecidableEq A] (l r : List A) : pol
    (prod l r)=pol l*pol r := by
  induction l with
  | nil => simp [prod,pol]
  | cons a l ih =>
    rw [prod,pAdd,pScale,pol]; split
    · rename_i eq; subst l; simp [pol]
    · rw [pol,ih]; simp; ring
private def compose {A : Type*} [CommRing A] [DecidableEq A] (l : List (List A)) := l.foldr prod [1]
private lemma productProof {A : Type*} [CommRing A] [DecidableEq A] (l : List (List A)) : pol
    (compose l)=(l.map pol).prod := by
  induction l with
  | nil => simp [compose,pol]
  | cons a l ih => change pol (prod a (compose l))=_; rw [pProd,ih]; rfl
/-- **Codes of monic polynomials.** A code `(n,a,b,c,d)` with $1\le n\le4$ stands for the
monic polynomial of degree $n$ whose lower coefficients, from the constant term up, are the
first $n$ of $a,b,c,d$; see `list`. -/
public abbrev F := ℕ×ℕ×ℕ×ℕ×ℕ
/-- **Coefficient list of a code** over $\mathbb F_p$, constant term first, ending with the
leading coefficient one: $[a,1]$, $[a,b,1]$, $[a,b,c,1]$ or $[a,b,c,d,1]$ according as the
degree entry is $1$, $2$, $3$ or anything else. -/
public def list (i : I) (f : F) : List (K i) := let (n,a,b,c,d):=f
  if n=1 then [a,1] else if n=2 then [a,b,1] else if n=3 then [a,b,c,1] else [a,b,c,d,1]
/-- **The polynomial of a code** over $\mathbb F_p$, with coefficient list `list i f`. -/
public noncomputable def poly (i : I) (f : F) := pol (list i f)
private def evalL {A : Type*} [CommRing A] (x : A) : List A → A
  | [] => 0
  | a::l => a+x*evalL x l
private lemma ev {A : Type*} [CommRing A] (x : A) (l : List A) : (pol l).eval x=evalL x l := by
  induction l with
  | nil => simp [pol,evalL]
  | cons a l ih => simp [pol,evalL,ih]
private lemma mon (i : I) (f : F) : (poly i f).Monic := by
  rcases f with ⟨n,a,b,c,d⟩; unfold poly list; dsimp only
  split_ifs <;> simp only [pol,map_one,mul_zero,add_zero,mul_one] <;> monicity!
private lemma deg (i : I) (f : F) (h : 1 ≤ f.1 ∧ f.1 ≤ 4) : (poly i f).natDegree=f.1 := by
  rcases f with ⟨n,a,b,c,d⟩; dsimp only at h ⊢; obtain ⟨lo,hi⟩:=h
  interval_cases n <;> norm_num only [poly,list,pol,ite_true,ite_false,
      map_one,mul_zero,add_zero,mul_one] <;> compute_degree!
private def noRoot (i : I) (f : F) := (List.finRange (primes i)).all fun j => evalL (j.val:K i)
    (list i f) != 0
private lemma nor (i : I) (f : F) (h : noRoot i f = true) (x : K i) : ¬(poly i f).IsRoot x := by
  have t:=List.all_eq_true.mp h ⟨x.val,ZMod.val_lt x⟩ (List.mem_finRange _)
  simp only [bne_iff_ne,ne_eq,ZMod.natCast_zmod_val] at t; rwa [Polynomial.IsRoot.def,poly,ev]
/-- **The cubic** $X^3+X+1$ over $\mathbb F_p$. The Boolean argument is not used. -/
public noncomputable def target (i : I) (_b : Bool) : (K i)[X] := X^3+X+1
private def f0at0 : List F := [(3,1,1,0,0)]
private def f0at1 : List F := [(1,2,0,0,0),(2,2,1,0,0)]
private def f0at2 : List F := [(3,1,1,0,0)]
private def f0at3 : List F := [(3,1,1,0,0)]
private def f0at4 : List F := [(1,9,0,0,0),(2,5,2,0,0)]
private def f0at5 : List F := [(1,6,0,0,0),(2,11,7,0,0)]
private def f0at6 : List F := [(1,6,0,0,0),(2,3,11,0,0)]
private def f0at7 : List F := [(3,1,1,0,0)]
private def f0at8 : List F := [(1,19,0,0,0),(2,17,4,0,0)]
private def f0at9 : List F := [(1,3,0,0,0),(2,10,26,0,0)]
private def f0at10 : List F := [(1,17,0,0,0),(1,17,0,0,0),(1,28,0,0,0)]
private def f0at11 : List F := [(1,12,0,0,0),(2,34,25,0,0)]
private def f0at12 : List F := [(3,1,1,0,0)]
private def f0at13 : List F := [(1,5,0,0,0),(2,26,38,0,0)]
private def f0at14 : List F := [(1,12,0,0,0),(1,13,0,0,0),(1,22,0,0,0)]
private def f0at15 : List F := [(1,17,0,0,0),(2,25,36,0,0)]
private def f0at16 : List F := [(3,1,1,0,0)]
private def f0at17 : List F := [(1,24,0,0,0),(2,28,37,0,0)]
private def f0at18 : List F := [(1,4,0,0,0),(1,9,0,0,0),(1,54,0,0,0)]
private def f0at19 : List F := [(3,1,1,0,0)]
private def f0at20 : List F := [(1,50,0,0,0),(2,19,23,0,0)]
private def f0at21 : List F := [(1,68,0,0,0),(2,43,11,0,0)]
private def f0at22 : List F := [(1,48,0,0,0),(2,64,35,0,0)]
private def f0at23 : List F := [(1,75,0,0,0),(2,19,14,0,0)]
private def f0at24 : List F := [(3,1,1,0,0)]
private def f0at25 : List F := [(3,1,1,0,0)]
private def f0at26 : List F := [(3,1,1,0,0)]
private def f0at27 : List F := [(3,1,1,0,0)]
private def f0at28 : List F := [(3,1,1,0,0)]
private def f0at29 : List F := [(3,1,1,0,0)]
private def f0at30 : List F := [(1,41,0,0,0),(2,31,86,0,0)]
private def f0at31 : List F := [(1,56,0,0,0),(1,80,0,0,0),(1,126,0,0,0)]
private def f0at32 : List F := [(1,71,0,0,0),(2,110,66,0,0)]
private def f0at33 : List F := [(1,34,0,0,0),(2,45,105,0,0)]
private def f0at34 : List F := [(1,11,0,0,0),(1,56,0,0,0),(1,82,0,0,0)]
private def f0at35 : List F := [(1,30,0,0,0),(2,146,121,0,0)]
private def f0at36 : List F := [(3,1,1,0,0)]
private def f0at37 : List F := [(3,1,1,0,0)]
private def f0at38 : List F := [(1,144,0,0,0),(2,29,23,0,0)]
private def f0at39 : List F := [(1,8,0,0,0),(1,37,0,0,0),(1,128,0,0,0)]
private def f0at40 : List F := [(1,30,0,0,0),(2,6,149,0,0)]
private def f0at41 : List F := [(1,41,0,0,0),(2,53,140,0,0)]
private def f0at42 : List F := [(3,1,1,0,0)]
private def f0at43 : List F := [(3,1,1,0,0)]
private def f0at44 : List F := [(1,64,0,0,0),(2,157,133,0,0)]
private def f0at45 : List F := [(1,89,0,0,0),(2,161,110,0,0)]
private def ff0 (i : I) : List F := (#[f0at0,f0at1,f0at2,f0at3,f0at4,f0at5,f0at6,f0at7,f0at8,
    f0at9,f0at10,f0at11,f0at12,
    f0at13,f0at14,f0at15,f0at16,f0at17,f0at18,f0at19,f0at20,f0at21,f0at22,f0at23,f0at24,
    f0at25,f0at26,f0at27,f0at28,f0at29,f0at30,f0at31,f0at32,f0at33,f0at34,f0at35,f0at36,
    f0at37,f0at38,f0at39,f0at40,f0at41,f0at42,f0at43,f0at44,f0at45]:Array (List F))[i.val]!
/-- **Stored factorization of $X^3+X+1$ modulo $p$**, as a list of codes; the theorem proves
that their polynomials are monic, irreducible and multiply to the cubic. The Boolean argument
is not used. -/
public def factors (i : I) (_b : Bool) := ff0 i
/-- **Stored factorization type** at $p$: $0$ when $X^3+X+1$ has three distinct linear
factors modulo $p$, $1$ for factors of degrees one and two, $2$ when it is irreducible and $3$
when a factor repeats. The Boolean argument is not used. -/
public def tag (i : I) (_b : Bool) := (![2,1,2,2,1,1,1,2,1,1,3,1,2,1,0,1,2,1,0,2,1,1,1,1,2,2,2,2,
    2,2,1,0,1,1,0,1,2,2,1,0,1,1,2,2,1,1]:I → ℕ) i
private def ok (i : I) (_b : Bool) (f : F) := decide (1≤f.1 ∧ f.1≤3) &&
  (if f.1=1 then true else noRoot i f)
private lemma factorGood (i : I) (b : Bool) (f : F) (h : ok i b f = true) :
    Irreducible (poly i f) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have bounds : 1≤f.1 ∧ f.1≤3 := h.1
  have d:=deg i f ⟨bounds.1,by omega⟩
  by_cases one:f.1=1
  · apply irreducible_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree (mon i f).ne_zero,d,one]; rfl
  have nr : noRoot i f=true := by simpa only [ite_eq_right one] using h.2
  apply irreducible_of_degree_le_three_of_not_isRoot _ (nor i f nr); rw [d,Finset.mem_Icc]; omega
private def coeffList (i : I) (_b : Bool) : List (K i) := [1,1,0,1]
private lemma targets (i : I) (b : Bool) : pol (coeffList i b)=target i b := by
  cases b <;> simp [coeffList,target,pol] <;> ring
private def check (i : I) (b : Bool) := decide (compose ((factors i b).map (list i))=coeffList i
    b) && (factors i b).all (ok i b)
private lemma cert0 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 46 (0+j.val)) b=true := by
  decide +kernel
private lemma cert8 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 46 (8+j.val)) b=true := by
  decide +kernel
private lemma cert16 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 46 (16+j.val)) b=true := by
  decide +kernel
private lemma cert24 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 46 (24+j.val)) b=true := by
  decide +kernel
private lemma cert32 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 46 (32+j.val)) b=true := by
  decide +kernel
private lemma cert40 : ∀ (j:Fin 6) (b:Bool),check (Fin.ofNat 46 (40+j.val)) b=true := by
  decide +kernel
private lemma checked (i : I) (b : Bool) : check i b=true := by
  by_cases h0:i.val<8
  · let j:Fin 8:=⟨i.val-0,by omega⟩
    have e:Fin.ofNat 46 (0+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert0 j b
  by_cases h8:i.val<16
  · let j:Fin 8:=⟨i.val-8,by omega⟩
    have e:Fin.ofNat 46 (8+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert8 j b
  by_cases h16:i.val<24
  · let j:Fin 8:=⟨i.val-16,by omega⟩
    have e:Fin.ofNat 46 (16+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert16 j b
  by_cases h24:i.val<32
  · let j:Fin 8:=⟨i.val-24,by omega⟩
    have e:Fin.ofNat 46 (24+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert24 j b
  by_cases h32:i.val<40
  · let j:Fin 8:=⟨i.val-32,by omega⟩
    have e:Fin.ofNat 46 (32+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert32 j b
  let j:Fin 6:=⟨i.val-40,by omega⟩
  have e:Fin.ofNat 46 (40+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
  exact e ▸ cert40 j b
private lemma fact (i : I) (b : Bool) : ((factors i b).map (poly i)).prod=target i b ∧
    ∀ f∈factors i b,(poly i f).Monic ∧ Irreducible (poly i f) ∧ (poly i f).natDegree=f.1 := by
  have h:=checked i b; simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  constructor
  · have v:=congrArg pol h.1; rw [productProof,List.map_map,targets] at v; exact v
  · intro f hf; have v:=h.2 f hf; refine ⟨mon i f,factorGood i b f v,deg i f ?_⟩
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at v; omega
private lemma coverage (p : ℕ) (hp : p ≤ 199) : p.Prime ↔ ∃ i,primes i=p := by
  exact (by decide +kernel : ∀ p:Fin 200,p.val.Prime ↔ ∃ i,primes i=p.val) ⟨p,by omega⟩
/-- **The norm form** $x^2+xy+8y^2$ of discriminant $-31$. -/
public def norm (x y : ℤ) := x^2+x*y+8*y^2
/-- **Coprimality** of the pair $(x,y)$: $\gcd(x,y)=1$. -/
public abbrev primitive (x y : ℤ) := Int.gcd x y=1
/-- **Number of primitive representations** of $n$: the number of coprime integer pairs
$(x,y)$ with $x^2+xy+8y^2=n$ (this set is finite). -/
public noncomputable def reps (n : ℕ) := Nat.card {z:ℤ×ℤ // norm z.1 z.2=n ∧ primitive z.1 z.2}
private def rad (n : ℕ) (y : ℤ) := 4*(n:ℤ)-31*y^2
private def possible (n : ℕ) (y : ℤ) := let d:=(rad n y).sqrt
  ({(d-y)/2,(-d-y)/2}:Finset ℤ).filter (fun x => norm x y=n ∧ primitive x y)
private lemma sound (n : ℕ) (x y : ℤ) : x∈possible n y ↔ norm x y=n ∧ primitive x y := by
  simp only [possible,Finset.mem_filter]; constructor
  · exact And.right
  · rintro ⟨h,p⟩; refine ⟨?_,h,p⟩
    have eq : rad n y=(2*x+y)^2 := by unfold norm at h; unfold rad; linear_combination -4*h
    rw [eq,pow_two,Int.sqrt_eq,Int.natCast_natAbs]; rcases le_total 0 (2*x+y) with z|z
    · simp [abs_of_nonneg z]
    · simp [abs_of_nonpos z]
private lemma hBound {n b : ℕ} (hb : 4 * n < 31 * (b + 1) ^ 2) {x y : ℤ} (h : norm x y = n) :
    -(b:ℤ)≤y ∧ y≤b := by
  have h' : 4*(n:ℤ)<31*((b:ℤ)+1)^2 := by exact_mod_cast hb
  have v:31*y^2≤4*n := by unfold norm at h; nlinarith [sq_nonneg (2*x+y)]
  constructor
  · by_contra! lo; have t:0≤(-y-b-1)*(-y+b+1) := mul_nonneg (by omega) (by omega); nlinarith
  · by_contra! hi; have t:0≤(y-b-1)*(y+b+1) := mul_nonneg (by omega) (by omega); nlinarith
private def sumY (n b : ℕ) := ∑ j:Fin (2*b+1),(possible n ((j.val:ℤ)-b)).card
private lemma count (n b : ℕ) (hb : 4 * n < 31 * (b + 1) ^ 2) : reps n = sumY n b := by
  classical
  have pairEq {i j:Fin (2*b+1)} {u:↥(possible n ((i.val:ℤ)-b))} {v:↥(possible n ((j.val:ℤ)-b))}
      (h:i=j) (e:u.val=v.val) : (⟨i,u⟩ : (i:Fin (2*b+1)) × ↥(possible n ((i.val:ℤ)-b)))=⟨j,v⟩ := by
    subst j; rw [Subtype.ext e]
  let ev : {z:ℤ×ℤ // norm z.1 z.2=n ∧ primitive z.1 z.2} ≃ (i:Fin (2*b+1)) × ↥(possible n
    ((i.val:ℤ)-b)) := {
    toFun := by
      rintro ⟨⟨x,y⟩,h⟩
      have bd:=hBound hb h.1; dsimp only at bd
      refine ⟨⟨(y+b).toNat,by omega⟩,x,(sound ..).mpr ?_⟩
      dsimp only; rw [show ((y+b).toNat:ℤ)-b=y by omega]; exact h
    invFun := fun ⟨i,x⟩ => ⟨(x.val,(i.val:ℤ)-b),(sound ..).mp x.2⟩
    left_inv := by
      rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext; ext <;> dsimp
      have bd:=hBound hb h.1; dsimp only at bd; omega
    right_inv := by rintro ⟨i,y⟩; apply pairEq (by apply Fin.ext; dsimp; omega); rfl }
  rw [reps,Nat.card_congr ev,Nat.card_sigma]; simp [sumY,Nat.card_eq_fintype_card]
private def unpack (i : I) (l : List (K i)) : F := (l.length-1,
  (l.getD 0 0).val,(if 1<l.length-1 then (l.getD 1 0).val else 0),
  (if 2<l.length-1 then (l.getD 2 0).val else 0),
  (if 3<l.length-1 then (l.getD 3 0).val else 0))
private lemma nth {A : Type*} [CommRing A] (l : List A) (j : ℕ) : (pol l).coeff j=l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [pol]
  | cons a l ih => cases j <;> simp [pol,Polynomial.coeff_X_mul,Polynomial.coeff_C,ih]
private lemma recover (i : I) (f g : F) (df : (poly i f).natDegree = f.1)
    (dg : (poly i g).natDegree = g.1)
    (ef : unpack i (list i f) = f) (eg : unpack i (list i g) = g)
    (e : poly i f = poly i g) : f=g := by
  have nd : (list i f).length-1=(list i g).length-1 := by
    have h:=congrArg Polynomial.natDegree e; rw [df,dg] at h
    exact (congrArg Prod.fst ef).trans (h.trans (congrArg Prod.fst eg).symm)
  have h (j:ℕ) : (list i f).getD j 0=(list i g).getD j 0 := by
    rw [←nth,←nth]; exact congrArg (fun p:(K i)[X] => p.coeff j) e
  rw [←ef,←eg]; unfold unpack; rw [nd,h 0,h 1,h 2,h 3]
private lemma recoverAll (i : I) (b : Bool) : Set.InjOn (poly i) {f | f∈factors i b} := by
  have ok : ∀ f∈factors i b,unpack i (list i f)=f :=
    (by decide +kernel : ∀ (i:I) (b:Bool),∀ f∈factors i b,unpack i (list i f)=f) i b
  intro f hf g hg eq
  exact recover i f g ((fact i b).2 f hf).2.2 ((fact i b).2 g hg).2.2 (ok f hf) (ok g hg) eq
/-- **Degree pattern of each factorization type**: $[1,1,1]$, $[1,2]$, $[3]$, and the empty
list for the type with a repeated factor. -/
public def part : Fin 4 → List ℕ := ![[1,1,1],[1,2],[3],[]]
/-- **Expected counts** of primitive representations of $p,p^2,p^3$ for each factorization
type: $(4,4,4)$, $(0,0,0)$, $(0,0,4)$ and $(2,0,0)$. -/
public def profile : Fin 4 → Fin 3 → ℕ := ![![4,4,4],![0,0,0],![0,0,4],![2,0,0]]
/-- **Factorization type** at $p$ = `primes i`, the value of `tag` as an element of
`Fin 4`. -/
public def kind (i : I) : Fin 4 := Fin.ofNat 4 (tag i false)
private def bound (i : I) (e : Fin 3) := (4*(primes i)^(e.val+1)/31).sqrt
private def boundSq (i : I) (e : Fin 3) := sumY ((primes i)^(e.val+1)) (bound i e)
private lemma n0 : ∀ e:Fin 3,boundSq 0 e=profile (kind 0) e := by decide +kernel
private lemma n1 : ∀ e:Fin 3,boundSq 1 e=profile (kind 1) e := by decide +kernel
private lemma n2 : ∀ e:Fin 3,boundSq 2 e=profile (kind 2) e := by decide +kernel
private lemma n3 : ∀ e:Fin 3,boundSq 3 e=profile (kind 3) e := by decide +kernel
private lemma n4 : ∀ e:Fin 3,boundSq 4 e=profile (kind 4) e := by decide +kernel
private lemma n5 : ∀ e:Fin 3,boundSq 5 e=profile (kind 5) e := by decide +kernel
private lemma n6 : ∀ e:Fin 3,boundSq 6 e=profile (kind 6) e := by decide +kernel
private lemma n7 : ∀ e:Fin 3,boundSq 7 e=profile (kind 7) e := by decide +kernel
private lemma n8 : ∀ e:Fin 3,boundSq 8 e=profile (kind 8) e := by decide +kernel
private lemma n9 : ∀ e:Fin 3,boundSq 9 e=profile (kind 9) e := by decide +kernel
private lemma n10 : ∀ e:Fin 3,boundSq 10 e=profile (kind 10) e := by decide +kernel
private lemma n11 : ∀ e:Fin 3,boundSq 11 e=profile (kind 11) e := by decide +kernel
private lemma n12 : ∀ e:Fin 3,boundSq 12 e=profile (kind 12) e := by decide +kernel
private lemma n13 : ∀ e:Fin 3,boundSq 13 e=profile (kind 13) e := by decide +kernel
private lemma n14 : ∀ e:Fin 3,boundSq 14 e=profile (kind 14) e := by decide +kernel
private lemma n15 : ∀ e:Fin 3,boundSq 15 e=profile (kind 15) e := by decide +kernel
private lemma n16 : ∀ e:Fin 3,boundSq 16 e=profile (kind 16) e := by decide +kernel
private lemma n17 : ∀ e:Fin 3,boundSq 17 e=profile (kind 17) e := by decide +kernel
private lemma n18 : ∀ e:Fin 3,boundSq 18 e=profile (kind 18) e := by decide +kernel
private lemma n19 : ∀ e:Fin 3,boundSq 19 e=profile (kind 19) e := by decide +kernel
private lemma n20 : ∀ e:Fin 3,boundSq 20 e=profile (kind 20) e := by decide +kernel
private lemma n21 : ∀ e:Fin 3,boundSq 21 e=profile (kind 21) e := by decide +kernel
private lemma n22 : ∀ e:Fin 3,boundSq 22 e=profile (kind 22) e := by decide +kernel
private lemma n23 : ∀ e:Fin 3,boundSq 23 e=profile (kind 23) e := by decide +kernel
private lemma n24 : ∀ e:Fin 3,boundSq 24 e=profile (kind 24) e := by decide +kernel
private lemma n25 : ∀ e:Fin 3,boundSq 25 e=profile (kind 25) e := by decide +kernel
private lemma n26 : ∀ e:Fin 3,boundSq 26 e=profile (kind 26) e := by decide +kernel
private lemma n27 : ∀ e:Fin 3,boundSq 27 e=profile (kind 27) e := by decide +kernel
private lemma n28 : ∀ e:Fin 3,boundSq 28 e=profile (kind 28) e := by decide +kernel
private lemma n29 : ∀ e:Fin 3,boundSq 29 e=profile (kind 29) e := by decide +kernel
private lemma n30 : ∀ e:Fin 3,boundSq 30 e=profile (kind 30) e := by decide +kernel
private lemma n31 : ∀ e:Fin 3,boundSq 31 e=profile (kind 31) e := by decide +kernel
private lemma n32 : ∀ e:Fin 3,boundSq 32 e=profile (kind 32) e := by decide +kernel
private lemma n33 : ∀ e:Fin 3,boundSq 33 e=profile (kind 33) e := by decide +kernel
private lemma n34 : ∀ e:Fin 3,boundSq 34 e=profile (kind 34) e := by decide +kernel
private lemma n35 : ∀ e:Fin 3,boundSq 35 e=profile (kind 35) e := by decide +kernel
private lemma n36 : ∀ e:Fin 3,boundSq 36 e=profile (kind 36) e := by decide +kernel
private lemma n37 : ∀ e:Fin 3,boundSq 37 e=profile (kind 37) e := by decide +kernel
private lemma n38 : ∀ e:Fin 3,boundSq 38 e=profile (kind 38) e := by decide +kernel
private lemma n39 : ∀ e:Fin 3,boundSq 39 e=profile (kind 39) e := by decide +kernel
private lemma n40 : ∀ e:Fin 3,boundSq 40 e=profile (kind 40) e := by decide +kernel
private lemma n41 : ∀ e:Fin 3,boundSq 41 e=profile (kind 41) e := by decide +kernel
private lemma n42 : ∀ e:Fin 3,boundSq 42 e=profile (kind 42) e := by decide +kernel
private lemma n43 : ∀ e:Fin 3,boundSq 43 e=profile (kind 43) e := by decide +kernel
private lemma n44 : ∀ e:Fin 3,boundSq 44 e=profile (kind 44) e := by decide +kernel
private lemma n45 : ∀ e:Fin 3,boundSq 45 e=profile (kind 45) e := by decide +kernel
private lemma byKind (i : I) (e : Fin 3) : reps ((primes i)^(e.val+1))=profile (kind i) e := by
  rw [count _ (bound i e) ((by decide +kernel : ∀ (i:I) (e:Fin 3),
    4*(primes i)^(e.val+1)<31*(bound i e+1)^2) i e)]
  change boundSq i e=_; fin_cases i
  · exact n0 e
  · exact n1 e
  · exact n2 e
  · exact n3 e
  · exact n4 e
  · exact n5 e
  · exact n6 e
  · exact n7 e
  · exact n8 e
  · exact n9 e
  · exact n10 e
  · exact n11 e
  · exact n12 e
  · exact n13 e
  · exact n14 e
  · exact n15 e
  · exact n16 e
  · exact n17 e
  · exact n18 e
  · exact n19 e
  · exact n20 e
  · exact n21 e
  · exact n22 e
  · exact n23 e
  · exact n24 e
  · exact n25 e
  · exact n26 e
  · exact n27 e
  · exact n28 e
  · exact n29 e
  · exact n30 e
  · exact n31 e
  · exact n32 e
  · exact n33 e
  · exact n34 e
  · exact n35 e
  · exact n36 e
  · exact n37 e
  · exact n38 e
  · exact n39 e
  · exact n40 e
  · exact n41 e
  · exact n42 e
  · exact n43 e
  · exact n44 e
  · exact n45 e
/-- **The four primitive pairs** of norm $193^3$. -/
public def at193 : Finset (ℤ×ℤ) := {(-2015,-512),(2527,-512),(-2527,512),(2015,512)}
private lemma special (x y : ℤ) : (norm x y=193^3 ∧ primitive x y) ↔ (x,y)∈at193 := by
  have e:reps (193^3)=4 := by exact byKind 43 2
  let T:={z:ℤ×ℤ // norm z.1 z.2=193^3 ∧ primitive z.1 z.2}
  have hv:∀ z∈at193,norm z.1 z.2=193^3 ∧ primitive z.1 z.2 := by decide +kernel
  let f:at193 → T := fun z => ⟨z.val,hv z.val z.2⟩
  have inj:Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z:T => z.val) h)
  have fT : Finite T := Nat.finite_of_card_ne_zero (by change reps (193^3)≠0; omega)
  have bij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj,
    (by change Nat.card (↥at193)=reps (193^3); rw [e,Nat.card_eq_fintype_card,
      Fintype.card_coe]; decide)⟩
  constructor
  · intro h; obtain ⟨z,hz⟩:=bij.2 ⟨(x,y),h⟩; have eq:z.val=(x,y) := congrArg Subtype.val hz
    exact eq ▸ z.2
  · exact hv (x,y)
end LeidenPrimeNorms
open LeidenPrimeNorms

/-- **Primitive norm exponents at discriminant minus thirty-one.**
For each prime $p<200$, count coprime integer pairs $(x,y)$ with
$x^2+xy+8y^2=p^e$ at $e=1,2,3$. If $X^3+X+1$ splits completely modulo $p$ the counts
are $4,4,4$. This occurs precisely at $47,67,131,149,173$. At the 17 irreducible primes
the counts are $0,0,4$, and at the 23 primes with factors of degrees one and two they
are $0,0,0$. At the repeated-root prime 31 they are $2,0,0$. The four primitive pairs
at $193^3$ are $(-2015,-512),(2527,-512),(-2527,512),(2015,512)$.

Source: The underlying problem is posed as an exercise in Peter Stevenhagen, *Number Rings*,
online version of 23 September 2026,
[§7, exercises 16–17, p. 80](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=80). -/
public theorem primitive_norm_exponents_at_discriminant_minus_thirty_one :
    (∀ p:ℕ,p<200 → (p.Prime ↔ ∃ i,primes i=p)) ∧
    (∀ i:I,((factors i false).map (poly i)).prod=target i false ∧ ∀ f∈factors i false,
      (poly i f).Monic ∧ Irreducible (poly i f) ∧ (poly i f).natDegree=f.1) ∧
    (∀ i:I,Set.InjOn (poly i) {f | f∈factors i false}) ∧
    (∀ i:I,(if (factors i false).Nodup then (factors i false).map Prod.fst else [])=part (kind i)) ∧
    (∀ j:Fin 4,(Finset.univ.filter fun i:I => kind i=j).card=(![5,23,17,1]:Fin 4 → ℕ) j) ∧
    (∀ i:I,kind i=0 ↔ primes i∈([47,67,131,149,173]:List ℕ)) ∧
    (∀ i:I,kind i=3 ↔ primes i=31) ∧ (∀ (i:I) (e:Fin 3),reps ((primes i)^(e.val+1))=profile
      (kind i) e) ∧
    (∀ x y:ℤ,(norm x y=193^3 ∧ primitive x y) ↔ (x,y)∈at193) := by
  refine ⟨fun p h => coverage p (by omega),fun i => fact i false,fun i => recoverAll i false,
    by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,byKind,special⟩
end MetaMathlibExt
