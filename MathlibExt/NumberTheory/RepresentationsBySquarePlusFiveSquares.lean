/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.PrimitiveRepresentationsRoots
public import MathlibExt.NumberTheory.QuadraticForms.SquareRootsOfDiscriminantCount
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! # Representation numbers for the two classes of discriminant $-20$ -/

namespace MetaMathlibExt
open ArithmeticFunction Finset AbsMoebiusKronecker
private def form (b : Bool) (x y : ℤ) := if b then 2*x^2+2*x*y+3*y^2 else x^2+5*y^2
private abbrev reps (b : Bool) (n : ℕ) := {p : ℤ × ℤ // form b p.1 p.2=n}
private abbrev prim (b : Bool) (n : ℕ) := {p : ℤ × ℤ // IsCoprime p.1 p.2 ∧ form b p.1 p.2=n}
private lemma lower (b : Bool) (x y : ℤ) : x^2+y^2≤form b x y := by
  cases b <;> dsimp [form] <;> nlinarith [sq_nonneg (x+y),sq_nonneg y]
private lemma fin (b : Bool) (n : ℕ) : Finite (prim b n) := by
  let box := Set.Icc (-(n:ℤ)-1) ((n:ℤ)+1)
  have bound (x y : ℤ) (L : x^2+y^2≤n) : x∈box := by
    change _≤_ ∧ _≤_; constructor <;> nlinarith [sq_nonneg y,sq_nonneg (2*x-1),sq_nonneg (2*x+1)]
  let f (p : prim b n) : box × box :=
    ⟨⟨p.1.1,bound _ _ ((lower ..).trans_eq p.2.2)⟩,
      ⟨p.1.2,bound _ _ (by rw [add_comm]; exact (lower ..).trans_eq p.2.2)⟩⟩
  exact Finite.of_injective f fun _ _ H ↦ Subtype.ext (Prod.ext (congrArg (fun p ↦ p.1.val) H)
    (congrArg (fun p ↦ p.2.val) H))
private lemma scale (b : Bool) (g x y : ℤ) : form b (g*x) (g*y)=g^2*form b x y := by
  cases b <;> dsimp [form] <;> ring
private lemma decomp (b : Bool) (n : ℕ) (N : n ≠ 0) :
    Nat.card (reps b n)=∑ d ∈ n.divisorsAntidiagonal,
      if IsSquare d.1 then Nat.card (prim b d.2) else 0 := by
  classical
  let I := n.divisorsAntidiagonal.filter fun d ↦ IsSquare d.1
  let S := (d : I) × prim b d.val.2
  have D (d : I) : d.val.1*d.val.2=n := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp d.prop).1).1
  have sq (d : I) : d.val.1.sqrt^2=d.val.1 := by
    obtain ⟨k,H⟩ := (mem_filter.mp d.prop).2; rw [H,Nat.sqrt_eq,pow_two]
  let f (z : S) : reps b n := ⟨(z.1.val.1.sqrt*z.2.val.1,z.1.val.1.sqrt*z.2.val.2),by
    rw [scale,z.2.prop.2,← Nat.cast_pow,sq,← Nat.cast_mul,D]⟩
  have G (z : S) : (f z).val.1.gcd (f z).val.2=z.1.val.1.sqrt := by
    dsimp only [f]
    rw [Int.gcd_mul_left,Int.isCoprime_iff_gcd_eq_one.mp z.2.prop.1,mul_one,Int.natAbs_natCast]
  have inj : Function.Injective f := by
    rintro ⟨d,x⟩ ⟨e,y⟩ H
    have J := (G ⟨d,x⟩).symm.trans ((congrArg (fun t ↦ t.val.1.gcd t.val.2) H).trans (G ⟨e,y⟩))
    have A : d.val.1=e.val.1 := (sq d).symm.trans ((congrArg (·^2) J).trans (sq e))
    have dn : d.val.1≠0 := by intro z; have h := D d; rw [z,zero_mul] at h; exact N h.symm
    have B : d.val.2=e.val.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero dn) (by rw [D, A,D])
    obtain rfl : d=e := Subtype.ext (Prod.ext A B)
    have nz : (d.val.1.sqrt:ℤ)≠0 := by
      exact_mod_cast (show d.val.1.sqrt≠0 by intro h; apply dn; rw [← sq d,h]; decide)
    apply congrArg (fun t : prim b d.val.2 ↦ (⟨d,t⟩:S)); apply Subtype.ext; apply Prod.ext
    · exact mul_left_cancel₀ nz (congrArg (fun p : reps b n ↦ p.val.1) H)
    · exact mul_left_cancel₀ nz (congrArg (fun p : reps b n ↦ p.val.2) H)
  have sur : Function.Surjective f := by
    rintro ⟨⟨x,y⟩,E⟩; change form b x y=n at E
    let g := x.gcd y; have gp : 0<g := Nat.pos_of_ne_zero (by
      intro h; obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp h; cases b <;> simp [form] at E <;> omega)
    let i := x/(g:ℤ); let j := y/(g:ℤ)
    have X : (g:ℤ)*i=x := by rw [mul_comm]; exact Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
    have Y : (g:ℤ)*j=y := by rw [mul_comm]; exact Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
    let k := (form b i j).toNat
    have K : (k:ℤ)=form b i j := Int.toNat_of_nonneg
      (by nlinarith [lower b i j,sq_nonneg i,sq_nonneg j])
    have T : g^2*k=n := by exact_mod_cast (show (g:ℤ)^2*(k:ℤ)=n by rw [K,← scale,X,Y,E])
    let d : I := ⟨(g^2,k),mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨T,N⟩,⟨g,pow_two g⟩⟩⟩
    let q : prim b k := ⟨(i,j),Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd gp),K.symm⟩
    exact ⟨⟨d,q⟩,Subtype.ext (by
      change (((g^2).sqrt:ℤ)*i,((g^2).sqrt:ℤ)*j)=(x,y); rw [pow_two,Nat.sqrt_eq,X,Y])⟩
  let _ (d : I) : Finite (prim b d.val.2) := fin b d.val.2
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Nat.card_sigma,
    Finset.sum_coe_sort I (fun d ↦ Nat.card (prim b d.2))]
  exact sum_filter ..
private lemma fundamental : IsFundamentalDiscriminant (-20) := Or.inr ⟨-5,by decide,by
  rw [← Int.squarefree_natAbs]; exact (by decide : Nat.Prime 5).squarefree,by decide⟩
private lemma primitive (n : ℕ) (N : n ≠ 0) :
    (Nat.card (prim false n):ℤ)+Nat.card (prim true n)=2*nu (-20) n := by
  have h := sum_natCard_primitiveRepresentations fundamental (by decide) (Nat.pos_of_ne_zero N)
  rw [show reducedFormsOfDiscriminant (-20)={(1,0,5),(2,2,3)} by decide +kernel] at h
  simp only [sum_insert (by decide : ((1,0,5):ℤ × ℤ × ℤ)∉({(2,2,3)}:Finset (ℤ × ℤ × ℤ))),
    sum_singleton] at h
  simp only [one_mul,zero_mul,add_zero] at h
  rw [← card_filter_sq_sub_dvd_eq_nu fundamental N]; exact_mod_cast h
private def squareIndicator : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if n≠0 ∧ IsSquare n then 1 else 0,by simp⟩
private noncomputable abbrev tot := squareIndicator*nu (-20)
private lemma total (n : ℕ) (N : n ≠ 0) :
    (Nat.card (reps false n):ℤ)+Nat.card (reps true n)=2*tot n := by
  classical
  rw [decomp false n N,decomp true n N,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib,
    ArithmeticFunction.mul_apply,mul_sum]
  apply sum_congr rfl; intro d D
  have h := (Nat.mem_divisorsAntidiagonal.mp D).1
  have A : d.1≠0 := by intro E; rw [E,zero_mul] at h; exact N h.symm
  have B : d.2≠0 := by intro E; rw [E,mul_zero] at h; exact N h.symm
  by_cases S : IsSquare d.1 <;> simp [squareIndicator,A,S,primitive _ B]

private lemma multiplicative : tot.IsMultiplicative := by
  apply IsMultiplicative.mul _ (isMultiplicative_nu (by decide)); constructor
  · decide
  · intro m n hm; by_cases M : m=0; · simp [M]
    by_cases N : n=0; · simp [N]
    have C : IsSquare (m*n) ↔ IsSquare m ∧ IsSquare n := by
      simp only [Nat.isSquare_iff_even_factorization,Nat.factorization_mul M N,Finsupp.add_apply]
      have zero (p : ℕ) (P : p.Prime) : m.factorization p=0 ∨ n.factorization p=0 := by
        by_cases H : p∣m
        · right; apply Nat.factorization_eq_zero_of_not_dvd; intro K
          exact P.not_dvd_one (hm ▸ Nat.dvd_gcd H K)
        · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd H)
      constructor
      · intro h; constructor <;> intro p P <;> rcases zero p P with a|a <;>
        first | simp [a] | simpa [a] using h p P
      · rintro ⟨f,g⟩ p P; exact (f p P).add (g p P)
    simp [squareIndicator,mul_ne_zero M N,M,N,C]; split_ifs <;> simp_all
private lemma sqPower (p k : ℕ) (P : p.Prime) :
    squareIndicator (p^k)=(if Even k then 1 else 0) := by
  have E : IsSquare (p^k) ↔ Even k := by
    rw [Nat.isSquare_iff_even_factorization]; simp only [P.factorization_pow,Finsupp.single_apply]
    constructor
    · intro H; simpa using H p P
    · intro H q _; split_ifs <;> simp [H]
  simp [squareIndicator,P.ne_zero,E]
private lemma localFactor (p k : ℕ) (P : p.Prime) : tot (p^k)=
    if kroneckerSym (-20) p=1 then k+1 else if kroneckerSym (-20) p=0 ∨ Even k then 1 else 0 := by
  let c := kroneckerSym (-20) p; have C := kroneckerSym_prime_values (-20) P
  have form (k : ℕ) : tot (p^k)=∑ j ∈ range (k+1), if Even j then nu (-20) (p^(k-j)) else 0 := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y ↦ squareIndicator x*nu (-20) y),
      Nat.sum_divisors_prime_pow P]
    apply sum_congr rfl; intro j J; rw [sqPower _ _ P,Nat.pow_div (by simpa using J) P.pos]
    split_ifs <;> simp
  have step (k : ℕ) : tot (p^(k+2))=tot (p^k)+nu (-20) (p^(k+2)) := by
    rw [form,form,Finset.sum_range_succ',Finset.sum_range_succ']
    simp [Nat.add_sub_add_right,Nat.even_add_one]
  induction k using Nat.twoStepInduction with
  | zero => simp only [pow_zero,multiplicative.map_one]; split_ifs <;> norm_num at *
  | one =>
    rw [form]; simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      show Even (0:ℕ) by decide,
      ite_true,show ¬Even 1 by decide,ite_false,add_zero,Nat.sub_zero]
    rw [nu_prime_pow (by decide) P (by decide : 1≤1)]; rcases C with h|h|h <;> norm_num [h]
  | more k H _ =>
    rw [step,H,nu_prime_pow (by decide) P (by omega : 1≤k+2)]
    rcases C with h|h|h <;> simp [h,Nat.even_add]; ring
private def splitResidue (p : ℕ) := p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9
private def inertResidue (p : ℕ) := p%20=11 ∨ p%20=13 ∨ p%20=17 ∨ p%20=19
private instance decSplit (p : ℕ) : Decidable (splitResidue p) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
private instance decInert (p : ℕ) : Decidable (inertResidue p) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
private lemma splitChar (p : ℕ) (P : p.Prime) : kroneckerSym (-20) p=
    if splitResidue p then 1 else if inertResidue p then -1 else 0 := by
  rw [kroneckerSym_prime _ _ P]; by_cases h : p=2; · subst p; decide +kernel
  by_cases h5 : p=5; · subst p; decide +kernel
  let _ : Fact p.Prime := ⟨P⟩; let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have five : p%5≠0 := fun E ↦ (Nat.dvd_prime P).mp (Nat.dvd_of_mod_eq_zero E)
    |>.elim (by decide) (fun h ↦ h5 h.symm)
  have odd := P.eq_two_or_odd.resolve_left h
  have nz : (2:ZMod p)≠0 := by
    intro Z; have D : p∣2 := (ZMod.natCast_eq_zero_iff ..).mp (show ((2:ℕ):ZMod p)=0 from Z)
    exact h ((Nat.dvd_prime Nat.prime_two).mp D |>.resolve_left P.ne_one)
  have four : legendreSym p 4=1 := by
    rw [show (4:ℤ)=2*2 by decide,legendreSym.mul,← sq]
    exact legendreSym.sq_one p (by simpa only [Int.cast_ofNat] using nz)
  simp only [kroneckerAtPrime,ite_eq_right h,dite_eq_left P]
  rw [show (-20:ℤ)=(-1)*4*5 by decide,legendreSym.mul,legendreSym.mul,four,mul_one,
    legendreSym.at_neg_one h,ZMod.χ₄_nat_eq_if_mod_four,show (5:ℤ)=((5:ℕ):ℤ) by rfl,
    legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (by decide) (by omega)]
  have E : legendreSym 5 (p:ℤ)=legendreSym 5 ((p%5:ℕ):ℤ) := by
    simpa only [Int.natCast_mod] using legendreSym.mod 5 (p:ℤ)
  rw [E]; let j : Fin 20 := ⟨p%20,Nat.mod_lt _ (by decide)⟩
  have cert : ∀ r : Fin 20, r.val%2=1 → r.val%5≠0 →
      (if r.val%2=0 then (0:ℤ) else if r.val%4=1 then 1 else -1)*legendreSym 5 (r.val%5:ℕ)=
        if splitResidue r.val then 1 else if inertResidue r.val then -1 else 0 := by decide +kernel
  have table := cert j
      (by simpa only [j,Nat.mod_mod_of_dvd p (by decide : 2∣20)] using odd)
      (by simpa only [j,Nat.mod_mod_of_dvd p (by decide : 5∣20)] using five)
  simp only [j,splitResidue,inertResidue,Nat.mod_mod,Nat.mod_mod_of_dvd p (by decide : 2∣20),
    Nat.mod_mod_of_dvd p (by decide : 4∣20),Nat.mod_mod_of_dvd p (by decide : 5∣20)] at table
  by_cases A : splitResidue p <;> by_cases B : inertResidue p <;>
    simp only [A,B,ite_true,ite_false] <;> dsimp only [splitResidue,inertResidue] at A B <;>
    simpa only [A,B,ite_true,ite_false] using table
private def genus (n : ℕ) : ZMod 4 := (-1)^(n.factorization 2)*(n/2^(n.factorization 2):ℕ)
private lemma gm {m n : ℕ} (m0 : m ≠ 0) (n0 : n ≠ 0) : genus (m*n)=genus m*genus n := by
  dsimp only [genus]
  rw [Nat.ordCompl_mul,Nat.factorization_mul m0 n0,Finsupp.add_apply,pow_add,Nat.cast_mul]; ring
private lemma gp {p : ℕ} (P : p.Prime) (k : ℕ) : genus (p^k)=(genus p)^k := by
  induction k with
  | zero => simp [genus]
  | succ k ih => rw [pow_succ p,gm (pow_ne_zero _ P.ne_zero) P.ne_zero,ih,pow_succ]
private lemma go {n : ℕ} (h : n % 2 = 1) : genus n=(n:ZMod 4) := by
  simp [genus,Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣n)]
private lemma genusForm (b : Bool) (x y : ℤ) (n : ℕ) (N : n ≠ 0) (E : form b x y = n) :
    genus n=(if b then -1 else 1) := by
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases T : Even x ∧ Even y
    · obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := T; let k := (form b u v).toNat
      have K : (k:ℤ)=form b u v := Int.toNat_of_nonneg
        (by nlinarith [lower b u v,sq_nonneg u,sq_nonneg v])
      have H : n=4*k := by
        exact_mod_cast (show (n:ℤ)=4*(k:ℤ) by rw [K,← E,← two_mul,← two_mul,scale]; ring)
      rw [H,gm (by decide) (by omega),show genus 4=1 by decide +kernel,one_mul]
      exact ih k (by omega) u v (by omega) K.symm
    · have cert : ∀ (b : Bool) (a c : ZMod 8), ¬(a.val%2=0 ∧ c.val%2=0) →
          let r := (if b then 2*a^2+2*a*c+3*c^2 else a^2+5*c^2).val
          if b then r%4=3 ∨ r=2 else r%4=1 ∨ r=6 := by decide +kernel
      have modv (x : ℤ) : ((x:ZMod 8).val:ℤ)=x%8 := ZMod.val_intCast ..
      have h := cert b (x:ZMod 8) (y:ZMod 8) (by
        rw [Int.even_iff,Int.even_iff] at T; have U := modv x; have V := modv y; omega)
      have M := congrArg (Int.cast : ℤ → ZMod 8) E; dsimp only [form] at M; push_cast at M
      have mn : ((n:ZMod 8).val)=n%8 := ZMod.val_natCast ..
      have C : (if b then (n%4=3 ∨ n%8=2) else (n%4=1 ∨ n%8=6)) := by
        cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h M ⊢ <;>
          rw [M,mn] at h <;> omega
      have lift (m : ℕ) : (m:ZMod 4)=(m%4:ℕ) := by simp
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at C ⊢ <;> rcases C with a|a
      · rw [go (by omega),lift n,a]; decide
      · have D : n=2*(n/2) := by omega
        rw [D,gm (by decide) (by omega),show genus 2= -1 by decide +kernel,go (by omega),
          lift (n/2),show n/2%4=3 by omega]; decide
      · rw [go (by omega),lift n,a]; decide
      · have D : n=2*(n/2) := by omega
        rw [D,gm (by decide) (by omega),show genus 2= -1 by decide +kernel,go (by omega),
          lift (n/2),show n/2%4=1 by omega]; decide

private def bad (p : ℕ) := p=2 ∨ p%20=3 ∨ p%20=7
private instance decBad (p : ℕ) : Decidable (bad p) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
private lemma signature {p : ℕ} (P : p.Prime) (k : ℕ) (I : inertResidue p → Even k) :
    genus (p^k)=(-1:ZMod 4)^(if bad p then k else 0) := by
  rw [gp P]; by_cases h : p=2; · subst p; rw [show genus 2= -1 by decide +kernel]; simp [bad]
  have odd := P.eq_two_or_odd.resolve_left h; rw [go odd]
  have E : (p:ZMod 4)=(p%4:ℕ) := by simp
  by_cases five : p=5
  · subst p; rw [show ((5:ℕ):ZMod 4)=1 by decide]; simp [bad]
  have H : p%5≠0 := fun E ↦ (Nat.dvd_prime P).mp (Nat.dvd_of_mod_eq_zero E)
    |>.elim (by decide) (fun F ↦ five F.symm)
  by_cases B : bad p
  · have r : p%4=3 := by dsimp [bad] at B; omega
    rw [ite_eq_left B,E,r]; rfl
  · rw [ite_eq_right B,pow_zero,E]; by_cases l : p%4=1
    · rw [l]; simp
    · have r : p%4=3 := by omega
      have inert : inertResidue p := by dsimp [inertResidue]; dsimp [bad] at B; omega
      rw [r]; exact (I inert).neg_one_pow
private lemma principalCount (n : ℕ) (N : n ≠ 0) : (Nat.card (reps false n):ℤ)=
    if genus n=1 then 2*tot n else 0 := by
  by_cases G : genus n=1
  · have empty : IsEmpty (reps true n) := ⟨fun x ↦
      (by decide : (1:ZMod 4)≠ -1) (G.symm.trans (genusForm true _ _ n N x.prop))⟩
    simpa [G,Nat.card_of_isEmpty] using total n N
  · have empty : IsEmpty (reps false n) := ⟨fun x ↦ G (genusForm false _ _ n N x.prop)⟩
    simp [G,Nat.card_of_isEmpty]
private lemma productGenus (n : ℕ) (N : n ≠ 0) :
    genus n=∏ p ∈ n.primeFactors, genus (p^(n.factorization p)) := by
  let a (p : ℕ) := p^(n.factorization p)
  have H (S : Finset ℕ) (Z : ∀ p ∈ S, p≠0) : genus (∏ p ∈ S, a p)=∏ p ∈ S, genus (a p) := by
    induction S using Finset.induction_on with
    | empty => simp [genus]
    | @insert b S h ih =>
      rw [prod_insert h,prod_insert h,gm (pow_ne_zero _ (Z b (mem_insert_self ..)))
        (prod_ne_zero_iff.mpr (fun p hp ↦ pow_ne_zero _ (Z p (mem_insert_of_mem hp)))),
        ih (fun p hp ↦ Z p (mem_insert_of_mem hp))]
  have E := H n.primeFactors (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have T : ∏ p ∈ n.primeFactors,a p=n := Nat.prod_factorization_pow_eq_self N
  rw [T] at E; exact E
private lemma answer (n : ℕ) (N : n ≠ 0) :
    let S := n.primeFactors; let v := n.factorization
    (Nat.card (reps false n):ℤ)=if (∀ p∈S, inertResidue p → Even (v p)) ∧
        Even (∑ p ∈ S, if bad p then v p else 0) then
      2*∏ p ∈ S, (if splitResidue p then (v p:ℤ)+1 else 1) else 0 := by
  classical
  dsimp only; let v := n.factorization; let S := n.primeFactors
  have prod : tot n=∏ p ∈ S, tot (p^(v p)) := multiplicative.multiplicative_factorization _ N
  rw [principalCount n N]; by_cases I : ∀ p∈S, inertResidue p → Even (v p)
  · have loc (p : ℕ) (pS : p∈S) : tot (p^v p)=if splitResidue p then (v p:ℤ)+1 else 1 := by
      have pr := Nat.prime_of_mem_primeFactors pS; rw [localFactor _ _ pr,splitChar p pr]
      by_cases sp : splitResidue p <;> by_cases k : inertResidue p <;> simp [sp,k,I p pS] at *
    have E := productGenus n N; change genus n=∏ p ∈ S,genus (p^v p) at E
    have eq : genus n=(-1:ZMod 4)^(∑ p ∈ S, if bad p then v p else 0) := by
      rw [E,← Finset.prod_pow_eq_pow_sum]; apply prod_congr rfl; intro p h
      exact signature (Nat.prime_of_mem_primeFactors h) _ (I p h)
    have iff : genus n=1 ↔ Even (∑ p ∈ S, if bad p then v p else 0) := by
      rw [eq]; rcases Nat.even_or_odd (∑ p ∈ S, if bad p then v p else 0) with h|h
      · simp [h,h.neg_one_pow]
      · rw [h.neg_one_pow]; exact iff_of_false (by decide) (Nat.not_even_iff_odd.mpr h)
    rw [prod,prod_congr rfl loc]
    by_cases h : Even (∑ p ∈ S, if bad p then v p else 0)
    · rw [ite_eq_left (iff.mpr h),ite_eq_left (And.intro I h)]
    · rw [ite_eq_right (fun e ↦ h (iff.mp e)),ite_eq_right (fun e ↦ h e.2)]
  · have neg := I; push Not at neg; obtain ⟨p,h,B,E⟩ := neg
    have P := Nat.prime_of_mem_primeFactors h
    have Bad : ¬splitResidue p := by dsimp [inertResidue] at B; dsimp [splitResidue]; omega
    have z : tot (p^v p)=0 := by rw [localFactor _ _ P,splitChar _ P]; simp [Bad,B,E]
    have zz := Finset.prod_eq_zero (f:=fun t ↦ tot (t^v t)) h z; rw [prod,zz,mul_zero]
    change _=(if (∀ p∈S, inertResidue p → Even (v p)) ∧ _ then _ else _); simp [I]

/-- **The number of signed representations by a square plus five times a square.**
Let $n\ge1$ and $e_p=v_p(n)$. The number of $(x,y)\in\mathbb Z^2$ with $x^2+5y^2=n$ is $0$ if $e_p$
is odd for some prime $p\equiv11,13,17,19\pmod{20}$, or if $e_2+\sum_{p\equiv3,7\ (20)}e_p$ is odd.
Otherwise it is $2\prod(e_p+1)$, the product over primes $p\equiv1,3,7,9\pmod{20}$.

Source: K. Conrad, [*Ideal classes and the Kronecker bound*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgroupKronecker.pdf),
§3, Theorems 3.1 and 3.3, pp. 6–8, for the two classes and the prime representation
criterion. The all-integer count is derived here from primitive representation numbers. -/
public theorem the_number_of_integral_representations_by_x_squared_plus_five_y_squared
    (n : ℕ) (hn : 0 < n) :
    let S := n.primeFactors; let v := n.factorization
    Nat.card {p : ℤ × ℤ // p.1^2+5*p.2^2=n}=
      if (∀ p∈S, (p%20=11 ∨ p%20=13 ∨ p%20=17 ∨ p%20=19) → Even (v p)) ∧
        Even (∑ p ∈ S, if p=2 ∨ p%20=3 ∨ p%20=7 then v p else 0) then
        2*∏ p ∈ S, (if p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9 then v p+1 else 1) else 0 := by
  have E := answer n hn.ne'; dsimp only [splitResidue,inertResidue,bad] at E
  exact_mod_cast E

end MetaMathlibExt
