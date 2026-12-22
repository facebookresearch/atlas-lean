/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.FieldTheory.KummerExtension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CubicComparison
open Polynomial NumberField Module
open scoped Matrix

section DenominatorDescent
variable {K : Type*} [Field K] [CharZero K]
variable (t g : K) (W : ℚ → ℚ → ℚ → K)
variable (Wdef : ∀ a b c, W a b c = (a : K) + (b : K) * t + (c : K) * g)
variable (intW : ∀ a b c : ℤ, IsIntegral ℤ (W a b c))
variable (m l : ℤ)
variable (Nm : ∀ a b c, Algebra.norm ℚ (W a b c) = a ^ 3 + m * b ^ 3 + l * c ^ 3 - 18 * a * b * c)
variable (nZ : ∀ z : K, IsIntegral ℤ z → ∃ a : ℤ, Algebra.norm ℚ z = a)
variable (small : ∀ u v w q : ℤ, (q = 2 ∨ q = 3) → 0 ≤ u → 0 ≤ v → 0 ≤ w → u < q → v < q → w < q →
  q ^ 3 ∣ u ^ 3 + m * v ^ 3 + l * w ^ 3 - 18 * u * v * w → u = 0 ∧ v = 0 ∧ w = 0)
include intW Nm nZ small Wdef in
private lemma saturated (p : ℕ) (hp : p = 2 ∨ p = 3) (a b c : ℤ)
    (hi : IsIntegral ℤ (W (a / p) (b / p) (c / p))) :
    (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c := by
  have pos : 0<(p:ℤ) := by rcases hp with rfl | rfl <;> decide
  let A := a % (p:ℤ); let B := b % (p:ℤ); let C := c % (p:ℤ)
  have repr (z : ℤ) : (↑(z%(p:ℤ)):ℚ)/(p:ℚ) = (z:ℚ)/p-(↑(z/(p:ℤ)):ℚ) := by
    have h : (p:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    field_simp; exact_mod_cast (by linear_combination Int.emod_add_mul_ediv z (p:ℤ) :
      z % (p:ℤ) = z-(p:ℤ)*(z/(p:ℤ)))
  have sub : W (A/p) (B/p) (C/p)=W (a/p) (b/p) (c/p)-W (a/(p:ℤ):ℤ) (b/(p:ℤ):ℤ) (c/(p:ℤ):ℤ) := by
    unfold A B C; rw [repr,repr,repr]; simp only [Wdef,Rat.cast_sub]; ring
  have h := hi.sub (intW (a/(p:ℤ)) (b/(p:ℤ)) (c/(p:ℤ))); rw [← sub] at h
  obtain ⟨n,hn⟩ := nZ _ h; rw [Nm] at hn
  have normD : (p:ℤ)^3 ∣ A^3+m*B^3+l*C^3-18*A*B*C := by
    use n; apply Int.cast_injective (α:=ℚ); push_cast
    have hnz : (p:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    field_simp at hn; linear_combination hn
  have bound (z : ℤ) : 0≤ z%(p:ℤ) ∧ z%(p:ℤ)<p :=
    ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
  obtain ⟨a0,a1⟩ : 0≤A ∧ A<p := bound a
  obtain ⟨b0,b1⟩ : 0≤B ∧ B<p := bound b
  obtain ⟨c0,c1⟩ : 0≤C ∧ C<p := bound c
  obtain ⟨ea,eb,ec⟩ := small A B C p (by rcases hp with rfl|rfl <;> simp) a0 b0 c0 a1 b1 c1 normD
  exact ⟨Int.dvd_of_emod_eq_zero ea, Int.dvd_of_emod_eq_zero eb, Int.dvd_of_emod_eq_zero ec⟩
include intW Wdef small nZ Nm in
private lemma integralCoordinates (denominator : ∀ x : K, IsIntegral ℤ x →
      ∃ a b c : ℤ, x=W (a/18) (b/18) (c/18)) (x : K) : IsIntegral ℤ x ↔ ∃ a b c : ℤ,x=W a b c := by
  constructor
  · intro hx; obtain ⟨a,b,c,rfl⟩ := denominator x hx
    have step (a b c : ℤ) (p d : ℕ) (hp : p=2 ∨ p=3) (hd : 0<d)
        (h : IsIntegral ℤ (W (a/(p*d:ℕ)) (b/(p*d:ℕ)) (c/(p*d:ℕ)))) :
        ∃ u v w : ℤ, W (a/(p*d:ℕ)) (b/(p*d:ℕ)) (c/(p*d:ℕ))=W (u/d) (v/d) (w/d) := by
      have hn : (p:ℚ)≠0 := by rcases hp with rfl | rfl <;> decide
      have hn' : (d:ℚ)≠0 := by positivity
      have e : (d:K)*W (a/(p*d:ℕ)) (b/(p*d:ℕ)) (c/(p*d:ℕ))=W (a/p) (b/p) (c/p) := by
        rw [Wdef,Wdef]; push_cast
        have H : (p:K)≠0 := by exact_mod_cast hn
        have H' : (d:K)≠0 := by exact_mod_cast hn'
        field_simp
      obtain ⟨⟨u,au⟩,⟨v,bv⟩,⟨w,cw⟩⟩ := saturated t g W Wdef intW m l Nm nZ small p hp a b c
        (e ▸ (isIntegral_natCast d).mul h)
      use u,v,w; rw [au,bv,cw]; push_cast; field_simp
    obtain ⟨u,v,w,e⟩ := step a b c 2 9 (Or.inl rfl) (by decide) hx
    rw [show (2*9:ℕ)=18 by decide] at e; push_cast at e; rw [e] at hx ⊢
    obtain ⟨U,V,W',f⟩ := step u v w 3 3 (Or.inr rfl) (by decide) hx
    rw [show (3*3:ℕ)=9 by decide] at f; push_cast at f; rw [f] at hx ⊢
    obtain ⟨A,B,C,j⟩ := step U V W' 3 1 (Or.inr rfl) (by decide) hx
    exact ⟨A,B,C,by simpa using j⟩
  · rintro ⟨a,b,c,rfl⟩; exact intW ..

end DenominatorDescent

namespace Six
private noncomputable def pol (R : Type*) [CommRing R] : R[X] := X^3-6
/-- The cubic field with a generator whose cube is six. -/
public abbrev K := AdjoinRoot (X^3-6 : ℚ[X])
private lemma mon (R : Type*) [CommRing R] [Nontrivial R] : (pol R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> unfold pol <;> compute_degree!
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] : (pol R).natDegree=3 := by
  unfold pol; compute_degree!
private lemma irr : Irreducible (pol ℤ) := by
  let primeTest : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 13)) (pol ℤ) (mon ℤ)
  simp only [pol,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_ofNat]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]; have hdeg : (X^3-6 : (ZMod 13)[X]).natDegree=3 := deg _
    rw [hdeg]; decide
  · intro x; simp only [IsRoot,eval_sub,eval_pow,eval_X,eval_ofNat]
    exact (by decide +kernel : ∀ z : ZMod 13,z^3-6≠0) x
@[expose] public local instance irreducible6 : Fact (Irreducible (X^3-6 : ℚ[X])) := by
  constructor
  simpa [pol] using ((mon ℤ).irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp irr
@[expose] public local instance field6 : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis' (show (X^3-6 : ℚ[X]).Monic by
    apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!)).finite
private noncomputable def t : K := AdjoinRoot.root _
private lemma cube : t^3=6 := by
  have h := AdjoinRoot.mk_self (f:=pol ℚ); change AdjoinRoot.mk (pol ℚ) (X^3-6)=0 at h
  rw [map_sub,map_pow,map_ofNat,AdjoinRoot.mk_X,sub_eq_zero] at h; exact h
private lemma intT : IsIntegral ℤ t := ⟨pol ℤ,mon ℤ,by simp [pol,cube]⟩
private noncomputable def g : K := t^2/1
private lemma gCube : g^3=36 := by
  unfold g; linear_combination (t^3+6)/1^3*cube
private lemma intG : IsIntegral ℤ g := by
  refine ⟨X^3-36, ?_, ?_⟩
  · apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!
  · simp [gCube]
private noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis' (mon ℚ)
private noncomputable def bas : Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr (deg ℚ))
private lemma basE (i : Fin 3) : bas i=t^i.val := by
  rw [bas,Basis.reindex_apply,pb.basis_eq_pow]; rfl
private def Xv (a b c : ℚ) : Fin 3 → ℚ := ![a,b,c]
private noncomputable def val (a b c : ℚ) : K := (a:K)+b*t+c*t^2
private lemma evalE (a b c : ℚ) : bas.equivFun.symm (Xv a b c)=val a b c := by
  rw [Basis.equivFun_symm_apply,Fin.sum_univ_three]; simp [basE,Xv,val,Algebra.smul_def]
private lemma coord (a b c : ℚ) : bas.equivFun (val a b c)=Xv a b c := by
  rw [←evalE,LinearEquiv.apply_symm_apply]
private lemma cover (x : K) : ∃ a b c : ℚ,x=val a b c := by
  let v := bas.equivFun x; use v 0,v 1,v 2; apply bas.equivFun.injective
  rw [coord]; funext i; fin_cases i <;> rfl
private lemma vt (a b c : ℚ) : val a b c*t=val (6*c) a b := by
  unfold val; push_cast; linear_combination (c:K)*cube
private lemma vt2 (a b c : ℚ) : val a b c*t^2=val (6*b) (6*c) a := by rw [sq,←mul_assoc,vt,vt]
private lemma mat (a b c : ℚ) : Algebra.leftMulMatrix bas (val a b c)=
    !![a,6*c,6*b;b,a,6*c;c,b,a] := by
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,basE]; change bas.equivFun (_*t^j.val) i=_
  fin_cases j <;> simp only [pow_zero,pow_one,mul_one,vt,vt2,coord] <;> fin_cases i <;> rfl
private lemma tr (a b c : ℚ) : Algebra.trace ℚ K (val a b c)=3*a := by
  rw [Algebra.trace_eq_matrix_trace bas,mat,Matrix.trace,Fin.sum_univ_three]; change a+a+a=_; ring
private lemma norm (a b c : ℚ) : Algebra.norm ℚ (val a b c)=a^3+6*b^3+36*c^3-18*a*b*c := by
  rw [Algebra.norm_eq_matrix_det bas,mat,Matrix.det_fin_three]; simp; ring
private lemma trZ (v : K) (h : IsIntegral ℤ v) : ∃ a : ℤ,Algebra.trace ℚ K v=a :=
  ⟨Algebra.trace ℤ (𝓞 K) (⟨v,h⟩:𝓞 K),(Algebra.coe_trace_int (⟨v,h⟩:𝓞 K)).symm⟩
private lemma nZ (v : K) (h : IsIntegral ℤ v) : ∃ a : ℤ,Algebra.norm ℚ v=a :=
  ⟨Algebra.norm ℤ (⟨v,h⟩:𝓞 K),(Algebra.coe_norm_int (⟨v,h⟩:𝓞 K)).symm⟩
private noncomputable def W (a b c : ℚ) := val a b (c/1)
private lemma Wdef (a b c : ℚ) : W a b c=(a:K)+b*t+c*g := by unfold W val g; push_cast; ring
private lemma sameW {a b c x y z : ℚ} (h : W a b c = W x y z) : a = x ∧ b = y ∧ c = z := by
  have e := congrArg bas.equivFun h; unfold W at e; rw [coord,coord] at e
  have e2 := congrFun e 2; change c/1=z/1 at e2
  exact ⟨congrFun e 0,congrFun e 1,by linarith⟩
private lemma Nm (a b c : ℚ) : Algebra.norm ℚ (W a b c)=a^3+6*b^3+36*c^3-18*a*b*c := by
  unfold W; rw [norm]; ring
private lemma intW (a b c : ℤ) : IsIntegral ℤ (W a b c) := by
  rw [Wdef]; push_cast
  exact ((isIntegral_intCast a).add ((isIntegral_intCast b).mul intT)).add
    ((isIntegral_intCast c).mul intG)
private lemma denominator (x : K) (hx : IsIntegral ℤ x) :
    ∃ a b c : ℤ, x=W (a/18) (b/18) (c/18) := by
  obtain ⟨u,v,w,rfl⟩ := cover x
  obtain ⟨A,ha⟩ := trZ _ hx
  obtain ⟨C,hc⟩ := trZ _ (hx.mul intT)
  obtain ⟨B,hb⟩ := trZ _ (hx.mul intG)
  rw [tr] at ha; rw [vt,tr] at hc
  have e : val u v w*g=val (6*v) (6*w) (u/1) := by
    unfold g val; push_cast; linear_combination ((w:K)*t+v)/1*cube
  rw [e,tr] at hb
  refine ⟨6*A,B,C,?_⟩; unfold W; congr 1 <;> push_cast <;> linarith
private lemma full (x : K) : IsIntegral ℤ x ↔ ∃ a b c : ℤ, x=W a b c := by
  have small (u v w q : ℤ) (hq : q=2 ∨ q=3) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w)
      (tu : u<q) (tv : v<q) (tw : w<q) (h : q^3 ∣ u^3+6*v^3+36*w^3-18*u*v*w) :
      u=0 ∧ v=0 ∧ w=0 := by
    rcases hq with rfl | rfl <;> interval_cases u <;> interval_cases v <;> interval_cases w <;>
      norm_num at *
  exact integralCoordinates t g W Wdef intW 6 36 (by simpa using Nm) nZ small denominator x

private abbrev O := 𝓞 K
private abbrev V := Fin 3 → ℤ
private noncomputable def elem (v : V) : O := ⟨W (v 0) (v 1) (v 2),intW ..⟩
private lemma inj : Function.Injective elem := by
  intro x y h; obtain ⟨e,f,j⟩ := sameW (congrArg Subtype.val h)
  funext i; fin_cases i <;> first | exact_mod_cast e | exact_mod_cast f | exact_mod_cast j
private lemma surj : Function.Surjective elem := by
  intro x; obtain ⟨a,b,c,e⟩ := (full x.val).mp x.property; exact ⟨![a,b,c],Subtype.ext e.symm⟩
private noncomputable def co := (Equiv.ofBijective elem ⟨inj,surj⟩).symm
private lemma ce (x : V) : co (elem x)=x := co.apply_symm_apply x
private lemma addE (x y : V) : elem (x+y)=elem x+elem y := by
  apply Subtype.ext; change W _ _ _ = W _ _ _ + W _ _ _; simp [Wdef]; ring
private noncomputable def coordZ : O ≃+ V where
  toEquiv := co
  map_add' x y := by
    obtain ⟨a,rfl⟩ := surj x; obtain ⟨b,rfl⟩ := surj y
    change co _ = co _ + co _; rw [←addE,ce,ce,ce]
private noncomputable def basisZ := Basis.ofEquivFun coordZ.toIntLinearEquiv
private noncomputable def tO : O := ⟨t,intT⟩
private noncomputable def gO : O := ⟨g,intG⟩
private lemma elemE (v : V) : elem v=(v 0:O)+v 1*tO+v 2*gO := by
  apply Subtype.ext; change W _ _ _=_; rw [Wdef]; push_cast; rfl
private lemma basisE (i : Fin 3) : basisZ i=elem (Pi.single i 1) := by
  rw [basisZ,Basis.coe_ofEquivFun]; rfl
private lemma three : Module.finrank ℤ O = 3 := by
  rw [Module.finrank_eq_card_basis basisZ,Fintype.card_fin]
private def mult (x y : V) : V :=
  ![x 0*y 0+6*(x 1*y 2+x 2*y 1), x 0*y 1+x 1*y 0+6*x 2*y 2,
    x 0*y 2+x 2*y 0+1*x 1*y 1]
private lemma mu (x y : V) : elem x*elem y=elem (mult x y) := by
  apply Subtype.ext; change W _ _ _ * W _ _ _ = W _ _ _
  simp [Wdef,mult,g]
  linear_combination (((x 2:K)*y 2*t)/1^2+((x 1:K)*y 2+(x 2:K)*y 1)/1)*cube
private lemma disc : NumberField.discr K= -972 := by
  have H (z : V) : Algebra.trace ℤ O (elem z)=3*z 0 := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_trace_int]
    change Algebra.trace ℚ K (val _ _ _)=_; rw [tr]; norm_cast
  rw [←NumberField.discr_eq_discr K basisZ,Algebra.discr_def]
  have M : Algebra.traceMatrix ℤ basisZ=!![3,0,0;0,0,18;0,18,0] := by
    ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,basisE,basisE,mu,H]
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [M]; decide +kernel
private lemma tEq : tO=elem ![0,1,0] := by rw [elemE]; simp
private lemma gEq : gO=elem ![0,0,1] := by rw [elemE]; simp
private lemma mulRel : tO^2=1*gO := by
  apply Subtype.ext; change t^2=1*g; unfold g; ring
private lemma principal (p : ℕ) (v : V) : elem v ∈ Ideal.span {(p:O)} ↔ ∀ i,(p:ℤ) ∣ v i := by
  rw [Ideal.mem_span_singleton]; have scale (u : V) : (p:O)*elem u=elem (fun i => (p:ℤ)*u i) := by
    rw [elemE,elemE]; push_cast; ring
  constructor
  · rintro ⟨x,e⟩; obtain ⟨u,rfl⟩ := surj x; rw [scale] at e; exact fun i => ⟨u i,congrFun (inj e) i⟩
  · intro h; choose u hu using h; exact ⟨elem u, by rw [scale]; exact congrArg elem (funext hu)⟩
private noncomputable def ev {A : Type*} [CommRing A] (r q : A)
    (hr : r ^ 2 = 1 * q) (hq : q ^ 2 = 6 * r) (hprod : r * q = 6) : O →+* A where
  toFun x := co x 0+co x 1*r+co x 2*q
  map_one' := by have e : (1:O)=elem ![1,0,0] := by rw [elemE]; simp
                 rw [e,ce]; simp
  map_zero' := by have e : (0:O)=elem ![0,0,0] := by rw [elemE]; simp
                  rw [e,ce]; simp
  map_add' x y := by obtain ⟨a,rfl⟩ := surj x; obtain ⟨b,rfl⟩ := surj y
                     rw [←addE,ce,ce,ce]; simp; ring
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := surj x; obtain ⟨b,rfl⟩ := surj y; rw [mu,ce,ce,ce]; simp [mult]
    linear_combination -(a 1:A)*b 1*hr-(a 2:A)*b 2*hq-((a 1:A)*b 2+(a 2:A)*b 1)*hprod
private lemma ev_e {A : Type*} [CommRing A] (r q : A) (hr hq hprod) (v : V) :
    ev r q hr hq hprod (elem v)=v 0+v 1*r+v 2*q := by change (co (elem v) 0: A)+_+_=_; rw [ce]
private lemma ev_t {A : Type*} [CommRing A] (r q : A) (hr hq hprod) : ev r q hr hq hprod tO=r := by
  rw [tEq,ev_e]; simp
private lemma ev_g {A : Type*} [CommRing A] (r q : A) (hr hq hprod) : ev r q hr hq hprod gO=q := by
  rw [gEq,ev_e]; simp
private local instance splitPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private def roots : Fin 3 → ℤ := ![3,5,6]
private def r (i : Fin 3) : F := roots i
private def q (i : Fin 3) : F := 1*(r i)^2
private lemma identities (i : Fin 3) : (r i)^2=1*q i ∧ (q i)^2=6*r i ∧ r i*q i=6 := by
  fin_cases i <;> decide +kernel
private noncomputable def phi (i : Fin 3) := ev (r i) (q i) (identities i).1
  (identities i).2.1 (identities i).2.2
private noncomputable def primeI (i : Fin 3) := RingHom.ker (phi i)
private lemma onto (i : Fin 3) : Function.Surjective (phi i) := by
  intro z; obtain ⟨a,rfl⟩ := ZMod.intCast_surjective z; exact ⟨a,map_intCast _ _⟩
private lemma maximal (i) : (primeI i).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (onto i)
private lemma normP (i) : (primeI i).absNorm=7 := by
  rw [primeI,Ideal.absNorm_eq_natCard,Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (onto i)).toEquiv,Nat.card_eq_fintype_card,ZMod.card]
private lemma twoGen (i) : primeI i=Ideal.span {(7:O),tO-(roots i:O)} := by
  let I := Ideal.span {(7:O),tO-(roots i:O)}
  let f := Ideal.Quotient.mk I
  have hin : I≤primeI i := by
    apply Ideal.span_le.mpr; intro x hx
    rcases hx with hx|hx
    · subst x; change phi i 7=0; rw [map_ofNat]; decide
    · obtain rfl : x=tO-(roots i:O) := hx; change phi i (tO-_)=0
      rw [map_sub,map_intCast,phi,ev_t]; exact sub_self _
  have pz : f 7=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have tr : f tO=(roots i:O ⧸ I) := by
    have e := (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mpr (Ideal.subset_span
      (by simp : tO-(roots i:O) ∈ ({(7:O),tO-(roots i:O)} : Set O)))
    simpa [map_sub] using sub_eq_zero.mp (map_sub f _ _ ▸ e)
  have castP : (7:O ⧸ I)=0 := by rw [map_ofNat] at pz; exact pz
  have gf : f gO=(1:O ⧸ I)*(roots i)^2 := by
    have h := congrArg f mulRel; simp only [map_pow,map_mul,map_one,tr] at h
    linear_combination -1*h - 0 * f gO*castP
  apply le_antisymm _ hin; intro x hx; obtain ⟨v,rfl⟩ := surj x
  change phi i (elem v)=0 at hx; rw [phi,ev_e] at hx
  let a := v 0+v 1*roots i+v 2*(1*(roots i)^2)
  have hd : (7:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [a,r,q] using hx)
  obtain ⟨j,hj⟩ := hd; apply Ideal.Quotient.eq_zero_iff_mem.mp
  have e : f (elem v)=(a:O ⧸ I) := by rw [elemE]; simp [map_add,map_mul,map_intCast,tr,gf,a]
  change f _=0; rw [e,hj]; push_cast; rw [castP,zero_mul]
private lemma neq {i j : Fin 3} (h : i ≠ j) : primeI i ≠ primeI j := by
  intro eq; have hm : tO-(roots i:O)∈primeI i := by rw [twoGen]; exact Ideal.subset_span (by simp)
  rw [eq] at hm; change phi j (tO-_)=0 at hm; rw [map_sub,map_intCast,phi,ev_t,sub_eq_zero] at hm
  exact h ((by decide +kernel : Function.Injective r) hm.symm)
private lemma splitProd : primeI 0*primeI 1*primeI 2=Ideal.span {(7:O)} := by
  have cop {i j : Fin 3} (h : i≠j) := Ideal.isCoprime_iff_sup_eq.mpr
    ((maximal i).coprime_of_ne (maximal j) (neq h))
  rw [Ideal.mul_eq_inf_of_isCoprime (IsCoprime.mul_left (cop (by decide : (0:Fin 3)≠2))
    (cop (by decide : (1:Fin 3)≠2))), Ideal.mul_eq_inf_of_isCoprime (cop (by decide : (0:Fin 3)≠1))]
  ext x; obtain ⟨v,rfl⟩ := surj x
  change _ ↔ elem v ∈ Ideal.span {((7:ℕ):O)}; rw [principal]
  change ((phi 0 (elem v)=0 ∧ phi 1 (elem v)=0) ∧ phi 2 (elem v)=0) ↔ _
  simp only [phi,ev_e]; constructor
  · intro h; have base : ∀ a b c : F, ((a+b*r 0+c*q 0=0 ∧ a+b*r 1+c*q 1=0) ∧
        a+b*r 2+c*q 2=0) → a=0 ∧ b=0 ∧ c=0 := by decide +kernel
    obtain ⟨e,f,g⟩ := base _ _ _ h; intro i; apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    fin_cases i <;> assumption
  · intro h; have h0 (i) := (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 7).mpr (h i)
    simp [h0]

private local instance inertPrime : Fact (Nat.Prime 13) := ⟨by decide⟩
private lemma inertCriterion (x : O) : x ∈ Ideal.span {(13:O)} ↔
    ((Algebra.norm ℤ x : ℤ) : ZMod 13)=0 := by
  obtain ⟨v,rfl⟩ := surj x
  have normZ : Algebra.norm ℤ (elem v)=(v 0)^3+6*(v 1)^3+36*(v 2)^3-18*(v 0)*(v 1)*(v 2) := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (W _ _ _)=_; rw [Nm]; push_cast; rfl
  rw [normZ]; change elem v ∈ Ideal.span {((13:ℕ):O)} ↔ _
  rw [principal]; push_cast
  have h (i) := ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 13
  constructor
  · intro e; simp [(h _).mpr (e _)]
  · intro e
    have test : ∀ a b c : ZMod 13, a^3+6*b^3+36*c^3-18*a*b*c=0 → a=0 ∧ b=0 ∧ c=0 := by
      decide +kernel
    obtain ⟨a,b,c⟩ := test _ _ _ e
    intro i; apply (h i).mp; fin_cases i <;> assumption
private lemma inert : (Ideal.span {(13:O)}).IsPrime := by
  refine ⟨?_,fun {x y} h => ?_⟩
  · intro ht; have h : (1:O) ∈ Ideal.span {(13:O)} := ht ▸ Submodule.mem_top
    have t := (inertCriterion _).mp h; rw [map_one,Int.cast_one] at t; exact one_ne_zero t
  · have e := (inertCriterion _).mp h; rw [map_mul,Int.cast_mul,mul_eq_zero] at e
    exact e.imp (inertCriterion _).mpr (inertCriterion _).mpr
private lemma inertNorm : (Ideal.span {(13:O)}).absNorm=2197 := by
  change (Ideal.span {((13:ℕ):O)}).absNorm=_; rw [Ideal.absNorm_span_natCast,three]; decide
private lemma noOther (z : K) : z^3 ≠ 12 := by
  intro h; have hi : IsIntegral ℤ z := by
    refine ⟨X^3-12, ?_, ?_⟩
    · apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!
    · simp [h]
  have e : (⟨z,hi⟩:O)^3 = 12 := Subtype.ext h
  have v : (phi 0 (⟨z,hi⟩ : O))^3 = 12 :=
    (map_pow (phi 0) _ 3).symm.trans ((congrArg (phi 0) e).trans (map_ofNat _ _))
  exact (by decide +kernel : ∀ a : F, a^3≠12) _ v

end Six

namespace Twelve
private noncomputable def pol (R : Type*) [CommRing R] : R[X] := X^3-12
/-- The cubic field with a generator whose cube is twelve. -/
public abbrev K := AdjoinRoot (X^3-12 : ℚ[X])
private lemma mon (R : Type*) [CommRing R] [Nontrivial R] : (pol R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> unfold pol <;> compute_degree!
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] : (pol R).natDegree=3 := by
  unfold pol; compute_degree!
private lemma irr : Irreducible (pol ℤ) := by
  let primeTest : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) (pol ℤ) (mon ℤ)
  simp only [pol,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_ofNat]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]; have hdeg : (X^3-12 : (ZMod 7)[X]).natDegree=3 := deg _
    rw [hdeg]; decide
  · intro x; simp only [IsRoot,eval_sub,eval_pow,eval_X,eval_ofNat]
    exact (by decide +kernel : ∀ z : ZMod 7,z^3-12≠0) x
@[expose] public local instance irreducible12 : Fact (Irreducible (X^3-12 : ℚ[X])) := by
  constructor
  simpa [pol] using ((mon ℤ).irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp irr
@[expose] public local instance field12 : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis' (show (X^3-12 : ℚ[X]).Monic by
    apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!)).finite
private noncomputable def t : K := AdjoinRoot.root _
private lemma cube : t^3=12 := by
  have h := AdjoinRoot.mk_self (f:=pol ℚ); change AdjoinRoot.mk (pol ℚ) (X^3-12)=0 at h
  rw [map_sub,map_pow,map_ofNat,AdjoinRoot.mk_X,sub_eq_zero] at h; exact h
private lemma intT : IsIntegral ℤ t := ⟨pol ℤ,mon ℤ,by simp [pol,cube]⟩
private noncomputable def g : K := t^2/2
private lemma gCube : g^3=18 := by
  unfold g; linear_combination (t^3+12)/2^3*cube
private lemma intG : IsIntegral ℤ g := by
  refine ⟨X^3-18, ?_, ?_⟩
  · apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!
  · simp [gCube]
private noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis' (mon ℚ)
private noncomputable def bas : Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr (deg ℚ))
private lemma basE (i : Fin 3) : bas i=t^i.val := by
  rw [bas,Basis.reindex_apply,pb.basis_eq_pow]; rfl
private def Xv (a b c : ℚ) : Fin 3 → ℚ := ![a,b,c]
private noncomputable def val (a b c : ℚ) : K := (a:K)+b*t+c*t^2
private lemma evalE (a b c : ℚ) : bas.equivFun.symm (Xv a b c)=val a b c := by
  rw [Basis.equivFun_symm_apply,Fin.sum_univ_three]; simp [basE,Xv,val,Algebra.smul_def]
private lemma coord (a b c : ℚ) : bas.equivFun (val a b c)=Xv a b c := by
  rw [←evalE,LinearEquiv.apply_symm_apply]
private lemma cover (x : K) : ∃ a b c : ℚ,x=val a b c := by
  let v := bas.equivFun x; use v 0,v 1,v 2; apply bas.equivFun.injective
  rw [coord]; funext i; fin_cases i <;> rfl
private lemma vt (a b c : ℚ) : val a b c*t=val (12*c) a b := by
  unfold val; push_cast; linear_combination (c:K)*cube
private lemma vt2 (a b c : ℚ) : val a b c*t^2=val (12*b) (12*c) a := by rw [sq,←mul_assoc,vt,vt]
private lemma mat (a b c : ℚ) : Algebra.leftMulMatrix bas (val a b c)=
    !![a,12*c,12*b;b,a,12*c;c,b,a] := by
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,basE]; change bas.equivFun (_*t^j.val) i=_
  fin_cases j <;> simp only [pow_zero,pow_one,mul_one,vt,vt2,coord] <;> fin_cases i <;> rfl
private lemma tr (a b c : ℚ) : Algebra.trace ℚ K (val a b c)=3*a := by
  rw [Algebra.trace_eq_matrix_trace bas,mat,Matrix.trace,Fin.sum_univ_three]; change a+a+a=_; ring
private lemma norm (a b c : ℚ) : Algebra.norm ℚ (val a b c)=a^3+12*b^3+144*c^3-36*a*b*c := by
  rw [Algebra.norm_eq_matrix_det bas,mat,Matrix.det_fin_three]; simp; ring
private lemma trZ (v : K) (h : IsIntegral ℤ v) : ∃ a : ℤ,Algebra.trace ℚ K v=a :=
  ⟨Algebra.trace ℤ (𝓞 K) (⟨v,h⟩:𝓞 K),(Algebra.coe_trace_int (⟨v,h⟩:𝓞 K)).symm⟩
private lemma nZ (v : K) (h : IsIntegral ℤ v) : ∃ a : ℤ,Algebra.norm ℚ v=a :=
  ⟨Algebra.norm ℤ (⟨v,h⟩:𝓞 K),(Algebra.coe_norm_int (⟨v,h⟩:𝓞 K)).symm⟩
private noncomputable def W (a b c : ℚ) := val a b (c/2)
private lemma Wdef (a b c : ℚ) : W a b c=(a:K)+b*t+c*g := by unfold W val g; push_cast; ring
private lemma sameW {a b c x y z : ℚ} (h : W a b c = W x y z) : a = x ∧ b = y ∧ c = z := by
  have e := congrArg bas.equivFun h; unfold W at e; rw [coord,coord] at e
  have e2 := congrFun e 2; change c/2=z/2 at e2
  exact ⟨congrFun e 0,congrFun e 1,by linarith⟩
private lemma Nm (a b c : ℚ) : Algebra.norm ℚ (W a b c)=a^3+12*b^3+18*c^3-18*a*b*c := by
  unfold W; rw [norm]; ring
private lemma intW (a b c : ℤ) : IsIntegral ℤ (W a b c) := by
  rw [Wdef]; push_cast
  exact ((isIntegral_intCast a).add ((isIntegral_intCast b).mul intT)).add
    ((isIntegral_intCast c).mul intG)
private lemma denominator (x : K) (hx : IsIntegral ℤ x) :
    ∃ a b c : ℤ, x=W (a/18) (b/18) (c/18) := by
  obtain ⟨u,v,w,rfl⟩ := cover x
  obtain ⟨A,ha⟩ := trZ _ hx
  obtain ⟨C,hc⟩ := trZ _ (hx.mul intT)
  obtain ⟨B,hb⟩ := trZ _ (hx.mul intG)
  rw [tr] at ha; rw [vt,tr] at hc
  have e : val u v w*g=val (6*v) (6*w) (u/2) := by
    unfold g val; push_cast; linear_combination ((w:K)*t+v)/2*cube
  rw [e,tr] at hb
  refine ⟨6*A,B,C,?_⟩; unfold W; congr 1 <;> push_cast <;> linarith
private lemma full (x : K) : IsIntegral ℤ x ↔ ∃ a b c : ℤ, x=W a b c := by
  have small (u v w q : ℤ) (hq : q=2 ∨ q=3) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w)
      (tu : u<q) (tv : v<q) (tw : w<q) (h : q^3 ∣ u^3+12*v^3+18*w^3-18*u*v*w) :
      u=0 ∧ v=0 ∧ w=0 := by
    rcases hq with rfl | rfl <;> interval_cases u <;> interval_cases v <;> interval_cases w <;>
      norm_num at *
  exact integralCoordinates t g W Wdef intW 12 18 (by simpa using Nm) nZ small denominator x

private abbrev O := 𝓞 K
private abbrev V := Fin 3 → ℤ
private noncomputable def elem (v : V) : O := ⟨W (v 0) (v 1) (v 2),intW ..⟩
private lemma inj : Function.Injective elem := by
  intro x y h; obtain ⟨e,f,j⟩ := sameW (congrArg Subtype.val h)
  funext i; fin_cases i <;> first | exact_mod_cast e | exact_mod_cast f | exact_mod_cast j
private lemma surj : Function.Surjective elem := by
  intro x; obtain ⟨a,b,c,e⟩ := (full x.val).mp x.property; exact ⟨![a,b,c],Subtype.ext e.symm⟩
private noncomputable def co := (Equiv.ofBijective elem ⟨inj,surj⟩).symm
private lemma ce (x : V) : co (elem x)=x := co.apply_symm_apply x
private lemma addE (x y : V) : elem (x+y)=elem x+elem y := by
  apply Subtype.ext; change W _ _ _ = W _ _ _ + W _ _ _; simp [Wdef]; ring
private noncomputable def coordZ : O ≃+ V where
  toEquiv := co
  map_add' x y := by
    obtain ⟨a,rfl⟩ := surj x; obtain ⟨b,rfl⟩ := surj y
    change co _ = co _ + co _; rw [←addE,ce,ce,ce]
private noncomputable def basisZ := Basis.ofEquivFun coordZ.toIntLinearEquiv
private noncomputable def tO : O := ⟨t,intT⟩
private noncomputable def gO : O := ⟨g,intG⟩
private lemma elemE (v : V) : elem v=(v 0:O)+v 1*tO+v 2*gO := by
  apply Subtype.ext; change W _ _ _=_; rw [Wdef]; push_cast; rfl
private lemma basisE (i : Fin 3) : basisZ i=elem (Pi.single i 1) := by
  rw [basisZ,Basis.coe_ofEquivFun]; rfl
private lemma three : Module.finrank ℤ O = 3 := by
  rw [Module.finrank_eq_card_basis basisZ,Fintype.card_fin]
private def mult (x y : V) : V :=
  ![x 0*y 0+6*(x 1*y 2+x 2*y 1), x 0*y 1+x 1*y 0+3*x 2*y 2,
    x 0*y 2+x 2*y 0+2*x 1*y 1]
private lemma mu (x y : V) : elem x*elem y=elem (mult x y) := by
  apply Subtype.ext; change W _ _ _ * W _ _ _ = W _ _ _
  simp [Wdef,mult,g]
  linear_combination (((x 2:K)*y 2*t)/2^2+((x 1:K)*y 2+(x 2:K)*y 1)/2)*cube
private lemma disc : NumberField.discr K= -972 := by
  have H (z : V) : Algebra.trace ℤ O (elem z)=3*z 0 := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_trace_int]
    change Algebra.trace ℚ K (val _ _ _)=_; rw [tr]; norm_cast
  rw [←NumberField.discr_eq_discr K basisZ,Algebra.discr_def]
  have M : Algebra.traceMatrix ℤ basisZ=!![3,0,0;0,0,18;0,18,0] := by
    ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,basisE,basisE,mu,H]
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [M]; decide +kernel
private lemma tEq : tO=elem ![0,1,0] := by rw [elemE]; simp
private lemma gEq : gO=elem ![0,0,1] := by rw [elemE]; simp
private lemma mulRel : tO^2=2*gO := by
  apply Subtype.ext; change t^2=2*g; unfold g; ring
private lemma principal (p : ℕ) (v : V) : elem v ∈ Ideal.span {(p:O)} ↔ ∀ i,(p:ℤ) ∣ v i := by
  rw [Ideal.mem_span_singleton]; have scale (u : V) : (p:O)*elem u=elem (fun i => (p:ℤ)*u i) := by
    rw [elemE,elemE]; push_cast; ring
  constructor
  · rintro ⟨x,e⟩; obtain ⟨u,rfl⟩ := surj x; rw [scale] at e; exact fun i => ⟨u i,congrFun (inj e) i⟩
  · intro h; choose u hu using h; exact ⟨elem u, by rw [scale]; exact congrArg elem (funext hu)⟩
private noncomputable def ev {A : Type*} [CommRing A] (r q : A)
    (hr : r ^ 2 = 2 * q) (hq : q ^ 2 = 3 * r) (hprod : r * q = 6) : O →+* A where
  toFun x := co x 0+co x 1*r+co x 2*q
  map_one' := by have e : (1:O)=elem ![1,0,0] := by rw [elemE]; simp
                 rw [e,ce]; simp
  map_zero' := by have e : (0:O)=elem ![0,0,0] := by rw [elemE]; simp
                  rw [e,ce]; simp
  map_add' x y := by obtain ⟨a,rfl⟩ := surj x; obtain ⟨b,rfl⟩ := surj y
                     rw [←addE,ce,ce,ce]; simp; ring
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := surj x; obtain ⟨b,rfl⟩ := surj y; rw [mu,ce,ce,ce]; simp [mult]
    linear_combination -(a 1:A)*b 1*hr-(a 2:A)*b 2*hq-((a 1:A)*b 2+(a 2:A)*b 1)*hprod
private lemma ev_e {A : Type*} [CommRing A] (r q : A) (hr hq hprod) (v : V) :
    ev r q hr hq hprod (elem v)=v 0+v 1*r+v 2*q := by change (co (elem v) 0: A)+_+_=_; rw [ce]
private lemma ev_t {A : Type*} [CommRing A] (r q : A) (hr hq hprod) : ev r q hr hq hprod tO=r := by
  rw [tEq,ev_e]; simp
private lemma ev_g {A : Type*} [CommRing A] (r q : A) (hr hq hprod) : ev r q hr hq hprod gO=q := by
  rw [gEq,ev_e]; simp
private local instance splitPrime : Fact (Nat.Prime 13) := ⟨by decide⟩
private abbrev F := ZMod 13
private def roots : Fin 3 → ℤ := ![4,10,12]
private def r (i : Fin 3) : F := roots i
private def q (i : Fin 3) : F := 7*(r i)^2
private lemma identities (i : Fin 3) : (r i)^2=2*q i ∧ (q i)^2=3*r i ∧ r i*q i=6 := by
  fin_cases i <;> decide +kernel
private noncomputable def phi (i : Fin 3) := ev (r i) (q i) (identities i).1
  (identities i).2.1 (identities i).2.2
private noncomputable def primeI (i : Fin 3) := RingHom.ker (phi i)
private lemma onto (i : Fin 3) : Function.Surjective (phi i) := by
  intro z; obtain ⟨a,rfl⟩ := ZMod.intCast_surjective z; exact ⟨a,map_intCast _ _⟩
private lemma maximal (i) : (primeI i).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (onto i)
private lemma normP (i) : (primeI i).absNorm=13 := by
  rw [primeI,Ideal.absNorm_eq_natCard,Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (onto i)).toEquiv,Nat.card_eq_fintype_card,ZMod.card]
private lemma twoGen (i) : primeI i=Ideal.span {(13:O),tO-(roots i:O)} := by
  let I := Ideal.span {(13:O),tO-(roots i:O)}
  let f := Ideal.Quotient.mk I
  have hin : I≤primeI i := by
    apply Ideal.span_le.mpr; intro x hx
    rcases hx with hx|hx
    · subst x; change phi i 13=0; rw [map_ofNat]; decide
    · obtain rfl : x=tO-(roots i:O) := hx; change phi i (tO-_)=0
      rw [map_sub,map_intCast,phi,ev_t]; exact sub_self _
  have pz : f 13=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have tr : f tO=(roots i:O ⧸ I) := by
    have e := (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mpr (Ideal.subset_span
      (by simp : tO-(roots i:O) ∈ ({(13:O),tO-(roots i:O)} : Set O)))
    simpa [map_sub] using sub_eq_zero.mp (map_sub f _ _ ▸ e)
  have castP : (13:O ⧸ I)=0 := by rw [map_ofNat] at pz; exact pz
  have gf : f gO=(7:O ⧸ I)*(roots i)^2 := by
    have h := congrArg f mulRel; simp only [map_pow,map_mul,map_ofNat,tr] at h
    linear_combination -7*h - 1 * f gO*castP
  apply le_antisymm _ hin; intro x hx; obtain ⟨v,rfl⟩ := surj x
  change phi i (elem v)=0 at hx; rw [phi,ev_e] at hx
  let a := v 0+v 1*roots i+v 2*(7*(roots i)^2)
  have hd : (13:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [a,r,q] using hx)
  obtain ⟨j,hj⟩ := hd; apply Ideal.Quotient.eq_zero_iff_mem.mp
  have e : f (elem v)=(a:O ⧸ I) := by rw [elemE]; simp [map_add,map_mul,map_intCast,tr,gf,a]
  change f _=0; rw [e,hj]; push_cast; rw [castP,zero_mul]
private lemma neq {i j : Fin 3} (h : i ≠ j) : primeI i ≠ primeI j := by
  intro eq; have hm : tO-(roots i:O)∈primeI i := by rw [twoGen]; exact Ideal.subset_span (by simp)
  rw [eq] at hm; change phi j (tO-_)=0 at hm; rw [map_sub,map_intCast,phi,ev_t,sub_eq_zero] at hm
  exact h ((by decide +kernel : Function.Injective r) hm.symm)
private lemma splitProd : primeI 0*primeI 1*primeI 2=Ideal.span {(13:O)} := by
  have cop {i j : Fin 3} (h : i≠j) := Ideal.isCoprime_iff_sup_eq.mpr
    ((maximal i).coprime_of_ne (maximal j) (neq h))
  rw [Ideal.mul_eq_inf_of_isCoprime (IsCoprime.mul_left (cop (by decide : (0:Fin 3)≠2))
    (cop (by decide : (1:Fin 3)≠2))), Ideal.mul_eq_inf_of_isCoprime (cop (by decide : (0:Fin 3)≠1))]
  ext x; obtain ⟨v,rfl⟩ := surj x
  change _ ↔ elem v ∈ Ideal.span {((13:ℕ):O)}; rw [principal]
  change ((phi 0 (elem v)=0 ∧ phi 1 (elem v)=0) ∧ phi 2 (elem v)=0) ↔ _
  simp only [phi,ev_e]; constructor
  · intro h; have base : ∀ a b c : F, ((a+b*r 0+c*q 0=0 ∧ a+b*r 1+c*q 1=0) ∧
        a+b*r 2+c*q 2=0) → a=0 ∧ b=0 ∧ c=0 := by decide +kernel
    obtain ⟨e,f,g⟩ := base _ _ _ h; intro i; apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp
    fin_cases i <;> assumption
  · intro h; have h0 (i) := (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 13).mpr (h i)
    simp [h0]

private local instance inertPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
private lemma inertCriterion (x : O) : x ∈ Ideal.span {(7:O)} ↔
    ((Algebra.norm ℤ x : ℤ) : ZMod 7)=0 := by
  obtain ⟨v,rfl⟩ := surj x
  have normZ : Algebra.norm ℤ (elem v)=(v 0)^3+12*(v 1)^3+18*(v 2)^3-18*(v 0)*(v 1)*(v 2) := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (W _ _ _)=_; rw [Nm]; push_cast; rfl
  rw [normZ]; change elem v ∈ Ideal.span {((7:ℕ):O)} ↔ _
  rw [principal]; push_cast
  have h (i) := ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 7
  constructor
  · intro e; simp [(h _).mpr (e _)]
  · intro e
    have test : ∀ a b c : ZMod 7, a^3+12*b^3+18*c^3-18*a*b*c=0 → a=0 ∧ b=0 ∧ c=0 := by
      decide +kernel
    obtain ⟨a,b,c⟩ := test _ _ _ e
    intro i; apply (h i).mp; fin_cases i <;> assumption
private lemma inert : (Ideal.span {(7:O)}).IsPrime := by
  refine ⟨?_,fun {x y} h => ?_⟩
  · intro ht; have h : (1:O) ∈ Ideal.span {(7:O)} := ht ▸ Submodule.mem_top
    have t := (inertCriterion _).mp h; rw [map_one,Int.cast_one] at t; exact one_ne_zero t
  · have e := (inertCriterion _).mp h; rw [map_mul,Int.cast_mul,mul_eq_zero] at e
    exact e.imp (inertCriterion _).mpr (inertCriterion _).mpr
private lemma inertNorm : (Ideal.span {(7:O)}).absNorm=343 := by
  change (Ideal.span {((7:ℕ):O)}).absNorm=_; rw [Ideal.absNorm_span_natCast,three]; decide
private lemma noOther (z : K) : z^3 ≠ 6 := by
  intro h; have hi : IsIntegral ℤ z := by
    refine ⟨X^3-6, ?_, ?_⟩
    · apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!
    · simp [h]
  have e : (⟨z,hi⟩:O)^3 = 6 := Subtype.ext h
  have v : (phi 0 (⟨z,hi⟩ : O))^3 = 6 :=
    (map_pow (phi 0) _ 3).symm.trans ((congrArg (phi 0) e).trans (map_ofNat _ _))
  exact (by decide +kernel : ∀ a : F, a^3≠6) _ v

end Twelve

attribute [local instance] Six.irreducible6 Six.field6 Twelve.irreducible12 Twelve.field12
open IntermediateField
private lemma realDegree {x y : ℝ} (hx : x ^ 3 = 6) (hy : y ^ 3 = 12) :
    Module.finrank ℚ ℚ⟮x,y⟯=9 := by
  let A := ℚ⟮x⟯
  have h6 : aeval x (Six.pol ℚ)=0 := by
    simp only [Six.pol,map_sub,map_pow,aeval_X,map_ofNat,hx,sub_self]
  have hI : IsIntegral ℚ x := ⟨_,Six.mon _,h6⟩
  have eq := minpoly.eq_of_irreducible_of_monic Six.irreducible6.out h6 (Six.mon _)
  let e : Six.K ≃ₐ[ℚ] A := (AdjoinRoot.algEquivOfEq ℚ _ _ eq).trans (adjoinRootEquivAdjoin ℚ hI)
  have hA : Module.finrank ℚ A=3 := by rw [adjoin.finrank hI,←eq]; exact Six.deg ℚ
  have hy' : Irreducible (X^3-C (12:A)) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_three
    intro z hz; apply Six.noOther (e.symm z)
    rw [← map_pow,hz,map_ofNat]
  have ae : aeval y (X^3-C (12:A))=0 := by simp only [map_sub,map_pow,aeval_X,map_ofNat,hy,sub_self]
  have mon := monic_X_pow_sub_C (12:A) (by decide : 3≠0)
  have iy : IsIntegral A y := ⟨_,mon,ae⟩
  have topdeg : Module.finrank A A⟮y⟯=3 := by
    rw [adjoin.finrank iy, ← minpoly.eq_of_irreducible_of_monic hy' ae mon,natDegree_X_pow_sub_C]
  rw [←adjoin_simple_adjoin_simple]; change Module.finrank ℚ A⟮y⟯=_
  rw [← Module.finrank_mul_finrank ℚ A A⟮y⟯,hA,topdeg]
private lemma sameField {x y : ℝ} (hx : x ^ 3 = 6) (hy : y ^ 3 = 12) :
    (y/x)^3=2 ∧ (x^2/y)^3=3 ∧ ℚ⟮x,y⟯=ℚ⟮y/x,x^2/y⟯ := by
  have a : x≠0 := by rintro rfl; norm_num at hx
  have b : y≠0 := by rintro rfl; norm_num at hy
  refine ⟨by rw [div_pow,hy,hx]; norm_num,
    by rw [div_pow,hy,show (x^2)^3=(x^3)^2 by ring,hx]; norm_num,?_⟩
  let A := ℚ⟮x,y⟯; let B := ℚ⟮y/x,x^2/y⟯
  have am : x∈A := subset_adjoin _ _ (by simp)
  have bm : y∈A := subset_adjoin _ _ (by simp)
  have cm : y/x∈B := subset_adjoin _ _ (by simp)
  have dm : x^2/y∈B := subset_adjoin _ _ (by simp)
  have xm : x∈B := by
    have eq : y/x*(x^2/y)=x := by field_simp
    exact eq ▸ B.mul_mem cm dm
  have ym : y∈B := by simpa [a] using B.mul_mem cm xm
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · exact Set.insert_subset xm (Set.singleton_subset_iff.mpr ym)
  · exact Set.insert_subset (A.div_mem bm am)
      (Set.singleton_subset_iff.mpr (A.div_mem (A.pow_mem am 2) bm))

/-- Integral basis, discriminant and the two prime factorizations of a cubic field. -/
public def factorizationProfile (L : Type*) [Field L] [NumberField L] (m d p q : ℕ)
    (r : Fin 3 → ℤ) : Prop :=
  let O := 𝓞 L
  ∃ t g : O, t^3=(m:O) ∧ t^2=(d:O)*g ∧
    (∃ b : Basis (Fin 3) ℤ O, ∀ i, b i=(![1,t,g] : Fin 3 → O) i) ∧
    NumberField.discr L = -972 ∧
    let P := fun i => Ideal.span {(p:O),t-(r i:O)}
    Function.Injective P ∧ (∀ i, (P i).IsMaximal ∧ (P i).absNorm=p) ∧
    P 0*P 1*P 2=Ideal.span {(p:O)} ∧
    (Ideal.span {(q:O)}).IsPrime ∧ (Ideal.span {(q:O)}).absNorm=q^3

namespace Six
private lemma profile : factorizationProfile K 6 1 7 13 roots := by
  refine ⟨tO,gO,Subtype.ext cube,mulRel,⟨basisZ,?_⟩,disc,?_,?_,?_,inert,inertNorm⟩
  · intro i; rw [basisE,elemE]; fin_cases i <;> simp
  · intro i j h; by_contra ne; apply neq ne; simpa only [Nat.cast_ofNat,twoGen] using h
  · intro i; simpa only [Nat.cast_ofNat,twoGen] using And.intro (maximal i) (normP i)
  · simpa only [Nat.cast_ofNat,twoGen] using splitProd
end Six

namespace Twelve
private lemma profile : factorizationProfile K 12 2 13 7 roots := by
  refine ⟨tO,gO,Subtype.ext cube,mulRel,⟨basisZ,?_⟩,disc,?_,?_,?_,inert,inertNorm⟩
  · intro i; rw [basisE,elemE]; fin_cases i <;> simp
  · intro i j h; by_contra ne; apply neq ne; simpa only [Nat.cast_ofNat,twoGen] using h
  · intro i; simpa only [Nat.cast_ofNat,twoGen] using And.intro (maximal i) (normP i)
  · simpa only [Nat.cast_ofNat,twoGen] using splitProd
end Twelve

end CubicComparison
open CubicComparison IntermediateField
attribute [local instance] Six.irreducible6 Six.field6 Twelve.irreducible12 Twelve.field12
/-- **Opposite prime splitting in the pure cubics of six and twelve.**
Let x and y be the real cube roots of 6 and 12. The respective integral bases are 1,x,x² and
1,y,y²/2. Both field discriminants are −972. At 7 the first field has three norm-seven primes,
with x reducing to 3, 5 and 6, while 7 stays prime of norm 343 in the second. At 13 the first
field has one prime of norm 2197, while the second has three norm-thirteen primes with y reducing
to 4, 10 and 12. Neither field embeds in the other over the rationals. Their real compositum has
degree nine and is also generated by the real cube roots of 2 and 3.

Source: I. Kiming, [Arithmetic in Pure Cubic Fields after Dedekind, Thm. 1, p. 1 and remark, p. 6](https://web.math.ku.dk/~kiming/algnum/pure_cubic_fields.pdf#page=6)
(not read; unverified). The remark identifies two different fields with equal discriminant.
The prime ideals and the compositum calculation are deductions here. -/
public theorem opposite_prime_splitting_in_the_pure_cubics_of_six_and_twelve :
    factorizationProfile Six.K 6 1 7 13 ![3,5,6] ∧
    factorizationProfile Twelve.K 12 2 13 7 ![4,10,12] ∧
    IsEmpty (Six.K →ₐ[ℚ] Twelve.K) ∧ IsEmpty (Twelve.K →ₐ[ℚ] Six.K) ∧
    (∃ x y : ℝ, x^3=6 ∧ y^3=12) ∧
    ∀ x y : ℝ, x^3=6 → y^3=12 →
      Module.finrank ℚ ℚ⟮x,y⟯=9 ∧ (y/x)^3=2 ∧ (x^2/y)^3=3 ∧ ℚ⟮x,y⟯=ℚ⟮y/x,x^2/y⟯ := by
  refine ⟨Six.profile,Twelve.profile,⟨fun f => Twelve.noOther (f Six.t) ?_⟩,
    ⟨fun f => Six.noOther (f Twelve.t) ?_⟩,?_,fun _ _ h j => ⟨realDegree h j,sameField h j⟩⟩
  · rw [← map_pow,Six.cube,map_ofNat]
  · rw [← map_pow,Twelve.cube,map_ofNat]
  · exact ⟨_,_,Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ)≤6) (by decide : 3≠0),
      Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ)≤12) (by decide : 3≠0)⟩
end MetaMathlibExt
