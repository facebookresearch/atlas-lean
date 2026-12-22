/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
public import MathlibExt.RingTheory.DiscreteValuationRing.TotallyRamified
public import MathlibExt.RingTheory.Polynomial.Eisenstein.DiscreteValuationRingRoot
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import MathlibExt.RingTheory.DiscreteValuationRing.RamificationFiltration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic
namespace MetaMathlibExt
open Polynomial Algebra IsLocalRing
open scoped Polynomial Function
private abbrev A := ℤ_[2]
private abbrev K := ℚ_[2]
private lemma root97 : ∃ u : K, u^8 = 97 ∧ u≠0 := by
  let f : ℤ[X] := X^8-97
  have norm (a : ℕ) (odd : Nat.Coprime 2 a) (m : ℕ) : ‖(2:A)^m*(a:A)‖ = (2:ℝ)^(-(m:ℤ)) := by
    rw [norm_mul, (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := a)).mpr odd, mul_one];
        exact PadicInt.norm_p_pow ..
  have ev : aeval (5:A) f = 2^7*(3051:A) := by norm_num [f,map_ofNat]
  have der : aeval (5:A) f.derivative = 2^3*(78125:A) := by norm_num [f, derivative_X_pow,
      map_ofNat, derivative_ofNat]
  have ineq : ‖aeval (5:A) f‖ < ‖aeval (5:A) f.derivative‖^2 := by
    rw [ev,der]; change ‖(2:A)^7*((3051:ℕ):A)‖ < ‖(2:A)^3*((78125:ℕ):A)‖^2
    rw [norm, norm] <;> norm_num
  obtain ⟨w,hw,_⟩ := hensels_lemma ineq
  have h : w^8=97 := by simpa [f,map_ofNat,sub_eq_zero] using hw
  have H : (algebraMap A K w)^8=97 := by rw [←map_pow,h,map_ofNat]
  exact ⟨_,H,fun hz => by rw [hz] at H; norm_num at H⟩
private def Adeg : Fin 4 → ℕ := ![2,2,2,4]
private noncomputable def Ap : Fin 4 → ℤ[X] := ![X^2-C 2, X^2+C 2, X^2+C 2*X+C 2, X^4+C
    4*X^3+C 6*X^2+C 4*X+C 2]
private noncomputable def fd (i : Fin 4) : A[X] := (Ap i).map (Int.castRingHom A)
private noncomputable abbrev fk (i : Fin 4) := (fd i).map (algebraMap A K)
private lemma eisData (i : Fin 4) : (fd i).Monic ∧ (fd i).natDegree=Adeg i ∧
    (fd i).IsEisensteinAt (maximalIdeal A) := by
  have dg : (Ap i).IsMonicOfDegree (Adeg i) := by
    fin_cases i
    · exact (isMonicOfDegree_X_pow ℤ 2).sub (by simp)
    · exact (isMonicOfDegree_X_pow ℤ 2).add_right (by simp)
    · exact ((isMonicOfDegree_X_pow ℤ 2).add_right ((natDegree_C_mul_le 2 X).trans_lt (by
        simp))).add_right (by simp)
    · apply IsMonicOfDegree.add_right _ (show (C (2:ℤ)).natDegree < 4 by simp)
      apply IsMonicOfDegree.add_right _ ((natDegree_C_mul_le 4 X).trans_lt (by simp))
      apply IsMonicOfDegree.add_right _ ((natDegree_C_mul_le 6 (X^2)).trans_lt (by simp))
      exact (isMonicOfDegree_X_pow ℤ 4).add_right ((natDegree_C_mul_le 4 (X^3)).trans_lt (by simp))
  have mo : (fd i).Monic := dg.2.map (Int.castRingHom A)
  have de : (fd i).natDegree=Adeg i := (dg.2.natDegree_map (Int.castRingHom A)).trans dg.1
  refine ⟨mo,de,?_,?_,?_⟩
  · rw [mo.leadingCoeff,(PadicInt.irreducible_p (p := 2)).maximalIdeal_eq,Ideal.mem_span_singleton,
      ← isUnit_iff_dvd_one]; exact PadicInt.irreducible_p.not_isUnit
  · intro j hj; rw [de] at hj
    have v : (Ap i).coeff j % 2 = 0 := by
      have b : Adeg i ≤ 4 := (by decide : ∀ k : Fin 4, Adeg k≤4) i
      fin_cases i <;> simp [Adeg] at hj <;> interval_cases j <;> norm_num [Ap, coeff_add,
          coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X]
    obtain ⟨q,h⟩ := Int.dvd_of_emod_eq_zero v
    rw [PadicInt.irreducible_p.maximalIdeal_eq,Ideal.mem_span_singleton,fd,coeff_map,h,map_mul]
    exact ⟨Int.castRingHom A q,by simp only [map_ofNat,Nat.cast_ofNat]⟩
  · have c : (Ap i).coeff 0=2 ∨ (Ap i).coeff 0= -2 := by fin_cases i <;> norm_num [Ap,
      coeff_X_pow, coeff_C_mul, coeff_C]
    have ir := PadicInt.irreducible_p (p := 2)
    rw [ir.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,fd,coeff_map]
    have z : ¬(2:A)^2∣(2:A) := by
      intro h; apply ir.not_isUnit; apply isUnit_iff_dvd_one.mpr
      apply (mul_dvd_mul_iff_left ir.ne_zero).mp; simpa only [pow_two, mul_one,
          Nat.cast_ofNat] using h
    rcases c with c|c <;> rw [c] <;> simpa only [map_ofNat,map_neg,dvd_neg,Nat.cast_ofNat] using z
private lemma ki (i : Fin 4) : (fk i).Monic ∧ Irreducible (fk i) ∧ (fk i).natDegree=Adeg i := by
  obtain ⟨m,d,e⟩ := eisData i
  have pos : 0 < (fd i).natDegree := by rw [d]; exact (by decide : ∀ k : Fin 4, 0 < Adeg k) i
  exact ⟨m.map _,(m.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    (e.irreducible (maximalIdeal.isMaximal _).isPrime m.isPrimitive pos),
    (m.natDegree_map _).trans d⟩
private lemma affine {F : Type*} [Field F] (f g : F[X]) (a b c d : F) (ha : a * c = 1)
    (hb : a * d + b = 0) (h₁ : g ∣ f.comp (C a * X + C b)) (h₂ : f ∣ g.comp (C c * X + C d)) :
    Nonempty (AdjoinRoot f ≃ₐ[F] AdjoinRoot g) := by
  let E (p : F[X]) (k v : F) := AdjoinRoot.of p k * AdjoinRoot.root p + AdjoinRoot.of p v
  have make (p q : F[X]) (k v : F) (h : q∣p.comp (C k*X+C v)) : aeval (E q k v) p=0 := by
    have eq := AdjoinRoot.mk_eq_zero.mpr h
    rw [← AdjoinRoot.aeval_eq,aeval_comp, map_add, map_mul, aeval_C,aeval_X,aeval_C] at eq; exact eq
  let H := AdjoinRoot.liftAlgHom f (Algebra.ofId F _) (E g a b) (make f g a b h₁)
  let J := AdjoinRoot.liftAlgHom g (Algebra.ofId F _) (E f c d) (make g f c d h₂)
  have mf : H (AdjoinRoot.root f)=E g a b := AdjoinRoot.liftAlgHom_root ..
  have mg : J (AdjoinRoot.root g)=E f c d := AdjoinRoot.liftAlgHom_root ..
  have h' : c*b+d=0 := by linear_combination c*hb-d*ha
  refine ⟨AlgEquiv.ofAlgHom H J (AdjoinRoot.algHom_ext ?_) (AdjoinRoot.algHom_ext ?_)⟩
  · change H (J _) = _; rw [mg]; dsimp only [E]; rw [map_add,map_mul,mf];
    rw [show H (AdjoinRoot.of f c)=AdjoinRoot.of g c from H.commutes c,
      show H (AdjoinRoot.of f d)=AdjoinRoot.of g d from H.commutes d]
    change AdjoinRoot.of g c*(AdjoinRoot.of g a*AdjoinRoot.root g+AdjoinRoot.of g
        b)+AdjoinRoot.of g d=_
    have c₁ := congrArg (AdjoinRoot.of g) ha; have c₂ := congrArg (AdjoinRoot.of g) h'
    rw [map_mul,map_one] at c₁; rw [map_add,map_mul,map_zero] at c₂
    simp only [AlgHom.id_apply]
    linear_combination (AdjoinRoot.root g)*c₁ + c₂
  · change J (H _) = _; rw [mf]; dsimp only [E]; rw [map_add,map_mul,mg];
    rw [show J (AdjoinRoot.of g a)=AdjoinRoot.of f a from J.commutes a,
      show J (AdjoinRoot.of g b)=AdjoinRoot.of f b from J.commutes b]
    change AdjoinRoot.of f a*(AdjoinRoot.of f c*AdjoinRoot.root f+AdjoinRoot.of f
        d)+AdjoinRoot.of f b=_
    have c₁ := congrArg (AdjoinRoot.of f) ha; have c₂ := congrArg (AdjoinRoot.of f) hb
    rw [map_mul,map_one] at c₁; rw [map_add,map_mul,map_zero] at c₂
    simp only [AlgHom.id_apply]
    linear_combination (AdjoinRoot.root f)*c₁ + c₂
private lemma productAlg {F : Type*} [Field F] (ps : Fin 4 → F[X]) (h : Pairwise
    (IsCoprime on ps)) :
    Nonempty (AdjoinRoot (∏ i,ps i) ≃ₐ[F] (∀ i, AdjoinRoot (ps i))) := by
  classical
  let I (i : Fin 4) := Ideal.span ({ps i} : Set F[X])
  have cop : Pairwise (IsCoprime on I) := fun i j ne =>
      (Ideal.isCoprime_span_singleton_iff ..).mpr (h ne)
  have e : Ideal.span {∏ i,ps i} = ⨅ i,I i := by
    simpa only [I, Ideal.prod_span_singleton, Finset.mem_univ, ciInf_pos] using
        Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := I) (fun i _ j _ h =>
        cop h)
  let φ := (Ideal.quotEquivOfEq e).trans (Ideal.quotientInfRingEquivPiQuotient I cop)
  refine ⟨{ φ with commutes' := fun a => ?_ }⟩
  ext i; rfl
private noncomputable def factors (v : Bool) : Fin 4 → K[X] := if v then
  ![X^2-C 2,X^2+C 2,X^2+C 2*X+C 2,X^2-C 2*X+C 2] else ![X-1,X+1,X^2+1,X^4+1]
private noncomputable def degrees (v : Bool) : Fin 4 → ℕ := if v then ![2,2,2,2] else ![1,1,2,4]
private noncomputable def diffs (v : Bool) : Fin 4 → ℕ := if v then ![3,3,2,2] else ![0,0,2,8]
private noncomputable def model (v : Bool) (i : Fin 4) : K[X] := if v then
    fk (![0,1,2,2] i) else if i.val < 2 then factors false i else fk (if i=2 then 2 else 3)
private def offset (v : Bool) : Fin 4 → ℤ := if v then ![0,0,0,2] else ![0,0,1,1]
private lemma relation (v : Bool) (i : Fin 4) : (model v i).comp (X-C ((offset v
    i:ℤ):K))=factors v i := by
  cases v <;> fin_cases i <;> simp [model,factors,offset,fk,fd,Ap,Polynomial.add_comp,
    Polynomial.mul_comp,pow_comp,X_comp,map_ofNat] <;> ring
private lemma eqModel (v : Bool) (i : Fin 4) : Nonempty (AdjoinRoot (factors v i) ≃ₐ[K]
    AdjoinRoot (model v i)) := by
  let b : K := offset v i
  apply affine _ _ 1 b 1 (-b) (by ring) (by ring)
  · rw [← relation]; simp [b, comp_assoc, sub_comp, X_comp]
  · simpa [b, sub_eq_add_neg] using (dvd_of_eq (relation v i).symm : factors v i ∣ (model
      v i).comp (X-C (offset v i:K)))
private lemma factorData (v : Bool) (i : Fin 4) : Irreducible (factors v i) ∧
    (factors v i).Monic ∧ (factors v i).natDegree=degrees v i := by
  have translated (f : K[X]) (h : Irreducible f) (b : K) : Irreducible (f.comp (X-C b)) := by
    have r := (MulEquiv.irreducible_iff (Polynomial.taylorEquiv (-b))).mpr h
    change Irreducible (f.comp (X+C (-b))) at r; simpa only [map_neg,sub_eq_add_neg] using r
  rw [← relation]
  have ds : (model v i).Monic ∧ Irreducible (model v i) ∧ (model v i).natDegree=degrees v i := by
    have lin (c : K) : (X-C c).Monic ∧ Irreducible (X-C c) ∧ (X-C c).natDegree=1 :=
      ⟨monic_X_sub_C _,irreducible_X_sub_C _,natDegree_X_sub_C _⟩
    cases v <;> fin_cases i
    · change (X-1 : K[X]).Monic ∧ Irreducible (X-1 : K[X]) ∧ (X-1 : K[X]).natDegree=1
      simpa only [map_one] using lin 1
    · change (X+1 : K[X]).Monic ∧ Irreducible (X+1 : K[X]) ∧ (X+1 : K[X]).natDegree=1
      simpa only [map_neg,map_one,sub_neg_eq_add] using lin (-1)
    · exact ki 2
    · exact ki 3
    · exact ki 0
    · exact ki 1
    · exact ki 2
    · exact ki 2
  refine ⟨translated _ ds.2.1 _,ds.1.comp (monic_X_sub_C _) ?_,?_⟩
  · rw [natDegree_X_sub_C]; decide
  · rw [natDegree_comp,natDegree_X_sub_C,mul_one,ds.2.2]
private lemma paircop (v : Bool) : Pairwise (IsCoprime on factors v) := by
  classical
  intro i j ne
  apply ((factorData v i).1.coprime_iff_not_dvd).mpr; intro dv
  have assoc := (factorData v i).1.associated_of_dvd (factorData v j).1 dv
  have eq := ((factorData v i).2.1.normalize_eq_self).symm.trans
    ((normalize_eq_normalize assoc.dvd assoc.symm.dvd).trans (factorData v j).2.1.normalize_eq_self)
  have h0 := congrArg (fun f : K[X] => f.coeff 0) eq; have h1 := congrArg (fun f : K[X] =>
      f.coeff 1) eq
  have h2 := congrArg (fun f : K[X] => f.coeff 2) eq
  cases v <;> fin_cases i <;> fin_cases j <;> first
    | exact ne rfl
    | (exfalso; solve | norm_num [factors,coeff_X_pow,coeff_C,coeff_X,coeff_C_mul] at h0)
    | (exfalso; solve | norm_num [factors,coeff_X_pow,coeff_C,coeff_X,coeff_C_mul] at h1)
    | norm_num [factors,coeff_X_pow,coeff_C,coeff_X,coeff_C_mul] at h2
private lemma factored (v : Bool) : ∏ i, factors v i = X^8-C (if v then (16:K) else 1) := by
  cases v <;> simp [factors,Fin.prod_univ_succ,map_ofNat] <;> ring
private lemma globalSplit (v : Bool) : Nonempty (AdjoinRoot (X^8-C (if v then (1552:K)
    else 97)) ≃ₐ[K]
    (∀ i : Fin 4, AdjoinRoot (model v i))) := by
  obtain ⟨u,hu,un⟩ := root97
  let c : K := if v then 16 else 1
  let d : K := if v then 1552 else 97
  have hd : d=97*c := by cases v <;> norm_num [d,c]
  obtain ⟨a⟩ := affine (X^8-C d) (X^8-C c) u 0 u⁻¹ 0 (mul_inv_cancel₀ un) (by ring) (by
    refine ⟨C (u^8),?_⟩; simp only [sub_comp,pow_comp,X_comp,C_comp,map_zero,add_zero,mul_pow];
    rw [← map_pow,hu,hd,map_mul]; ring) (by
    refine ⟨C (u⁻¹^8),?_⟩; simp only [sub_comp,pow_comp,X_comp,C_comp,map_zero,add_zero,mul_pow]
    rw [←map_pow]; have v : d*(u⁻¹)^8=c := by rw [hd,←hu,inv_pow]; field_simp
    have cv := congrArg (C : K → K[X]) v; rw [map_mul] at cv
    linear_combination (norm := ring) cv)
  obtain ⟨e⟩ := productAlg (factors v) (paircop v)
  have base : X^8-C c=∏ i,factors v i := (factored v).symm
  exact ⟨a.trans ((AdjoinRoot.algEquivOfEq K _ _ base).trans (e.trans
    (AlgEquiv.piCongrRight fun i => (eqModel v i).some)))⟩
private noncomputable abbrev O {L : Type*} [Field L] [Algebra A L] (x : L) := Algebra.adjoin A {x}
private abbrev EDiff : Fin 4 → ℕ := ![3,3,2,8]
private instance perlisTorsion {L : Type*} [Field L] [Algebra A L] [Algebra K L]
    [IsScalarTower A K L] (x : L) :
    Module.IsTorsionFree A (O x) := by
  apply Module.isTorsionFree_iff_algebraMap_injective.mpr
  have inj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  exact fun _ _ h => inj (congrArg Subtype.val h)
private lemma locData (i : Fin 4) {L : Type*} [Field L] [Algebra A L] [Algebra K L]
    [IsScalarTower A K L] (x : L) (hx : aeval x (fk i) = 0) (gx : Algebra.adjoin K {x} = ⊤) :
    Module.finrank K L=Adeg i ∧ ∃ (_cl : IsIntegralClosure (O x) A L) (_dv :
        IsDiscreteValuationRing (O x)),
      (maximalIdeal (O x)).ramificationIdx A=Adeg i ∧
      differentIdeal A (O x)=maximalIdeal (O x)^(EDiff i) := by
  obtain ⟨mon,deg,eis⟩ := eisData i
  have x0 : aeval x (fd i)=0 := by simpa only [fk,aeval_map_algebraMap] using hx
  have pos : 0<Adeg i := (by decide : ∀ j : Fin 4,0<Adeg j) i
  obtain ⟨mr,mk,rank,dv,ir,int⟩ := IsDiscreteValuationRing.adjoin_root_of_isEisensteinAt_properties
    (F := K) eis mon (deg.trans_gt pos) x0
  have top : IntermediateField.adjoin K {x} = ⊤ := by
    apply top_unique; intro z _; have hz : z ∈ Algebra.adjoin K {x} := by rw [gx]; trivial
    exact Algebra.adjoin_le (fun y hy => IntermediateField.subset_adjoin _ _ hy) hz
  rw [top, IntermediateField.finrank_top',deg] at rank
  have cl : IsIntegralClosure (O x) A L := ⟨Subtype.val_injective,fun {z} => by
    rw [int z (by rw [top]; trivial)]; exact ⟨fun h => ⟨⟨z,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.2⟩⟩
  have fin : FiniteDimensional K L := Module.finite_of_finrank_pos (rank.trans_gt pos)
  have fr := IsIntegralClosure.isFractionRing_of_finite_extension A K L (O x)
  have finO : Module.Finite A (O x) := Algebra.finite_adjoin_simple_of_isIntegral ⟨_,mon,x0⟩
  have loc := Algebra.IsIntegral.isLocalHom A (O x)
  let y : O x := ⟨x,Algebra.self_mem_adjoin_singleton _ _⟩
  have gen : Algebra.adjoin A {y}=⊤ := by
    apply top_unique; rintro ⟨z,hz⟩ _; change z∈Algebra.adjoin A {x} at hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz ⊢
    obtain ⟨f,hf⟩ := hz; exact ⟨f,Subtype.ext ((aeval_algHom_apply (O x).val y f).symm.trans hf)⟩
  have ram := IsDiscreteValuationRing.ramificationIdx_eq_finrank_of_adjoin_uniformizer (K
      := K) (L := L) y ir gen
  have base := IsDiscreteValuationRing.map_maximalIdeal_eq_pow_ramificationIdx (A := A) (B := O x)
  rw [ram,rank] at base
  rw [(PadicInt.irreducible_p (p := 2)).maximalIdeal_eq, Ideal.map_span,
      Set.image_singleton, map_natCast, Nat.cast_ofNat] at base
  have diff := conductor_mul_differentIdeal A K L y gx
  have mp : minpoly A y = fd i := (minpoly.algHom_eq (O x).val Subtype.val_injective
      y).symm.trans mr
  rw [conductor_eq_top_of_adjoin_eq_top gen,Ideal.top_mul,mp] at diff
  have plus : IsUnit (y+1) := by
    apply notMem_maximalIdeal.mp; intro h; have ym := (mem_maximalIdeal _).mpr ir.not_isUnit
    exact (maximalIdeal.isMaximal (O x)).ne_top ((Ideal.eq_top_iff_one _).mpr (by
      convert (maximalIdeal (O x)).sub_mem h ym using 1; ring))
  have q : maximalIdeal (O x)=Ideal.span {y} := ir.maximalIdeal_eq
  have der : aeval y (fd i).derivative =
      (if i=0 ∨ i=1 then 2*y else if i=2 then 2*(y+1) else 4*(y+1)^3) := by
    fin_cases i <;> norm_num [fd, Ap, derivative_add, derivative_sub, map_ofNat] <;> ring
  refine ⟨rank,cl,dv,ram.trans rank,?_⟩; rw [diff,der]
  fin_cases i
  all_goals dsimp only [Adeg,EDiff] at base ⊢
  all_goals first
    | (change Ideal.span {2*y}=maximalIdeal (O x)^3; rw [←
        Ideal.span_singleton_mul_span_singleton, base, ←q, pow_succ]; rfl)
    | (change Ideal.span {2*(y+1)}=maximalIdeal (O x)^2; rw [←
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr plus,
        Ideal.mul_top, base]; rfl)
    | (change Ideal.span {4*(y+1)^3}=maximalIdeal (O x)^8; rw [←
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr (plus.pow 3),
        Ideal.mul_top, show (4:O x)=2^2 by norm_num, ← Ideal.span_singleton_pow, base,
        ←pow_mul]; rfl)
local notation "𝔬" => ℤ_[2]
local notation "𝕜" => ℚ_[2]
/-- **Two octic fields with different dyadic prime profiles and the same discriminant exponent.**
At two the polynomial $X^8-97$ gives two linear fields, the Gaussian dyadic field and the
quartic field of eighth roots of unity. Its ramification indices are $1,1,2,4$ and its
different exponents are $0,0,2,8$. For $X^8-1552$ the four fields instead come from square
roots of two, minus two, and two copies of the Gaussian field. Their indices are all two
and their different exponents are $3,3,2,2$. All residue degrees are one, so both total
discriminant exponents are ten.
Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 11, Problem 4(j), pp. 5–6,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet11.pdf#page=6>. The local algebras and
exact different exponents are derived here; global arithmetic equivalence is not needed. -/
public theorem dyadic_prime_and_different_profiles_for_perlis_eighth_roots (v : Bool) :
    let P : Fin 4 → ℤ[X] := ![X^2-C 2,X^2+C 2,X^2+C 2*X+C 2,X^4+C 4*X^3+C 6*X^2+C 4*X+C 2]
    let F (i : Fin 4) := (P i).map (Int.castRingHom 𝔬)
    let G (i : Fin 4) := (F i).map (algebraMap 𝔬 𝕜)
    let T (i : Fin 4) := if v then G (![0,1,2,2] i) else if i.val < 2 then
      (if i=0 then X-1 else X+1) else G (if i=2 then 2 else 3)
    let d : Fin 4 → ℕ := ![2,2,2,4]; let m : Fin 4 → ℕ := ![3,3,2,8]
    let profile : Fin 4 → ℕ := if v then ![3,3,2,2] else ![0,0,2,8]
    Nonempty (AdjoinRoot (X^8-C (if v then (1552:𝕜) else 97)) ≃ₐ[𝕜] (∀ i, AdjoinRoot (T i))) ∧
    (∑ j,profile j)=10 ∧
    (∀ i, (F i).IsEisensteinAt (maximalIdeal 𝔬) ∧ Irreducible (G i)) ∧
    (∀ (i : Fin 4) (L : Type*) [Field L] [Algebra 𝔬 L] [Algebra 𝕜 L] [IsScalarTower 𝔬 𝕜 L]
      (x : L), aeval x (G i)=0 → Algebra.adjoin 𝕜 {x} = ⊤ →
      let R := Algebra.adjoin 𝔬 {x}
      Module.finrank 𝕜 L=d i ∧ ∃ (_cl : IsIntegralClosure R 𝔬 L) (_dv : IsDiscreteValuationRing R)
        (_tf : Module.IsTorsionFree 𝔬 R), (maximalIdeal R).ramificationIdx 𝔬=d i ∧
        differentIdeal 𝔬 R=(maximalIdeal R)^(m i) ∧
        ∀ z : R, ∃ a : 𝔬, z-algebraMap 𝔬 R a ∈ maximalIdeal R) := by
  dsimp only
  have ident (i : Fin 4) : model v i = (if v then fk (![0,1,2,2] i) else if i.val < 2 then
    (if i=0 then X-1 else X+1) else fk (if i=2 then 2 else 3)) := by cases v <;> fin_cases i <;> rfl
  refine ⟨?_,?_,fun i => ⟨(eisData i).2.2,(ki i).2.1⟩,?_⟩
  · exact ⟨(globalSplit v).some.trans (AlgEquiv.piCongrRight
      (fun i => AdjoinRoot.algEquivOfEq K _ _ (ident i)))⟩
  · cases v <;> decide +kernel
  · intro i L instF instA instK instT x hx top
    change aeval x (fk i) = 0 at hx
    obtain ⟨rank,cl,dv,ram,df⟩ := locData i x hx top
    refine ⟨rank,cl,dv,perlisTorsion x,ram,df,?_⟩
    have x0 : aeval x (fd i)=0 := by simpa only [fk,aeval_map_algebraMap] using hx
    obtain ⟨mo,de,eis⟩ := eisData i
    obtain ⟨_, _, _, _, ir, _⟩ :=
        IsDiscreteValuationRing.adjoin_root_of_isEisensteinAt_properties (F := 𝕜)
      eis mo (de.trans_gt ((by decide : ∀ j : Fin 4,0<Adeg j) i)) x0
    let y : O x := ⟨x,Algebra.self_mem_adjoin_singleton _ _⟩
    rintro ⟨z, hz⟩; change z∈Algebra.adjoin 𝔬 {x} at hz; rw
        [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨f,rfl⟩ := hz; refine ⟨f.coeff 0,?_⟩
    rw [ir.maximalIdeal_eq,Ideal.mem_span_singleton]
    have div := X_dvd_iff.mpr (show (f-C (f.coeff 0)).coeff 0=0 by simp)
    have h := map_dvd (aeval y) div
    rw [aeval_X, map_sub,aeval_C] at h
    convert h using 2; apply Subtype.ext; exact aeval_algHom_apply (O x).val y f
end MetaMathlibExt
