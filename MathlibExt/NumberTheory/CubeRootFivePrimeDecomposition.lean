/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.PureCubicIntegralClosure
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic
namespace MetaMathlibExt
open Polynomial NumberField Ideal Algebra UniqueFactorizationMonoid
open scoped Polynomial NumberField
private noncomputable def row (p : ℕ) : List ℤ[X] := match p with
  | 2 => [X+1,X^2+X+1]
  | 3 => [X+1,X+1,X+1]
  | 5 => [X,X,X]
  | 7 => [X^3-5]
  | 11 => [X-3,X^2+3*X+9]
  | 13 => [X-7,X-8,X-11]
  | _ => []
private noncomputable abbrev red (p : ℕ) := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
private lemma noRoot {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (h2 : 2 ≤ f.natDegree)
    (h3 : f.natDegree ≤ 3) (hn : ∀ x, f.eval x ≠ 0) : Irreducible f := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three h2 h3,roots_eq_zero_iff_not_isRoot]
  · exact hn
  · intro h; simp_all
private lemma linFac {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (red p (X-C a)).Monic ∧ Irreducible (red p (X-C a)) := by
  change ((X-C a).map _).Monic ∧ Irreducible ((X-C a).map (Int.castRingHom (ZMod p)))
  rw [Polynomial.map_sub,map_X,map_C]; exact ⟨monic_X_sub_C _,irreducible_X_sub_C _⟩
private lemma plusFac {p : ℕ} [Fact p.Prime] :
    (red p (X+1)).Monic ∧ Irreducible (red p (X+1)) := by
  simpa only [map_neg,map_one,sub_neg_eq_add] using linFac (p := p) (-1)
private lemma quadFac {p : ℕ} [Fact p.Prime] (a b : ℤ)
    (h : ∀ x : ZMod p, x^2+a*x+b ≠ 0) :
    let g := red p (X^2+C a*X+C b); g.Monic ∧ Irreducible g := by
  dsimp only; change _ ∧ Irreducible ((X^2+C a*X+C b).map _)
  simp only [red, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, map_X, map_C]
  have mon := ((isMonicOfDegree_X_pow (ZMod p) 2).add_right
    ((natDegree_C_mul_le (Int.castRingHom (ZMod p) a) X).trans_lt (by simp))).add_right
      (show (C (Int.castRingHom (ZMod p) b)).natDegree < 2 by simp)
  exact ⟨mon.2,noRoot _ mon.1.ge (mon.1.le.trans (by decide)) (by simpa using h)⟩
private lemma rowSpec (p : ℕ) [Fact p.Prime] (mem : p ∈ [2, 3, 5, 7, 11, 13]) :
    ((row p).map (red p)).prod = (X^3-5 : (ZMod p)[X]) ∧
    ∀ Q ∈ row p, (red p Q).Monic ∧ Irreducible (red p Q) := by
  simp only [List.mem_cons,List.not_mem_nil, or_false] at mem
  have z : (row p).prod = X^3-5 + C (p:ℤ) *
      (match p with | 2 => X^2+X+3 | 3 => X^2+X+2 | 5 => 1 | 7 => 0 | 11 => -2
                    | 13 => (-2*X^2+17*X-47 : ℤ[X]) | _ => 0) := by
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [row] <;> ring
  constructor
  · rw [← map_list_prod, z, map_add, map_mul]; simp [red]
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · intro Q h; simp only [row,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact plusFac
    · simpa only [map_ofNat,map_one,one_mul] using quadFac (p := 2) 1 1 (by
        decide +revert +kernel)
  · intro Q h; simp only [row,List.mem_cons,List.not_mem_nil,or_false,or_self] at h
    subst Q
    exact plusFac
  · intro Q h; simp only [row,List.mem_cons,List.not_mem_nil,or_false,or_self] at h
    subst Q
    simpa [red] using (show (X : (ZMod 5)[X]).Monic ∧ Irreducible X from ⟨monic_X,irreducible_X⟩)
  · intro Q h; simp only [row,List.mem_cons,List.not_mem_nil,or_false] at h
    subst Q
    have e : red 7 (X^3-5) = X^3-5 := by simp [red]
    rw [e]
    have mon := (isMonicOfDegree_X_pow (ZMod 7) 3).sub (show (5 : (ZMod 7)[X]).natDegree <
        3 by simp)
    exact ⟨mon.2,noRoot _ (show 2≤(X^3-5 : (ZMod 7)[X]).natDegree by rw [mon.1]; decide)
        mon.1.le (by
      simp only [eval_sub,eval_pow,eval_X,eval_ofNat]; clear mon e; decide +revert +kernel)⟩
  · intro Q h; simp only [row,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · simpa only [map_ofNat] using linFac (p := 11) 3
    · simpa only [map_ofNat,map_one,one_mul] using quadFac (p := 11) 3 9 (by
        decide +revert +kernel)
  · intro Q h; simp only [row,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · simpa only [map_ofNat] using linFac (p := 13) 7
    · simpa only [map_ofNat] using linFac (p := 13) 8
    · simpa only [map_ofNat] using linFac (p := 13) 11
private lemma floorGenerator {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (gen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hm : minpoly ℤ θ = X ^ 3 - 5) :
    Algebra.adjoin ℤ {θ}=⊤ := by
  have hθ : IsIntegral ℚ (θ : K) := Algebra.IsIntegral.isIntegral _
  let pb := PowerBasis.ofAdjoinEqTop hθ gen
  have minK : minpoly ℤ pb.gen = X^3-C (5:ℤ) := by
    change minpoly ℤ ((IsScalarTower.toAlgHom ℤ (𝓞 K) K) θ)=_
    rw [minpoly.algHom_eq
        (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
      (IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K)]; simpa using hm
  have e := NumberField.pureCubic_integralClosure pb (m := 5) (show Prime (5:ℤ) by
      norm_num).squarefree (by decide) (by decide) minK
  change integralClosure ℤ K = Algebra.adjoin ℤ {(θ : K)} at e
  apply top_unique; intro x _
  have mem : (x:K) ∈ Algebra.adjoin ℤ {(θ:K)} := by rw [← e]; exact x.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at mem ⊢
  obtain ⟨f,hf⟩ := mem
  exact ⟨f,Subtype.ext ((aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 K) K) θ f).symm.trans hf)⟩
private noncomputable abbrev pairI {K : Type*} [Field K] [NumberField K] (p : ℕ) (θ : 𝓞 K)
    (Q : ℤ[X]) :=
  Ideal.span {(p : 𝓞 K),aeval θ Q}
private lemma decompose {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (gen :
    Algebra.adjoin ℤ {θ} = ⊤)
    (hm : minpoly ℤ θ = X ^ 3 - 5) {p : ℕ} [Fact p.Prime] (mem : p ∈ [2, 3, 5, 7, 11, 13]) :
    ((row p).map (pairI p θ)).prod=span {(p : 𝓞 K)} ∧
    ∀ Q∈row p, (pairI p θ Q).IsPrime ∧ (pairI p θ Q).LiesOver (span {(p:ℤ)}) ∧
      (pairI p θ Q).inertiaDeg ℤ = (red p Q).natDegree ∧
      (pairI p θ Q).ramificationIdx ℤ = ((row p).map (red p)).count (red p Q) := by
  classical
  obtain ⟨prod,info⟩ := rowSpec p mem
  let S : Multiset ℤ[X] := row p
  let M := S.map (red p)
  have pr := (Fact.out : p.Prime)
  have he : ¬p ∣ NumberField.RingOfIntegers.exponent θ := by rw
      [NumberField.RingOfIntegers.exponent_eq_one_iff.mpr gen]; exact pr.not_dvd_one
  let E := Ideal.primesOverSpanEquivMonicFactorsMod he
  have factor : normalizedFactors ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) = M := by
    have z : M.prod=(minpoly ℤ θ).map (Int.castRingHom (ZMod p)) := by simpa
        [hm,M,S,Multiset.map_coe] using prod
    rw [← z,normalizedFactors_prod_eq]; swap
    · intro f h; obtain ⟨Q,hQ,rfl⟩ := Multiset.mem_map.mp h; exact (info _ hQ).2
    conv_rhs => rw [← Multiset.map_id M]
    apply Multiset.map_congr rfl; intro f h; obtain ⟨Q,hQ,rfl⟩ := Multiset.mem_map.mp h
    exact (info _ hQ).1.normalize_eq_self
  have fm (Q : ℤ[X]) (hQ : Q∈S) : red p Q ∈ NumberField.RingOfIntegers.monicFactorsMod θ p := by
    change _ ∈ (normalizedFactors _).toFinset; rw [Multiset.mem_toFinset,factor]; exact
        Multiset.mem_map_of_mem _ hQ
  have specs (Q : ℤ[X]) (hQ : Q∈S) :=
      Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span he (fm Q hQ)
  have data (Q : ℤ[X]) (hQ : Q∈S) : (pairI p θ Q).IsPrime ∧ (pairI p θ Q).LiesOver (span {(p:ℤ)}) ∧
      (pairI p θ Q).inertiaDeg ℤ = (red p Q).natDegree ∧ (pairI p θ Q).ramificationIdx ℤ =
          M.count (red p Q) := by
    rw [show pairI p θ Q = (E.symm ⟨_,fm Q hQ⟩ : Ideal (𝓞 K)) from (specs Q hQ).symm]
    refine ⟨(E.symm ⟨_,fm Q hQ⟩).2.1,(E.symm ⟨_,fm Q hQ⟩).2.2,
      Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply he (fm Q hQ),?_⟩
    calc _ = _ := Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply he (fm Q hQ)
         _ = _ := by
           change multiplicity (red p Q) _ = _
           rw [multiplicity_eq_count_normalizedFactors (info Q hQ).2, factor,(info Q
               hQ).1.normalize_eq_self]
  have hbase : (span {(p:ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 K))=span {(p:𝓞 K)} := by simp
      [Ideal.map_span]
  have nbase : (span {(p:ℤ)} : Ideal ℤ) ≠ ⊥ := by simp [pr.ne_zero]
  have nbig : (span {(p:𝓞 K)} : Ideal (𝓞 K)) ≠ ⊥ := by simp [pr.ne_zero]
  have factI : S.map (pairI p θ) = normalizedFactors (span {(p:𝓞 K)}) := by
    ext P
    by_cases memP : P ∈ (span {(p:ℤ)}).primesOver (𝓞 K)
    · let q := E ⟨P,memP⟩
      have hq : q.val ∈ M := by
        have h := q.2; change _∈(normalizedFactors _).toFinset at h; simpa [factor] using h
      obtain ⟨Q,hQ,eq⟩ := Multiset.mem_map.mp hq
      have pe : pairI p θ Q=P := (specs Q hQ).symm.trans (congrArg Subtype.val
        (show E.symm ⟨_,fm Q hQ⟩=⟨P,memP⟩ from E.symm_apply_eq.mpr (Subtype.ext eq)))
      have ppr := memP.1; have plo := memP.2
      rw [← hbase,← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ P
          (by rwa [hbase]),
        ← pe,(data Q hQ).2.2.2]
      simp only [M,Multiset.count,Multiset.countP_map]
      congr 1; apply Multiset.filter_congr; intro V hV
      change (span {_,aeval θ Q} : Ideal (𝓞 K)) = span {_,aeval θ V} ↔ _
      rw [← specs V hV,← specs Q hQ,Subtype.val_inj,Equiv.apply_eq_iff_eq,Subtype.ext_iff]; rfl
    · have h : P ∉ S.map (pairI p θ) := by
        rintro h; obtain ⟨Q,hQ,rfl⟩ := Multiset.mem_map.mp h; exact memP ⟨(data Q
            hQ).1,(data Q hQ).2.1⟩
      rw [Multiset.count_eq_zero.mpr h,eq_comm,Multiset.count_eq_zero]; rwa [← hbase,←
          Ideal.mem_primesOver_iff_mem_normalizedFactors _ nbase]
  refine ⟨(congrArg Multiset.prod factI).trans (Ideal.prod_normalizedFactors_eq_self nbig),?_⟩
  intro Q hQ; simpa only [M,S,Multiset.map_coe,Multiset.coe_count] using data Q hQ
private lemma threeNegFive : -(5:ZMod 3)=1 := by decide
private lemma noMixed {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (gen : Algebra.adjoin
    ℤ {θ} = ⊤)
    (hm : minpoly ℤ θ = X ^ 3 - 5) (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)) (memP : P ∈
        (span {(p:ℤ)}).primesOver (𝓞 K)) :
    P.ramificationIdx ℤ ≠ 2 := by
  classical
  have pr := (Fact.out : p.Prime)
  have he : ¬p ∣ NumberField.RingOfIntegers.exponent θ := by rw
      [NumberField.RingOfIntegers.exponent_eq_one_iff.mpr gen]; exact pr.not_dvd_one
  let E := Ideal.primesOverSpanEquivMonicFactorsMod he
  let q := E ⟨P,memP⟩
  have ir := NumberField.RingOfIntegers.irreducible_monicFactorsMod q
  have mq := NumberField.RingOfIntegers.monic_monicFactorsMod q
  have div := NumberField.RingOfIntegers.monicFactorsMod_dvd_map_minpoly q
  have eq := Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_apply he ⟨P,memP⟩
  change P.ramificationIdx ℤ = multiplicity (q.val) _ at eq
  have reduced : (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) = X^3-5 := by simp [hm]
  rw [reduced] at eq div
  intro ram; have mult : multiplicity q.val (X^3-5)=2 := eq.symm.trans ram
  have sq : q.val^2 ∣ X^3-5 := mult ▸ pow_multiplicity_dvd ..
  have prime3 : (3:ZMod p)=0 → p=3 := fun h => (Nat.prime_dvd_prime_iff_eq pr (by decide :
      Nat.Prime 3)).mp ((ZMod.natCast_eq_zero_iff ..).mp h)
  have prime5 : (5:ZMod p)=0 → p=5 := fun h => (Nat.prime_dvd_prime_iff_eq pr (by decide :
      Nat.Prime 5)).mp ((ZMod.natCast_eq_zero_iff ..).mp h)
  by_cases pp : p=3 ∨ p=5
  · rcases pp with rfl|rfl
    · have f : (X^3-5 : (ZMod 3)[X])=(X+1)^3 := by
        rw [add_pow_char,one_pow,sub_eq_add_neg]
        congr 1; have e : -(5:ZMod 3)=1 := threeNegFive
        simpa only [map_neg,map_ofNat,map_one] using congrArg C e
      change q.val ∣ (X^3-5 : (ZMod 3)[X]) at div
      rw [f] at div mult; have d := ir.prime.dvd_of_dvd_pow div
      have irr : Irreducible (X+1 : (ZMod 3)[X]) := by simpa [red] using (plusFac (p := 3)).2
      rw [← multiplicity_eq_of_associated_left (ir.associated_of_dvd irr d),
        multiplicity_pow_self irr.ne_zero irr.not_isUnit] at mult; omega
    · have f : (X^3-5 : (ZMod 5)[X])=X^3 := by
        rw [show (5:(ZMod 5)[X])=0 from CharP.cast_eq_zero _ 5, sub_zero]
      rw [f] at div mult; have d := ir.prime.dvd_of_dvd_pow div
      rw [← multiplicity_eq_of_associated_left (ir.associated_of_dvd irreducible_X d),
        multiplicity_pow_self X_ne_zero irreducible_X.not_isUnit] at mult; omega
  · have hh : (3:ZMod p)≠0 := fun z => pp (Or.inl (prime3 z))
    have jj : (5:ZMod p)≠0 := fun z => pp (Or.inr (prime5 z))
    have sf := (separable_X_pow_sub_C (n := 3) (5:ZMod p) (by simpa using hh) jj).squarefree
    apply ir.not_isUnit; apply sf q.val; simpa only [← pow_two,map_ofNat] using sq
private abbrev Q₃ := ℚ_[3]
private noncomputable abbrev qf : Q₃[X] := X^2+C 3
private noncomputable abbrev ef := AdjoinRoot qf
private lemma ternaryRoot : ∃ b : Q₃, b^3=19 ∧ b≠0 := by
  let H : ℤ[X] := 3*X^3+3*X^2+X-2
  have ev (z : ℤ_[3]) : aeval z H = 3*z^3+3*z^2+z-2 := by simp [H,map_ofNat]
  have de : aeval (2:ℤ_[3]) H.derivative=49 := by norm_num
      [H,map_ofNat,derivative_add,derivative_mul,derivative_pow]
  have dob : ‖(49:ℤ_[3])‖=1 := (PadicInt.norm_natCast_eq_one_iff (n := 49)).mpr (by decide)
  have sm : ‖aeval (2:ℤ_[3]) H‖ < ‖aeval (2:ℤ_[3]) H.derivative‖ ^ 2 := by
    rw [ev,de,dob,one_pow]; norm_num1; exact (PadicInt.norm_natCast_lt_one_iff (n :=
        36)).mpr (by decide)
  obtain ⟨u,hu,_⟩ := hensels_lemma sm; rw [ev] at hu
  have h : (1+3*u)^3=(19:ℤ_[3]) := by linear_combination 9*hu
  let b : Q₃ := algebraMap ℤ_[3] Q₃ (1+3*u)
  have hb : b^3=19 := by
    change (algebraMap ℤ_[3] Q₃ (1+3*u))^3=19
    rw [← map_pow,h,map_ofNat]
  exact ⟨b,hb,fun z => by rw [z] at hb; norm_num at hb⟩
private instance cubeFiveQuadraticPrime : Fact (Irreducible qf) := by
  constructor
  apply noRootQ
  where noRootQ : Irreducible qf := by
          have deg : qf.natDegree=2 := by simp [qf]
          rw [irreducible_iff_roots_eq_zero_of_degree_le_three deg.ge (deg.le.trans (by decide)),
            roots_eq_zero_iff_not_isRoot (by intro h; rw [h] at deg; simp at deg)]
          intro z h; change eval z qf=0 at h
          rw [show eval z qf=z^2+3 by simp [qf]] at h
          have hh : z^2=-(3:Q₃) := eq_neg_of_add_eq_zero_left h
          have v := congrArg Padic.valuation hh
          have neg : Padic.valuation (-(3:Q₃)) = 1 := by
            rw [show -(3:Q₃)=((-3:ℤ):Q₃) by norm_num, Padic.valuation_intCast]; norm_num
                [padicValInt,Int.natAbs_neg,Nat.Prime.multiplicity_self]
          rw [Padic.valuation_pow,neg] at v; omega
private lemma mixed : Nonempty (AdjoinRoot (X^3-19 : Q₃[X]) ≃ₐ[Q₃] Q₃ × ef) := by
  obtain ⟨b,hb,bn⟩ := ternaryRoot
  let w := AdjoinRoot.root qf
  have w2 : w^2 = -3 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [qf,w,map_ofNat] using AdjoinRoot.eval₂_root qf
  let B : ef := algebraMap _ _ b
  let y : Q₃ × ef := (b,B*(w-1)/2)
  have cp0 : CharZero ef := charZero_of_injective_algebraMap (algebraMap Q₃ ef).injective
  have qmon : qf.Monic := by simpa [qf] using monic_X_pow_add_C (3:Q₃) (by decide : 2≠0)
  have nzq : qf ≠ 0 := qmon.ne_zero
  have fe := (AdjoinRoot.powerBasis nzq).finite
  have mon19 : (X^3-19 : Q₃[X]).Monic := by
    simpa only [map_ofNat] using monic_X_pow_sub_C (19:Q₃) (by decide : 3≠0)
  have f19 := (AdjoinRoot.powerBasis mon19.ne_zero).finite
  have bB : B ^ 3=19 := by rw [← map_ofNat (algebraMap Q₃ ef) 19, ← hb,map_pow]
  have y3 : y^3=19 := by
    apply Prod.ext hb; change (B*(w-1)/2)^3=19
    rw [div_pow,mul_pow,bB]; apply (div_eq_iff (by norm_num : (2:ef)^3≠0)).mpr
    linear_combination (norm := ring) 19*(w-3)*w2
  let g : AdjoinRoot (X^3-19 : Q₃[X]) →ₐ[Q₃] Q₃ × ef := AdjoinRoot.liftAlgHom _
      (Algebra.ofId ..) y (by
    change aeval y (X^3-19 : Q₃[X])=0; simp [y3,map_ofNat])
  have rg : g (AdjoinRoot.root _) = y := AdjoinRoot.liftAlgHom_root ..
  have onto : Function.Surjective g := by
    intro z; change z ∈ g.range
    have ym : y∈g.range := ⟨_,rg⟩
    have idem : ((1,0):Q₃×ef)∈g.range := by
      have h := g.range.toSubmodule.smul_mem (1/(3*b^2)) (g.range.add_mem (g.range.add_mem
          (g.range.pow_mem ym 2)
        (g.range.toSubmodule.smul_mem b ym)) (g.range.algebraMap_mem (b^2)))
      change _ ∈ g.range at h
      convert h using 1; apply Prod.ext
      · change _=1/(3*b^2)*(b^2+b*b+b^2); field_simp; ring
      · simp only [Algebra.smul_def, Prod.algebraMap_apply, map_pow]
        change _ = _ * ((B*(w-1)/2)^2+B*(B*(w-1)/2)+B^2); rw [show
            (B*(w-1)/2)^2+B*(B*(w-1)/2)+B^2=0 by
          field_simp; linear_combination B^2*w2]; simp
    have includes (z : ef) : (0,z) ∈ g.range := by
      induction z using AdjoinRoot.induction_on with
      | ih f =>
        induction f using Polynomial.induction_on' with
        | add p q hp hq => simpa [map_add] using g.range.add_mem hp hq
        | monomial k a =>
          have one0 : ((0,1):Q₃×ef)∈g.range := by
            convert g.range.sub_mem g.range.one_mem idem using 1; apply Prod.ext <;> simp
          have wm : (0,w) ∈ g.range := by
            have h := g.range.add_mem (g.range.toSubmodule.smul_mem (2/b) (g.range.mul_mem
                one0 ym)) one0
            change _ ∈ g.range at h
            convert h using 1; apply Prod.ext
            · simp [y,Algebra.smul_def]
            · simp only [Algebra.smul_def]
              change w=algebraMap Q₃ ef (2/b)*(1*(B*(w-1)/2))+1
              rw [map_div₀,map_ofNat]; have bn' : B≠0 := (map_ne_zero_iff _ (algebraMap Q₃
                  ef).injective).mpr bn
              change w=2/B*(1*(B*(w-1)/2))+1; field_simp; ring
          have h := g.range.mul_mem one0 (g.range.toSubmodule.smul_mem a (g.range.pow_mem wm k))
          simpa [← C_mul_X_pow_eq_monomial, AdjoinRoot.mk_C,
              AdjoinRoot.mk_X,w,Algebra.smul_def] using h
    simpa [Algebra.smul_def] using g.range.add_mem (g.range.toSubmodule.smul_mem z.1 idem)
        (includes z.2)
  have dim : Module.finrank Q₃ (AdjoinRoot (X^3-19 : Q₃[X])) = Module.finrank Q₃ (Q₃×ef) := by
    rw [(AdjoinRoot.powerBasis mon19.ne_zero).finrank,Module.finrank_prod,Module.finrank_self,
      (AdjoinRoot.powerBasis nzq).finrank]
    change (X^3-19 : Q₃[X]).natDegree = 1+qf.natDegree
    rw [← Polynomial.C_ofNat (R := Q₃) 19]; simp [qf]
  exact ⟨AlgEquiv.ofBijective g ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := g.toLinearMap) dim).mpr onto,onto⟩⟩
private lemma field19 : Irreducible (X^3-19 : ℚ[X]) := by
  let f := (X^3 - C (19:ℤ) : ℤ[X])
  have m : f.Monic := monic_X_pow_sub_C _ (by decide)
  have hp : (Ideal.span {(19:ℤ)}).IsPrime := (Ideal.span_singleton_prime (by decide)).mpr
      (by norm_num)
  have deg : f.natDegree=3 := natDegree_X_pow_sub_C _
  have eis : f.IsEisensteinAt (Ideal.span {(19:ℤ)}) := by
    refine ⟨?_,?_,?_⟩
    · rw [m.leadingCoeff,Ideal.mem_span_singleton]; decide
    · intro j h; rw [deg] at h; interval_cases j <;> norm_num
        [f,coeff_X_pow,coeff_C,Ideal.mem_span_singleton]
    · norm_num [f,coeff_X_pow,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  have ir := (m.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (eis.irreducible hp m.isPrimitive (by rw [deg]; decide))
  simpa [f,map_ofNat] using ir
private lemma ternaryEis : (X^2+C (3:ℤ_[3])).IsEisensteinAt (IsLocalRing.maximalIdeal ℤ_[3]) := by
  have irr := PadicInt.irreducible_p (p := 3)
  rw [irr.maximalIdeal_eq]; refine ⟨?_,?_,?_⟩
  · rw [(monic_X_pow_add_C (3:ℤ_[3]) (by decide : 2≠0)).leadingCoeff,mem_span_singleton,←
      isUnit_iff_dvd_one]
    exact irr.not_isUnit
  · intro j h; simp at h; interval_cases j <;> norm_num [coeff_X_pow,coeff_C,mem_span_singleton]
  · have cf : (X^2+C (3:ℤ_[3])).coeff 0=3 := by simp [coeff_X_pow]
    rw [Ideal.span_singleton_pow,mem_span_singleton,cf]; intro h
    apply irr.not_isUnit; apply isUnit_iff_dvd_one.mpr
    apply (mul_dvd_mul_iff_left irr.ne_zero).mp
    simpa only [pow_two, mul_one, Nat.cast_ofNat] using h
set_option maxHeartbeats 800000 in
-- The six ideal products elaborate in different residue fields.
/-- **Prime decomposition in the cube-root-of-five field and the missing cubic pattern.**
Let $\alpha^3=5$. Then the ring of integers is $\mathbb Z[\alpha]$. Over the primes 2, 3, 5, 7, 11
and 13 the complete factorizations have types $(1,2)$, totally ramified, totally ramified, inert,
$(1,2)$ and completely split. Modulo these primes $X^3-5$ factors as $(X+1)(X^2+X+1)$, $(X+1)^3$,
$X^3$, irreducible, $(X-3)(X^2+3X+9)$ and $(X-7)(X-8)(X-11)$. Each prime ideal is generated by $p$
and a factor evaluated at the root. No prime factors as $\mathfrak p_1^2\mathfrak p_2$ in this
field. In contrast, the cubic of radicand 19 has at three the product of the base field and the
ramified quadratic field generated by a square root of minus three.
Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 3, Problem 1(a)–(d), p. 1,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet3.pdf#page=1>. The six prime ideals'
factorizations and the contrasting example of radicand nineteen are derived here. -/
public theorem cube_root_five_prime_decompositions_and_mixed_ternary_example
    {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (gen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hm : minpoly ℤ θ = X ^ 3 - 5) :
    let factors (p : ℕ) : List ℤ[X] := match p with
      | 2 => [X+1,X^2+X+1] | 3 => [X+1,X+1,X+1] | 5 => [X,X,X] | 7 => [X^3-5]
      | 11 => [X-3,X^2+3*X+9] | 13 => [X-7,X-8,X-11] | _ => []
    Algebra.adjoin ℤ {θ} = ⊤ ∧
    (∀ (p : ℕ) [Fact p.Prime], p∈[2,3,5,7,11,13] →
      let P (Q : ℤ[X]) := span {(p : 𝓞 K),aeval θ Q}
      let red := Polynomial.map (Int.castRingHom (ZMod p))
      ((factors p).map P).prod=span {(p : 𝓞 K)} ∧ ∀ Q∈factors p,
        (P Q).IsPrime ∧ (P Q).LiesOver (span {(p:ℤ)}) ∧ (P Q).inertiaDeg ℤ=(red Q).natDegree ∧
        (P Q).ramificationIdx ℤ=((factors p).map red).count (red Q)) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∀ P ∈ (span {(p:ℤ)}).primesOver (𝓞 K), P.ramificationIdx ℤ ≠ 2) ∧
    Irreducible (X^3-19 : ℚ[X]) ∧ Irreducible (X^2+C 3 : ℚ_[3][X]) ∧
    (X^2+C (3:ℤ_[3])).IsEisensteinAt (IsLocalRing.maximalIdeal ℤ_[3]) ∧
    Nonempty (AdjoinRoot (X^3-19 : ℚ_[3][X]) ≃ₐ[ℚ_[3]] ℚ_[3] × AdjoinRoot (X^2+C 3 :
        ℚ_[3][X])) := by
  have hgen := floorGenerator θ gen hm
  exact ⟨hgen,fun p _ mem => decompose θ hgen hm mem,fun p _ P hP => noMixed θ hgen hm p P hP,
    field19,cubeFiveQuadraticPrime.out,ternaryEis,mixed⟩
end MetaMathlibExt
