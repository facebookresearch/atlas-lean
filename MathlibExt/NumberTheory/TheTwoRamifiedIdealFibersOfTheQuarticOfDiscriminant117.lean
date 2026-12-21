/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The maximal quartic order of discriminant 117 -/

namespace MetaMathlibExt
open Polynomial Ideal Finset
private abbrev red (p : ℕ) := Int.castRingHom (ZMod p)
private lemma mapmk {p : ℕ} (f g : ℤ[X]) (q : (ZMod p)[X]) (h : q ∣ f.map (red p)) :
    AdjoinRoot.map (red p) f q h (AdjoinRoot.mk f g)=AdjoinRoot.mk q (g.map (red p)) := by
  rw [AdjoinRoot.map,AdjoinRoot.lift_mk,← Polynomial.eval₂_map,← AdjoinRoot.aeval_eq]
  rfl
private lemma residual {p : ℕ} {h : ℤ[X]} (eq : h.map (red p) = 0) : C (p:ℤ) ∣ h := by
  rw [C_dvd_iff_dvd_coeff]; intro i; apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simpa only [coeff_map,coeff_zero,red,Int.coe_castRingHom] using
    congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) eq
private lemma row {p : ℕ} [Fact p.Prime] (f h : ℤ[X]) (q : (ZMod p)[X]) (lift : h.map (red p) = q)
    (dvd : q ∣ f.map (red p)) (irr : Irreducible q) :
    let R := AdjoinRoot f; let I := span {(p:R),AdjoinRoot.mk f h}
    I.IsMaximal ∧ Nat.card (R ⧸ I)=p^q.natDegree ∧
      ∀ g : ℤ[X], AdjoinRoot.mk f g ∈ I ↔ q ∣ g.map (red p) := by
  classical
  let _ : Fact (Irreducible q) := ⟨irr⟩
  let _ : Module.Finite (ZMod p) (AdjoinRoot q) :=
    (AdjoinRoot.powerBasis irr.ne_zero).finite
  let e := AdjoinRoot.map (red p) f q dvd
  have sur : Function.Surjective e := by
    intro z; obtain ⟨v,rfl⟩ := AdjoinRoot.mk_surjective z
    obtain ⟨g,rfl⟩ := Polynomial.map_surjective (red p) (ZMod.intCast_surjective (n:=p)) v
    exact ⟨_,mapmk ..⟩
  let I := span {(p:AdjoinRoot f),AdjoinRoot.mk f h}
  have ker : I=RingHom.ker e := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ (rfl|H)
      · change e p=0; rw [map_natCast,← map_natCast (AdjoinRoot.of q) p,ZMod.natCast_self,map_zero]
      · obtain rfl := Set.mem_singleton_iff.mp H
        change AdjoinRoot.map _ _ _ _ _=0; rw [mapmk,lift,AdjoinRoot.mk_self]
    · intro z K; obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
      change AdjoinRoot.map _ _ _ _ _=0 at K; rw [mapmk,AdjoinRoot.mk_eq_zero] at K
      obtain ⟨b,B⟩ := K; obtain ⟨c,rfl⟩ := Polynomial.map_surjective (red p)
        (ZMod.intCast_surjective (n:=p)) b
      have H : (g-h*c).map (red p)=0 := by
        rw [Polynomial.map_sub,Polynomial.map_mul,lift,B,sub_self]
      obtain ⟨v,V⟩ := residual H
      have E := congrArg (AdjoinRoot.mk f) V
      rw [map_sub,map_mul,map_mul,AdjoinRoot.mk_C,map_natCast] at E
      have A : (p:AdjoinRoot f)∈I := subset_span (by simp)
      have L : AdjoinRoot.mk f h∈I := subset_span (by simp)
      rw [sub_eq_iff_eq_add.mp E]; exact I.add_mem (I.mul_mem_right _ A) (I.mul_mem_right _ L)
  change I.IsMaximal ∧ Nat.card (AdjoinRoot f ⧸ I)=_ ∧ ∀ g, AdjoinRoot.mk f g∈I ↔ _
  rw [ker]; refine ⟨RingHom.ker_isMaximal_of_surjective e sur,?_,?_⟩
  · rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv,
      Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_zmod,
      (AdjoinRoot.powerBasis irr.ne_zero).finrank]
    rfl
  · intro g; rw [RingHom.mem_ker]; change AdjoinRoot.map _ _ _ _ _=0 ↔ _
    rw [mapmk,AdjoinRoot.mk_eq_zero]

open NumberField Matrix Module
open scoped NumberField
private noncomputable abbrev f : ℤ[X] := X^4+2*X^2+3*X+1
private abbrev R := AdjoinRoot f
private noncomputable abbrev x : R := AdjoinRoot.root f
private lemma rf : x^4+2*x^2+3*x+1=0 := by
  simpa only [f,map_add,map_pow,map_mul,map_one,map_ofNat,AdjoinRoot.mk_X] using
    (AdjoinRoot.mk_self (f:=f))
private abbrev comp : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,-1;1,0,0,-3;0,1,0,-2;0,0,1,0]
private def G : Matrix (Fin 4) (Fin 4) ℤ := !![4,0,-4,-9;0,-4,-9,4;-4,-9,4,30;-9,4,30,23]
private lemma gram {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (h : a ^ 4 + 2 * a ^ 2 + 3 * a + 1 = 0) (b : Basis (Fin 4) ℚ K)
    (E : ∀ i, b i = (a : K) ^ i.val) : Algebra.traceMatrix ℤ (fun i : Fin 4 ↦ a^i.val)=G := by
  let z : K := a
  have rel : z^4+2*z^2+3*z+1=0 := by
    simpa [z,RingOfIntegers.coe_eq_algebraMap,map_ofNat] using congrArg (algebraMap (𝓞 K) K) h
  have H (j : Fin 4) : z*b j=∑ i, comp i j • b i := by
    simp only [Fin.sum_univ_four,E,Algebra.smul_def]; change z*z^j.val=_
    fin_cases j <;> norm_num [comp] <;> dsimp only [z] at * <;>
      first | linear_combination rel | ring
  have M : Algebra.leftMulMatrix b z=comp := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; simp [Finset.sum_apply',Finsupp.single_apply]
  ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,← pow_add]
  apply Rat.intCast_injective
  have tr := Algebra.trace_localization ℤ (Rₘ:=ℚ) (Sₘ:=K) (nonZeroDivisors ℤ) (a^(i.val+j.val))
  rw [map_pow,Algebra.trace_eq_matrix_trace b,map_pow] at tr
  change (Algebra.leftMulMatrix b z^(i.val+j.val)).trace=(_ : ℚ) at tr
  apply tr.symm.trans; rw [M]; fin_cases i <;> fin_cases j <;> decide +kernel
private lemma determinant : G.det=117 := by
  rw [det_succ_row_zero,Fin.sum_univ_four]; simp only [det_fin_three,submatrix_apply]
  decide +kernel
private lemma maximalBasis {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (h : a ^ 4 + 2 * a ^ 2 + 3 * a + 1 = 0) (b : Basis (Fin 4) ℚ K)
    (E : ∀ i, b i = (a : K) ^ i.val) : ∃ v : Basis (Fin 4) ℤ (𝓞 K), ∀ i, v i=a^i.val := by
  classical
  let z (i : Fin 4) := a^i.val
  have H : Algebra.discr ℤ z=117 := (congrArg det (gram a h b E)).trans determinant
  have rank : finrank ℚ K=4 := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 4)
  let c := (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis (RingOfIntegers.basis K),RingOfIntegers.rank,rank]))
  have disc := Algebra.discr_of_matrix_vecMul (A:=ℤ) (B:=𝓞 K) c (c.toMatrix z)
  rw [c.toMatrix_map_vecMul,NumberField.discr_eq_discr,H] at disc
  have bd := NumberField.abs_discr_ge (K:=K) (by omega); rw [rank] at bd
  have P : (13:ℝ) < (4/9:ℝ)*(3*Real.pi/4)^4 := calc
    _ < (4/9:ℝ)*(3*3.14/4)^4 := by norm_num
    _ ≤ _ := by gcongr; exact Real.pi_gt_d2.le
  have large : (13:ℤ) < |NumberField.discr K| := by exact_mod_cast P.trans_le bd
  let d := (c.toMatrix z).det; change 117=d^2*NumberField.discr K at disc
  have pos : 0<NumberField.discr K := by
    by_contra! N; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) N]
  rw [abs_of_pos pos] at large
  have small : -2≤d ∧ d≤2 := by
    have m := mul_nonneg (sq_nonneg d) (by omega : 0≤NumberField.discr K-14)
    constructor <;> by_contra! H <;>
      nlinarith [mul_nonneg (by positivity : 0≤d^2) (by omega : 0≤NumberField.discr K-14)]
  have unit : IsUnit d := by
    rw [Int.isUnit_iff]; rcases small with ⟨lo,hi⟩
    have hh : d = -2 ∨ d = -1 ∨ d=0 ∨ d=1 ∨ d=2 := by omega
    rcases hh with A|A|A|A|A <;> rw [A] at disc ⊢ <;> omega
  have L := (c.is_basis_iff_det (v:=z)).mpr unit
  exact ⟨Basis.mk L.1 L.2.ge,fun i ↦ Basis.mk_apply ..⟩

private lemma rows {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (e : R ≃+* 𝓞 K) (E : e x = θ) (p : ℕ) [Fact p.Prime] (h : ℤ[X])
    (q : (ZMod p)[X]) (H : h.map (red p) = q) (dvd : q ∣ f.map (red p)) (irr : Irreducible q) :
    let I := span {(p:𝓞 K),aeval θ h}
    I.IsMaximal ∧ I.absNorm=p^q.natDegree := by
  let J := span {(p:R),AdjoinRoot.mk f h}; obtain ⟨maxi,N,_⟩ := row f h q H dvd irr
  have Jm : J.IsMaximal := maxi; let _ := Jm
  have eval (u : ℤ[X]) : e (AdjoinRoot.mk f u)=aeval θ u := by
    induction u using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add,hu,hv]
    | monomial n c => rw [← C_mul_X_pow_eq_monomial]; simp [← E,x,eq_intCast]
  have eq : span {(p:𝓞 K),aeval θ h}=J.map e := by
    dsimp only [J]; rw [map_span,Set.image_pair,map_natCast,eval]
  refine ⟨eq ▸ Ideal.map_isMaximal_of_equiv e,?_⟩
  rw [absNorm_apply,Submodule.cardQuot_apply,
    ← Nat.card_congr (Ideal.quotientEquiv _ _ e eq).toEquiv]
  exact N
private lemma normExt {K : Type*} [Field K] [NumberField K] {I J : Ideal (𝓞 K)}
    (le : I ≤ J) (hi : I.absNorm = J.absNorm) (non : J.absNorm ≠ 0) : I=J := by
  obtain ⟨T,Tp⟩ := Ideal.dvd_iff_le.mpr le; rw [Tp,map_mul] at hi
  have h : T.absNorm=1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero non)
    (show J.absNorm*T.absNorm=J.absNorm*1 by rwa [mul_one])
  rw [Tp,Ideal.absNorm_eq_one_iff.mp h,mul_top]
private lemma residueRows {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (e : R ≃+* 𝓞 K) (E : e x = θ) :
    let P := span {(3:𝓞 K),θ^2+1}; let Q := span {(13:𝓞 K),θ-10}
    let T := span {(13:𝓞 K),θ^2+7*θ+3}
    P.IsMaximal ∧ Q.IsMaximal ∧ T.IsMaximal ∧ P.absNorm=9 ∧ Q.absNorm=13 ∧ T.absNorm=169 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let l : (ZMod 13)[X] := X-10; let t : (ZMod 13)[X] := X^2+7*X+3; let a : (ZMod 3)[X] := X^2+1
  have h3 : f.map (red 3)=a^2 := by
    have H : f=(X^2+1)^2+3*X := by dsimp [f]; ring
    rw [H]; simp [a,show (3:(ZMod 3)[X])=0 by
      simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 3 →+* _)
        (show (3:ZMod 3)=0 by decide)]
  have h13 : f.map (red 13)=l^2*t := by
    have H : f=(X-10)^2*(X^2+7*X+3)+13*(X^3+3*X^2-49*X-23) := by dsimp [f]; ring
    rw [H]; simp [l,t,show (13:(ZMod 13)[X])=0 by
      simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 13 →+* _)
        (show (13:ZMod 13)=0 by decide)]
  have deg : a.natDegree=2 := by dsimp [a]; compute_degree!
  have degl : l.natDegree=1 := by dsimp [l]; compute_degree!
  have degt : t.natDegree=2 := by dsimp [t]; compute_degree!
  have A := rows θ e E 3 (X^2+1) a (by simp [a]) (h3 ▸ dvd_pow_self _ (by decide : 2≠0))
    (irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide) (by
      intro y; simpa [a,IsRoot] using (show ∀ u : ZMod 3, u^2+1≠0 by decide) y))
  have L := rows θ e E 13 (X-10) l (by simp [l])
    (h13 ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _)
    (irreducible_X_sub_C (10:ZMod 13))
  have T := rows θ e E 13 (X^2+7*X+3) t (by simp [t]) (h13 ▸ dvd_mul_left ..)
    (irreducible_of_degree_le_three_of_not_isRoot (by rw [degt]; decide) (by
      intro y; simpa [t,IsRoot,map_ofNat] using (show ∀ u : ZMod 13, u^2+7*u+3≠0 by decide) y))
  simp only [map_add,map_mul,map_pow,map_sub,map_one,map_ofNat,aeval_X,deg,degl,degt] at A L T
  exact ⟨A.1,L.1,T.1,A.2,L.2,T.2⟩

/-- **The two ramified fibers and the different of the quartic of discriminant 117.**
Let $K$ be a number field and $\alpha\in\mathcal O_K$ a root of $T^4+2T^2+3T+1$ such that
$1,\alpha,\alpha^2,\alpha^3$ is a $\mathbb Q$-basis of $K$, so $K=\mathbb Q(\alpha)$. Put
$P=(3,\alpha^2+1)$, $Q=(13,\alpha-10)$ and $T=(13,\alpha^2+7\alpha+3)$. Then
$\mathcal O_K=\mathbb Z[\alpha]$, the discriminant of $K$ is $117=3^2\cdot13$, and $P$, $Q$, $T$
are maximal ideals with $Q\ne T$ and norms $9$, $13$, $169$. Moreover $P=(\alpha^2+1)$, $(3)=P^2$,
$(13)=Q^2T$, and the different $\mathfrak D_{K/\mathbb Q}$ equals $PQ$, of norm $117$.

Source: K. Conrad, [*Dedekind’s index theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf),
Example 2.9, p. 4. The prime ideals $(3,\alpha^2+1)$, $(13,\alpha-10)$, $(13,\alpha^2+7\alpha+3)$
and the different calculation are derived here. -/
public theorem the_two_ramified_ideal_fibers_of_the_quartic_of_discriminant_117
    {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (h : a ^ 4 + 2 * a ^ 2 + 3 * a + 1 = 0) (b : Basis (Fin 4) ℚ K)
    (E : ∀ i : Fin 4, b i = (a:K)^i.val) :
    let P := span {(3:𝓞 K),a^2+1}; let Q := span {(13:𝓞 K),a-10}
    let T := span {(13:𝓞 K),a^2+7*a+3}; let D := differentIdeal ℤ (𝓞 K)
    Algebra.adjoin ℤ {a}=⊤ ∧ NumberField.discr K=117 ∧
    P.IsMaximal ∧ Q.IsMaximal ∧ T.IsMaximal ∧ Q≠T ∧ P.absNorm=9 ∧ Q.absNorm=13 ∧ T.absNorm=169 ∧
    P=span {a^2+1} ∧ span {(3:𝓞 K)}=P^2 ∧ span {(13:𝓞 K)}=Q^2*T ∧ D=P*Q ∧ D.absNorm=117 := by
  obtain ⟨v,V⟩ := maximalBasis a h b E; let pb : PowerBasis ℤ (𝓞 K) := ⟨a,4,v,V⟩
  have mon : f.Monic := by dsimp [f]; monicity!
  have ev : aeval a f=0 := by simpa [f,map_ofNat] using h
  have md : minpoly ℤ a=f := by
    apply Eq.symm; apply minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly mon ev
    have nd : (minpoly ℤ a).natDegree=4 := pb.natDegree_minpoly
    rw [degree_eq_natDegree mon.ne_zero,degree_eq_natDegree (minpoly.ne_zero a.isIntegral),nd]
    rw [show f.natDegree=4 by dsimp [f]; compute_degree!]
  let equiv := AdjoinRoot.equiv' f pb (by
    change aeval x (minpoly ℤ a)=0; rw [md,AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self) ev
  have ex : equiv x=a := AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℤ (𝓞 K)) a ev
  have S := residueRows a equiv.toRingEquiv ex; obtain ⟨m,n,t,np,nq,nt⟩ := S
  let P := span {(3:𝓞 K),a^2+1}; let Q := span {(13:𝓞 K),a-10}
  let T := span {(13:𝓞 K),a^2+7*a+3}
  let d := differentIdeal ℤ (𝓞 K); have rank : finrank ℤ (𝓞 K)=4 := pb.finrank
  have dc : NumberField.discr K=117 := by
    rw [← NumberField.discr_eq_discr K v,Algebra.discr_def,
      show ⇑v=(fun i : Fin 4 ↦ a^i.val) from funext V,
      gram a h b E,determinant]
  have dn : d.absNorm=117 := by rw [NumberField.absNorm_differentIdeal K,dc]; decide
  have ne : Q≠T := fun z ↦
    (by decide : (13:ℕ)≠169) (nq.symm.trans ((congrArg Ideal.absNorm z).trans nt))
  have div : (a^2+1)^2= -3*a := by linear_combination h
  have au : IsUnit a := isUnit_iff_exists_inv.mpr ⟨-(a^3+2*a+3),by linear_combination -h⟩
  have z : IsUnit (-a) := au.neg
  have square : span {a^2+1}^2=span {(3:𝓞 K)} := by
    rw [span_singleton_pow,div,show -3*a=3*(-a) by ring,span_singleton_mul_right_unit z]
  have pp : P=span {a^2+1} := by
    dsimp only [P]; rw [span_insert,← square]
    exact sup_eq_right.mpr (Ideal.pow_le_self (by decide))
  have le : Q^2*T≤span {(13:𝓞 K)} := by
    rw [pow_two Q]; apply Ideal.mul_le.mpr; intro u U w W
    obtain ⟨i,j,rfl⟩ := mem_span_pair.mp W
    have V : u*(a^2+7*a+3)∈span {(13:𝓞 K)} := by
      refine Submodule.mul_induction_on U ?_ ?_
      · intro x X y Y
        obtain ⟨k,l,rfl⟩ := mem_span_pair.mp X; obtain ⟨m,n,rfl⟩ := mem_span_pair.mp Y
        apply mem_span_singleton.mpr
        let t := a^2+7*a+3; let z := a-10
        refine ⟨13*k*m*t+(k*n+l*m)*z*t+l*n*(-a^3-3*a^2+49*a+23),?_⟩
        dsimp [t,z]; linear_combination l*n*h
      · intro x y hx hy; rw [add_mul]; exact Ideal.add_mem _ hx hy
    rw [mul_add,mul_left_comm u j]
    exact (span {(13:𝓞 K)}).add_mem (mem_span_singleton.mpr ⟨u*i,by ring⟩)
      ((span {(13:𝓞 K)}).mul_mem_left j V)
  have ff : Q^2*T=span {(13:𝓞 K)} := normExt le (by rw [map_mul,map_pow,nq,nt,
    show (13:𝓞 K)=((13:ℕ):𝓞 K) by simp,absNorm_span_natCast,rank]; decide)
    (by rw [show (13:𝓞 K)=((13:ℕ):𝓞 K) by simp,absNorm_span_natCast]; positivity)
  have eq := conductor_mul_differentIdeal ℤ ℚ K a (by
    change Algebra.adjoin ℚ {(a:K)}=⊤
    exact (show PowerBasis ℚ K from ⟨(a:K),4,b,E⟩).adjoin_gen_eq_top)
  rw [conductor_eq_top_iff_adjoin_eq_top.mpr pb.adjoin_gen_eq_top,top_mul,md] at eq
  have dx : d=span {4*a^3+4*a+3} := by
    simpa [f,map_ofNat,show 2*(2*a)=4*a by ring] using eq
  have cop : IsCoprime P Q := isCoprime_iff_sup_eq.mpr (m.coprime_of_ne n (fun z ↦ by
    have V : (9:ℕ)=13 := np.symm.trans ((congrArg Ideal.absNorm z).trans nq); contradiction))
  have dprod : d=P*Q := by
    apply normExt _ (by rw [map_mul,np,nq,dn]) (by rw [map_mul,np,nq]; decide)
    rw [dx,mul_eq_inf_of_isCoprime cop,span_singleton_le_iff_mem]; constructor
    · apply mem_span_pair.mpr; exact ⟨1,4*a,by ring⟩
    · apply mem_span_pair.mpr; exact ⟨311,4*a^2+40*a+404,by ring⟩
  exact ⟨pb.adjoin_gen_eq_top,dc,m,n,t,ne,np,nq,nt,pp,by
    change span {(3:𝓞 K)}=P^2; rw [pp,square],ff.symm,dprod,dn⟩

/-- **Only the zero residue vector gives an integral third of a quartic numerator.**
Let $K$ be a number field and $\alpha\in\mathcal O_K$ a root of $T^4+2T^2+3T+1$ such that
$1,\alpha,\alpha^2,\alpha^3$ is a $\mathbb Q$-basis of $K$. For $v_0,\ldots,v_3\in\{0,1,2\}$, the
element $\bigl(\sum_{j=0}^3 v_j\alpha^j\bigr)/3$ of $K$ is integral over $\mathbb Z$ if and only if
all four $v_j$ are zero.

Source: K. Conrad, [*Dedekind’s index theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf),
Example 2.9, p. 4. The 81-case formulation is derived here. -/
public theorem integral_thirds_in_the_quartic_of_discriminant_117
    {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (h : a ^ 4 + 2 * a ^ 2 + 3 * a + 1 = 0) (b : Basis (Fin 4) ℚ K)
    (E : ∀ i : Fin 4, b i = (a : K) ^ i.val) (v : Fin 4 → Fin 3) :
    IsIntegral ℤ ((∑ j, (v j).val*(a:K)^j.val)/3) ↔ ∀ j, v j=0 := by
  obtain ⟨c,C⟩ := maximalBasis a h b E
  constructor
  · intro H; let z : 𝓞 K := ⟨_,H⟩
    let r (j : Fin 4) : ℤ := (v j).val
    have Z : (3:ℤ) • z=c.equivFun.symm r := by
      apply (IsFractionRing.injective (𝓞 K) K); rw [Basis.equivFun_symm_apply]
      simp only [zsmul_eq_mul,map_sum,map_mul,C,map_pow,r,Int.cast_natCast,map_natCast,
        Int.cast_ofNat]; change (3:K)*((∑ j, (v j).val*(a:K)^j.val)/3)=_
      field_simp
    have Z' := congrArg c.equivFun Z; rw [map_smul,c.equivFun.apply_symm_apply] at Z'
    intro j; have J := congrFun Z' j; change 3*c.equivFun z j=((v j).val:ℤ) at J
    apply Fin.ext; have small := (v j).isLt; change (v j).val=0; omega
  · intro H; simpa [H] using (isIntegral_zero : IsIntegral ℤ (0:K))

end MetaMathlibExt
