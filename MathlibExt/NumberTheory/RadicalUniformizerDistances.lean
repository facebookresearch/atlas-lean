/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Polynomial IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]
private abbrev L (p : ℕ) [Fact p.Prime] := PadicAlgCl p
private lemma pnorm : ‖(p : L p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (L p)) p, norm_algebraMap',Padic.norm_p]
private lemma rootMin {n : ℕ} (hn : 1 < n) {α : L p} (ha : α ^ n = p) :
    minpoly ℚ_[p] α = X ^ n - C (p : ℚ_[p]) := by
  let F : ℤ_[p][X] := X^n-C (p:ℤ_[p])
  have d : F.natDegree=n := natDegree_X_pow_sub_C _
  have mon : F.Monic := monic_X_pow_sub_C _ (by omega)
  have pr := PadicInt.prime_p (p := p)
  have ir : Irreducible F := by
    apply irreducible_of_eisenstein_criterion (P := Ideal.span {(p:ℤ_[p])})
      ((Ideal.span_singleton_prime pr.ne_zero).mpr pr)
    · rw [mon.leadingCoeff,Ideal.mem_span_singleton]; exact pr.not_dvd_one
    · intro j hj; rw [degree_eq_natDegree mon.ne_zero,d] at hj
      have jn : j≠n := by exact_mod_cast (ne_of_lt hj)
      by_cases z : j=0
      · subst j; simp only [F,coeff_sub,coeff_X_pow,coeff_C_zero,
          ite_eq_right (by omega : 0≠n),zero_sub,Ideal.mem_span_singleton,dvd_neg,dvd_refl]
      · simp [F,coeff_X_pow,jn,z]
    · rw [← natDegree_pos_iff_degree_pos,d]; omega
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      simp only [F,coeff_sub,coeff_X_pow,coeff_C_zero,
          ite_eq_right (by omega : 0≠n),zero_sub,dvd_neg]
      intro bad; obtain ⟨u,hu⟩ := bad
      have e : (p:ℤ_[p])*1=p*(p*u) := by rw [← mul_assoc,← sq,← hu,mul_one]
      exact pr.not_isUnit (isUnit_iff_dvd_one.mpr ⟨u,mul_left_cancel₀ pr.ne_zero e⟩)
    · exact mon.isPrimitive
  have im := (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).mp ir
  have mapC : (C (p:ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p]) = C (p:ℚ_[p]) := by
    rw [Polynomial.map_C,map_natCast]
  rw [show F=X^n-C (p:ℤ_[p]) from rfl,Polynomial.map_sub,Polynomial.map_pow,map_X,mapC] at im
  symm; apply minpoly.eq_of_irreducible_of_monic im
  · simp [aeval_def,ha]
  · exact monic_X_pow_sub_C _ (by omega)

private lemma oneNorm {z : L p} {n : ℕ} (hn : n ≠ 0) (h : z ^ n = 1) : ‖z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp; rw [← norm_pow,h,norm_one,one_pow]
private lemma distPow (z : L p) (h : ‖z‖ = 1) (i : ℕ) : ‖1 - z ^ i‖ ≤ ‖1 - z‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show (1:L p)-z^(i+1)=(1-z^i)*z+(1-z) by rw [pow_succ]; ring]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le (by simpa [norm_mul,h] using ih) le_rfl)
private lemma tameNorm {z : L p} {m : ℕ} (hm : ¬p ∣ m) (h : z ^ m = 1) (ne : z ≠ 1) :
    ‖1 - z‖ = 1 := by
  have nz : m ≠ 0 := fun e ↦ hm (e ▸ dvd_zero _)
  have zn := oneNorm nz h
  refine le_antisymm (by simpa [sub_eq_add_neg,zn] using PadicAlgCl.isNonarchimedean p 1 (-z)) ?_
  have sum0 : ∑ i∈Finset.range m,z^i=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne); rw [geom_sum_mul,h,sub_self,zero_mul]
  have bound (s : Finset ℕ) : ‖∑ i ∈ s, (1-z^i)‖ ≤ ‖1-z‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s ht ih =>
      rw [Finset.sum_insert ht]
      exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le (distPow z zn i) ih)
  have r := bound (Finset.range m); rw [Finset.sum_sub_distrib,sum0,sub_zero] at r
  have mn : ‖(m:L p)‖=1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (L p)) m,norm_algebraMap']
    rw [show (m:ℚ_[p])=((m:ℚ):ℚ_[p]) by norm_cast,Padic.eq_padicNorm]
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := p) m).mpr hm
  simpa [mn] using r
private lemma wildNorm {z : L p} (j : ℕ) (hz : IsPrimitiveRoot z (p ^ (j + 1))) :
    ‖1 - z‖ ^ (p ^ (j + 1)).totient = (p : ℝ)⁻¹ := by
  classical
  have same {w : L p} (hw : IsPrimitiveRoot w (p^(j+1))) : ‖1-w‖=‖1-z‖ := by
    obtain ⟨i,_,ei⟩ := hz.eq_pow_of_pow_eq_one hw.pow_eq_one
    obtain ⟨k,_,ek⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
    exact le_antisymm (ei ▸ distPow z (oneNorm (pow_ne_zero _ hp.out.ne_zero) hz.pow_eq_one) i)
      (ek ▸ distPow w (oneNorm (pow_ne_zero _ hp.out.ne_zero) hw.pow_eq_one) k)
  have eq := congrArg (fun f : (L p)[X] ↦ ‖f.eval 1‖) (cyclotomic_eq_prod_X_sub_primitiveRoots hz)
  simp only [eval_one_cyclotomic_prime_pow,pnorm,eval_prod,eval_sub,eval_X,eval_C,norm_prod] at eq
  rw [eq]; symm; calc
    _ = ∏ _ ∈ primitiveRoots (p^(j+1)) (L p), ‖1-z‖ :=
      Finset.prod_congr rfl (fun _ hw ↦ same ((mem_primitiveRoots (pow_pos hp.out.pos _)).mp hw))
    _ = _ := by rw [Finset.prod_const,hz.card_primitiveRoots]

private def label {n : ℕ} (hn : n ≠ 0) (α : L p) (ha : α ^ n = p) :
    {β : L p // β ^ n = p} ≃ rootsOfUnity n (L p) := by
  have pn : (p:L p)≠0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have nz : α≠0 := fun e ↦ pn (by rw [← ha,e,zero_pow hn])
  let rootLabelNonzero : NeZero n := ⟨hn⟩
  exact { toFun := fun β ↦ rootsOfUnity.mkOfPowEq (β.1/α) (by rw [div_pow,β.2,ha,div_self pn])
          invFun := fun ζ ↦ ⟨(ζ.1:L p)*α,by rw [mul_pow,(mem_rootsOfUnity' ..).mp ζ.2,one_mul,ha]⟩
          left_inv := fun β ↦ Subtype.ext (div_mul_cancel₀ _ nz)
          right_inv := fun ζ ↦ Subtype.ext (Units.ext (mul_div_cancel_right₀ _ nz)) }

/-- **The conjugates of a radical uniformizer have an explicit distance distribution.**
Let $n=p^am>1$ with $p\nmid m$, and let $\alpha$ in an algebraic closure of $\mathbb Q_p$ satisfy
$\alpha^n=p$. The conjugates of $\alpha$ are the roots $\beta$ of $X^n=p$, and $|\alpha|^n=1/p$. If
$(\beta/\alpha)^{p^a}\ne1$ then $|\alpha-\beta|=|\alpha|$; there are $n-p^a$ such $\beta$. For $1\le
j\le a$, the $\varphi(p^j)$ conjugates with $\beta/\alpha$ of order $p^j$ satisfy
$|1-\beta/\alpha|^{\varphi(p^j)}=1/p$. If $|\alpha-\gamma|<|\alpha|$ and
$(|\alpha-\gamma|/|\alpha|)^{\varphi(p^j)}<1/p$ for all $1\le j\le a$, then $\alpha\in\mathbb
Q_p(\gamma)$. When $a=0$, $\gamma=0$ shows the bound $|\alpha-\gamma|<|\alpha|$ cannot be relaxed to
$\le$.

Source: A. V. Sutherland, MIT 18.785, Fall 2016, Lecture 11, Example 11.8 and Lemma 11.12,
pp. 2–3, <https://math.mit.edu/classes/18.785/2016fa/LectureNotes11.pdf#page=2>. The radical
extension and Krasner criterion are taken as known. The distances and counts are derived here. -/
public theorem radical_uniformizer_conjugate_distance_spectrum (p : ℕ) [Fact p.Prime] (a m : ℕ)
    (hm : ¬p ∣ m) (hn : 1 < p ^ a * m) (α : PadicAlgCl p) (hα : α ^ (p ^ a * m) = p) :
    let n := p ^ a * m; let B := {β : PadicAlgCl p // β ^ n = p}
    (∀ β : PadicAlgCl p, IsConjRoot ℚ_[p] α β ↔ β ^ n = p) ∧ ‖α‖ ^ n = (p : ℝ)⁻¹ ∧
    (∀ β : B, (β.1 / α) ^ (p ^ a) ≠ 1 → ‖α - β.1‖ = ‖α‖) ∧
    Nat.card {β : B // (β.1 / α) ^ (p ^ a) ≠ 1} = n - p ^ a ∧
    (∀ j < a, (∀ β : B, orderOf (β.1 / α) = p ^ (j + 1) →
      ‖1 - β.1 / α‖ ^ (p ^ (j + 1)).totient = (p : ℝ)⁻¹) ∧
      Nat.card {β : B // orderOf (β.1 / α) = p ^ (j + 1)}=(p ^ (j + 1)).totient) ∧
    (∀ γ : PadicAlgCl p, ‖α - γ‖ < ‖α‖ →
      (∀ j < a, (‖α - γ‖ / ‖α‖) ^ (p ^ (j + 1)).totient < (p : ℝ)⁻¹) →
      α ∈ ℚ_[p]⟮γ⟯) ∧ (a = 0 → ‖α - (0 : PadicAlgCl p)‖ = ‖α‖ ∧ α∉ℚ_[p]⟮(0 : PadicAlgCl p)⟯) := by
  intro n B; have pos : 0<n := by omega
  let e : B ≃ rootsOfUnity n (L p) := label pos.ne' α hα
  have np : (p:L p)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have an : α≠0 := fun z ↦ np (by rw [← hα,z,zero_pow pos.ne'])
  have mp := rootMin hn hα
  have conj (β : L p) : IsConjRoot ℚ_[p] α β ↔ β^n=p := by
    rw [isConjRoot_iff_aeval_eq_zero (Algebra.IsIntegral.isIntegral _),mp]; simp [n,sub_eq_zero]
  have di (β : L p) : ‖α-β‖=‖α‖*‖1-β/α‖ := by rw [← norm_mul]; congr 1; field_simp
  have far (β : B) (h : (β.1/α)^(p^a)≠1) : ‖α-β.1‖=‖α‖ := by
    have ee : (β.1/α)^n=1 := by rw [div_pow,β.2,hα,div_self np]
    have close := tameNorm hm (z := (β.1/α)^(p^a)) (by rw [← pow_mul]; exact ee) h
    have le := distPow (β.1/α) (oneNorm pos.ne' ee) (p^a)
    have up := PadicAlgCl.isNonarchimedean p 1 (-(β.1/α))
    rw [← sub_eq_add_neg,norm_one,norm_neg,oneNorm pos.ne' ee,max_self] at up
    rw [di,le_antisymm up (close ▸ le),mul_one]
  have cRoots (d : ℕ) (hd : 0<d) (dn : d∣n) : Nat.card {β : B // (β.1/α)^d=1}=d := by
    let neDegreeRadical : NeZero d := ⟨hd.ne'⟩
    let back (z : rootsOfUnity d (L p)) : {β : B // (β.1/α)^d=1} := by
      have en : (z.1:L p)^n=1 := by
        obtain ⟨k,hk⟩ := dn; rw [hk,pow_mul,(mem_rootsOfUnity' ..).mp z.2,one_pow]
      exact ⟨⟨(z.1:L p)*α,by rw [mul_pow,en,one_mul]; exact hα⟩,
        by
          change ((z.1:L p)*α/α)^d=1
          rw [mul_div_cancel_right₀ _ an]; exact (mem_rootsOfUnity' ..).mp z.2⟩
    let E : {β : B // (β.1/α)^d=1} ≃ rootsOfUnity d (L p) :=
      { toFun := fun x ↦ rootsOfUnity.mkOfPowEq _ x.2
        invFun := back
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (div_mul_cancel₀ _ an))
        right_inv := fun z ↦ by
          apply Subtype.ext; apply Units.ext; change (z.1:L p)*α/α=z.1
          exact mul_div_cancel_right₀ _ an }
    rw [Nat.card_congr E,HasEnoughRootsOfUnity.natCard_rootsOfUnity]
  let neTotalRadical : NeZero n := ⟨pos.ne'⟩
  have cr : Nat.card B=n := (Nat.card_congr e).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity ..)
  let finiteRadicalFamily : Finite B := Nat.finite_of_card_ne_zero (cr.trans_ne pos.ne')
  let finiteRadicalRoots : Fintype B := Fintype.ofFinite _
  classical
  refine ⟨conj,by rw [← norm_pow,hα,pnorm],far,?_,?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card,cr,cRoots _ (pow_pos (Fact.out : p.Prime).pos _)
        (dvd_mul_right ..)]
  · intro j hj; constructor
    · intro β h; exact wildNorm j (IsPrimitiveRoot.iff_orderOf.mpr h)
    · have dv : p^(j+1) ∣ n := (pow_dvd_pow p (by omega : j+1≤a)).trans (dvd_mul_right ..)
      have cmp (b : B) : orderOf (b.1/α)=orderOf (e b) := by
        have eq : (((e b).1):L p)=b.1/α := rfl
        rw [← eq,orderOf_units,Subgroup.orderOf_coe]
      let F := Equiv.subtypeEquiv e (p := fun β : B ↦ orderOf (β.1/α)=p^(j+1))
        (q := fun z ↦ orderOf z=p^(j+1)) (fun β ↦ by rw [cmp])
      let finiteUnityG : Fintype (rootsOfUnity n (L p)) := Fintype.ofFinite _
      have card : Fintype.card (rootsOfUnity n (L p))=n := by
        rw [← Nat.card_eq_fintype_card]; exact HasEnoughRootsOfUnity.natCard_rootsOfUnity ..
      rw [Nat.card_congr F,Nat.card_eq_fintype_card,Fintype.card_subtype,
        IsCyclic.card_orderOf_eq_totient (card.symm ▸ dv)]
  · intro γ hg hsmall
    let radicalKrasner := IsKrasner.of_completeSpace_of_normal (K := ℚ_[p]) (L := L p)
    apply IsKrasner.krasner (minpoly.irreducible (Algebra.IsIntegral.isIntegral α)).separable
      (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral _)
    intro β hb ne; let b : B := ⟨β,(conj β).mp hb⟩
    by_cases h : (β/α)^(p^a)=1
    · obtain ⟨j,hj,ord⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one h)
      cases j with
      | zero => simp [orderOf_eq_one_iff,div_eq_one_iff_eq an] at ord; exact (ne ord.symm).elim
      | succ j =>
        have w := wildNorm j (IsPrimitiveRoot.iff_orderOf.mpr ord)
        rw [di β]; apply (div_lt_iff₀' (norm_pos_iff.mpr an)).mp
        apply lt_of_pow_lt_pow_left₀ _ (norm_nonneg _); rw [w]; exact hsmall j (by omega)
    · rwa [far b h]
  · intro _; refine ⟨by simp,?_⟩; rw [show ℚ_[p]⟮(0:L p)⟯=⊥ by simp]
    rintro ⟨x,hx⟩; change algebraMap ℚ_[p] (L p) x=α at hx; have h := congrArg natDegree mp
    rw [← hx,minpoly.eq_X_sub_C_of_algebraMap_inj x (algebraMap ℚ_[p] (L p)).injective,
      natDegree_X_sub_C,natDegree_X_pow_sub_C] at h; omega

end
end MetaMathlibExt
