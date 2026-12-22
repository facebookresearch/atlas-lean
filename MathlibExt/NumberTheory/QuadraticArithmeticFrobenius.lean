/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import Mathlib.RingTheory.Frobenius
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# Arithmetic Frobenius on a quadratic radical

The existing Kronecker splitting-sign theorem identifies the prime decomposition. In the
split case Frobenius must fix its prime, whereas the nonidentity automorphism interchanges
the two primes. In the inert case the identity cannot induce the $p$-th power map on a
field with $p^2$ elements. This argument works without dividing by two in the residue field.
-/

namespace MathlibExt.NumberTheory
open NumberField Polynomial IntermediateField MetaMathlibExt
open scoped NumberField
noncomputable section

private lemma stable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : S ≃ₐ[R] S) (P : Ideal S) [P.IsPrime] (h : f.toAlgHom.IsArithFrobAt P) :
    P.map f.toRingHom = P := by
  have hc := h.comap_eq
  calc
    _ = (P.comap f.toRingHom).map f.toRingHom := congrArg _ hc.symm
    _ = P := P.map_comap_eq_self_of_equiv f.toRingEquiv

/-- **Arithmetic Frobenius acts on a quadratic radical by the discriminant's Kronecker sign.**
Let $K$ be a quadratic number field with discriminant $D$, and let $\theta\in K$ generate $K$
over $\mathbb Q$ with $\theta^2=d$ an integer. Let $p$ be a prime not dividing $D$ (so $p=2$ is
allowed when it is unramified), let $P$ be a prime of $\mathcal O_K$ over $p$, and let $\sigma$
be an automorphism of $K$ whose restriction to $\mathcal O_K$ satisfies
$\sigma(x)\equiv x^p \pmod P$ for every $x\in\mathcal O_K$. Then
$\sigma(\theta)=\bigl(\tfrac{D}{p}\bigr)\theta$.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 7, Example 7.25,
p. 9, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes7.pdf>, treats a squarefree integer
radicand; the extension to an arbitrary integer radicand generating $K$ is derived here. That
the splitting of $p$ in $K$ is governed by $\bigl(\tfrac{D}{p}\bigr)$ is taken as known. -/
public theorem quadratic_arithmetic_frobenius_on_radical_eq_kronecker
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (d : ℤ) (θ : K) (hθ : θ ^ 2 = d) (hgen : IntermediateField.adjoin ℚ {θ} = ⊤)
    (p : ℕ) [hp : Fact p.Prime] (unram : ¬ (p:ℤ) ∣ discr K) (P : Ideal (𝓞 K)) [P.IsPrime]
    (hOver : P.under ℤ = Ideal.span {(p:ℤ)}) (σ : K ≃ₐ[ℚ] K)
    (hσ : (galRestrict ℤ ℚ K (𝓞 K) σ).toAlgHom.IsArithFrobAt P) :
    σ θ = (kroneckerSym (discr K) p : K)*θ := by
  classical
  let f := galRestrict ℤ ℚ K (𝓞 K) σ
  have nev : kroneckerSym (discr K) p ≠ 0 := by
    rw [kroneckerSym_prime _ _ hp.out]; by_cases e : p=2
    · subst p; simp only [kroneckerAtPrime_two,kroneckerAtTwo]; split_ifs <;> omega
    · simp only [kroneckerAtPrime,e,ite_false,dite_eq_left hp.out,ne_eq,legendreSym.eq_zero_iff,
        ZMod.intCast_zmod_eq_zero_iff_dvd]; exact unram
  have H := quadraticSplittingSign_eq_one_or K p
  rw [quadraticSplittingSign_eq_kroneckerSym_discr hK hp.out] at H
  have leP : Ideal.span {(p : 𝓞 K)} ≤ P := by
    rw [Ideal.span_singleton_le_iff_mem]
    have h : (p:ℤ) ∈ P.under ℤ := hOver ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa [Ideal.under,Ideal.mem_comap] using h
  have memp : (p : 𝓞 K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have eqIf (J : Ideal (𝓞 K)) (pr : J.IsPrime) (norm : J.absNorm ≠ 0) (incl : J ≤ P) : J=P :=
    (pr.isMaximal (fun eq ↦ norm (by simp [eq]))).eq_of_le (inferInstance : P.IsPrime).ne_top incl
  obtain ⟨_,sp,iner⟩ := primeDecomposition_kroneckerSym_discr hK hp.out
  rcases H with e|e|e
  · obtain ⟨J,T,jt,pJ,pT,prod,nJ,nT,swap⟩ := sp e
    rw [prod] at leP; have st := stable f P hσ
    have one : σ = 1 := by
      by_contra not1; have tr : T=J.map f.toRingHom := swap σ not1
      rcases (Ideal.IsPrime.mul_le (inferInstance : P.IsPrime)).mp leP with left|right
      · have jp := eqIf J pJ (nJ ▸ hp.out.ne_zero) left
        rw [jp] at tr jt; exact jt (tr.trans st).symm
      · have tp := eqIf T pT (nT ▸ hp.out.ne_zero) right
        have same : J.map f.toRingHom = T.map f.toRingHom := by rw [← tr,tp,st]
        have eq := congrArg (Ideal.comap f.toRingHom) same
        have bij : Function.Bijective f.toRingHom := f.bijective
        rw [Ideal.comap_map_of_bijective f.toRingHom bij,
          Ideal.comap_map_of_bijective f.toRingHom bij] at eq
        exact jt eq
    simp [one,e]
  · obtain ⟨prime,norm⟩ := iner e
    have pe := eqIf _ prime (norm ▸ pow_ne_zero 2 hp.out.ne_zero) leP
    have card : Nat.card (𝓞 K ⧸ P) = p^2 := by
      rw [← pe,← Submodule.cardQuot_apply,← Ideal.absNorm_apply]; exact norm
    let ringFinite : Finite (𝓞 K ⧸ P) :=
      Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ hp.out.ne_zero)
    let fieldFinite := Fintype.ofFinite (𝓞 K ⧸ P)
    have cp : Nat.card (ℤ ⧸ P.under ℤ) = p := by
      rw [hOver,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
        Nat.card_eq_fintype_card,ZMod.card]
    have not1 : σ ≠ 1 := by
      intro one; subst σ
      let F := 𝓞 K ⧸ P
      have all (x : F) : x^p=x := by
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
        have h := hσ.mk_apply a; rw [cp] at h; simpa using h.symm
      let g : F[X] := X^p-X
      have hdeg : g.natDegree = p := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp [hp.out.one_lt]),
          natDegree_X_pow]
      have zero : g=0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g
        (Function.injective_id (α := F)) (by intro x; simp [g,all]) (by
          rw [hdeg,← Nat.card_eq_fintype_card,card]; nlinarith [hp.out.two_le])
      rw [zero,natDegree_zero] at hdeg; exact hp.out.ne_zero hdeg.symm
    have nonfix : σ θ ≠ θ := by
      intro eq; apply not1; apply AlgEquiv.ext; intro x
      have hx : x ∈ IntermediateField.adjoin ℚ {θ} := hgen ▸ trivial
      induction hx using IntermediateField.adjoin_induction with
      | mem a ha => obtain rfl := Set.mem_singleton_iff.mp ha; exact eq
      | algebraMap a => exact σ.commutes a
      | add a b _ _ ha hb => simp only [map_add,ha,hb]
      | mul a b _ _ ha hb => simp only [map_mul,ha,hb]
      | inv a _ ha => simp only [map_inv₀,ha]
    have sq : (σ θ)^2=θ^2 := by rw [← map_pow,hθ,map_intCast]
    have sign : σ θ= -θ := (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left nonfix
    simp [e,sign]
  · exact (nev e).elim

end
end MathlibExt.NumberTheory
