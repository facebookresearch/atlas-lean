/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic

/-!
# The primitive layer polynomial for the sparse Lubin–Tate endomorphism

## References

* J. S. Milne, *Class Field Theory*, I, Example 2.10 and Theorem 3.6.
-/

open Polynomial IntermediateField
open scoped IntermediateField
namespace Polynomial

/-- **The polynomial of the primitive sparse Lubin–Tate layer is Eisenstein.**
Let $R$ be a discrete valuation ring with irreducible element $\pi$ and fraction field $K$, let
$q\ge2$, and let $F_0=T$, $F_{k+1}=\pi F_k+F_k^q$ be the iterates of $T\mapsto\pi T+T^q$. Then
$E=\pi+F_n^{q-1}$ satisfies $F_{n+1}=F_n\cdot E$, is monic of degree $(q-1)q^n$, is Eisenstein
at $(\pi)$, and is irreducible over $K$. In every field $L$ over $K$, $x$ is a root of $E$
exactly when $F_{n+1}(x)=0$ and $F_n(x)\ne0$. Each such root has norm $(-1)^{(q-1)q^n}\pi$ from
$K(x)$ to $K$, with the sign kept also when $(q-1)q^n=1$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, I, Example 2.10(a), p. 32, worked choice pp. 36–37 and Theorem 3.6(c), p. 39. The
factorization and the direct proof by reduction modulo the uniformizer are derived here.
The argument only needs an integer $q\ge2$, not the residue cardinality assumption. -/
public theorem lubin_tate_sparse_primitive_layer_polynomial {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (π : R) (hπ : Irreducible π) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    let F : ℕ → R[X] := Nat.rec X (fun _ P => C π*P+P^q)
    let E := C π+(F n)^(q-1)
    let D := (q-1)*q^n
    F (n+1)=F n*E ∧ E.Monic ∧ E.natDegree=D ∧ E.IsEisensteinAt (Ideal.span {π}) ∧
      Irreducible (E.map (algebraMap R K)) ∧
      ∀ (L : Type*) [Field L] [Algebra K L] (x : L),
        let ev := fun P : R[X] => eval₂ ((algebraMap K L).comp (algebraMap R K)) x P
        (ev E=0 ↔ ev (F (n+1))=0 ∧ ev (F n)≠0) ∧
          (ev E=0 → Algebra.norm K (AdjoinSimple.gen K x)=(-1:K)^D*algebraMap R K π) := by
  intro F E D
  have q0 : q≠0 := by omega
  have s0 : q-1≠0 := by omega
  have succ : q=q-1+1 := by omega
  let I := Ideal.span {π}
  have prime : I.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime
  let := prime
  have zπ : Ideal.Quotient.mk I π=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have data (i : ℕ) : (F i).Monic ∧ (F i).natDegree=q^i ∧ (F i).coeff 0=0 ∧
      (F i).map (Ideal.Quotient.mk I)=X^(q^i) := by
    induction i with
    | zero => simp [F]
    | succ i ih =>
      obtain ⟨M,N,Z,V⟩ := ih
      have nd : (C π*F i).natDegree<((F i)^q).natDegree := by
        rw [natDegree_C_mul hπ.ne_zero,natDegree_pow,N]; nlinarith [pow_pos (by omega : 0<q) i]
      change (C π*F i+F i^q).Monic ∧ _
      refine ⟨(M.pow q).add_of_right (degree_lt_degree nd),?_,?_,?_⟩
      · change (C π*F i+F i^q).natDegree=_
        rw [natDegree_add_eq_right_of_natDegree_lt nd,natDegree_pow,N,pow_succ]; ring
      · change (C π*F i+F i^q).coeff 0=0; simp [coeff_zero_eq_eval_zero] at Z ⊢; simp [Z,q0]
      · change (C π*F i+F i^q).map _=_
        simp [Polynomial.map_add,Polynomial.map_mul,zπ,V,pow_mul,pow_succ]
  obtain ⟨mon,nd,z,red⟩ := data n
  have powD : ((F n)^(q-1)).natDegree=D := by rw [natDegree_pow,nd]
  have pos : 0<D := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have monE : E.Monic := (mon.pow _).add_of_right (by
    rw [degree_C hπ.ne_zero,degree_eq_natDegree (pow_ne_zero _ mon.ne_zero),powD]
    exact_mod_cast pos)
  have ndE : E.natDegree=D := by
    apply Eq.trans (natDegree_add_eq_right_of_natDegree_lt _) powD; simpa [powD] using pos
  have const : E.coeff 0=π := by
    rw [coeff_zero_eq_eval_zero] at z; simp [E,coeff_zero_eq_eval_zero,z,s0]
  have Eisen : E.IsEisensteinAt I := monE.isEisensteinAt_of_mem_of_notMem prime.ne_top (by
    intro j hj; rw [←Ideal.Quotient.eq_zero_iff_mem,←coeff_map]
    have V : E.map (Ideal.Quotient.mk I)=X^D := by simp [E,D,zπ,red,pow_mul,mul_comm]
    rw [V,coeff_X_pow]; simp [show j≠D from (hj.trans_eq ndE).ne]) (by
    rw [const,Ideal.span_singleton_pow,Ideal.mem_span_singleton]; intro h
    obtain ⟨a,ha⟩ := h
    exact hπ.not_isUnit (isUnit_iff_dvd_one.mpr ⟨a,
      mul_left_cancel₀ hπ.ne_zero (by linear_combination ha : π*1=π*(π*a))⟩))
  have irr := (monE.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    (Eisen.irreducible prime monE.isPrimitive (ndE ▸ pos))
  have fac : F (n+1)=F n*E := by
    change C π*F n+(F n)^q=F n*(C π+(F n)^(q-1))
    conv_lhs => rw [succ,pow_succ]
    ring
  refine ⟨fac,monE,ndE,Eisen,irr,?_⟩; intro L _ _ x ev
  have prod : ev (F (n+1))=ev (F n)*ev E := by rw [fac]; exact eval₂_mul ..
  have v : ev E=algebraMap K L (algebraMap R K π)+(ev (F n))^(q-1) := by simp [ev,E,eval₂_pow]
  constructor
  · constructor
    · intro H; rw [prod,H,mul_zero]; refine ⟨rfl,?_⟩; intro h; rw [v,h,zero_pow s0,add_zero] at H
      apply hπ.ne_zero; apply IsFractionRing.injective R K; apply (algebraMap K L).injective
      simpa using H
    · rintro ⟨h,h'⟩; rw [prod] at h; exact (mul_eq_zero.mp h).resolve_left h'
  · intro h; let P := E.map (algebraMap R K)
    have root : aeval x P=0 := by simpa [P,aeval_def,eval₂_map,ev] using h
    have minp := minpoly.eq_of_irreducible_of_monic irr root (monE.map _)
    let pb := IntermediateField.adjoin.powerBasis (show IsIntegral K x from ⟨P,monE.map _,root⟩)
    change Algebra.norm K pb.gen=_
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,←pb.natDegree_minpoly]
    rw [show minpoly K pb.gen=P by
      exact (minpoly.algHom_eq K⟮x⟯.val Subtype.val_injective pb.gen).symm.trans minp.symm]
    simp [P,monE.natDegree_map,ndE,const]

end Polynomial
