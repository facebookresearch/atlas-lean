/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-!
# Cyclotomic polynomials after a non-Galois base change of prime degree

## References

* Keith Conrad, *Cyclotomic extensions*, Theorem 4.4 and Example 4.5.
-/

open Polynomial Module IsCyclotomicExtension
open scoped IntermediateField
namespace IntermediateField

/-- **Cyclotomic polynomials remain irreducible over a non-Galois prime-degree field.**
Let $L$ be a field of characteristic zero and $E\subseteq L$ a subfield whose degree over
$\mathbb Q$ is prime and which is not Galois over $\mathbb Q$. Let $n\ge1$ and suppose $L$ is
the $n$-th cyclotomic extension of $E$; let $\zeta_n$ be Mathlib's chosen primitive $n$-th root of
unity `zeta n E L` in $L$. Then the $n$-th cyclotomic polynomial is irreducible over $E$, the
degree of $L/E$ is $\varphi(n)$, and there is a multiplicative isomorphism $\sigma\mapsto a_\sigma$
from the group of $E$-automorphisms of $L$ onto $(\mathbb Z/n\mathbb Z)^\times$ with
$\sigma(\zeta_n)=\zeta_n^{a_\sigma}$, where the exponent is the natural-number representative of
$a_\sigma$. No coprimality between $[E:\mathbb Q]$ and $\varphi(n)$ is assumed.

Source: Keith Conrad, [*Cyclotomic extensions*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf),
Theorem 4.4 and Example 4.5, pp. 8–9, for the degree, the group isomorphism and the power
action. Irreducibility over $E$ is derived here from the degree and the minimal polynomial. -/
public theorem cyclotomic_irreducible_over_nongalois_prime_degree {L : Type*} [Field L]
    [CharZero L] (E : IntermediateField ℚ L) (hp : (finrank ℚ E).Prime) (hn : ¬IsGalois ℚ E)
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} E L] :
    Irreducible (cyclotomic n E) ∧ finrank E L=n.totient ∧
      ∃ e : (L ≃ₐ[E] L) ≃* (ZMod n)ˣ, ∀ σ, σ (zeta n E L)=(zeta n E L)^(e σ).val.val := by
  classical
  let z := zeta n E L; have hz := zeta_spec n E L
  let K := ℚ⟮z⟯
  let : Algebra ℚ K := inferInstanceAs (Algebra ℚ ℚ⟮z⟯)
  let : IsCyclotomicExtension {n} ℚ K := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {n} ℚ K
  let : IsGalois E L := IsCyclotomicExtension.isGalois {n} E L
  let : FiniteDimensional E L := (hz.powerBasis E).finite
  let : FiniteDimensional ℚ K := ( (zeta_spec n ℚ K).powerBasis ℚ).finite
  let : FiniteDimensional ℚ E := Module.finite_of_finrank_pos hp.pos
  have dis : K ⊓ E=⊥ := by
    have dv := finrank_dvd_of_le_right (inf_le_right : K ⊓ E ≤ E)
    rcases (Nat.dvd_prime hp).mp dv with one|full
    · exact finrank_eq_one_iff.mp one
    · have le : E≤K := (eq_of_le_of_finrank_eq (inf_le_right : K ⊓ E ≤ E) full) ▸ inf_le_left
      let J := E.comap K.val
      have eq : lift J=E := by ext x; exact ⟨fun ⟨v,hv,eq⟩ => eq ▸ hv,fun h => ⟨⟨x,le h⟩,h,rfl⟩⟩
      exact (hn (IsGalois.of_algEquiv ((liftAlgEquiv J).trans (equivOfEq eq)))).elim
  let res := restrictRestrictAlgEquivMapHom ℚ K E L
  have sur : Function.Surjective res := restrictRestrictAlgEquivMapHom_surjective K E dis
  have lower := Nat.card_le_card_of_surjective res sur
  rw [IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (NeZero.pos n))] at lower
  have he : aeval z (cyclotomic n E)=0 := by
    rw [←eval_map_algebraMap,map_cyclotomic]; exact hz.isRoot_cyclotomic (NeZero.pos n)
  have int := hz.isIntegral (NeZero.pos n)
  have mp : minpoly E z=cyclotomic n E := by
    symm; apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (int.tower_top (A := E)))
      (cyclotomic.monic ..) (minpoly.dvd E z he)
    rw [natDegree_cyclotomic,←hz.powerBasis_dim E,←(hz.powerBasis E).finrank]; exact lower
  have ir : Irreducible (cyclotomic n E) := by
    rw [←mp]; exact minpoly.irreducible (int.tower_top (A := E))
  exact ⟨ir,IsCyclotomicExtension.finrank L ir,autEquivPow L ir,autEquivPow_spec L ir⟩

end IntermediateField
