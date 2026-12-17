/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.HomotopyCentralizerOperator
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassComposition

/-!
# Actual composition and homotopy readers for class coefficients

For cochain complexes \(K,L\) in a preadditive category and \(n\in\mathbb Z\),
write \(Q\) for the native homotopy quotient and
\(\sigma_n(t)=Q(t[n])\in\operatorname{End}(Q(L[n]))\) for a chain endomorphism
\(t\). The transported endomorphism action on the original degree-\(n\)
class is exactly the existing composition \([x]\cdot[\operatorname{ofHom}(t)]\).

The action depends only on the homotopy class of \(t\). Commutation up to an
actual chain homotopy therefore gives commuting class actions. Strictly
commuting chain endomorphisms give elements of the actual homotopy
endomorphism centralizer, through the native shift-and-quotient functor.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K L : CochainComplex C ℤ) (n : ℤ)

local notation "σ" => ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) ⋙
  HomotopyCategory.quotient C (.up ℤ)).mapEnd

/-- **The original composition has its native shifted-homotopy chart.**
For a degree-\(n\) class \(\xi\) and a chain map \(t:L\to M\), the native
chart sends the existing product \(\xi[\operatorname{ofHom}(t)]\) to
\(\operatorname{chart}(\xi)\gg Q(t[n])\).

Source: derived here.
-/
theorem toHom_comp_ofHom_right {M : CochainComplex C ℤ}
    (t : L ⟶ M) (x : CohomologyClass K L n) :
    CohomologyClass.toHom
        (CohomologyClass.comp x (CohomologyClass.mk (Cocycle.ofHom t)) (add_zero n)) =
      CohomologyClass.toHom x ≫
        (HomotopyCategory.quotient C (.up ℤ)).map (t⟦n⟧') := by
  induction x using CohomologyClass.rec with
  | mk z =>
    rw [CohomologyClass.comp_mk, CohomologyClass.toHom_mk, CohomologyClass.toHom_mk]
    change (HomotopyCategory.quotient C (.up ℤ)).map
        (Cocycle.equivHomShift.symm (z.postcomp t)) = _
    rw [Cocycle.equivHomShift_symm_postcomp, Functor.map_comp]

/-- **A chain endomorphism acts by the existing class composition.**
For \(t\in\operatorname{End}(L)\), its actual shifted homotopy endomorphism
\(\sigma_n(t)\) acts on \(\xi\in H^n\operatorname{Hom}^{\bullet}(K,L)\) as
\(\xi[\operatorname{ofHom}(t)]\). The scalar module is transported from the
native endomorphism action; the product is the existing class product.

Source: derived here.
-/
theorem mapEnd_smul_eq_original_comp (t : End L) (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    σ t • x = CohomologyClass.comp x
      (CohomologyClass.mk (Cocycle.ofHom t.asHom)) (add_zero n) := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  apply (CohomologyClass.homAddEquiv K L n).injective
  rw [homAddEquiv_homotopyCoefficients]
  change CohomologyClass.toHom x ≫
      (HomotopyCategory.quotient C (.up ℤ)).map (t.asHom⟦n⟧') = _
  exact (toHom_comp_ofHom_right K L n t.asHom x).symm

/-- **Homotopic chain endomorphisms have equal class actions in every degree.**
For an actual chain homotopy \(h:t\simeq u\), the shifted homotopy
endomorphisms \(\sigma_n(t)\) and \(\sigma_n(u)\) act equally on every
original degree-\(n\) Hom-complex class.

Source: derived here.
-/
theorem mapEnd_smul_homotopy (t u : End L) (h : Homotopy t.asHom u.asHom)
    (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    σ t • x = σ u • x := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  have hc : CohomologyClass.mk (Cocycle.ofHom t.asHom) =
      CohomologyClass.mk (Cocycle.ofHom u.asHom) := by
    apply CohomologyClass.mk_eq_mk_iff.mpr
    apply (mem_coboundaries_iff _ (-1) rfl).mpr
    refine ⟨Cochain.ofHomotopy h, ?_⟩
    change δ (-1) 0 (Cochain.ofHomotopy h) =
      Cochain.ofHom t.asHom - Cochain.ofHom u.asHom
    exact Cochain.δ_ofHomotopy h
  rw [mapEnd_smul_eq_original_comp, mapEnd_smul_eq_original_comp, hc]

/-- **The two successive actions retain the original composition order.**
For chain endomorphisms \(t,u\), acting first by \(t\) and then by \(u\)
is the action of \(t\gg u\). Native endomorphism multiplication is reversed
categorical composition, and no degree sign is changed.

Source: derived here.
-/
theorem mapEnd_smul_composition (t u : End L) (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    σ u • (σ t • x) = σ (End.of (t.asHom ≫ u.asHom)) • x := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  rw [← mul_smul, ← map_mul]
  rfl

/-- **Commutation up to chain homotopy gives commuting class coefficients.**
If \(t\gg u\) is actually homotopic to \(u\gg t\), then the two shifted
homotopy endomorphism actions commute on every original degree-\(n\) class.

Source: derived here.
-/
theorem mapEnd_smul_commute_of_homotopy (t u : End L)
    (h : Homotopy (t.asHom ≫ u.asHom) (u.asHom ≫ t.asHom))
    (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    σ u • (σ t • x) = σ t • (σ u • x) := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  rw [mapEnd_smul_composition, mapEnd_smul_composition]
  exact mapEnd_smul_homotopy K L n
    (End.of (t.asHom ≫ u.asHom)) (End.of (u.asHom ≫ t.asHom)) h x

/-- **A null-homotopic endomorphism kills every original class.**
For an actual homotopy \(t\simeq0\), the coefficient \(\sigma_n(t)\)
annihilates every degree-\(n\) class, without a homology-vanishing premise.

Source: derived here.
-/
theorem mapEnd_smul_eq_zero_of_homotopy (t : End L)
    (h : Homotopy t.asHom (0 : L ⟶ L)) (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    σ t • x = 0 := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  have hs := mapEnd_smul_homotopy K L n t (End.of (0 : L ⟶ L)) h x
  simpa [Functor.mapEnd] using hs

/-- **Strictly commuting chain endomorphisms enter the actual homotopy centralizer.**
For \(p,t\in\operatorname{End}(L)\) with \(pt=tp\), the actual scalar
\(\sigma_n(t)\) belongs to \(C(\sigma_n(p))\). The membership follows from
the native shift-and-quotient monoid homomorphism.

Source: derived here.
-/
theorem mapEnd_mem_homotopy_centralizer (p t : End L) (h : Commute p t) :
    σ t ∈ Subring.centralizer ({σ p} : Set (End _)) := by
  apply Subring.mem_centralizer_iff.mpr
  intro a ha
  have ha' : a = σ p := Set.mem_singleton_iff.mp ha
  subst a
  simpa only [map_mul] using congrArg (fun z : End L => σ z) h.eq

/-- **Homotopy-commuting coefficients preserve the actual class annihilator.**
If \(t\gg p\simeq p\gg t\) and \(\sigma_n(p)\xi=0\), then
\(\sigma_n(p)(\sigma_n(t)\xi)=0\). The condition is an actual homotopy,
and the annihilator concerns the original degree-\(n\) class.

Source: derived here.
-/
theorem mapEnd_smul_preserves_annihilator (p t : End L)
    (h : Homotopy (t.asHom ≫ p.asHom) (p.asHom ≫ t.asHom))
    (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    σ p • x = 0 → σ p • (σ t • x) = 0 := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  intro hx
  rw [mapEnd_smul_commute_of_homotopy K L n t p h, hx, smul_zero]

/-- **Native homology has the same original chain-endomorphism reader.**
For \(t\in\operatorname{End}(L)\), the native homology-to-class chart sends
the action of \(\sigma_n(t)\) to the existing product with
\([\operatorname{ofHom}(t)]\), on the original Hom-complex homology object.

Source: derived here.
-/
theorem homology_mapEnd_smul_original_comp (t : End L)
    (x : (HomComplex K L).homology n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    letI := homologyModuleOfHomotopyCoefficients K L n (RingHom.id (End _))
    homologyAddEquiv K L n (σ t • x) =
      CohomologyClass.comp (homologyAddEquiv K L n x)
        (CohomologyClass.mk (Cocycle.ofHom t.asHom)) (add_zero n) := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  letI := homologyModuleOfHomotopyCoefficients K L n (RingHom.id (End _))
  rw [homologyAddEquiv_homotopyCoefficients, mapEnd_smul_eq_original_comp]

end CochainComplex.HomComplex
