/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.MappedCocycleBoundary

/-!
# The actual additive map on the native cohomology quotient

The mapped cocycle preserves the subgroup of incoming coboundaries by mapping its
original primitive. Descent therefore earns an additive map on native cohomology
classes. Its reader characteristic agrees with native shifted-Hom transport through
the homotopy functor, retaining both actual quotient shift comparisons.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex.CohomologyClass

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (Φ : C ⥤ D) [Φ.Additive] {K L : CochainComplex C ℤ} {n : ℤ}

/-- **The original mapped cocycle descends to an additive cohomology map.**
Fix preadditive $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with Hom worlds
$v_C,v_D$, additive $\Phi:C\to D$, integer complexes $K,L$ and $n\in\mathbb Z$.
The original primitive identity $\delta(\Phi_*b)=\Phi_*(\delta b)$ earns
$\Phi_*(B^n)\subseteq B^n$. Quotient descent defines
$H^n_\Phi:H^n\operatorname{Hom}(K,L)\to^+
H^n\operatorname{Hom}(\Phi K,\Phi L)$ with $H^n_\Phi[z]=[\Phi_*z]$.

Source: derived here. -/
def mapFunctorAddHom :
    CohomologyClass K L n →+
      CohomologyClass ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
        ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom _ _ _).comp (Cocycle.mapFunctorAddHom Φ)) (by
      intro z hz
      change CohomologyClass.mk (Cocycle.mapFunctor Φ z) = 0
      exact (CohomologyClass.mk_eq_zero_iff _).2 (Cocycle.mapFunctor_mem_coboundaries Φ z hz))

/-- **The earned quotient map has the literal mapped-cocycle characteristic.**
For preadditive $C,D$ with independent worlds, additive $\Phi:C\to D$, integer
complexes $K,L$, $n\in\mathbb Z$ and native cocycle $z$, the quotient map obeys
$H^n_\Phi([z])=[\Phi_*z]$, where the right side is the existing native quotient.

Source: derived here. -/
lemma mapFunctorAddHom_mk (z : Cocycle K L n) :
    mapFunctorAddHom Φ (CohomologyClass.mk z) =
      CohomologyClass.mk (Cocycle.mapFunctor Φ z) := rfl

/-- **The mapped quotient reader is the native shifted-Hom image.**
Fix preadditive $C,D$ with independent Hom worlds, additive $\Phi:C\to D$,
integer complexes $K,L$, $n\in\mathbb Z$ and $x\in H^n\operatorname{Hom}(K,L)$.
Let $Q_C,Q_D$ be the native homotopy quotient functors, $\Phi_h$ the induced
homotopy functor, $\rho_C,\rho_D$ the existing native homology-Hom equivalences,
and $s_{Q_C,n,L},s_{Q_D,n,\Phi L}$ their actual shift comparisons. Then
$\rho_D(H^n_\Phi x);s_{Q_D,n,\Phi L}
=(\rho_C(x);s_{Q_C,n,L}).\operatorname{map}(\Phi_h)$.

Source: derived here. -/
lemma mapFunctorAddHom_homAddEquiv (x : CohomologyClass K L n) :
    CohomologyClass.homAddEquiv (mapFunctorAddHom Φ x) ≫
        (((HomotopyCategory.quotient D (.up ℤ)).commShiftIso n).hom.app
          ((Φ.mapHomologicalComplex (.up ℤ)).obj L)) =
      (CohomologyClass.homAddEquiv x ≫
        (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso n).hom.app L)).map
          (Φ.mapHomotopyCategory (.up ℤ)) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [mapFunctorAddHom_mk]
  change (Cocycle.equivHomShift.symm (Cocycle.mapFunctor Φ z)).map
      (HomotopyCategory.quotient D (.up ℤ)) =
    ((Cocycle.equivHomShift.symm z).map (HomotopyCategory.quotient C (.up ℤ))).map
      (Φ.mapHomotopyCategory (.up ℤ))
  rw [← Cocycle.mapFunctor_equivHomShift Φ z]
  have h := ShiftedHom.map_naturality (Cocycle.equivHomShift.symm z)
    (Φ.mapHomotopyCategoryFactors (.up ℤ)).hom
  simpa only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp,
    Φ.mapHomotopyCategoryFactors_hom_app, Functor.map_id,
    Category.comp_id, Category.id_comp, ShiftedHom.comp_map] using h.symm

/-- **The native quotient-Hom reader has an explicit formula with actual shift comparisons.**
Fix preadditive $C,D$, additive $\Phi:C\to D$, integer complexes $K,L$,
$n\in\mathbb Z$ and $x\in H^n\operatorname{Hom}(K,L)$. Let $Q_C,Q_D$ be native
homotopy quotients, $\Phi_h$ the induced homotopy functor and $\rho$ the native
quotient-Hom reader. With actual quotient and homotopy-functor shift components,
$\rho_D(H^n_\Phi x)=\Phi_h(\rho_C x);\Phi_h(s_{Q_C});s_{\Phi_h};s_{Q_D}^{-1}$.
Every comparison is the native one; no strict shift-commutation hypothesis is used.

Source: derived here. -/
lemma mapFunctorAddHom_toHom (x : CohomologyClass K L n) :
    CohomologyClass.toHom (mapFunctorAddHom Φ x) =
      (Φ.mapHomotopyCategory (.up ℤ)).map (CohomologyClass.toHom x) ≫
        (Φ.mapHomotopyCategory (.up ℤ)).map
          (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso n).hom.app L) ≫
        (((Φ.mapHomotopyCategory (.up ℤ)).commShiftIso n).hom.app
          ((HomotopyCategory.quotient C (.up ℤ)).obj L)) ≫
        (((HomotopyCategory.quotient D (.up ℤ)).commShiftIso n).inv.app
          ((Φ.mapHomologicalComplex (.up ℤ)).obj L)) := by
  apply (cancel_mono
    (((HomotopyCategory.quotient D (.up ℤ)).commShiftIso n).hom.app
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L))).1
  have h := mapFunctorAddHom_homAddEquiv Φ x
  change CohomologyClass.toHom (mapFunctorAddHom Φ x) ≫ _ =
    (CohomologyClass.toHom x ≫ _).map (Φ.mapHomotopyCategory (.up ℤ)) at h
  rw [h]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

end CochainComplex.HomComplex.CohomologyClass
