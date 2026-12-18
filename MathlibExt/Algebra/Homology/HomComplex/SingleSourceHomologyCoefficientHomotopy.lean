/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyShiftCoefficientNaturality
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCoefficientHomotopy
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Actual coefficient homotopies and signed target shifts of the homology comparison

Original chain homotopies give equality of the earned quotient actions. Their
mapped homotopies give the same equality in native homology. Combining those
facts with arbitrary additive coefficient naturality retains the original source
coefficient. Native signed homotopy shift and functor/homology shift comparisons
carry this equation to every integer target shift.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  (P : C) {K L : CochainComplex C ℤ} {n : ℤ}

private lemma mappedSigma_postcomp (f : K ⟶ L)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ (CohomologyClass.postcompAddHom f x))) =
      singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
          (CohomologyClass.precompAddHom
            ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Φ x)) ≫
        HomologicalComplex.homologyMap ((Φ.mapHomologicalComplex (.up ℤ)).map f) n := by
  rw [CohomologyClass.mapFunctorAddHom_postcomp,
    ← CohomologyClass.precomp_postcomp_rectangle,
    singleSourceHomologyComparison_complex_naturality]

/-- **The original coefficient homology readout is unchanged by an actual chain homotopy.**
Fix preadditive $C:\mathrm{Type}\,u_C$ with Hom world $v_C$ and zero object,
abelian $D:\mathrm{Type}\,u_D$ with Hom world $v_D$, additive $\Phi:C\to D$,
$P\in C$, integer complexes $K,L$, $n\in\mathbb Z$, original maps $f,g:K\to L$,
an actual $H:f\simeq g$, and $x\in H^n\operatorname{Hom}(P[0],K)$.
For the native normalized image $\zeta_\Phi x$, its readout satisfies
$\sigma_{\Phi P,\Phi K,n}(\zeta_\Phi x);H^n(\Phi f)
=\sigma_{\Phi P,\Phi K,n}(\zeta_\Phi x);H^n(\Phi g)$.
The native mapped homotopy earns the equality for the actual maps.

Source: derived here. -/
lemma singleSourceHomologyComparison_mapped_homotopy {f g : K ⟶ L} (H : Homotopy f g)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ x)) ≫
        HomologicalComplex.homologyMap ((Φ.mapHomologicalComplex (.up ℤ)).map f) n =
      singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
          (CohomologyClass.precompAddHom
            ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Φ x)) ≫
        HomologicalComplex.homologyMap ((Φ.mapHomologicalComplex (.up ℤ)).map g) n := by
  rw [(Functor.mapHomotopy Φ H).homologyMap_eq n]

/-- **An arbitrary coefficient transformation retains the actual homotopic target map.**
For preadditive $C$ with zero object and independent worlds, abelian $D$ with
independent worlds, additive $\Phi,\Psi:C\to D$, $\tau:\Phi\to\Psi$, $P\in C$,
integer complexes $K,L$, $n\in\mathbb Z$, $H:f\simeq g$ and original
$x\in H^n\operatorname{Hom}(P[0],K)$, the actual normalized readouts satisfy
$\sigma_\Phi(\zeta_\Phi x);H^n(\Phi f);H^n(\tau_L)
=\tau_P;\sigma_\Psi(\zeta_\Psi(g_*x))$.
The quotient homotopy and the original noninvertible coefficient are both retained.

Source: derived here. -/
lemma singleSourceHomologyComparison_mixed_homotopy (τ : Φ ⟶ Ψ)
    {f g : K ⟶ L} (H : Homotopy f g)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ x)) ≫
        HomologicalComplex.homologyMap ((Φ.mapHomologicalComplex (.up ℤ)).map f) n ≫
        HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app L) n =
      τ.app P ≫
        singleSourceHomologyComparison (Ψ.obj P) ((Ψ.mapHomologicalComplex (.up ℤ)).obj L) n
          (CohomologyClass.precompAddHom
            ((HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Ψ (CohomologyClass.postcompAddHom g x))) := by
  have h := singleSourceHomologyComparison_mapped_natTrans Φ Ψ P L n τ
    (CohomologyClass.postcompAddHom f x)
  rw [mappedSigma_postcomp] at h
  simpa only [Category.assoc, CohomologyClass.postcompAddHom_eq_of_homotopy H x] using h

variable (a : ℤ)

local notation "cΦK" => ((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app K
local notation "cΦL" => ((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L
local notation "sΦK" =>
  ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso a n (n + a)
    (by omega)).hom.app ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
local notation "sΦL" =>
  ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso a n (n + a)
    (by omega)).hom.app ((Φ.mapHomologicalComplex (.up ℤ)).obj L)
local notation "cΨL" => ((Ψ.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L
local notation "sΨL" =>
  ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso a n (n + a)
    (by omega)).hom.app ((Ψ.mapHomologicalComplex (.up ℤ)).obj L)

/-- **Original complex-map homology commutes with native coefficient target-shift transport.**
Fix preadditive $C$ with zero object and independent worlds, abelian $D$ with
independent worlds, additive $\Phi:C\to D$, integer complexes $K,L$,
original $f:K\to L$ and $a,n\in\mathbb Z$. For the native functor-shift maps
$c_{\Phi,K},c_{\Phi,L}$ and homology-shift maps $s_{\Phi,K},s_{\Phi,L}$,
$H^n(\Phi(f[a]));H^n(c_{\Phi,L});s_{\Phi,L}
=H^n(c_{\Phi,K});s_{\Phi,K};H^{n+a}(\Phi f)$.
Native functor and homology-shift naturality prove the actual square.

Source: derived here. -/
@[reassoc]
lemma homologyShift_mapped_complex_naturality (n : ℤ) (f : K ⟶ L) :
    HomologicalComplex.homologyMap ((Φ.mapHomologicalComplex (.up ℤ)).map (f⟦a⟧')) n ≫
        HomologicalComplex.homologyMap cΦL n ≫ sΦL =
      HomologicalComplex.homologyMap cΦK n ≫ sΦK ≫
        HomologicalComplex.homologyMap ((Φ.mapHomologicalComplex (.up ℤ)).map f) (n + a) := by
  have hc := Functor.commShiftIso_hom_naturality (Φ.mapHomologicalComplex (.up ℤ)) f a
  have hs := ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso a n (n + a)
    (by omega)).hom.naturality ((Φ.mapHomologicalComplex (.up ℤ)).map f)
  change HomologicalComplex.homologyMap
      (((Φ.mapHomologicalComplex (.up ℤ)).map f)⟦a⟧') n ≫ sΦL =
      sΦK ≫ HomologicalComplex.homologyMap ((Φ.mapHomologicalComplex (.up ℤ)).map f) (n + a) at hs
  calc
    _ = HomologicalComplex.homologyMap
        ((Φ.mapHomologicalComplex (.up ℤ)).map (f⟦a⟧') ≫ cΦL) n ≫ sΦL := by
      rw [HomologicalComplex.homologyMap_comp, Category.assoc]
    _ = HomologicalComplex.homologyMap
        (cΦK ≫ ((Φ.mapHomologicalComplex (.up ℤ)).map f)⟦a⟧') n ≫ sΦL := by rw [hc]
    _ = _ := by rw [HomologicalComplex.homologyMap_comp, Category.assoc, hs]

/-- **The signed native target shift retains an original homotopy in the coefficient diagram.**
For preadditive $C$ with zero object and independent worlds, abelian $D$ with
independent worlds, additive $\Phi,\Psi:C\to D$, arbitrary $\tau:\Phi\to\Psi$,
$P\in C$, integer complexes $K,L$, $H:f\simeq g$, $a,n\in\mathbb Z$ and
$x\in H^{n+a}\operatorname{Hom}(P[0],K)$, take the actual right-shifted class $S_a x$.
Transport its mapped readout by $H^n(c_{\Phi,K});s_{\Phi,K}$, then by
$H^{n+a}(\Phi f);H^{n+a}(\tau_L)$. This equals $\tau_P$ followed by the transported
$\Psi$ readout of $(g[a])_*S_a x$. The homotopy is the native signed $H[a]$.

Source: derived here. -/
lemma singleSourceHomologyComparison_shifted_mixed_homotopy (n : ℤ) (τ : Φ ⟶ Ψ)
    {f g : K ⟶ L} (H : Homotopy f g)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K (n + a)) :
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj (K⟦a⟧)) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ (CohomologyClass.rightShiftAddHom a n rfl x))) ≫
        HomologicalComplex.homologyMap cΦK n ≫ sΦK ≫
        HomologicalComplex.homologyMap ((Φ.mapHomologicalComplex (.up ℤ)).map f) (n + a) ≫
        HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app L) (n + a) =
      τ.app P ≫
        singleSourceHomologyComparison (Ψ.obj P) ((Ψ.mapHomologicalComplex (.up ℤ)).obj (L⟦a⟧)) n
          (CohomologyClass.precompAddHom
            ((HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Ψ
              (CohomologyClass.postcompAddHom (g⟦a⟧')
                (CohomologyClass.rightShiftAddHom a n rfl x)))) ≫
          HomologicalComplex.homologyMap cΨL n ≫ sΨL := by
  have h := singleSourceHomologyComparison_mixed_homotopy Φ Ψ P τ (H.shift a)
    (CohomologyClass.rightShiftAddHom a n rfl x)
  have he := congrArg (fun t => t ≫ HomologicalComplex.homologyMap cΨL n ≫ sΨL) h
  have ht := homologyShift_mapped_coefficient_naturality Φ Ψ L a n τ
  simpa only [Category.assoc, ht,
    homologyShift_mapped_complex_naturality_assoc Φ a n f] using he

end CochainComplex.HomComplex
