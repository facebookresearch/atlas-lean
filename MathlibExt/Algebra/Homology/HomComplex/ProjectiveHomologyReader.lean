/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import MathlibExt.Algebra.Homology.HomComplex.HomologyRepresentatives
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Projective
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

/-!
# The canonical projective-source quotient reader and its original cycle formula

The native single-cochain equivalence identifies the Hom complex from $P[0]$ with
the complex obtained by applying the original additive functor $\operatorname{Hom}(P,-)$.
For projective $P$, native epimorphism preservation and native limit preservation
earn preservation of homology. Composing those native comparisons gives the
quotient reader into $\operatorname{Hom}(P,H^nK)$, with its actual cycle projection.
No derived category, Ext comparison, or expected reader square is required.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] (P : C)

local notation "Hₚ" => preadditiveCoyoneda.obj (Opposite.op P)

/-- **The original single-source Hom complex is the native mapped representable complex.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, object $P\in C$ and an
integer complex $K$. Let $H_P=\operatorname{preadditiveCoyoneda}(P):C\to\mathrm{Ab}$.
The existing canonical `DerivedCoyoneda.mappedComplexIsoHomSingle` gives
$(H_P)_{\mathrm{HC}}K\cong\operatorname{HomComplex}(P[0],K)$; use its inverse here.
Its degree-$n$ map is the native single-cochain equivalence with $P\to K^n$.
Projectivity is not needed for this complex comparison.

Source: derived here. -/
def singleHomComplexIso (K : CochainComplex C ℤ) :
    HomComplex ((CochainComplex.singleFunctor C 0).obj P) K ≅
      (Hₚ.mapHomologicalComplex (.up ℤ)).obj K :=
  (CategoryTheory.DerivedCoyoneda.mappedComplexIsoHomSingle P K).symm

section Projective

local instance projectiveHomFunctorPreservesHomology [Projective P] : Hₚ.PreservesHomology := by
  letI : Hₚ.PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj P).1 inferInstance
  letI : ∀ {X Y : C} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) Hₚ :=
    fun {X Y} f => inferInstance
  exact Functor.preservesHomology_of_preservesEpis_and_kernels Hₚ

/-- **The projective-source reader is the canonical native composite on cohomology classes.**
Fix abelian $C$ with independent object/Hom worlds, projective $P\in C$, integer
complex $K$ and $n\in\mathbb Z$. Use the existing native comparison from the
Hom-complex homology to its cohomology quotient, the actual single-Hom complex
comparison, and the canonical homology comparison of $H_P=\operatorname{Hom}(P,-)$.
Their composite gives
$\rho_{P,K,n}:H^n\operatorname{Hom}(P[0],K)\cong^+\operatorname{Hom}(P,H^nK)$.
Projectivity and native limit preservation earn the required homology preservation.

Source: derived here. -/
def projectiveHomologyReader [Projective P] (K : CochainComplex C ℤ) (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ≃+ (P ⟶ K.homology n) :=
  ((homologyAddEquiv ((CochainComplex.singleFunctor C 0).obj P) K n).symm.trans
    (HomologicalComplex.homologyMapIso (singleHomComplexIso P K) n).addCommGroupIsoToAddEquiv).trans
      ((K.sc n).mapHomologyIso Hₚ).addCommGroupIsoToAddEquiv

/-- **The canonical projective reader is the actual native cycle-to-homology projection.**
Fix abelian $C$ with independent object/Hom worlds, projective $P$, integer
complex $K$, $n\in\mathbb Z$, and an original cycle $f:P\to K^n$ with
$f;d^{n,n+1}=0$. Let $z_f$ be the native single-source cocycle and
$\rho_{P,K,n}$ the canonical composite reader. With the actual native successor
proof and original cycle lift, the characteristic is
$\rho_{P,K,n}[z_f]=\operatorname{liftCycles}(f);K.\operatorname{homology\pi}_n$.
The characteristic is derived through the original native homology-data maps.

Source: derived here. -/
lemma projectiveHomologyReader_fromSingle [Projective P] (K : CochainComplex C ℤ) (n : ℤ)
    (f : P ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    projectiveHomologyReader P K n
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) =
      K.liftCycles f (n + 1)
        ((ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)) hf ≫ K.homologyπ n := by
  let A := HomComplex ((CochainComplex.singleFunctor C 0).obj P) K
  let B := (Hₚ.mapHomologicalComplex (.up ℤ)).obj K
  let e := singleHomComplexIso P K
  let hA := leftHomologyData ((CochainComplex.singleFunctor C 0).obj P) K n
  let hK := (K.sc n).leftHomologyData
  let z := Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf
  let a := hA.cyclesIso.inv z
  let b := HomologicalComplex.cyclesMap e.hom n a
  let c := (hK.map Hₚ).cyclesIso.hom b
  have hk : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  have hAπ : (homologyAddEquiv ((CochainComplex.singleFunctor C 0).obj P) K n).symm
        (.mk z) = A.homologyπ n a := by
    have h := congrArg (fun m : hA.K ⟶ A.homology n => m z)
      hA.π_comp_homologyIso_inv
    change (homologyAddEquiv ((CochainComplex.singleFunctor C 0).obj P) K n).symm
      (.mk z) = A.homologyπ n a at h
    exact h
  have heπ : HomologicalComplex.homologyMap e.hom n (A.homologyπ n a) =
      B.homologyπ n b := by
    exact congrArg (fun m : A.cycles n ⟶ B.homology n => m a)
      (HomologicalComplex.homologyπ_naturality e.hom n)
  have hci : c ≫ hK.i = f := by
    have hcomp : hA.cyclesIso.inv ≫ HomologicalComplex.cyclesMap e.hom n ≫
        (hK.map Hₚ).cyclesIso.hom ≫ Hₚ.map hK.i = hA.i ≫ e.hom.f n := by
      rw [(hK.map Hₚ).cyclesIso_hom_comp_i,
        HomologicalComplex.cyclesMap_i, ← Category.assoc,
        hA.cyclesIso_inv_comp_iCycles]
    have h := congrArg (fun m : hA.K ⟶ Hₚ.obj (K.X n) => m z) hcomp
    change c ≫ hK.i = Cochain.fromSingleEquiv (zero_add n)
      (z : Cochain ((CochainComplex.singleFunctor C 0).obj P) K n) at h
    simpa only [z, Cocycle.fromSingleMk_coe, Cochain.fromSingleEquiv_fromSingleMk] using h
  have hc : c = K.liftCycles f (n + 1) hk hf ≫ hK.cyclesIso.hom := by
    apply (cancel_mono hK.i).1
    rw [hci, Category.assoc, hK.cyclesIso_hom_comp_i, K.liftCycles_i]
  have hBπ : B.homologyπ n ≫ ((K.sc n).mapHomologyIso Hₚ).hom =
      (hK.map Hₚ).cyclesIso.hom ≫ Hₚ.map hK.π ≫ Hₚ.map hK.homologyIso.inv := by
    rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq (F := Hₚ) (hl := hK)]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [← Category.assoc, (hK.map Hₚ).homologyπ_comp_homologyIso_hom]
    simp only [Category.assoc]
  have hvalue : ((K.sc n).mapHomologyIso Hₚ).hom (B.homologyπ n b) =
      (c ≫ hK.π) ≫ hK.homologyIso.inv := by
    exact congrArg (fun m : B.cycles n ⟶ Hₚ.obj (K.homology n) => m b) hBπ
  calc
    projectiveHomologyReader P K n (.mk z) =
        ((K.sc n).mapHomologyIso Hₚ).hom (B.homologyπ n b) := by
      change ((K.sc n).mapHomologyIso Hₚ).hom
        (HomologicalComplex.homologyMap e.hom n
          ((homologyAddEquiv ((CochainComplex.singleFunctor C 0).obj P) K n).symm (.mk z))) = _
      rw [hAπ, heπ]
    _ = (c ≫ hK.π) ≫ hK.homologyIso.inv := hvalue
    _ = K.liftCycles f (n + 1) hk hf ≫ K.homologyπ n := by
      rw [hc]
      simp only [Category.assoc]
      rw [hK.π_comp_homologyIso_inv, Iso.hom_inv_id_assoc]

end Projective

end CochainComplex.HomComplex
