/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalPrefixMaps
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public meta import Lean.Elab.Tactic.Omega

/-!
# Degree charts and sections of product-total prefixes

Let \(C\) be abelian and \(K\) an integer chain bicomplex in \(C^{\mathrm{op}}\), zero in negative resolution
degrees, whose total exists. Set \(T(K)=(K.\mathrm{total})^{\mathrm{unop}}\),
\(X_{n,r}=((K_{n-r})_r)^{\mathrm{unop}}\), and \(F_{p,n}=\prod_{r<p}X_{n,r}\).

The coordinate projection \(\pi_{p,n}:T(K)_n\to F_{p,n}\) has a zero-extension section. Its kernel quotient is
\(F_{p,n}\); evaluation thus gives a chart \((P_p)_n\cong F_{p,n}\) for each prefix complex. Under these charts,
successor transitions forget the last coordinate, and all comparable-cutoff transitions have degreewise sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂.ProductTotalPrefix

variable {C : Type u} [Category.{v} C] [Abelian C]

/--
For a family \(X\) indexed by \(\mathrm{Fin}(p+1)\), the product map \(\prod_{r<p+1}X_r\to\prod_{r<p}X_r\) forgets
the last coordinate.
-/
def forgetLast (p : ℕ) (X : Fin (p + 1) → C) :
    (∏ᶜ X) ⟶ ∏ᶜ (fun i : Fin p => X i.castSucc) :=
  Pi.lift (fun i : Fin p => Pi.π X i.castSucc)

@[reassoc]
theorem forgetLast_π (p : ℕ) (X : Fin (p + 1) → C) (i : Fin p) :
    forgetLast p X ≫ Pi.π (fun j : Fin p => X j.castSucc) i = Pi.π X i.castSucc :=
  Pi.lift_π _ _

variable (K : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (π : ∀ p n, K.oppositeTotalComplex.X n ⟶ terms K p n)
  (hπ : ∀ p n (r : Fin p), π p n ≫ Pi.π (fun s : Fin p => cell K n (s : ℕ)) r =
    K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega))
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))

/--
The map \(F_{p,n}\to T(K)_n\) extends the first \(p\) coordinates by zero in all remaining resolution degrees.
-/
def fullSection (p : ℕ) (n : ℤ) : terms K p n ⟶ K.oppositeTotalComplex.X n :=
  (K.oppositeTotalPositiveFanIsLimit hz n).lift
    (Fan.mk (terms K p n) (fun r : ℕ =>
      if hr : r < p then Pi.π (fun s : Fin p => cell K n (s : ℕ)) ⟨r, hr⟩ else 0))

@[reassoc]
theorem fullSection_projection (p : ℕ) (n : ℤ) (r : ℕ) :
    fullSection K hz p n ≫
        K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) =
      if hr : r < p then Pi.π (fun s : Fin p => cell K n (s : ℕ)) ⟨r, hr⟩ else 0 :=
  (K.oppositeTotalPositiveFanIsLimit hz n).fac _ (Discrete.mk r)

include hπ in
/--
The zero-extension map is a right section of \(\pi_{p,n}:T(K)_n\to F_{p,n}\).
-/
theorem fullSection_π (p : ℕ) (n : ℤ) : fullSection K hz p n ≫ π p n = 𝟙 _ := by
  apply Pi.hom_ext
  intro r
  rw [Category.assoc, hπ, fullSection_projection]
  simp only [dif_pos r.isLt, Category.id_comp]

include hπ hz in
/--
Each coordinate projection \(\pi_{p,n}\) is an epimorphism, since it admits the zero-extension section.
-/
theorem finiteProjection_epi (p : ℕ) (n : ℤ) : Epi (π p n) :=
  (show SplitEpi (π p n) from
    { section_ := fullSection K hz p n
      id := fullSection_π K π hπ hz p n }).epi

/--
The epimorphism \(\pi_{p,n}\) identifies \(\operatorname{coker}(\ker\pi_{p,n}\hookrightarrow T(K)_n)\) with
\(F_{p,n}\).
-/
def projectionCokernelIso (p : ℕ) (n : ℤ) :
    cokernel (kernel.ι (π p n)) ≅ terms K p n := by
  letI : Epi (π p n) := finiteProjection_epi K π hπ hz p n
  exact (cokernelIsCokernel (kernel.ι (π p n))).coconePointUniqueUpToIso
    (ShortComplex.kernelSequence_exact (π p n)).gIsCokernel

@[reassoc]
theorem projectionCokernelIso_π (p : ℕ) (n : ℤ) :
    cokernel.π (kernel.ι (π p n)) ≫ (projectionCokernelIso K π hπ hz p n).hom = π p n := by
  letI : Epi (π p n) := finiteProjection_epi K π hπ hz p n
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (kernel.ι (π p n)))
    (ShortComplex.kernelSequence_exact (π p n)).gIsCokernel WalkingParallelPair.one

/--
Evaluation of the prefix quotient gives the canonical degree chart \((P_p)_n\cong F_{p,n}\).
-/
def degreeIso (p : ℕ) (n : ℤ) :
    (quotientComplex K π hπ hz p).X n ≅ terms K p n :=
  gradedKernelQuotientXIso K.oppositeTotalComplex (terms K p) (π p)
    (kernel_d K π hπ hz p) n ≪≫ projectionCokernelIso K π hπ hz p n

@[reassoc]
theorem quotientProjection_degreeIso (p : ℕ) (n : ℤ) :
    (quotientProjection K π hπ hz p).f n ≫ (degreeIso K π hπ hz p n).hom = π p n := by
  rw [degreeIso, Iso.trans_hom, ← Category.assoc, quotientProjection,
    gradedKernelQuotientProjection_f_XIso, projectionCokernelIso_π]

@[reassoc]
theorem quotientProjection_degreeIso_inv (p : ℕ) (n : ℤ) :
    π p n ≫ (degreeIso K π hπ hz p n).inv = (quotientProjection K π hπ hz p).f n := by
  apply (cancel_mono (degreeIso K π hπ hz p n).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, quotientProjection_degreeIso]

/--
For \(r<p\), projection through the degree chart reads the \(r\)-th coordinate \((P_p)_n\to X_{n,r}\).
-/
def coordinate (p : ℕ) (n : ℤ) (r : Fin p) :
    (quotientComplex K π hπ hz p).X n ⟶ cell K n (r : ℕ) :=
  (degreeIso K π hπ hz p n).hom ≫ Pi.π (fun s : Fin p => cell K n (s : ℕ)) r

@[reassoc]
theorem quotientProjection_coordinate (p : ℕ) (n : ℤ) (r : Fin p) :
    (quotientProjection K π hπ hz p).f n ≫ coordinate K π hπ hz p n r =
      K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) := by
  rw [coordinate, ← Category.assoc, quotientProjection_degreeIso, hπ]

/--
Under the degree charts, the successor transition \((P_{p+1})_n\to(P_p)_n\) is the finite-product map that forgets
its last coordinate.
-/
@[reassoc]
theorem successor_degreeIso (p : ℕ) (n : ℤ) :
    (transition K π hπ hz (Nat.le_succ p)).f n ≫ (degreeIso K π hπ hz p n).hom =
      (degreeIso K π hπ hz (p + 1) n).hom ≫
        forgetLast p (fun r : Fin (p + 1) => cell K n (r : ℕ)) := by
  let q := quotientProjection K π hπ hz (p + 1)
  letI : Epi q := inferInstance
  letI : Epi (q.f n) := inferInstance
  apply (cancel_epi (q.f n)).1
  have h := congrArg (fun f => f.f n)
    (transition_projection K π hπ hz (Nat.le_succ p))
  simp only [HomologicalComplex.comp_f] at h
  calc
    q.f n ≫ ((transition K π hπ hz (Nat.le_succ p)).f n ≫
        (degreeIso K π hπ hz p n).hom) =
      (quotientProjection K π hπ hz p).f n ≫ (degreeIso K π hπ hz p n).hom := by
        rw [← Category.assoc, h]
    _ = π p n := quotientProjection_degreeIso K π hπ hz p n
    _ = π (p + 1) n ≫ forgetLast p (fun r : Fin (p + 1) => cell K n (r : ℕ)) := by
        apply Pi.hom_ext
        intro i
        simp only [Category.assoc, forgetLast_π, hπ]
    _ = q.f n ≫ ((degreeIso K π hπ hz (p + 1) n).hom ≫
        forgetLast p (fun r : Fin (p + 1) => cell K n (r : ℕ))) := by
        rw [← Category.assoc, quotientProjection_degreeIso]

/--
Zero extension followed by the quotient projection defines \((P_p)_n\to(P_q)_n\). When \(p\le q\), this is a
section of the transition \((P_q)_n\to(P_p)_n\).
-/
def transitionSection (p q : ℕ) (n : ℤ) :
    (quotientComplex K π hπ hz p).X n ⟶ (quotientComplex K π hπ hz q).X n :=
  (degreeIso K π hπ hz p n).hom ≫ fullSection K hz p n ≫
    (quotientProjection K π hπ hz q).f n

theorem transitionSection_transition {p q : ℕ} (hpq : p ≤ q) (n : ℤ) :
    transitionSection K π hπ hz p q n ≫ (transition K π hπ hz hpq).f n = 𝟙 _ := by
  have h := congrArg (fun f => f.f n) (transition_projection K π hπ hz hpq)
  simp only [HomologicalComplex.comp_f] at h
  calc
    transitionSection K π hπ hz p q n ≫ (transition K π hπ hz hpq).f n =
        (degreeIso K π hπ hz p n).hom ≫ fullSection K hz p n ≫
          (quotientProjection K π hπ hz p).f n := by
      simp only [transitionSection, Category.assoc, h]
    _ = ((degreeIso K π hπ hz p n).hom ≫ (fullSection K hz p n ≫ π p n)) ≫
        (degreeIso K π hπ hz p n).inv := by
      rw [← quotientProjection_degreeIso_inv K π hπ hz p n]
      simp only [Category.assoc]
    _ = 𝟙 _ := by rw [fullSection_π, Category.comp_id, Iso.hom_inv_id]

/--
For \(p\le q\), the transition \(P_q\to P_p\) is an epimorphism of cochain complexes, as its component in each
degree admits a section.
-/
theorem transition_epi {p q : ℕ} (hpq : p ≤ q) : Epi (transition K π hπ hz hpq) :=
  HomologicalComplex.epi_of_epi_f _ (fun n =>
    (show SplitEpi ((transition K π hπ hz hpq).f n) from
      { section_ := transitionSection K π hπ hz p q n
        id := transitionSection_transition K π hπ hz hpq n }).epi)

end HomologicalComplex₂.ProductTotalPrefix
