/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.OneSidedCoefficientHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# The actual smart lower cut on native single-source cocycles

At a native strict lower endpoint, a cocycle from a single object lifts into the
actual cycles object. If the actual endpoint homology is zero, the zero incoming
differential makes that cycles object zero, and the cocycle itself is zero.
Applying this to the actual smart lower truncation shows that its canonical
projection kills endpoint single-source cocycles whenever the original endpoint
homology is zero. This need not mean those cocycles were coboundaries before the cut.

Source: native cycles, `ShortComplex.isIso_homologyπ`, native single-source
cocycle surjectivity, the actual truncation quasi-isomorphism, and native
`CohomologyClass.homologyAddEquiv`. No quotient map factory is redefined.
-/

@[expose] public section

universe v u

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Zero homology at a strict lower endpoint forces zero cycles.**
For abelian `C : Type u`, `Category.{v} C`, an actual integer cochain complex
`K`, a degree `n : ℤ`, native strict lower term support `K.IsStrictlyGE n`, and
actual `hH : IsZero (K.homology n)`,
\[
  Z^n(K)=0.
\]
The incoming differential is zero by the actual strict support, so the native
homology projection from cycles is an isomorphism.

Source: native `ShortComplex.isIso_homologyπ` and actual strict-support zero data. -/
lemma isZero_cycles_of_strictLower (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsStrictlyGE n] (hH : IsZero (K.homology n)) : IsZero (K.cycles n) := by
  letI := ShortComplex.isIso_homologyπ (S := K.sc n) (sc_f_eq_zero_of_strictlyGE K n)
  exact hH.of_iso (asIso (K.homologyπ n))

/-- **An actual single-source cocycle vanishes at a zero strict lower endpoint.**
In the same abelian category, for an actual integer cochain `K`, degree `n`,
strict lower support, actual zero endpoint homology, and any object `X : C`,
\[
  \alpha\in Z^n\operatorname{Hom}(X[0],K)\quad\Longrightarrow\quad\alpha=0.
\]
The proof uses the native single-source component and its actual cycles lift.

Source: native `Cocycle.fromSingleMk_surjective` and the actual zero cycles object. -/
lemma singleCocycle_eq_zero_of_strictLower (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsStrictlyGE n] (hH : IsZero (K.homology n)) {X : C}
    (α : Cocycle ((singleFunctor C 0).obj X) K n) : α = 0 := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective α n (zero_add n) (n + 1) rfl
  let z := K.liftCycles f (n + 1)
    ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)) hf
  have hz : z = 0 := (isZero_cycles_of_strictLower K n hH).eq_of_tgt _ _
  have h : f = 0 := by
    calc
      f = z ≫ K.iCycles n := (K.liftCycles_i _ _ _ _).symm
      _ = 0 := by rw [hz, Limits.zero_comp]
  rw [h, Cocycle.fromSingleMk_zero]

/-- **Native single-source cohomology is zero at this strict endpoint.**
For the same abelian `C`, actual integer cochain `K`, native strict lower bound
at `n`, actual zero `H^n(K)`, object `X : C`, and native cohomology class `x`,
\[
  x\in H^n\operatorname{Hom}(X[0],K)\quad\Longrightarrow\quad x=0.
\]
This is the existing native quotient of cocycles by coboundaries.

Source: the native cohomology-class recursor and the proved zero cocycle theorem. -/
lemma singleCohomologyClass_eq_zero_of_strictLower (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsStrictlyGE n] (hH : IsZero (K.homology n)) {X : C}
    (x : CohomologyClass ((singleFunctor C 0).obj X) K n) : x = 0 := by
  refine CohomologyClass.rec (fun α ↦ ?_) x
  rw [singleCocycle_eq_zero_of_strictLower K n hH α]
  exact CohomologyClass.mk_zero _ _ _

/-- **The actual lower-cut projection kills endpoint cocycles.**
For abelian `C : Type u`, `Category.{v} C`, an actual integer cochain complex
`K`, degree `n`, actual `hH : IsZero (K.homology n)`, object `X : C`, and native
single-source cocycle `α`, the canonical projection satisfies
\[
  \alpha\,\pi_{\ge n}=0\quad\text{as a native cocycle into }\tau_{\ge n}K.
\]
The original `K` itself is not assumed strictly supported above `n`.

Source: native endpoint quasi-isomorphism of `πTruncGE` and the actual strict
support of the smart lower truncation. -/
lemma singleCocycle_postcomp_smartLower_eq_zero (K : CochainComplex C ℤ) (n : ℤ)
    (hH : IsZero (K.homology n)) {X : C}
    (α : Cocycle ((singleFunctor C 0).obj X) K n) :
    α.postcomp (K.πTruncGE n) = 0 := by
  have ht : IsZero ((K.truncGE n).homology n) :=
    hH.of_iso (asIso (homologyMap (K.πTruncGE n) n)).symm
  exact singleCocycle_eq_zero_of_strictLower (K.truncGE n) n ht _

/-- **The native cohomology class of the projected cocycle is zero.**
For the same abelian `C`, actual integer cochain `K`, degree `n`, actual zero
endpoint homology, object `X`, and original native cocycle `α`,
\[
  [\alpha\,\pi_{\ge n}]=0.
\]
The cohomology quotient and cocycle postcomposition are the existing native APIs.

Source: the actual zero projected cocycle and native `CohomologyClass.mk_zero`. -/
lemma singleCohomologyClass_smartLower_value_eq_zero (K : CochainComplex C ℤ) (n : ℤ)
    (hH : IsZero (K.homology n)) {X : C}
    (α : Cocycle ((singleFunctor C 0).obj X) K n) :
    CohomologyClass.mk (α.postcomp (K.πTruncGE n)) = 0 := by
  rw [singleCocycle_postcomp_smartLower_eq_zero K n hH α]
  exact CohomologyClass.mk_zero _ _ _

/-- **Ordinary Hom-complex homology vanishes at the actual smart lower endpoint.**
For abelian `C : Type u`, `Category.{v} C`, actual integer cochain `K`, degree
`n`, actual zero `H^n(K)`, object `X`, and any native ordinary Hom-complex
homology element `x`,
\[
  x\in H^n(\operatorname{HomComplex}(X[0],\tau_{\ge n}K))
    \quad\Longrightarrow\quad x=0.
\]
This uses the native cohomology quotient comparison, not a new quotient factory.

Source: native `CohomologyClass.homologyAddEquiv` and the proved strict-endpoint class zero. -/
lemma singleHomComplex_homology_smartLower_eq_zero (K : CochainComplex C ℤ) (n : ℤ)
    (hH : IsZero (K.homology n)) {X : C}
    (x : (HomComplex ((singleFunctor C 0).obj X) (K.truncGE n)).homology n) : x = 0 := by
  have ht : IsZero ((K.truncGE n).homology n) :=
    hH.of_iso (asIso (homologyMap (K.πTruncGE n) n)).symm
  let e := CohomologyClass.homologyAddEquiv ((singleFunctor C 0).obj X) (K.truncGE n) n
  apply e.injective
  exact (singleCohomologyClass_eq_zero_of_strictLower (K.truncGE n) n ht (e x)).trans
    e.map_zero.symm

end CochainComplex
