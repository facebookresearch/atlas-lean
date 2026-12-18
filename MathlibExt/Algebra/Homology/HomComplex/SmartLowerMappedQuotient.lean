/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartLowerCocycleProjection
public import MathlibExt.Algebra.Homology.HomComplex.MappedQuotientNaturality

/-!
# Actual smart lower cuts through the canonical mapped cohomology quotient

The canonical cohomology postcomposition map for an actual smart lower cut is
zero in a degree where the original complex has zero ordinary homology. The
existing mapped cohomology quotient functor then puts the image of every additive
coefficient functor into the kernel of postcomposition with its actual mapped cut.
No exactness of the coefficient functor or comparison with the truncation of its
image is required. The original single-source object and the mapped complexes
remain the ones supplied by the native and existing quotient APIs.

Source: the existing `CohomologyClass.postcompAddHom`, `mapFunctorAddHom`, and
`mapFunctorAddHom_postcomp` owners, together with the actual smart-cut cocycle result.
No quotient map factory is introduced here.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex.HomComplex.CohomologyClass

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]

/-- **The canonical original quotient map of the actual smart lower cut is zero.**
For abelian `C : Type uC`, `Category.{vC} C`, actual integer cochain `K`, degree
`n`, actual zero `H^n(K)`, and original object `X : C`, the existing quotient map is
\[
  \pi_{\ge n,*}:H^n\operatorname{Hom}(X[0],K)
    \longrightarrow H^n\operatorname{Hom}(X[0],\tau_{\ge n}K)=0.
\]
The source cohomology group itself need not be zero.

Source: native quotient representatives and the proved actual smart-cut cocycle projection. -/
lemma postcomp_smartLower_eq_zero (K : CochainComplex C ℤ) (n : ℤ)
    (hH : IsZero (K.homology n)) {X : C} :
    (postcompAddHom (K.πTruncGE n) :
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) K n →+
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) (K.truncGE n) n) = 0 := by
  apply AddMonoidHom.ext
  intro x
  refine CohomologyClass.rec (fun α ↦ ?_) x
  rw [postcompAddHom_mk]
  exact CochainComplex.singleCohomologyClass_smartLower_value_eq_zero K n hH α

/-- **Mapped original classes are killed by the actual mapped smart cut.**
For the same abelian source category, preadditive `D : Type uD` with
`Category.{vD} D`, additive `Φ : C ⥤ D`, actual integer cochain `K`, degree `n`,
actual zero `H^n(K)`, object `X`, and original quotient class `x`,
\[
  F(\pi_{\ge n})_*\,F_*(x)=0.
\]
The mapped source is `Φ(single X[0])`, and the target is `Φ(τ≥n K)`.
There is no interchange with `τ≥n(ΦK)` or preservation-of-homology assumption.

Source: the existing mapped quotient postcomposition square and the actual original cut map. -/
lemma mapFunctor_smartLower_value_eq_zero (Φ : C ⥤ D) [Φ.Additive]
    (K : CochainComplex C ℤ) (n : ℤ) (hH : IsZero (K.homology n)) {X : C}
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) K n) :
    postcompAddHom ((Φ.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE n))
      (mapFunctorAddHom Φ x) = 0 := by
  have hx : postcompAddHom (K.πTruncGE n) x = 0 := by
    rw [postcomp_smartLower_eq_zero K n hH]
    rfl
  exact (mapFunctorAddHom_postcomp Φ (K.πTruncGE n) x).symm.trans
    ((congrArg (mapFunctorAddHom Φ) hx).trans (map_zero _))

/-- **Actual mapped quotient image lies in the kernel of the mapped cut.**
For the same source and target categories, additive `Φ`, actual integer cochain
`K`, degree `n`, actual zero `H^n(K)`, and original object `X : C`,
\[
  \operatorname{im}(F_*:H^n\operatorname{Hom}(X[0],K)
    \to H^n\operatorname{Hom}(FX[0],FK))\subseteq\ker F(\pi_{\ge n})_*.
\]
The displayed mapped single complex means the actual `Φ(single X[0])`.

Source: the proved mapped-cut value equality, using the existing additive quotient maps. -/
lemma mapFunctor_smartLower_range_le_kernel (Φ : C ⥤ D) [Φ.Additive]
    (K : CochainComplex C ℤ) (n : ℤ) (hH : IsZero (K.homology n)) {X : C} :
    (mapFunctorAddHom Φ :
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) K n →+
        CohomologyClass
          ((Φ.mapHomologicalComplex (.up ℤ)).obj
            ((CochainComplex.singleFunctor C 0).obj X))
          ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n).range ≤
      (postcompAddHom ((Φ.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE n))).ker := by
  rintro z ⟨x, rfl⟩
  exact mapFunctor_smartLower_value_eq_zero Φ K n hH x

/-- **The mapped-cut conclusion retains original source morphisms.**
For the same categories, additive `Φ`, actual `K`, degree `n`, zero `H^n(K)`,
objects `X',X`, original `a : X' ⟶ X`, and original quotient class `x`,
\[
  F(\pi_{\ge n})_*\,F_*(a^*x)=0.
\]
The precomposition map is the existing canonical single-complex source map.

Source: the actual mapped-cut theorem applied to the existing source coefficient map. -/
lemma mapFunctor_smartLower_source_value_eq_zero (Φ : C ⥤ D) [Φ.Additive]
    (K : CochainComplex C ℤ) (n : ℤ) (hH : IsZero (K.homology n)) {X X' : C}
    (a : X' ⟶ X) (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) K n) :
    postcompAddHom ((Φ.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE n))
      (mapFunctorAddHom Φ (precompAddHom ((CochainComplex.singleFunctor C 0).map a) x)) = 0 :=
  mapFunctor_smartLower_value_eq_zero Φ K n hH _

end CochainComplex.HomComplex.CohomologyClass
