/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.BarConjugationChainMap
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.InnerConjugationLowDegree

/-!
# **Inner conjugation is the identity in every ordinary cohomological degree**

The actual conjugation/coefficient cochain map is precomposition with the
given bar-resolution endomap \(q_t\), through the original free-lift cochain
isomorphism. Since \(q_t\) lies over the identity augmentation, its homology
precomposition is the identity by the original resolution comparison.
This proves the ordinary inner-conjugation identity in every degree.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep Finsupp
open scoped MonoidAlgebra

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The actual conjugation cochain map is the bar precomposition map.**
Through \(C^*(G,A)\simeq\operatorname{Hom}(\operatorname{Bar}(G),A)\),
the map \(x(g)\mapsto\rho(t^{-1})x(c_t\circ g)\) is
\(\operatorname{Hom}(q_t,A)\).

Source: derived here.
-/
theorem cochainsMap_innerConjugation_eq_bar (A : Rep k G) (t : G) :
    cochainsMap (MulAut.conj t).toMonoidHom (innerConjugationCoefficient A t) =
      (inhomogeneousCochainsIso A).hom ≫
        ProjectiveResolution.linearYonedaObjMap (R := k) (barConjugationChainMap t) A ≫
          (inhomogeneousCochainsIso A).inv := by
  ext n x g
  change A.ρ t⁻¹ (x (fun i => t * g i * t⁻¹)) =
    (freeLift k G _ x).hom
      ((barConjugationComponent (k := k) t n).hom (single g (.single (1 : G) 1)))
  rw [barConjugationComponent_generator]
  change _ = Representation.freeLift A.ρ x
    (single (fun i => t * g i * t⁻¹) (.single t⁻¹ 1))
  rw [Representation.freeLift_single_single, one_smul]

/-- **The original inner-conjugation map is the identity in every degree.**
For \(n\ge0\), \(H^n(c_t,\rho(t^{-1}))=\operatorname{id}_{H^n(G,A)}\).
Its bar-map comparison and augmentation are proved, rather than supplied.

Source: derived here.
-/
theorem map_innerConjugation_all (A : Rep k G) (t : G) (n : ℕ) :
    map (MulAut.conj t).toMonoidHom (innerConjugationCoefficient A t) n =
      𝟙 (groupCohomology A n) := by
  rw [map, cochainsMap_innerConjugation_eq_bar,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    barConjugationChainMap_homology_precomposition]
  simp only [Category.id_comp]
  rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
    HomologicalComplex.homologyMap_id]

end groupCohomology
