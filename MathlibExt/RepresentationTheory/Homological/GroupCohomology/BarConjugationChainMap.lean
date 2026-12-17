/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.BarConjugationDifferential
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

/-!
# **The original bar endomap lies over the identity augmentation**

The components \(q_t^n\) define an endomap of the original bar resolution.
Its degree-zero map preserves the original augmentation. The existing
projective-resolution comparison theorem therefore makes precomposition
with \(q_t\) the identity on \(H^n(\operatorname{Hom}(\operatorname{Bar},A))\),
in every degree and for every coefficient representation.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep Finsupp
open scoped MonoidAlgebra

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The given components define the actual bar chain map.** For
\(t\in G\), \(q_t:\operatorname{Bar}(G)\to\operatorname{Bar}(G)\)
has component \(q_t^n\) in every degree.

Source: derived here.
-/
def barConjugationChainMap (t : G) : barComplex k G ⟶ barComplex k G where
  f n := barConjugationComponent (k := k) t n
  comm' i j := by
    rintro (rfl : j + 1 = i)
    exact barConjugationComponent_comm t j

/-- **The bar endomap lies over the original identity augmentation.**
The degree-zero equality is \(q_t^0;\pi^0=\pi^0\), with the original
projective-resolution augmentation \(\pi\).

Source: derived here.
-/
theorem barConjugationChainMap_augmentation (t : G) :
    (barConjugationChainMap (k := k) t).f 0 ≫ (barResolution k G).π.f 0 =
      (barResolution k G).π.f 0 := by
  apply free_ext k G _ _ _
  intro g
  change ((barResolution k G).π.f 0).hom
      ((barConjugationComponent (k := k) t 0).hom (single g (.single (1 : G) 1))) =
    ((barResolution k G).π.f 0).hom (single g (.single (1 : G) 1))
  rw [barConjugationComponent_generator, barResolution_π_f_zero_single,
    barResolution_π_f_zero_single]

/-- **Precomposition with the actual bar endomap is the identity on homology.**
For every \(n\ge0\) and representation \(A\),
\(H^n(\operatorname{Hom}(q_t,A))=\operatorname{id}\).
The original resolution-comparison theorem applies to the proved augmentation equation.

Source: derived here.
-/
theorem barConjugationChainMap_homology_precomposition (t : G) (A : Rep k G) (n : ℕ) :
    HomologicalComplex.homologyMap
      (ProjectiveResolution.linearYonedaObjMap (R := k) (barConjugationChainMap (k := k) t) A) n =
        𝟙 (((barComplex k G).linearYonedaObj k A).homology n) := by
  have h := ProjectiveResolution.isoExt_inv_comp_isoExt_hom (R := k)
    (barResolution k G) (barResolution k G) (barConjugationChainMap (k := k) t)
    (barConjugationChainMap_augmentation t) n A
  rw [Iso.inv_hom_id] at h
  exact h.symm

end groupCohomology
