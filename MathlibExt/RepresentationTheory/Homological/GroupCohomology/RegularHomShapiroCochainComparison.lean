/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.QuasiIso
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomCohomologyComputation

/-!
# **The original regular-Hom Shapiro cochain comparison is a quasi-isomorphism**

The earned regular-Hom/coinduction representation map followed by the original
trivial-subgroup restriction and coinduction counit gives an actual cochain map
\(C^\bullet(G,\operatorname{Hom}_k(k[G],A))\to C^\bullet(1,\operatorname{Res}A)\).
The existing Shapiro characteristic identifies its ordinary cohomology map with
the earned computation Iso in every degree. Thus it is a quasi-isomorphism of the
original inhomogeneous cochains for every group, without an expected-Iso input.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The actual regular-Hom comparison map uses the original cochains and counit.**
It first applies the earned representation map, then restricts to the trivial subgroup
and evaluates the original coinduced function at \(1\).

Source: derived here. -/
def regularHomShapiroCochainsMap (A : Rep.{u} k G) :
    inhomogeneousCochains ((Rep.ihom (Rep.leftRegular k G)).obj A) ⟶
      inhomogeneousCochains (Rep.res (⊥ : Subgroup G).subtype A) :=
  cochainsMap (MonoidHom.id G) (regularHomCoindIso A).hom ≫
    cochainsMap (⊥ : Subgroup G).subtype
      ((Rep.resCoindAdjunction.{u} k (⊥ : Subgroup G).subtype).counit.app
        (Rep.res (⊥ : Subgroup G).subtype A))

/-- **The original cochain comparison induces the earned cohomology computation.**
At every \(n\), its actual homology map equals the forward map of
\(H^n(G,\operatorname{Hom}(k[G],A))\cong H^n(1,\operatorname{Res}A)\).

Source: derived here. -/
theorem regularHomShapiroCochainsMap_homologyMap (A : Rep.{u} k G) (n : ℕ) :
    HomologicalComplex.homologyMap (regularHomShapiroCochainsMap A) n =
      (regularHomCohomologyIso A n).hom := by
  simpa only [regularHomShapiroCochainsMap, HomologicalComplex.homologyMap_comp,
    regularHomCohomologyIso, Iso.trans_hom, Functor.mapIso_hom, coindIso_hom_eq]

/-- **The actual regular-Hom Shapiro cochain map is a quasi-isomorphism.**
The original map \(C^\bullet(G,\operatorname{Hom}(k[G],A))\to C^\bullet(1,\operatorname{Res}A)\)
induces the earned isomorphism in every ordinary degree.

Source: derived here. -/
instance regularHomShapiroCochainsMap_quasiIso (A : Rep.{u} k G) :
    HomologicalComplex.QuasiIso (regularHomShapiroCochainsMap A) := by
  rw [HomologicalComplex.quasiIso_iff]
  intro n
  rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap,
    regularHomShapiroCochainsMap_homologyMap]
  infer_instance

end groupCohomology
