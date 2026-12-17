/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.QuasiIso
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CoinductionCoefficientExactFaithful
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

/-!
# **The original Shapiro cochain map is natural and a quasi-isomorphism**

For every \(S\le G\), the existing restriction/coinduction counit defines the actual map
\(C^\bullet(G,\operatorname{Coind}_S^G B)\to C^\bullet(S,B)\).
Its degree-\(n\) reader is \(x\mapsto(s\mapsto x(s)(1))\), and the original counit
naturality makes it a coefficient natural transformation. The canonical Shapiro
characteristic identifies every homology map with the existing cohomology Iso,
so each original cochain map is a quasi-isomorphism without finite index.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G)

/-- **The original Shapiro cochain map is restriction with the original counit.**
It sends \(C^\bullet(G,\operatorname{Coind}_S^G B)\) to \(C^\bullet(S,B)\)
using \(S\hookrightarrow G\) and \(\varepsilon_B(f)=f(1)\).

Source: derived here. -/
def shapiroCochainsMap (B : Rep.{u} k S) :
    inhomogeneousCochains (Rep.coind S.subtype B) ⟶ inhomogeneousCochains B :=
  cochainsMap S.subtype ((Rep.resCoindAdjunction.{u} k S.subtype).counit.app B)

/-- **The original Shapiro cochain map has its actual coefficient reader.**
For \(x\in C^n(G,\operatorname{Coind}_S^G B)\) and \(s\in S^n\), its value is \(x(s)(1)\).

Source: derived here. -/
theorem shapiroCochainsMap_f_apply (B : Rep.{u} k S) (n : ℕ)
    (x : (inhomogeneousCochains (Rep.coind S.subtype B)).X n) (s : Fin n → S) :
    ((shapiroCochainsMap S B).f n).hom x s = (x (S.subtype ∘ s)).val 1 := rfl

/-- **The original Shapiro cochain map is natural in every coefficient morphism.**
For \(f:B\to B'\), original coinduced postcomposition and coefficient postcomposition
commute with restriction and the actual counit.

Source: derived here. -/
@[reassoc]
theorem shapiroCochainsMap_naturality {B B' : Rep.{u} k S} (f : B ⟶ B') :
    cochainsMap (MonoidHom.id G) (Rep.coindMap S.subtype f) ≫ shapiroCochainsMap S B' =
      shapiroCochainsMap S B ≫ cochainsMap (MonoidHom.id S) f := by
  have hc := (Rep.resCoindAdjunction.{u} k S.subtype).counit_naturality f
  change (Rep.resFunctor S.subtype).map (Rep.coindMap S.subtype f) ≫
      (Rep.resCoindAdjunction.{u} k S.subtype).counit.app B' =
    (Rep.resCoindAdjunction.{u} k S.subtype).counit.app B ≫ f at hc
  calc
    _ = cochainsMap S.subtype ((Rep.resFunctor S.subtype).map (Rep.coindMap S.subtype f) ≫
        (Rep.resCoindAdjunction.{u} k S.subtype).counit.app B') :=
      (cochainsMap_comp (MonoidHom.id G) S.subtype (Rep.coindMap S.subtype f)
        ((Rep.resCoindAdjunction.{u} k S.subtype).counit.app B')).symm
    _ = cochainsMap S.subtype ((Rep.resCoindAdjunction.{u} k S.subtype).counit.app B ≫ f) := by
      rw [hc]
    _ = _ := cochainsMap_comp S.subtype (MonoidHom.id S)
      ((Rep.resCoindAdjunction.{u} k S.subtype).counit.app B) f

/-- **The original Shapiro cochain maps form a coefficient natural transformation.**
It is \(\operatorname{Coind}_S^G\gg C^\bullet(G,-)\to C^\bullet(S,-)\)
with the original counit components.

Source: derived here. -/
def shapiroCochainsNatTrans : Rep.coindFunctor.{u} k S.subtype ⋙ cochainsFunctor k G ⟶
    cochainsFunctor k S where
  app B := shapiroCochainsMap S B
  naturality {B B'} f := shapiroCochainsMap_naturality S f

/-- **The original Shapiro cochain map induces the existing cohomology Iso.**
At every \(n\), its actual homology map is the forward map of
\(H^n(G,\operatorname{Coind}_S^G B)\cong H^n(S,B)\).

Source: derived here. -/
theorem shapiroCochainsMap_homologyMap (B : Rep.{u} k S) (n : ℕ) :
    HomologicalComplex.homologyMap (shapiroCochainsMap S B) n = (coindIso B n).hom :=
  (coindIso_hom_eq B n).symm

/-- **Every original natural Shapiro cochain component is a quasi-isomorphism.**
The actual map \(C^\bullet(G,\operatorname{Coind}_S^G B)\to C^\bullet(S,B)\)
induces the earned cohomology Iso in every ordinary degree.

Source: derived here. -/
instance shapiroCochainsMap_quasiIso (B : Rep.{u} k S) :
    HomologicalComplex.QuasiIso (shapiroCochainsMap S B) := by
  rw [HomologicalComplex.quasiIso_iff]
  intro n
  rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap, shapiroCochainsMap_homologyMap]
  infer_instance

end groupCohomology
