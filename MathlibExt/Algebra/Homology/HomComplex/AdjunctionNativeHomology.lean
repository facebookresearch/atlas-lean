/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionHomClasses
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
**The Hom adjunction compares the original native Hom-complex homology objects.**

For an additive adjunction $F\dashv G$ and arbitrary integer complexes
$K,L$, the native Hom class quotient is identified with the homology of
the original integer-linear Hom complex by its existing native homology data.
Compose those native readers with the constructed Hom class adjunction to obtain
the integer-linear comparison of the two actual homology objects.

The comparison reads the original cocycle-to-cycle inclusion followed by
the original homology projection. No replacement homology object or output
isomorphism is assumed. The two Hom universes may differ, and no exactness or
product-preservation assumption on $F$ or $G$ is added.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)

/-- **Constructed comparison of the two original native homology groups.**

For every integer degree $n$, the native homology readers and actual Hom
class adjunction give
$H^n\operatorname{Hom}_{\mathbb Z}(F(K),L)\simeq_\mathbb Z
H^n\operatorname{Hom}_{\mathbb Z}(K,G(L))$.
Both sides are the original native homology objects.

Source: derived here.
-/
def adjunctionLinearHomComplexHomologyEquiv (n : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    (linearHomComplex ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L).homology n ≃ₗ[ℤ]
      (linearHomComplex ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L)).homology n := by
  letI : G.Additive := adj.right_adjoint_additive
  exact (homologyLinearEquiv ℤ _ _ n).trans
    ((adjunctionHomClassAddEquiv adj K L n).toIntLinearEquiv.trans
      (homologyLinearEquiv ℤ _ _ n).symm)

/-- **The native homology class reader agrees with the actual class adjunction.**

For $x$ in the original degree-$n$ homology of the source Hom complex,
the target native homology reader of its constructed image is the Hom class
adjunction of its source native homology reader.

Source: derived here.
-/
theorem adjunctionLinearHomComplexHomologyEquiv_reader (n : ℤ)
    (x : (linearHomComplex ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L).homology n) :
    letI : G.Additive := adj.right_adjoint_additive
    homologyLinearEquiv ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L) n
        (adjunctionLinearHomComplexHomologyEquiv adj K L n x) =
      adjunctionHomClassAddEquiv adj K L n
        (homologyLinearEquiv ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L n x) := by
  letI : G.Additive := adj.right_adjoint_additive
  exact (homologyLinearEquiv ℤ _ _ n).apply_symm_apply _

/-- **The inverse native homology reader agrees with the inverse class adjunction.**

For $x$ in the original degree-$n$ target Hom-complex homology, the source
native reader of its inverse image is the inverse actual Hom class adjunction
of its target native reader.

Source: derived here.
-/
theorem adjunctionLinearHomComplexHomologyEquiv_symm_reader (n : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    ∀ x : (linearHomComplex ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L)).homology n,
      homologyLinearEquiv ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L n
          ((adjunctionLinearHomComplexHomologyEquiv adj K L n).symm x) =
        (adjunctionHomClassAddEquiv adj K L n).symm
          (homologyLinearEquiv ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L) n x) := by
  letI : G.Additive := adj.right_adjoint_additive
  intro x
  exact (homologyLinearEquiv ℤ _ _ n).apply_symm_apply _

/-- **The comparison reads the original cycle inclusion and homology projection.**

For a native Hom cocycle $z:F(K)\to L$ of integer degree $n$, use the
existing native homology data to include $z$ in the original cycle object and
apply the original homology projection. Its constructed homology image is the
same native cycle-and-projection class of the coefficientwise adjoint cocycle.

Source: derived here.
-/
theorem adjunctionLinearHomComplexHomologyEquiv_cocycle (n : ℤ)
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G.Additive := adj.right_adjoint_additive
    adjunctionLinearHomComplexHomologyEquiv adj K L n
        (((linearLeftHomologyData ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L n).cyclesIso.inv ≫
          (linearHomComplex ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L).homologyπ n).hom z) =
      (((linearLeftHomologyData ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L) n).cyclesIso.inv ≫
        (linearHomComplex ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L)).homologyπ n).hom
          (adjunctionHomCocycleAddEquiv adj K L n z) := by
  letI : G.Additive := adj.right_adjoint_additive
  have hs :
      (((linearLeftHomologyData ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L n).cyclesIso.inv ≫
        (linearHomComplex ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L).homologyπ n).hom z) =
      (homologyLinearEquiv ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L n).symm
        (CohomologyClass.mk z) := by
    exact (congrArg (fun f : ModuleCat.of ℤ
        (Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) ⟶
        (linearHomComplex ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L).homology n => f.hom z)
      (linearLeftHomologyData ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L n).π_comp_homologyIso_inv).symm
  have ht :
      (((linearLeftHomologyData ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L) n).cyclesIso.inv ≫
        (linearHomComplex ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L)).homologyπ n).hom
          (adjunctionHomCocycleAddEquiv adj K L n z)) =
      (homologyLinearEquiv ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L) n).symm
        (CohomologyClass.mk (adjunctionHomCocycleAddEquiv adj K L n z)) := by
    exact (congrArg (fun f : ModuleCat.of ℤ
        (Cocycle K ((G.mapHomologicalComplex (.up ℤ)).obj L) n) ⟶
        (linearHomComplex ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L)).homology n =>
          f.hom (adjunctionHomCocycleAddEquiv adj K L n z))
      (linearLeftHomologyData ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L) n).π_comp_homologyIso_inv).symm
  rw [hs, ht]
  change (homologyLinearEquiv ℤ K ((G.mapHomologicalComplex (.up ℤ)).obj L) n).symm
      (adjunctionHomClassAddEquiv adj K L n
        (homologyLinearEquiv ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L n
          ((homologyLinearEquiv ℤ ((F.mapHomologicalComplex (.up ℤ)).obj K) L n).symm
            (CohomologyClass.mk z)))) = _
  rw [LinearEquiv.apply_symm_apply, adjunctionHomClassAddEquiv_mk]

end CochainComplex.HomComplex
