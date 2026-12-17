/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.OriginalFilteredConnectingSquares
public import MathlibExt.Algebra.Homology.OriginalModuleCycleHomologyMapComparison
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Original native connecting maps on actual cycle-boundary quotients

The native long exact boundary is conjugated by the earned original module
homology comparisons. Its coefficient-natural square uses the actual original
cycle-boundary maps of the three sequence components. Supplied original
filtration-step preservation then descends this square to the corresponding
associated-step quotients. No comparison target or cycle representative is
assumed as an expected outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex.HomologySequence

universe uR u

variable {R : Type uR} [Ring R]
    {S T : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ)}
    (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ℤ) (hij : (.up ℤ).Rel i j)

/-- **Actual original connecting map on the cycle-boundary modules.**

Use \(δ_Z=h_{S_3}^{-1}\,;\,δ_S\,;\,h_{S_1}\), where the actual
native comparisons \(h\) identify homology with the original kernel/range quotient.

Source: derived here.
-/
def originalModuleCycleConnecting :
    originalModuleCycleHomology S.X₃ i →ₗ[R] originalModuleCycleHomology S.X₁ j :=
  ((originalModuleCycleHomologyIso S.X₃ i).inv ≫ hS.δ i j hij ≫
    (originalModuleCycleHomologyIso S.X₁ j).hom).hom

/-- **The actual connecting map retains the native original boundary.**

The original coordinate map satisfies
\(h_{S_3}\,;\,δ_Z=δ_S\,;\,h_{S_1}\).

Source: derived here.
-/
theorem originalModuleCycleConnecting_hom :
    (originalModuleCycleHomologyIso S.X₃ i).hom ≫
      ModuleCat.ofHom (originalModuleCycleConnecting hS i j hij) =
        hS.δ i j hij ≫ (originalModuleCycleHomologyIso S.X₁ j).hom := by
  change (originalModuleCycleHomologyIso S.X₃ i).hom ≫
    ((originalModuleCycleHomologyIso S.X₃ i).inv ≫ hS.δ i j hij ≫
      (originalModuleCycleHomologyIso S.X₁ j).hom) = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **Original coordinate connecting map is natural in actual sequence maps.**

For an actual \(φ:S\to T\),
\(H_Z^j(φ_1)\circ δ_{Z,S}=δ_{Z,T}\circ H_Z^i(φ_3)\).

Source: derived here.
-/
theorem originalModuleCycleConnecting_naturality (φ : S ⟶ T) :
    (originalModuleCycleHomologyMap j φ.τ₁).comp (originalModuleCycleConnecting hS i j hij) =
      (originalModuleCycleConnecting hT i j hij).comp
        (originalModuleCycleHomologyMap i φ.τ₃) := by
  apply ModuleCat.hom_bijective.injective
  apply (cancel_epi (originalModuleCycleHomologyIso S.X₃ i).hom).1
  change (originalModuleCycleHomologyIso S.X₃ i).hom ≫
      (ModuleCat.ofHom (originalModuleCycleConnecting hS i j hij) ≫
        ModuleCat.ofHom (originalModuleCycleHomologyMap j φ.τ₁)) =
    (originalModuleCycleHomologyIso S.X₃ i).hom ≫
      (ModuleCat.ofHom (originalModuleCycleHomologyMap i φ.τ₃) ≫
        ModuleCat.ofHom (originalModuleCycleConnecting hT i j hij))
  calc
    _ = (hS.δ i j hij ≫ homologyMap φ.τ₁ j) ≫
        (originalModuleCycleHomologyIso T.X₁ j).hom := by
      rw [← Category.assoc, originalModuleCycleConnecting_hom, Category.assoc,
        ← originalModuleCycleHomologyMap_native]
    _ = homologyMap φ.τ₃ i ≫ hT.δ i j hij ≫
        (originalModuleCycleHomologyIso T.X₁ j).hom := by
      rw [δ_naturality φ hS hT i j hij, Category.assoc]
    _ = _ := by
      rw [← originalModuleCycleConnecting_hom, ← Category.assoc,
        originalModuleCycleHomologyMap_native, Category.assoc]

/-- **Actual original connecting square descends through supplied filtration steps.**

If the native original coordinate boundary and sequence coefficient maps carry
the supplied upper and lower steps to the indicated targets, their actual
associated-step maps commute. The hypotheses describe filtration membership.

Source: derived here.
-/
theorem originalModuleCycleFilteredConnectingSquare (φ : S ⟶ T)
    (P Q : Submodule R (originalModuleCycleHomology S.X₃ i))
    (U V : Submodule R (originalModuleCycleHomology S.X₁ j))
    (P' Q' : Submodule R (originalModuleCycleHomology T.X₃ i))
    (U' V' : Submodule R (originalModuleCycleHomology T.X₁ j))
    (hδP : P ≤ U.comap (originalModuleCycleConnecting hS i j hij))
    (hδQ : Q ≤ V.comap (originalModuleCycleConnecting hS i j hij))
    (hδP' : P' ≤ U'.comap (originalModuleCycleConnecting hT i j hij))
    (hδQ' : Q' ≤ V'.comap (originalModuleCycleConnecting hT i j hij))
    (hfP : P ≤ P'.comap (originalModuleCycleHomologyMap i φ.τ₃))
    (hfQ : Q ≤ Q'.comap (originalModuleCycleHomologyMap i φ.τ₃))
    (hgU : U ≤ U'.comap (originalModuleCycleHomologyMap j φ.τ₁))
    (hgV : V ≤ V'.comap (originalModuleCycleHomologyMap j φ.τ₁)) :
    (Submodule.originalAssociatedStepMap (originalModuleCycleHomologyMap j φ.τ₁)
      U V U' V' hgU hgV).comp
        (Submodule.originalFilteredConnectingMap (originalModuleCycleConnecting hS i j hij)
          P Q U V hδP hδQ) =
      (Submodule.originalFilteredConnectingMap (originalModuleCycleConnecting hT i j hij)
        P' Q' U' V' hδP' hδQ').comp
          (Submodule.originalAssociatedStepMap (originalModuleCycleHomologyMap i φ.τ₃)
            P Q P' Q' hfP hfQ) := by
  apply Submodule.originalFilteredConnectingSquare
  intro x
  exact congrArg (fun f => f x) (originalModuleCycleConnecting_naturality hS hT i j hij φ)

end HomologicalComplex.HomologySequence
