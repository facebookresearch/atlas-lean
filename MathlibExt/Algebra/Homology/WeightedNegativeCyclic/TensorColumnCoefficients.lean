/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCoefficients
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnLimit

/-!
# Tensor coefficients on the actual finite-column tower

Finite column terms commute with tensoring for every coefficient module.
The native finite-product equivalence preserves the existing d+uε
formula, the finite-column projections and all tower bonding maps.
This statement is distinct from preservation of the full infinite product;
finite projectivity is required only for that later comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped TensorProduct
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorColumnCoefficients

variable {R : Type u} [CommRing R] (U : ModuleCat.{u} R)
  (G : GradedMixed R) (p n : ℤ)

local notation "F" => (ModuleCat.tensorBifunctorAt R).obj U
local notation "FC" => F.mapHomologicalComplex (.up ℤ)

/-- The finite-column coefficient chart is Mathlib's actual finite-product
comparison, available without finite projectivity of the coefficient. -/
def termIso (k : ℕ) :
    F.obj (FiniteColumns.term G p n k) ≅
      FiniteColumns.term (TensorCoefficients.graded U G) p n k :=
  (TensorProduct.piRight R R U
    (fun i : Fin k => (G.weight (p + (i.val : ℤ))).X (n - 2 * (i.val : ℤ)))).toModuleIso

/-- The finite coefficient chart reads the original pure tensor in each
retained column. -/
@[simp]
theorem termIso_tmul (k : ℕ) (u : U) (x : FiniteColumns.Coefficients G p n k)
    (i : Fin k) : (termIso U G p n k).hom (u ⊗ₜ[R] x) i = u ⊗ₜ[R] x i := rfl

/-- The full canonical product map retains the actual finite prefix. -/
@[reassoc]
theorem restrict_naturality (k : ℕ) :
    F.map (FiniteColumns.restrict G p n k) ≫ (termIso U G p n k).hom =
      TensorCoefficients.termComparison U G p n ≫
        FiniteColumns.restrict (TensorCoefficients.graded U G) p n k := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro u x
  funext i
  rfl

/-- Tensor coefficients preserve degreewise zero extension. This remains
an underlying-module statement, not an asserted chain-map section. -/
@[reassoc]
theorem extend_naturality (k : ℕ) :
    F.map (FiniteColumns.extend G p n k) ≫
        TensorCoefficients.termComparison U G p n =
      (termIso U G p n k).hom ≫
        FiniteColumns.extend (TensorCoefficients.graded U G) p n k := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro u x
  funext i
  by_cases hi : i < k
  · simp [FiniteColumns.extend, termIso, TensorCoefficients.termComparison,
      ModuleCat.tensorBifunctorAt, ModuleCat.tensorHomAt, hi]
  · simp [FiniteColumns.extend, termIso, TensorCoefficients.termComparison,
      ModuleCat.tensorBifunctorAt, ModuleCat.tensorHomAt, hi]

/-- The finite coefficient chart commutes with the actual inherited
finite-column differential. -/
@[reassoc]
theorem differential_naturality (k : ℕ) :
    F.map (FiniteColumns.differential G p n k) ≫ (termIso U G p (n + 1) k).hom =
      (termIso U G p n k).hom ≫
        FiniteColumns.differential (TensorCoefficients.graded U G) p n k := by
  simp only [FiniteColumns.differential, F.map_comp, Category.assoc]
  rw [restrict_naturality, TensorCoefficients.differential_naturality_assoc,
    extend_naturality_assoc]

/-- The same coefficient chart retains every original finite-column
forgetting map. -/
@[reassoc]
theorem cut_naturality {k l : ℕ} (h : k ≤ l) :
    F.map (FiniteColumns.cut G p n h) ≫ (termIso U G p n k).hom =
      (termIso U G p n l).hom ≫
        FiniteColumns.cut (TensorCoefficients.graded U G) p n h := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro u x
  funext i
  rfl

variable {G p} (M : NegativeCyclicModel G p)
  (N : NegativeCyclicModel (TensorCoefficients.graded U G) p)

/-- The actual width-k complex comparison is earned by native finite
product preservation and the original mixed differential. -/
def stageIso (k : ℕ) :
    FC.obj (FiniteColumns.complex M k) ≅ FiniteColumns.complex N k :=
  HomologicalComplex.Hom.isoOfComponents (fun n => termIso U G p n k)
    (fun n m h => by
      change n + 1 = m at h
      subst m
      simp only [FiniteColumns.complex, CochainComplex.of_d,
        Functor.mapHomologicalComplex_obj_d]
      exact (differential_naturality U G p n k).symm)

/-- Tensoring the full-model projection gives the same actual finite
quotient as the canonical full-product comparison. -/
@[reassoc]
theorem projection_naturality (k : ℕ) :
    FC.map (FiniteColumns.projection M k) ≫ (stageIso U M N k).hom =
      TensorCoefficients.comparison U M N ≫ FiniteColumns.projection N k := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [Functor.mapHomologicalComplex_map_f, HomologicalComplex.comp_f,
    FiniteColumns.projection_f, F.map_comp, stageIso, Hom.isoOfComponents_hom_f,
    TensorCoefficients.comparison, Category.assoc, Iso.inv_hom_id_assoc]
  rw [restrict_naturality]

/-- All actual finite-column bonding maps retain the earned coefficient
comparison, including the empty stage. -/
@[reassoc]
theorem stageIso_bonding {k l : ℕ} (h : k ≤ l) :
    FC.map (FiniteColumns.bonding M h) ≫ (stageIso U M N k).hom =
      (stageIso U M N l).hom ≫ FiniteColumns.bonding N h := by
  apply HomologicalComplex.hom_ext
  intro n
  exact cut_naturality U G p n h

/-- The whole actual finite-column tower has its native tensor
comparison, without assuming completed product preservation. -/
def towerIso : ColumnTower.tower M ⋙ FC ≅ ColumnTower.tower N :=
  NatIso.ofComponents (fun k => stageIso U M N k.unop)
    (fun k l a => stageIso_bonding U M N (leOfHom a.unop))

/-- The original coefficient tower component is exactly the width-k
finite comparison, rather than a new truncation model. -/
@[simp]
theorem towerIso_hom_app (k : ℕᵒᵖ) :
    (towerIso U M N).hom.app k = (stageIso U M N k.unop).hom := rfl

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorColumnCoefficients
