/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveLimits
public import MathlibExt.Algebra.Homology.GradedMixedCochainModels
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Actual tensor coefficients of weighted negative-cyclic models

The native additive tensor functor maps the weight complexes and the
closed mixed cochains. Its canonical product map commutes with d+uε for
arbitrary coefficients. Finite projectivity earns invertibility of that
map, so the mapped original complex becomes a normalized product model.
The model uses the existing common carrier universe of GradedMixed; the
underlying product and tensor results retain their independent universes.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex CochainComplex.HomComplex
open scoped TensorProduct
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCoefficients

variable {R : Type u} [CommRing R] (U : ModuleCat.{u} R) (G : GradedMixed R)

local notation "F" => (ModuleCat.tensorBifunctorAt R).obj U
local notation "FC" => F.mapHomologicalComplex (.up ℤ)

/-- Map the actual weight complexes and mixed cochains through the
native additive tensor functor. -/
def graded : GradedMixed R where
  weight w := FC.obj (G.weight w)
  epsilon w := (G.epsilon w).map F
  closed w := by simp only [δ_map, G.closed, Cochain.map_zero]
  square w := by
    rw [← Cochain.map_comp, G.square, Cochain.map_zero]

/-- The canonical product map on one weighted negative-cyclic degree. -/
def termComparison (p n : ℤ) :
    F.obj (GradedMixedCochainModels.term G p n) ⟶
      GradedMixedCochainModels.term (graded U G) p n :=
  ModuleCat.ofHom (TensorProduct.piRightHom R R U
    (fun i : ℕ => (G.weight (p + (i : ℤ))).X (n - 2 * (i : ℤ))))

/-- Its literal pure-tensor coordinate, at any closing index. -/
@[simp]
theorem termComparison_tmul (p n : ℤ) (u : U) (x : Coefficients G p n) (i : ℕ) :
    termComparison U G p n (u ⊗ₜ[R] x) i = u ⊗ₜ[R] x i := rfl

/-- Tensor coefficients preserve the actual mixed differential. Neither
flatness nor an isomorphism of completed coefficients is used. -/
@[reassoc]
theorem differential_naturality (p n : ℤ) :
    F.map (GradedMixedCochainModels.differential G p n) ≫
        termComparison U G p (n + 1) =
      termComparison U G p n ≫
        GradedMixedCochainModels.differential (graded U G) p n := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro u x
  funext i
  cases i <;>
    simp [termComparison, GradedMixedCochainModels.differential, incoming, graded,
      ModuleCat.tensorBifunctorAt, ModuleCat.tensorHomAt, Cochain.map_v,
      TensorProduct.map_tmul, TensorProduct.tmul_add, Nat.cast_add, add_assoc]

variable {G} {p : ℤ} (M : NegativeCyclicModel G p)

/-- The actual comparison from the mapped full complex to any normalized
model of the mapped weights. The target supplies its chain-level product
terms and differential, never a desired cohomology isomorphism. -/
def comparison (N : NegativeCyclicModel (graded U G) p) : FC.obj M.complex ⟶ N.complex :=
  CochainComplex.ofHom
    (fun n => F.map (M.termIso n).hom ≫ termComparison U G p n ≫ (N.termIso n).inv)
    (fun n => by
      apply (cancel_mono (N.termIso (n + 1)).hom).1
      simp only [Category.assoc, N.differential_eq, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id, Functor.mapHomologicalComplex_obj_d]
      rw [← differential_naturality, ← Category.assoc, ← F.map_comp,
        M.differential_eq, F.map_comp, Category.assoc])

/-- Every degree of the comparison retains the actual product normalization. -/
@[reassoc]
theorem comparison_term (N : NegativeCyclicModel (graded U G) p) (n : ℤ) :
    (comparison U M N).f n ≫ (N.termIso n).hom =
      F.map (M.termIso n).hom ≫ termComparison U G p n := by
  simp [comparison, Category.assoc]

variable [Module.Finite R U] [Module.Projective R U]

/-- The existing finite-factor equivalence earns the actual completed
coefficient chart, on the canonical product map. -/
def termIso (G : GradedMixed R) (p n : ℤ) :
    F.obj (GradedMixedCochainModels.term G p n) ≅
      GradedMixedCochainModels.term (graded U G) p n :=
  (TensorProduct.piRightFiniteFactor R
    (fun i : ℕ => (G.weight (p + (i : ℤ))).X (n - 2 * (i : ℤ))) U).toModuleIso

@[simp]
theorem termIso_hom (G : GradedMixed R) (p n : ℤ) :
    (termIso U G p n).hom = termComparison U G p n := rfl

/-- Finite projectivity earns a normalized model whose complex is the
native tensor image of the original complex. -/
def model : NegativeCyclicModel (graded U G) p where
  complex := FC.obj M.complex
  termIso n := F.mapIso (M.termIso n) ≪≫ termIso U G p n
  differential_eq n := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, termIso_hom,
      Functor.mapHomologicalComplex_obj_d]
    rw [← Category.assoc, ← F.map_comp, M.differential_eq, F.map_comp,
      Category.assoc, differential_naturality]

/-- The original chain complex remains the literal mapped complex. -/
@[simp]
theorem model_complex : (model U M).complex = FC.obj M.complex := rfl

/-- Finite projectivity earns the full comparison isomorphism between
actual normalized models, with the original product comparison as its map. -/
def comparisonIso (N : NegativeCyclicModel (graded U G) p) :
    FC.obj M.complex ≅ N.complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => F.mapIso (M.termIso n) ≪≫ termIso U G p n ≪≫ (N.termIso n).symm)
    (fun n m h => by
      have hm : m = n + 1 := by
        change n + 1 = m at h
        exact h.symm
      subst m
      exact (comparison U M N).comm n (n + 1))

/-- Its forward map is the comparison defined before the finite-projective hypothesis. -/
@[simp]
theorem comparisonIso_hom (N : NegativeCyclicModel (graded U G) p) :
    (comparisonIso U M N).hom = comparison U M N := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- The completed tensor comparison is a quasi-isomorphism because its
actual chain map is invertible, rather than by a supplied outcome assumption. -/
instance comparison_quasiIso (N : NegativeCyclicModel (graded U G) p) :
    QuasiIso (comparison U M N) := by
  rw [← comparisonIso_hom U M N]
  infer_instance

/-- Mapping to the earned native tensor model is the identity chain map. -/
@[simp]
theorem comparison_model : comparison U M (model U M) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  simp [comparison, model, Category.assoc, ← termIso_hom]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCoefficients
