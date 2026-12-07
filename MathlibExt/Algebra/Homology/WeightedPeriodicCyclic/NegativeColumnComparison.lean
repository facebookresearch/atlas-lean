/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Periodicity
public import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Actual negative-column models inside periodic localization

The localized stage with lower bound -k is the actual weight-(p-k)
negative model shifted by 2k. Natural-number column i corresponds to
Laurent exponent i-k, with the same factor G(p-k+i)^(n+2k-2i).
The native product reindexing and the original differential formulas
earn the cochain comparison. The shift is even and has sign +1.

Each source negative model is already the proved limit of its finite
columns. Thus the periodic cocone consists of actual shifted negative
column limits, with no Milnor or derived-outcome comparison assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.NegativeColumnComparison

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

/-- Column i in the negative product is the actual Laurent exponent i-k. -/
def exponentEquiv (k : ℕ) : ℕ ≃ {j : ℤ // -(k : ℤ) ≤ j} where
  toFun i := ⟨(i : ℤ) - (k : ℤ), by omega⟩
  invFun j := (j.val + (k : ℤ)).toNat
  left_inv i := by simp
  right_inv j := by
    apply Subtype.ext
    change (((j.val + (k : ℤ)).toNat : ℤ) - (k : ℤ)) = j.val
    rw [Int.toNat_of_nonneg (by have := j.property; omega)]
    omega

/-- Native product reindexing identifies the actual shifted negative terms with a fixed Laurent bound. -/
def factorIso (k i : ℕ) : factors G p n (exponentEquiv k i).val ≅
    (G.weight ((p - (k : ℤ)) + (i : ℤ))).X (n + 2 * (k : ℤ) - 2 * (i : ℤ)) :=
  eqToIso (by dsimp [factors, exponentEquiv]; congr 2 <;> omega)

/-- Native product reindexing identifies all actual shifted negative terms with the Laurent stage. -/
def termIso (k : ℕ) :
    GradedMixedCochainModels.term G (p - (k : ℤ)) (n + 2 * (k : ℤ)) ≅
      LaurentProduct.stage (factors G p n) k :=
  (ModuleCat.piIsoPi (fun i : ℕ =>
    (G.weight ((p - (k : ℤ)) + (i : ℤ))).X (n + 2 * (k : ℤ) - 2 * (i : ℤ)))).symm ≪≫
    Pi.whiskerEquiv (exponentEquiv k) (factorIso G p n k) ≪≫
    ModuleCat.piIsoPi (fun j : {j : ℤ // -(k : ℤ) ≤ j} => factors G p n j.val)

/-- The actual product reindexing has its original coefficient value at exponent i-k. -/
@[reassoc]
theorem termIso_projection (k i : ℕ) :
    (termIso G p n k).hom ≫ ModuleCat.ofHom (LinearMap.proj (exponentEquiv k i)) =
      ModuleCat.ofHom (LinearMap.proj i) ≫
        (factorIso G p n k i).inv := by
  dsimp only [termIso, Iso.trans_hom, Iso.symm_hom, Pi.whiskerEquiv]
  simp only [Category.assoc, ModuleCat.piIsoPi_hom_ker_subtype, Pi.map'_comp_π,
    Equiv.symm_apply_apply]
  rw [← Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι]
  simp only [Category.assoc, Category.comp_id, Equiv.apply_symm_apply, eqToHom_refl]

/-- The actual coefficient value of the negative-to-Laurent stage reindexing. -/
@[simp]
theorem termIso_apply (k i : ℕ)
    (x : GradedMixedCochainModels.term G (p - (k : ℤ)) (n + 2 * (k : ℤ))) :
    (termIso G p n k).hom x (exponentEquiv k i) =
      (factorIso G p n k i).inv (x i) :=
  ConcreteCategory.congr_hom (termIso_projection G p n k i) x

variable {G} (M : ∀ q : ℤ, NegativeCyclicModel G q)

/-- The actual shifted negative model has its original degreewise Laurent stage comparison. -/
def shiftedTermIso (p n : ℤ) (k : ℕ) :
    ((shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 * (k : ℤ))).obj
      (M (p - (k : ℤ))).complex).X n ≅ LaurentProduct.stage (factors G p n) k :=
  (M (p - (k : ℤ))).complex.shiftFunctorObjXIso (2 * (k : ℤ)) n (n + 2 * (k : ℤ)) rfl ≪≫
    (M (p - (k : ℤ))).termIso (n + 2 * (k : ℤ)) ≪≫ termIso G p n k

/-- The actual localized cochain stage is the native even shift of its original negative ground model. -/
def stageIso (p : ℤ) (k : ℕ) :
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 * (k : ℤ))).obj
      (M (p - (k : ℤ))).complex ≅ LocalizedStages.stage M p k :=
  HomologicalComplex.isoOfComponents (fun n => shiftedTermIso M p n k) (by
    intro n m hnm
    change n + 1 = m at hnm
    subst m
    apply ModuleCat.hom_ext
    intro x
    funext j
    obtain ⟨i, rfl⟩ := (exponentEquiv k).surjective j
    have h := ConcreteCategory.congr_hom
      ((M (p - (k : ℤ))).differential_eq (n + 2 * (k : ℤ))) x
    have hi := congrArg (fun y => y i) h
    have hnext : n + 2 * (k : ℤ) + 1 = n + 1 + 2 * (k : ℤ) := by omega
    have hw : p + ((i : ℤ) - (k : ℤ)) = p - (k : ℤ) + (i : ℤ) := by omega
    have hd : n - 2 * ((i : ℤ) - (k : ℤ)) = n + 2 * (k : ℤ) - 2 * (i : ℤ) := by omega
    have hd' : n + 1 - 2 * ((i : ℤ) - (k : ℤ)) = n + 1 + 2 * (k : ℤ) - 2 * (i : ℤ) := by omega
    cases i with
    | zero =>
      simp [shiftedTermIso, CochainComplex.shiftFunctor_obj_d', Int.negOnePow_two_mul,
        LocalizedStages.stage, CochainComplex.of_d, LocalizedStages.differential,
        termIso_apply, factorIso, LaurentProduct.embed, exponentEquiv, ambient, mixedEntry,
        GradedMixedCochainModels.differential, incoming, hnext, hw, hd, hd'] at hi ⊢
      exact hi.symm
    | succ i =>
      have hj : ((i + 1 : ℕ) : ℤ) - (k : ℤ) - 1 = (i : ℤ) - (k : ℤ) := by omega
      have hjbound : -(k : ℤ) ≤ (i : ℤ) - (k : ℤ) := by omega
      simp [shiftedTermIso, CochainComplex.shiftFunctor_obj_d', Int.negOnePow_two_mul,
        LocalizedStages.stage, CochainComplex.of_d, LocalizedStages.differential,
        termIso_apply, factorIso, LaurentProduct.embed, exponentEquiv, ambient, mixedEntry,
        GradedMixedCochainModels.differential, incoming, hnext, hw, hd, hd', hj, hjbound] at hi ⊢
      exact hi.symm)

/-- The periodic complex has its actual map from every localized shifted negative model. -/
def inclusion (p : ℤ) (k : ℕ) :
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 * (k : ℤ))).obj
      (M (p - (k : ℤ))).complex ⟶ LaurentDifferential.complex M p :=
  (stageIso M p k).hom ≫ LocalizedStages.embedding M p k

/-- The original negative model already carries the proved finite-column limit comparison at each ground weight. -/
def negativeColumnLimitIso (p : ℤ) (k : ℕ) :
    (M (p - (k : ℤ))).complex ≅ limit (ColumnTower.tower (M (p - (k : ℤ)))) :=
  ColumnLimit.productLimitIso (M (p - (k : ℤ)))

/-- The periodic inclusion is an actual inclusion of the shifted finite-column limit of the negative model. -/
def columnLimitInclusion (p : ℤ) (k : ℕ) :
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 * (k : ℤ))).obj
      (limit (ColumnTower.tower (M (p - (k : ℤ))))) ⟶ LaurentDifferential.complex M p :=
  (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 * (k : ℤ))).map
      (negativeColumnLimitIso M p k).inv ≫ inclusion M p k

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.NegativeColumnComparison
