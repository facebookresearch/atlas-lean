/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnLimit
public import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# The first-weight quotient of the actual negative-column tower

Width one is the original weight-p cochain complex. The term isomorphism
uses native product comparison and the product over Fin 1. Its cochain
compatibility is earned from the actual quotient projection and the
existing first-weight cochain map. Thus the first stage retains the same
original projection and coefficient naturality as the weighted model.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedClosedFormSpaces
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FirstWeight

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

/-- The sole finite column is the original weight-p term in the same cochain degree. -/
def termIso : FiniteColumns.term G p n 1 ≅ (G.weight p).X n :=
  (ModuleCat.piIsoPi (fun i : Fin 1 =>
    (G.weight (p + (i.val : ℤ))).X (n - 2 * (i.val : ℤ)))).symm ≪≫
      productUniqueIso (fun i : Fin 1 =>
        (G.weight (p + (i.val : ℤ))).X (n - 2 * (i.val : ℤ))) ≪≫
      eqToIso (by simp)

/-- The native one-column comparison is the original coefficient evaluation and degree transport. -/
theorem termIso_hom : (termIso G p n).hom =
    ModuleCat.ofHom (LinearMap.proj (0 : Fin 1)) ≫
      eqToHom (by simp : (G.weight (p + (0 : ℤ))).X (n - 2 * (0 : ℤ)) = (G.weight p).X n) := by
  dsimp only [termIso, Iso.trans_hom, Iso.symm_hom]
  rw [productUniqueIso_hom, ← Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι]

variable {G p} (M : NegativeCyclicModel G p)

/-- The actual width-one projection followed by term comparison is the original first-weight map. -/
@[reassoc]
theorem projection_termIso (n : ℤ) :
    (projection M 1).f n ≫ (termIso G p n).hom =
      (weightProjection M).f n := by
  rw [termIso_hom]
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- Width one is genuinely isomorphic as a cochain complex to the original mixed weight. -/
def complexIso : complex M 1 ≅ G.weight p :=
  HomologicalComplex.isoOfComponents (fun n => termIso G p n) (by
    intro n m hnm
    change n + 1 = m at hnm
    subst m
    apply (cancel_epi ((projection M 1).f n)).1
    calc
      _ = (weightProjection M).f n ≫ (G.weight p).d n (n + 1) := by
        rw [← Category.assoc, projection_termIso]
      _ = M.complex.d n (n + 1) ≫ (weightProjection M).f (n + 1) :=
        (weightProjection M).comm n (n + 1)
      _ = M.complex.d n (n + 1) ≫
          ((projection M 1).f (n + 1) ≫ (termIso G p (n + 1)).hom) := by
        rw [projection_termIso]
      _ = ((projection M 1).f n ≫ (complex M 1).d n (n + 1)) ≫
          (termIso G p (n + 1)).hom := by
        rw [← Category.assoc, ← (projection M 1).comm n (n + 1)]
      _ = _ := Category.assoc _ _ _)

/-- The actual tower's first-stage comparison recovers the original first-weight cochain projection. -/
@[reassoc]
theorem projection_complexIso : projection M 1 ≫ (complexIso M).hom = weightProjection M := by
  apply HomologicalComplex.hom_ext
  intro n
  exact projection_termIso M n

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
    (f : MixedMap G H) (g : M.complex ⟶ N.complex)
    (hg : IsNegativeCyclicMap f p M N g)

/-- The same first-weight comparison is natural for the original normalized coefficient maps. -/
@[reassoc]
theorem complexIso_naturality :
    ColumnMaps.map f M N g hg 1 ≫ (complexIso N).hom = (complexIso M).hom ≫ f.map p := by
  apply (cancel_epi (projection M 1)).1
  calc
    _ = (g ≫ projection N 1) ≫ (complexIso N).hom := by
      rw [← Category.assoc, ColumnMaps.projection_map]
    _ = g ≫ weightProjection N := by rw [Category.assoc, projection_complexIso]
    _ = weightProjection M ≫ f.map p :=
      MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams.weightProjection_natural f p M N g hg
    _ = (projection M 1 ≫ (complexIso M).hom) ≫ f.map p := by rw [projection_complexIso]
    _ = _ := Category.assoc _ _ _

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FirstWeight
