/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Continuous.FractionRationalizationNaturality
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.FractionRationalizationDimensionShift

/-!
# Naturality of rationalization connecting maps

The connecting map of continuous cohomology is natural in morphisms of
continuous short exact sequences. For rationalization, this gives the
coefficient naturality squares for both sequences and their positive-degree
dimension-shift isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uI uR uK v w

private theorem complex_delta_naturality
    {C : Type uC} [Category.{vC} C] [Abelian C]
    {I : Type uI} {c : ComplexShape I}
    {S T : ShortComplex (HomologicalComplex C c)}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T)
    (i j : I) (hij : c.Rel i j) :
    homologyMap φ.τ₃ i ≫ hT.δ i j hij = hS.δ i j hij ≫ homologyMap φ.τ₁ j := by
  let f : HomologySequence.snakeInput hS i j hij ⟶
      HomologySequence.snakeInput hT i j hij :=
    { f₀ := (homologyFunctor C c i).mapShortComplex.map φ
      f₁ := (opcyclesFunctor C c i).mapShortComplex.map φ
      f₂ := (cyclesFunctor C c j).mapShortComplex.map φ
      f₃ := (homologyFunctor C c j).mapShortComplex.map φ
      comm₀₁ := by
        apply ShortComplex.Hom.ext
        · exact (natTransHomologyι C c i).naturality φ.τ₁
        · exact (natTransHomologyι C c i).naturality φ.τ₂
        · exact (natTransHomologyι C c i).naturality φ.τ₃
      comm₁₂ := by
        apply ShortComplex.Hom.ext
        · exact (natTransOpCyclesToCycles C c i j).naturality φ.τ₁
        · exact (natTransOpCyclesToCycles C c i j).naturality φ.τ₂
        · exact (natTransOpCyclesToCycles C c i j).naturality φ.τ₃
      comm₂₃ := by
        apply ShortComplex.Hom.ext
        · exact (natTransHomologyπ C c j).naturality φ.τ₁
        · exact (natTransHomologyπ C c j).naturality φ.τ₂
        · exact (natTransHomologyπ C c j).naturality φ.τ₃ }
  have h := (ShortComplex.SnakeInput.naturality_δ f).symm
  change homologyMap φ.τ₃ i ≫ hT.δ i j hij =
    hS.δ i j hij ≫ homologyMap φ.τ₁ j at h
  exact h

namespace ContinuousCohomology

variable {R : Type uR} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]
  {S T : ShortComplex (TopRep.{w} R G)}

/-- Continuous-cohomology connecting maps are natural in morphisms of exact sequences. -/
@[reassoc]
theorem δ_naturality (hS : TopRep.ContShortExact S) (hT : TopRep.ContShortExact T)
    (φ : S ⟶ T) (i j : ℕ) (hij : i + 1 = j) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).map (map (.id G) φ.τ₃ i) ≫ δ hT i j hij =
      δ hS i j hij ≫
        (forget₂ (TopModuleCat R) (ModuleCat R)).map (map (.id G) φ.τ₁ j) := by
  let F := cochainsModuleCatFunctor R G
  let φF := F.mapShortComplex.map φ
  have h := complex_delta_naturality
    (map_cochainsModuleCatFunctor_shortExact hS)
    (map_cochainsModuleCatFunctor_shortExact hT) φF i j hij
  change homologyMap (F.map φ.τ₃) i ≫
      (map_cochainsModuleCatFunctor_shortExact hT).δ i j hij =
    (map_cochainsModuleCatFunctor_shortExact hS).δ i j hij ≫
      homologyMap (F.map φ.τ₁) j at h
  dsimp only [δ]
  calc
    _ = (toModuleCatHomologyIso S.X₃ i).hom ≫
        (homologyMap (F.map φ.τ₃) i ≫
          (map_cochainsModuleCatFunctor_shortExact hT).δ i j hij) ≫
        (toModuleCatHomologyIso T.X₁ j).inv := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (map_cochainsModuleCatFunctor_shortExact hT).δ i j hij ≫
          (toModuleCatHomologyIso T.X₁ j).inv)
        (toModuleCatHomologyIso_hom_naturality φ.τ₃ i)
    _ = (toModuleCatHomologyIso S.X₃ i).hom ≫
        ((map_cochainsModuleCatFunctor_shortExact hS).δ i j hij ≫
          homologyMap (F.map φ.τ₁) j) ≫
        (toModuleCatHomologyIso T.X₁ j).inv :=
      congrArg (fun f => (toModuleCatHomologyIso S.X₃ i).hom ≫ f ≫
        (toModuleCatHomologyIso T.X₁ j).inv) h
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => (toModuleCatHomologyIso S.X₃ i).hom ≫
          (map_cochainsModuleCatFunctor_shortExact hS).δ i j hij ≫ f)
        (toModuleCatHomologyIso_inv_naturality φ.τ₁ j)

end ContinuousCohomology

namespace TopRep.FractionRationalization

variable {R : Type uR} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {K : Type uK} [CommRing K] [Algebra R K] [IsFractionRing R K]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]
  {M N : TopRep.{max uK w} R G} [DiscreteTopology M] [DiscreteTopology N]
  (hM : ∀ m : M, IsOpen {g : G | M.ρ g m = m})
  (hN : ∀ n : N, IsOpen {g : G | N.ρ g n = n})

/-- Torsion-sequence connecting maps commute with coefficient maps. -/
@[reassoc]
theorem torsionSequence_δ_naturality (φ : M ⟶ N) (i j : ℕ) (hij : i + 1 = j) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).map
        (ContinuousCohomology.map (.id G) (quotientMap (K := K) φ) i) ≫
        ContinuousCohomology.δ (torsionSequence_contShortExact (K := K) N hN) i j hij =
      ContinuousCohomology.δ (torsionSequence_contShortExact (K := K) M hM) i j hij ≫
        (forget₂ (TopModuleCat R) (ModuleCat R)).map
          (ContinuousCohomology.map (.id G) (torsionMap (K := K) φ) j) := by
  exact ContinuousCohomology.δ_naturality
    (torsionSequence_contShortExact (K := K) M hM)
    (torsionSequence_contShortExact (K := K) N hN)
    (torsionSequenceMap (K := K) φ) i j hij

/-- Rationalization connecting maps commute with coefficient maps in every degree. -/
@[reassoc]
theorem rationalSequence_δ_naturality (φ : M ⟶ N) (i j : ℕ) (hij : i + 1 = j) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).map
        (ContinuousCohomology.map (.id G) (cokernelMap (K := K) φ) i) ≫
        ContinuousCohomology.δ (rationalSequence_contShortExact (K := K) N hN) i j hij =
      ContinuousCohomology.δ (rationalSequence_contShortExact (K := K) M hM) i j hij ≫
        (forget₂ (TopModuleCat R) (ModuleCat R)).map
          (ContinuousCohomology.map (.id G) (quotientMap (K := K) φ) j) := by
  exact ContinuousCohomology.δ_naturality
    (rationalSequence_contShortExact (K := K) M hM)
    (rationalSequence_contShortExact (K := K) N hN)
    (rationalSequenceMap (K := K) φ) i j hij

end TopRep.FractionRationalization

namespace TopRep.FractionRationalization

variable {R : Type uR} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {K : Type uK} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ZeroDimensionalSpace G]
  {M N : TopRep.{max uK w} R G} [DiscreteTopology M] [DiscreteTopology N]
  (hM : ∀ m : M, IsOpen {g : G | M.ρ g m = m})
  (hN : ∀ n : N, IsOpen {g : G | N.ρ g n = n})

/-- Rationalization dimension-shift isomorphisms are natural in coefficient maps. -/
@[reassoc]
theorem cokernelToQuotientDimensionShiftIso_naturality
    (φ : M ⟶ N) (n : ℕ) (hn : 0 < n) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).map
        (ContinuousCohomology.map (.id G) (cokernelMap (K := K) φ) n) ≫
        (cokernelToQuotientDimensionShiftIso (K := K) N hN n hn).hom =
      (cokernelToQuotientDimensionShiftIso (K := K) M hM n hn).hom ≫
        (forget₂ (TopModuleCat R) (ModuleCat R)).map
          (ContinuousCohomology.map (.id G) (quotientMap (K := K) φ) (n + 1)) := by
  rw [cokernelToQuotientDimensionShiftIso_hom, cokernelToQuotientDimensionShiftIso_hom]
  exact rationalSequence_δ_naturality (K := K) hM hN φ n (n + 1) rfl

end TopRep.FractionRationalization
