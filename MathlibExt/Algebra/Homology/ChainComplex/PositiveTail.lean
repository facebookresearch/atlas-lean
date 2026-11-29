/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Embedding.PositiveNatHomology

/-!
# Positive-tail coordinates for the native restriction

The positive tail is the restriction along `kernelTailEmbedding`, with term `K.X (n+1)`.
Its maps and all-degree homology comparison reuse the native restriction APIs. The coordinate
names below identify the actual chosen cycle and homology maps, including degree zero when
the omitted outgoing differential vanishes. The short-complex and cokernel data refer to this
same restriction; they do not define another complex model.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ChainComplex

variable {C : Type u} [Category.{v} C]

section
variable [HasZeroMorphisms C]

/-- The positive tail is the native restriction by `n ↦ n+1`. -/
abbrev positiveTail (K : ChainComplex C ℕ) : ChainComplex C ℕ :=
  K.restriction kernelTailEmbedding

@[simp]
theorem positiveTail_X (K : ChainComplex C ℕ) (n : ℕ) :
    (positiveTail K).X n = K.X (n + 1) := rfl

@[simp]
theorem positiveTail_d_succ (K : ChainComplex C ℕ) (n : ℕ) :
    (positiveTail K).d (n + 1) n = K.d (n + 2) (n + 1) := rfl

/-- Positive-tail maps are the native restriction maps. -/
abbrev positiveTailMap {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    positiveTail K ⟶ positiveTail L :=
  HomologicalComplex.restrictionMap f kernelTailEmbedding

@[simp]
theorem positiveTailMap_f {K L : ChainComplex C ℕ} (f : K ⟶ L) (n : ℕ) :
    (positiveTailMap f).f n = f.f (n + 1) := rfl

@[simp]
theorem positiveTailMap_id (K : ChainComplex C ℕ) :
    positiveTailMap (𝟙 K) = 𝟙 (positiveTail K) := rfl

theorem positiveTailMap_comp {K L M : ChainComplex C ℕ} (f : K ⟶ L) (g : L ⟶ M) :
    positiveTailMap (f ≫ g) = positiveTailMap f ≫ positiveTailMap g := rfl

/-- The positive rows are the native restriction short-complex comparison. -/
def positiveTailRowIso (K : ChainComplex C ℕ) (n : ℕ) :
    (positiveTail K).sc' (n + 2) (n + 1) n ≅ K.sc' (n + 3) (n + 2) (n + 1) :=
  HomologicalComplex.restriction.sc'Iso K kernelTailEmbedding
    (n + 2) (n + 1) n rfl rfl rfl (by simp) (by simp)

end

section
variable [Abelian C]

/-- Native cokernel homology data for the tail's zero outgoing differential. -/
def positiveTailZeroData (K : ChainComplex C ℕ) :
    ((positiveTail K).sc' 1 0 0).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofHasCokernel _ (by
    exact (positiveTail K).shape 0 0 (by decide))

/-- Native cokernel data in original degree one when its outgoing differential vanishes. -/
def originalOneData (K : ChainComplex C ℕ) (hK : K.d 1 0 = 0) :
    (K.sc' 2 1 0).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofHasCokernel _ hK

/-- The two chosen cokernels are compared through the same incoming differential. -/
def positiveTailZeroCokernelIso (K : ChainComplex C ℕ) (hK : K.d 1 0 = 0) :
    (positiveTailZeroData K).H ≅ (originalOneData K hK).H :=
  cokernel.mapIso ((positiveTail K).sc' 1 0 0).f (K.d 2 1)
    (eqToIso (by rfl)) (eqToIso (by rfl)) (by simp)

/-- Coordinate form of the chosen native cycle comparison, for all natural degrees. -/
def positiveTailExplicitCyclesIso (K : ChainComplex C ℕ) (hK : K.d 1 0 = 0) :
    ∀ n : ℕ, ((positiveTail K).sc' (n + 1) n (n - 1)).cycles ≅
      (K.sc' (n + 2) (n + 1) n).cycles := fun n =>
  ((positiveTail K).cyclesIsoSc' (n + 1) n (n - 1)
    (by simp) (by cases n <;> simp)).symm ≪≫
      positiveRestrictionCyclesIso K hK n ≪≫
        K.cyclesIsoSc' (n + 2) (n + 1) n (by simp [Nat.add_assoc]) (by simp)

/-- Coordinate form of the existing native all-degree homology comparison. -/
def positiveTailExplicitHomologyIso (K : ChainComplex C ℕ) (hK : K.d 1 0 = 0) :
    ∀ n : ℕ, ((positiveTail K).sc' (n + 1) n (n - 1)).homology ≅
      (K.sc' (n + 2) (n + 1) n).homology := fun n =>
  ((positiveTail K).homologyIsoSc' (n + 1) n (n - 1)
    (by simp) (by cases n <;> simp)).symm ≪≫
      positiveRestrictionHomologyIso K hK n ≪≫
        K.homologyIsoSc' (n + 2) (n + 1) n (by simp [Nat.add_assoc]) (by simp)

/-- The chosen native cycle isomorphism for the positive restriction. -/
abbrev positiveTailCyclesIso (K : ChainComplex C ℕ) (hK : K.d 1 0 = 0) (n : ℕ) :
    (positiveTail K).cycles n ≅ K.cycles (n + 1) :=
  positiveRestrictionCyclesIso K hK n

/-- The existing native all-degree homology isomorphism for the positive restriction. -/
abbrev positiveTailHomologyIso (K : ChainComplex C ℕ) (hK : K.d 1 0 = 0) (n : ℕ) :
    (positiveTail K).homology n ≅ K.homology (n + 1) :=
  positiveRestrictionHomologyIso K hK n

/-- Let `e_Z := positiveTailCyclesIso K hK n`. This chosen comparison preserves inclusions. -/
theorem positiveTailCyclesIso_i (K : ChainComplex C ℕ) (hK : K.d 1 0 = 0) (n : ℕ) :
    (positiveTailCyclesIso K hK n).hom ≫ K.iCycles (n + 1) = (positiveTail K).iCycles n :=
  positiveRestrictionCyclesIso_i K hK n

/-- The chosen cycle and homology comparisons preserve the homology quotient. -/
theorem positiveTailHomologyIso_π (K : ChainComplex C ℕ) (hK : K.d 1 0 = 0) (n : ℕ) :
    (positiveTailCyclesIso K hK n).hom ≫ K.homologyπ (n + 1) =
      (positiveTail K).homologyπ n ≫ (positiveTailHomologyIso K hK n).hom :=
  positiveRestrictionHomologyIso_π K hK n

/-- The chosen cycle comparisons are natural in the chain map. -/
theorem positiveTailCyclesIso_naturality {K L : ChainComplex C ℕ} (f : K ⟶ L)
    (hK : K.d 1 0 = 0) (hL : L.d 1 0 = 0) (n : ℕ) :
    HomologicalComplex.cyclesMap (positiveTailMap f) n ≫ (positiveTailCyclesIso L hL n).hom =
      (positiveTailCyclesIso K hK n).hom ≫ HomologicalComplex.cyclesMap f (n + 1) :=
  positiveRestrictionCyclesIso_naturality f hK hL n

/-- The chosen all-degree homology comparisons are natural in the chain map. -/
theorem positiveTailHomologyIso_naturality {K L : ChainComplex C ℕ} (f : K ⟶ L)
    (hK : K.d 1 0 = 0) (hL : L.d 1 0 = 0) (n : ℕ) :
    HomologicalComplex.homologyMap (positiveTailMap f) n ≫ (positiveTailHomologyIso L hL n).hom =
      (positiveTailHomologyIso K hK n).hom ≫ HomologicalComplex.homologyMap f (n + 1) :=
  positiveRestrictionHomologyIso_naturality f hK hL n

end
end ChainComplex
