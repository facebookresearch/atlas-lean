/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesHomotopy
public import MathlibExt.Algebra.Homology.PartialTotalDegreeCoordinates
public import MathlibExt.Algebra.Homology.PartialTotalCokernel
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Tactic

/-!
# Actual first-column comparison for the cyclic SBI sequences

The actual alternating-to-Connes maps carry the first two alternating columns
into Connes column zero and conversely. The native exact-sequence lift therefore
constructs their prefix maps. The original odd-column homotopy has the same
support, so it lifts to the actual prefix. No output equivalence is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "C" => ModuleCat.{max u v} k
local notation "c" => ComplexShape.down ℕ
local notation "K" => NonUnital.cyclicBicomplex k A
local notation "L" => (CyclicConnes.regularMixed k A).connesBicomplex

/-- The original first-two-column cyclic cokernel sequence. -/
abbrev alternatingSequence := K.partialTotalCokernelShortComplex 1

/-- The original Connes column-zero cokernel sequence. -/
abbrev regularSequence := L.partialTotalCokernelShortComplex 0

/-- Native exactness of the actual alternating sequence. -/
theorem alternatingSequence_shortExact : (alternatingSequence k A).ShortExact :=
  K.partialTotalCokernelShortExact 1

/-- Native exactness of the actual regular sequence. -/
theorem regularSequence_shortExact : (regularSequence k A).ShortExact :=
  L.partialTotalCokernelShortExact 0

private theorem cyclicι_cokernel (p n j : ℕ) (hp : p < 2) (hj : p + n = j) :
    CyclicConnes.cyclicι k A p n j hj ≫
      (cokernel.π (K.partialTotalι 1)).f j = 0 :=
  K.ιTotal_cokernel_partialTotalι_π_eq_zero 1 p n j hp hj

private theorem connesι_cokernel (n j : ℕ) (hj : n = j) :
    CyclicConnes.connesι k A 0 n j (by omega) ≫
      (cokernel.π (L.partialTotalι 0)).f j = 0 := by
  dsimp only [CyclicConnes.connesι, MixedComplex.connesSummandι]
  rw [Category.assoc, L.ιTotal_cokernel_partialTotalι_π_eq_zero 0 0 (n + 0) j
    (by omega) (by omega), comp_zero]

/-- The actual projection of the two retained alternating columns has no
Connes-tail component. -/
theorem projection_prefix_tail_zero :
    K.partialTotalι 1 ≫ CyclicConnes.projection k A ≫
      cokernel.π (L.partialTotalι 0) = 0 := by
  apply K.partialTotal_hom_ext 1
  intro i n j hj
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [K.partialTotalComponent_comp_partialTotalι_assoc]
  fin_cases i
  · rw [CyclicConnes.cyclicι_projection_assoc, CyclicConnes.projectionCell_even]
    exact connesι_cokernel k A n j (by omega)
  · rw [CyclicConnes.cyclicι_projection_assoc, CyclicConnes.projectionCell_odd]
    simp only [Category.assoc]
    rw [connesι_cokernel k A (n + 1) j (by omega), comp_zero]
  all_goals simp only [HomologicalComplex.zero_f, comp_zero]

/-- The actual reverse map of Connes column zero has no alternating-tail component. -/
theorem inclusion_prefix_tail_zero :
    L.partialTotalι 0 ≫ CyclicConnes.inclusion k A ≫
      cokernel.π (K.partialTotalι 1) = 0 := by
  apply L.partialTotal_hom_ext 0
  intro i n j hj
  fin_cases i
  apply (cancel_epi ((CyclicConnes.regularMixed k A).connesDoubleData.objIso 0 n
    (by omega)).inv).1
  simp only [HomologicalComplex.comp_f, Category.assoc,
    L.partialTotalComponent_comp_partialTotalι]
  change CyclicConnes.connesι k A 0 n j (by omega) ≫
    CyclicConnes.inclusionF k A j ≫ (cokernel.π (K.partialTotalι 1)).f j = 0
  rw [CyclicConnes.connesι_inclusion_assoc]
  simp only [CyclicConnes.inclusionOriginal, zero_mul, add_zero]
  exact cyclicι_cokernel k A 0 n j (by omega) (by omega)

/-- The actual prefix projection is the native exact-sequence lift of the
already constructed full projection. -/
def prefixProjection : K.partialTotal 1 ⟶ L.partialTotal 0 :=
  (regularSequence_shortExact k A).exact.lift
    (K.partialTotalι 1 ≫ CyclicConnes.projection k A) (projection_prefix_tail_zero k A)

/-- The actual reverse prefix map is the corresponding native lift of the
already constructed full reverse map. -/
def prefixInclusion : L.partialTotal 0 ⟶ K.partialTotal 1 :=
  (alternatingSequence_shortExact k A).exact.lift
    (L.partialTotalι 0 ≫ CyclicConnes.inclusion k A) (inclusion_prefix_tail_zero k A)

@[reassoc (attr := simp)]
theorem prefixProjection_ι :
    prefixProjection k A ≫ L.partialTotalι 0 =
      K.partialTotalι 1 ≫ CyclicConnes.projection k A :=
  ShortComplex.Exact.lift_f _ _ _

@[reassoc (attr := simp)]
theorem prefixInclusion_ι :
    prefixInclusion k A ≫ K.partialTotalι 1 =
      L.partialTotalι 0 ≫ CyclicConnes.inclusion k A :=
  ShortComplex.Exact.lift_f _ _ _

/-- The cube correction is zero on the actual Connes column-zero prefix. -/
theorem regular_prefix_composite :
    L.partialTotalι 0 ≫ CyclicConnes.inclusion k A ≫ CyclicConnes.projection k A =
      L.partialTotalι 0 := by
  apply L.partialTotal_hom_ext 0
  intro i n j hj
  fin_cases i
  apply (cancel_epi ((CyclicConnes.regularMixed k A).connesDoubleData.objIso 0 n
    (by omega)).inv).1
  simp only [HomologicalComplex.comp_f, Category.assoc,
    L.partialTotalComponent_comp_partialTotalι]
  change CyclicConnes.connesι k A 0 n j (by omega) ≫
      CyclicConnes.inclusionF k A j ≫ CyclicConnes.projectionF k A j =
    CyclicConnes.connesι k A 0 n j (by omega)
  rw [CyclicConnes.connesι_composite]
  simp only [CyclicConnes.squareCorrectionOriginal, add_zero]

/-- The actual prefix inclusion followed by projection is identity. -/
theorem prefixInclusion_projection :
    prefixInclusion k A ≫ prefixProjection k A = 𝟙 (L.partialTotal 0) := by
  apply (cancel_mono (L.partialTotalι 0)).1
  rw [Category.assoc, prefixProjection_ι, ← Category.assoc, prefixInclusion_ι,
    regular_prefix_composite, Category.id_comp]

/-- The original odd-column homotopy of the full cyclic comparison stays
inside the actual first-two-column prefix. -/
theorem alternating_prefix_homotopy_tail_zero (i j : ℕ) (h : c.Rel j i) :
    (K.partialTotalι 1).f i ≫ CyclicConnes.alternatingHomotopyFamily k A i j h ≫
      (cokernel.π (K.partialTotalι 1)).f j = 0 := by
  have hj : j = i + 1 := h.symm
  subst j
  apply K.partialTotal_degree_hom_ext 1 i
  intro p q hpq
  rw [K.partialTotalComponent_comp_partialTotalι_assoc]
  simp only [CyclicConnes.alternatingHomotopyFamily,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  fin_cases p
  · rw [CyclicConnes.cyclicι_alternatingHomotopy_assoc]
    simp only [dif_neg (by decide : ¬ (0 : ℕ) % 2 = 1), zero_comp]
  · rw [CyclicConnes.cyclicι_alternatingHomotopy_assoc]
    simp only [dif_pos (by decide : (1 : ℕ) % 2 = 1), Category.assoc]
    rw [cyclicι_cokernel k A 1 (q + 1) (i + 1) (by omega) (by omega), comp_zero]

/-- The actual prefix homotopy component is its native degreewise
exact-sequence lift, retaining the original full homotopy. -/
def prefixHomotopyFamily (i j : ℕ) (h : c.Rel j i) :
    (K.partialTotal 1).X i ⟶ (K.partialTotal 1).X j :=
  ((alternatingSequence_shortExact k A).map_of_exact (HomologicalComplex.eval C c j)).exact.lift
    ((K.partialTotalι 1).f i ≫ CyclicConnes.alternatingHomotopyFamily k A i j h)
    (alternating_prefix_homotopy_tail_zero k A i j h)

@[reassoc (attr := simp)]
theorem prefixHomotopyFamily_ι (i j : ℕ) (h : c.Rel j i) :
    prefixHomotopyFamily k A i j h ≫ (K.partialTotalι 1).f j =
      (K.partialTotalι 1).f i ≫ CyclicConnes.alternatingHomotopyFamily k A i j h :=
  ShortComplex.Exact.lift_f _ _ _

/-- The lifted native operator boundary is the actual prefix composite
minus identity, so no prefix outcome equivalence is an assumption. -/
theorem prefix_nullMap :
    Homotopy.nullHomotopicMap' (prefixHomotopyFamily k A) =
      prefixProjection k A ≫ prefixInclusion k A - 𝟙 (K.partialTotal 1) := by
  apply (cancel_mono (K.partialTotalι 1)).1
  rw [Homotopy.nullHomotopicMap'_comp]
  simp only [prefixHomotopyFamily_ι]
  rw [← Homotopy.comp_nullHomotopicMap', CyclicConnes.alternating_nullMap,
    Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
    Category.id_comp, Category.assoc, prefixInclusion_ι,
    ← Category.assoc, prefixProjection_ι, Category.assoc]

/-- The native prefix lifts and original supported homotopy earn the actual
first-two-column to Connes-column-zero homotopy equivalence. -/
def prefixHomotopyEquiv : HomotopyEquiv (K.partialTotal 1) (L.partialTotal 0) where
  hom := prefixProjection k A
  inv := prefixInclusion k A
  homotopyHomInvId := by
    have h := Homotopy.nullHomotopy' (prefixHomotopyFamily k A)
    rw [prefix_nullMap] at h
    have he : prefixProjection k A ≫ prefixInclusion k A =
        (prefixProjection k A ≫ prefixInclusion k A - 𝟙 _) + 𝟙 _ := by abel
    exact (Homotopy.ofEq he).trans
      ((h.add (Homotopy.refl (𝟙 _))).trans (Homotopy.ofEq (zero_add _)))
  homotopyInvHomId := Homotopy.ofEq (prefixInclusion_projection k A)

end ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison
