/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntColumnQuasiIsoReduction
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.Homotopy
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomologyComparison
public import Lean.Elab.Tactic.Omega

/-!
# Actual split contractions of Cartan–Eilenberg rows

The stored boundary and homology resolutions make the corresponding
objects in every nonnegative-resolution row projective. The two actual
short exact sequences, boundaries–cycles–homology and
cycles–terms–outgoing-boundaries, therefore split by the native projective
splitting construction. Their sections and retractions give a contraction
of the same row onto its homology with zero differential.

All original chain degrees remain integers. No lower bound on the original
complex is used; the nonnegative index is only the existing resolution
coordinate. Additive coefficients preserve the displayed contraction
equations, including the side conditions needed for a locally finite
perturbation by the vertical differential.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uD vD

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex C ℤ)

/-- Splittings of the two native cycle sequences on the actual row. -/
structure SplitCycleSequences where
  cycleTerm : ∀ p : ℤ, (cyclesTermBoundariesSequence K p).Splitting
  boundaryHomology : ∀ p : ℤ, (ShortComplex.kernelSequence (K.homologyπ p)).Splitting

namespace SplitCycleSequences

variable {K}

/-- The splittings are earned from actual projective boundary/homology
objects; no contracting homotopy is an input. -/
def ofProjective [∀ p : ℤ, Projective (K.boundaries p)]
    [∀ p : ℤ, Projective (K.homology p)] : SplitCycleSequences K where
  cycleTerm p := (cyclesTermBoundariesSequence_shortExact K p).splittingOfProjective
  boundaryHomology p :=
    (ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (K.homologyπ p))
      inferInstance inferInstance).splittingOfProjective

variable (s : SplitCycleSequences K)

/-- The actual outgoing differential factored through the next boundary object. -/
abbrev outgoingBoundary (p : ℤ) : K.X p ⟶ K.boundaries (p - 1) :=
  (cyclesTermBoundariesSequence K p).g

/-- The factorization retains the original differential and its original cycle inclusion. -/
@[reassoc]
theorem outgoingBoundary_factor (p : ℤ) :
    outgoingBoundary (K := K) p ≫ kernel.ι (K.homologyπ (p - 1)) ≫
        K.iCycles (p - 1) = K.d p (p - 1) := by
  dsimp only [outgoingBoundary, cyclesTermBoundariesSequence]
  rw [kernel.lift_ι_assoc, K.toCycles_i]

/-- The actual projection to row homology. -/
def projection (p : ℤ) : K.X p ⟶ K.homology p :=
  (s.cycleTerm p).r ≫ K.homologyπ p

/-- The actual inclusion of row homology, through the split cycle quotient. -/
def inclusion (p : ℤ) : K.homology p ⟶ K.X p :=
  (s.boundaryHomology p).s ≫ K.iCycles p

/-- The degree-raising chain homotopy on the original row. -/
def homotopyComponent (p : ℤ) : K.X p ⟶ K.X (p + 1) :=
  (s.cycleTerm p).r ≫ (s.boundaryHomology p).r ≫ (s.cycleTerm (p + 1)).s

/-- The homology inclusion followed by its projection is the identity. -/
@[reassoc]
theorem inclusion_projection (p : ℤ) : s.inclusion p ≫ s.projection p = 𝟙 (K.homology p) := by
  dsimp only [inclusion, projection]
  rw [Category.assoc, ← Category.assoc, (s.cycleTerm p).f_r,
    Category.id_comp, (s.boundaryHomology p).s_g]

/-- The first half of the row contraction uses the split outgoing boundary. -/
@[reassoc]
theorem homotopy_d (p : ℤ) :
    s.homotopyComponent p ≫ K.d (p + 1) p =
      (s.cycleTerm p).r ≫ (s.boundaryHomology p).r ≫
        kernel.ι (K.homologyπ p) ≫ K.iCycles p := by
  have hd := outgoingBoundary_factor (K := K) (p + 1)
  simp only [add_sub_cancel_right] at hd
  rw [← hd]
  dsimp only [homotopyComponent]
  simp only [add_sub_cancel_right, Category.assoc, (s.cycleTerm (p + 1)).s_g_assoc]

/-- The second half retains the original differential into the previous degree. -/
@[reassoc]
theorem d_homotopy (p : ℤ) :
    K.d p (p - 1) ≫ s.homotopyComponent (p - 1) =
      outgoingBoundary (K := K) p ≫ (s.cycleTerm p).s := by
  rw [← outgoingBoundary_factor (K := K) p]
  dsimp only [homotopyComponent]
  simp only [sub_add_cancel, Category.assoc, (s.cycleTerm (p - 1)).f_r_assoc,
    (s.boundaryHomology (p - 1)).f_r_assoc]

/-- The actual row differential and the constructed homotopy retract
the row onto its actual homology, in every integer degree. -/
theorem contraction_identity (p : ℤ) :
    s.homotopyComponent p ≫ K.d (p + 1) p +
      K.d p (p - 1) ≫ s.homotopyComponent (p - 1) +
        s.projection p ≫ s.inclusion p = 𝟙 (K.X p) := by
  rw [s.homotopy_d, s.d_homotopy]
  have h := congrArg (fun f => (s.cycleTerm p).r ≫ f ≫ K.iCycles p)
    (s.boundaryHomology p).id
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    Category.id_comp] at h
  calc
    _ = (s.cycleTerm p).r ≫ K.iCycles p +
        outgoingBoundary (K := K) p ≫ (s.cycleTerm p).s := by
      dsimp only [projection, inclusion]
      rw [add_right_comm, h]
    _ = _ := (s.cycleTerm p).id

/-- The chosen row homotopy has square zero. -/
@[reassoc]
theorem homotopy_square_zero (p : ℤ) :
    s.homotopyComponent p ≫ s.homotopyComponent (p + 1) = 0 := by
  dsimp only [homotopyComponent]
  simp only [Category.assoc, (s.cycleTerm (p + 1)).s_r_assoc, CategoryTheory.Limits.comp_zero]

/-- The row homotopy kills the homology inclusion. -/
@[reassoc]
theorem inclusion_homotopy_zero (p : ℤ) : s.inclusion p ≫ s.homotopyComponent p = 0 := by
  dsimp only [inclusion, homotopyComponent]
  simp only [Category.assoc, (s.cycleTerm p).f_r_assoc,
    (s.boundaryHomology p).s_r_assoc, CategoryTheory.Limits.comp_zero]

/-- The homology projection kills the row homotopy. -/
@[reassoc]
theorem homotopy_projection_zero (p : ℤ) :
    s.homotopyComponent p ≫ s.projection (p + 1) = 0 := by
  dsimp only [homotopyComponent, projection]
  simp only [Category.assoc, (s.cycleTerm (p + 1)).s_r_assoc, CategoryTheory.Limits.comp_zero]

/-- The actual row homology objects with zero differential. -/
def homologyZeroComplex (_s : SplitCycleSequences K) : ChainComplex C ℤ where
  X p := K.homology p
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- The row projection is a genuine map of complexes. -/
def projectionMap : K ⟶ s.homologyZeroComplex where
  f p := s.projection p
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    have hd := outgoingBoundary_factor (K := K) (j + 1)
    simp only [add_sub_cancel_right] at hd
    rw [← hd]
    dsimp only [projection, homologyZeroComplex]
    simp only [add_sub_cancel_right, Category.assoc, (s.cycleTerm j).f_r_assoc,
      kernel.condition, CategoryTheory.Limits.comp_zero]

/-- The row homology inclusion is a genuine map of complexes. -/
def inclusionMap : s.homologyZeroComplex ⟶ K where
  f p := s.inclusion p
  comm' i j _ := by
    dsimp only [homologyZeroComplex, inclusion]
    simp only [CategoryTheory.Limits.zero_comp, Category.assoc, K.iCycles_d,
      CategoryTheory.Limits.comp_zero]

/-- The inclusion/projector equation holds as an equality of complex maps. -/
theorem inclusionMap_projectionMap :
    s.inclusionMap ≫ s.projectionMap = 𝟙 s.homologyZeroComplex := by
  ext p
  exact s.inclusion_projection p

private def homotopyMatrix (i j : ℤ) : K.X i ⟶ K.X j :=
  if h : i + 1 = j then s.homotopyComponent i ≫ (K.XIsoOfEq h).hom else 0

/-- The actual degreewise contraction equations package a row homotopy;
neither the complex nor its original grading is truncated. -/
def contractionHomotopy : Homotopy (𝟙 K) (s.projectionMap ≫ s.inclusionMap) where
  hom := s.homotopyMatrix
  zero i j h := by
    change ¬ (i + 1 = j) at h
    simp only [homotopyMatrix, dif_neg h]
  comm i := by
    rw [Homotopy.dNext_eq _ (ComplexShape.down_mk _ _ (sub_add_cancel i 1)),
      Homotopy.prevD_eq _ (ComplexShape.down_mk _ _ rfl)]
    dsimp only [projectionMap, inclusionMap]
    simp only [homotopyMatrix, sub_add_cancel, dif_pos rfl,
      HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    simpa only [add_comm] using (s.contraction_identity i).symm

/-- The row is homotopy equivalent to its own homology complex with
zero differential by the maps just constructed. -/
def homotopyEquivToHomology : HomotopyEquiv K s.homologyZeroComplex where
  hom := s.projectionMap
  inv := s.inclusionMap
  homotopyHomInvId := s.contractionHomotopy.symm
  homotopyInvHomId := Homotopy.ofEq s.inclusionMap_projectionMap

section RowMaps

variable {L : ChainComplex C ℤ} (t : SplitCycleSequences L) (a : K ⟶ L)

/-- The original induced map on row homology, read as a zero-differential complex map. -/
def homologyZeroMap : s.homologyZeroComplex ⟶ t.homologyZeroComplex where
  f p := HomologicalComplex.homologyMap a p
  comm' _ _ _ := by simp [homologyZeroComplex]

/-- The actual inclusion, original row map and projection induce
exactly the native homology map, independently of the chosen splittings. -/
theorem inclusionMap_map_projectionMap :
    s.inclusionMap ≫ a ≫ t.projectionMap = s.homologyZeroMap t a := by
  ext p
  change s.inclusion p ≫ a.f p ≫ t.projection p = HomologicalComplex.homologyMap a p
  dsimp only [inclusion, projection]
  rw [Category.assoc, ← Category.assoc, ← HomologicalComplex.cyclesMap_i a p,
    Category.assoc, (t.cycleTerm p).f_r_assoc,
    ← HomologicalComplex.homologyπ_naturality a p,
    ← Category.assoc, (s.boundaryHomology p).s_g, Category.id_comp]

/-- Projection commutes with the actual row map up to the explicitly
constructed source-row homotopy. This applies to the vertical CE differential. -/
def projectionMap_naturalityHomotopy :
    Homotopy (a ≫ t.projectionMap) (s.projectionMap ≫ s.homologyZeroMap t a) := by
  let h := s.contractionHomotopy.compRight (a ≫ t.projectionMap)
  exact (Homotopy.ofEq (Category.id_comp (a ≫ t.projectionMap)).symm).trans
    (h.trans (Homotopy.ofEq (by
      rw [Category.assoc, s.inclusionMap_map_projectionMap t a])))

/-- Inclusion commutes with the same row map up to the actual target-row
homotopy, retaining the native induced homology differential. -/
def inclusionMap_naturalityHomotopy :
    Homotopy (s.inclusionMap ≫ a) (s.homologyZeroMap t a ≫ t.inclusionMap) := by
  let h := t.contractionHomotopy.compLeft (s.inclusionMap ≫ a)
  exact (Homotopy.ofEq (Category.comp_id (s.inclusionMap ≫ a)).symm).trans
    (h.trans (Homotopy.ofEq (by
      rw [← Category.assoc, s.inclusionMap_map_projectionMap t a])))

end RowMaps

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The earned row homotopy equivalence is preserved by additive
coefficients, even when the coefficient functor is not exact. -/
def coefficientModelHomologyIso (p : ℤ) :
    ((F.mapHomologicalComplex (.down ℤ)).obj K).homology p ≅
      ((F.mapHomologicalComplex (.down ℤ)).obj s.homologyZeroComplex).homology p where
  hom := HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℤ)).map s.projectionMap) p
  inv := HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℤ)).map s.inclusionMap) p
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp]
    have h := (F.mapHomotopy s.contractionHomotopy.symm).homologyMap_eq p
    simpa only [Functor.map_id, HomologicalComplex.homologyMap_id] using h
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
      s.inclusionMap_projectionMap, Functor.map_id, HomologicalComplex.homologyMap_id]

/-- Native zero-differential homology identifies the actual coefficient
homology object of this same row; no preservation engine is reproved. -/
def coefficientRowHomologyIso (p : ℤ) :
    ((F.mapHomologicalComplex (.down ℤ)).obj K).homology p ≅ F.obj (K.homology p) := by
  let H := (F.mapHomologicalComplex (.down ℤ)).obj s.homologyZeroComplex
  have hd (i j : ℤ) : H.d i j = 0 := by
    change F.map (0 : K.homology i ⟶ K.homology j) = 0
    exact F.map_zero
  exact s.coefficientModelHomologyIso F p ≪≫
    HomologicalComplex.zeroDifferentialHomologyIso H p hd

/-- The coefficient row-homology chart is natural in the actual row
map, so the induced vertical differential is the original one on homology. -/
@[reassoc]
theorem coefficientRowHomologyIso_naturality {L : ChainComplex C ℤ}
    (t : SplitCycleSequences L) (a : K ⟶ L) (p : ℤ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℤ)).map a) p ≫
        (t.coefficientRowHomologyIso F p).hom =
      (s.coefficientRowHomologyIso F p).hom ≫ F.map (HomologicalComplex.homologyMap a p) := by
  let Hs := (F.mapHomologicalComplex (.down ℤ)).obj s.homologyZeroComplex
  let Ht := (F.mapHomologicalComplex (.down ℤ)).obj t.homologyZeroComplex
  have hs (i j : ℤ) : Hs.d i j = 0 := F.map_zero
  have ht (i j : ℤ) : Ht.d i j = 0 := F.map_zero
  have h := (F.mapHomotopy (s.projectionMap_naturalityHomotopy t a)).homologyMap_eq p
  simp only [Functor.map_comp, HomologicalComplex.homologyMap_comp] at h
  dsimp only [coefficientRowHomologyIso, Iso.trans_hom, coefficientModelHomologyIso]
  rw [← Category.assoc, h, Category.assoc,
    HomologicalComplex.zeroDifferentialHomologyIso_naturality
      ((F.mapHomologicalComplex (.down ℤ)).map (s.homologyZeroMap t a)) p hs ht]
  simpa only [Category.assoc]

end Coefficients

/-- Additive coefficients preserve the exact row-contraction equation.
No homology-preservation or exactness assumption on the coefficient functor is used. -/
theorem map_contraction_identity {D : Type uD} [Category.{vD} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (p : ℤ) :
    F.map (s.homotopyComponent p) ≫ F.map (K.d (p + 1) p) +
      F.map (K.d p (p - 1)) ≫ F.map (s.homotopyComponent (p - 1)) +
        F.map (s.projection p) ≫ F.map (s.inclusion p) = 𝟙 (F.obj (K.X p)) := by
  simpa only [Functor.map_add, Functor.map_comp, Functor.map_id] using
    congrArg F.map (s.contraction_identity p)

end SplitCycleSequences

end ChainComplex

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

/-- The actual boundary object of an actual nonnegative-resolution row
is projective by the stored boundary-resolution field. -/
theorem row_boundaries_projective (q : ℕ) (p : ℤ) :
    Projective ((Q.bicomplex.flip.X (q : ℤ)).boundaries p) := by
  change Projective ((HomologicalComplex₂.hBoundaries Q.bicomplex p).X q)
  rw [← Q.boundaryResolution_complex p]
  exact (Q.boundaryResolution p).projective q

/-- The actual row-homology object is projective by the stored homology
resolution, not by a supplied row-splitting hypothesis. -/
theorem row_homology_projective (q : ℕ) (p : ℤ) :
    Projective ((Q.bicomplex.flip.X (q : ℤ)).homology p) := by
  change Projective ((HomologicalComplex₂.hHomologyCx Q.bicomplex p).X q)
  rw [← Q.homologyResolution_complex p]
  exact (Q.homologyResolution p).projective q

/-- The two actual row splittings are earned from the exact original
CE boundary and homology resolution fields. -/
def rowSplitContraction (q : ℕ) :
    ChainComplex.SplitCycleSequences (Q.bicomplex.flip.X (q : ℤ)) := by
  letI : ∀ p : ℤ, Projective ((Q.bicomplex.flip.X (q : ℤ)).boundaries p) :=
    Q.row_boundaries_projective q
  letI : ∀ p : ℤ, Projective ((Q.bicomplex.flip.X (q : ℤ)).homology p) :=
    Q.row_homology_projective q
  exact ChainComplex.SplitCycleSequences.ofProjective

/-- The actual vertical differential between successive CE rows. -/
abbrev rowVerticalMap (q : ℕ) :
    Q.bicomplex.flip.X ((q + 1 : ℕ) : ℤ) ⟶ Q.bicomplex.flip.X (q : ℤ) :=
  Q.bicomplex.flip.d ((q + 1 : ℕ) : ℤ) (q : ℤ)

/-- The actual induced homology differential, not a separately supplied
vertical comparison map. -/
def rowVerticalHomologyMap (q : ℕ) :
    (Q.rowSplitContraction (q + 1)).homologyZeroComplex ⟶
      (Q.rowSplitContraction q).homologyZeroComplex :=
  (Q.rowSplitContraction (q + 1)).homologyZeroMap
    (Q.rowSplitContraction q) (Q.rowVerticalMap q)

/-- Projection/vertical commutation uses the actual source-row homotopy
and the same native vertical homology differential. -/
def rowVerticalProjectionHomotopy (q : ℕ) :
    Homotopy
      (Q.rowVerticalMap q ≫ (Q.rowSplitContraction q).projectionMap)
      ((Q.rowSplitContraction (q + 1)).projectionMap ≫ Q.rowVerticalHomologyMap q) :=
  (Q.rowSplitContraction (q + 1)).projectionMap_naturalityHomotopy
    (Q.rowSplitContraction q) (Q.rowVerticalMap q)

/-- Inclusion/vertical commutation is retained through the actual
target-row homotopy, with every original integer degree unchanged. -/
def rowVerticalInclusionHomotopy (q : ℕ) :
    Homotopy
      ((Q.rowSplitContraction (q + 1)).inclusionMap ≫ Q.rowVerticalMap q)
      (Q.rowVerticalHomologyMap q ≫ (Q.rowSplitContraction q).inclusionMap) :=
  (Q.rowSplitContraction (q + 1)).inclusionMap_naturalityHomotopy
    (Q.rowSplitContraction q) (Q.rowVerticalMap q)

end CategoryTheory.CartanEilenbergResolutionInt
