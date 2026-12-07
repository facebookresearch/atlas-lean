/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.ConnesBoundary
public import MathlibExt.Algebra.Homology.MixedComplex.OfBoundaryHomotopy
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesFunctoriality
public import MathlibExt.Algebra.Homology.ChainComplex.ContractionPowers
public import MathlibExt.Algebra.Homology.TotalComplexDownNat

/-!
# Coordinates for the alternating cyclic and regular Connes comparison

The maps use the existing cyclic operators 1-t, N and the native front-unit
contraction of the b-prime complex. Even cyclic columns correspond to regular
Connes columns; an odd cyclic column projects by (1-t)s. The inverse-direction
map adds the actual sN term in the preceding odd column.

The contraction need not square to zero. The comparison therefore retains its
square correction and the corresponding cube homotopy. All tensor operators,
complex differentials and total signs come from the existing models.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace ModuleCat.Algebra.Hochschild.CyclicConnes

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "c" => ComplexShape.down ℕ
local notation "W" => NonUnital.chainLevel k A A
local notation "Cyc" => NonUnital.cyclicBicomplex k A

/-- The regular unital b/B model uses the existing Connes zero homotopy. -/
def regularMixed : MixedComplex (ModuleCat.{max u v} k) :=
  MixedComplex.ofBoundaryHomotopy (NonUnital.bComplex k A)
    (NonUnital.connesBoundaryHomotopy k A) (by
      intro n
      simpa only [NonUnital.connesBoundaryHomotopy_hom] using
        NonUnital.connesBoundary_square k A n)

/-- The literal alternating b/b-prime cyclic total. -/
abbrev alternatingTotal := NonUnital.cyclicTotal k A

/-- The literal regular b/B Connes total. -/
abbrev regularTotal := (regularMixed k A).connesTotal

/-- The native front-unit contraction. -/
abbrev contraction := NonUnital.bPrimeContractionOfLeftUnit k A 1 (fun a => one_mul a)

/-- The actual relevant contraction component. -/
abbrev s (n : ℕ) : W n ⟶ W (n + 1) := (contraction k A).contractionComponent n

/-- The actual norm chain-map component. -/
abbrev N (n : ℕ) : W n ⟶ W n := (NonUnital.normChainMap k A).f n

/-- The actual one-minus-cyclic chain-map component. -/
abbrev a (n : ℕ) : W n ⟶ W n := (NonUnital.oneSubCyclicChainMap k A).f n

@[simp]
theorem B_eq (n : ℕ) :
    (regularMixed k A).B n = N k A n ≫ s k A n ≫ a k A (n + 1) := by
  rw [MixedComplex.ofBoundaryHomotopy_B, NonUnital.connesBoundaryHomotopy_hom]
  simp only [N, s, a, contraction, Homotopy.contractionComponent,
    NonUnital.normChainMap_f, NonUnital.oneSubCyclicChainMap_f,
    NonUnital.bPrimeContractionOfLeftUnit_hom, NonUnital.connesBoundary,
    NonUnital.connesBoundaryWith]

/-- An original alternating cyclic cell coprojection. -/
def cyclicι (p q j : ℕ) (h : p + q = j) : W q ⟶ (alternatingTotal k A).X j :=
  Cyc.ιTotal c p q j h

/-- An original regular mixed-degree coprojection. -/
def connesι (p n j : ℕ) (h : 2 * p + n = j) : W n ⟶ (regularTotal k A).X j :=
  (regularMixed k A).connesSummandι p n (n + p) j rfl (by omega)

/-- Project an alternating cell to the regular total. Odd columns use the
actual unit contraction followed by one-minus-cyclic. -/
def projectionCell (p q j : ℕ) (h : p + q = j) : W q ⟶ (regularTotal k A).X j :=
  if hp : p % 2 = 0 then
    connesι k A (p / 2) q j (by omega)
  else
    s k A q ≫ a k A (q + 1) ≫ connesι k A (p / 2) (q + 1) j (by omega)

/-- Include an original regular mixed-degree cell in its even alternating
column, adding the canonical preceding-odd-column correction when present. -/
def inclusionOriginal (p n j : ℕ) (h : 2 * p + n = j) :
    W n ⟶ (alternatingTotal k A).X j :=
  cyclicι k A (2 * p) n j h +
    match p with
    | 0 => 0
    | r + 1 => N k A n ≫ s k A n ≫ cyclicι k A (2 * r + 1) (n + 1) j (by omega)

/-- Include a characterized Connes bicomplex cell using its native original-term chart. -/
def inclusionCell (p q j : ℕ) (h : p + q = j) :
    (((regularMixed k A).connesBicomplex.X p).X q) ⟶ (alternatingTotal k A).X j :=
  if hpq : p ≤ q then
    ((regularMixed k A).connesDoubleData.objIso p q hpq).hom ≫
      inclusionOriginal k A p (q - p) j (by omega)
  else 0

/-- The projection in each total degree is the native total descent. -/
def projectionF (j : ℕ) : (alternatingTotal k A).X j ⟶ (regularTotal k A).X j :=
  Cyc.totalDesc (fun p q h => projectionCell k A p q j h)

/-- The reverse comparison in each total degree is the same native total descent. -/
def inclusionF (j : ℕ) : (regularTotal k A).X j ⟶ (alternatingTotal k A).X j :=
  (regularMixed k A).connesBicomplex.totalDesc (fun p q h => inclusionCell k A p q j h)

/-- The alternating homotopy acts by the original unit contraction on odd
columns and vanishes on even columns. -/
def alternatingHomotopyF (j : ℕ) :
    (alternatingTotal k A).X j ⟶ (alternatingTotal k A).X (j + 1) :=
  Cyc.totalDesc (fun p q h =>
    if hp : p % 2 = 1 then s k A q ≫ cyclicι k A p (q + 1) (j + 1) (by omega)
    else 0)

/-- The regular homotopy lowers one Connes column and uses the original
contraction cube. This accounts for the nonzero square correction. -/
def regularHomotopyOriginal (p n j : ℕ) (h : 2 * p + n = j) :
    W n ⟶ (regularTotal k A).X (j + 1) :=
  match p with
  | 0 => 0
  | r + 1 => N k A n ≫ s k A n ≫ s k A (n + 1) ≫ s k A (n + 2) ≫
      a k A (n + 3) ≫ connesι k A r (n + 3) (j + 1) (by omega)

/-- The cube homotopy in each actual regular total degree. -/
def regularHomotopyF (j : ℕ) :
    (regularTotal k A).X j ⟶ (regularTotal k A).X (j + 1) :=
  (regularMixed k A).connesBicomplex.totalDesc (fun p q h =>
    if hpq : p ≤ q then
      ((regularMixed k A).connesDoubleData.objIso p q hpq).hom ≫
        regularHomotopyOriginal k A p (q - p) j (by omega)
    else 0)

/-- Projecting the actual cyclic cell keeps the chosen original-term coordinate. -/
@[reassoc]
theorem cyclicι_projection (p q j : ℕ) (h : p + q = j) :
    cyclicι k A p q j h ≫ projectionF k A j = projectionCell k A p q j h :=
  Cyc.ι_totalDesc _ p q h

/-- Including an original Connes term keeps its native mixed-degree coordinate. -/
@[reassoc]
theorem connesι_inclusion (p n j : ℕ) (h : 2 * p + n = j) :
    connesι k A p n j h ≫ inclusionF k A j = inclusionOriginal k A p n j h := by
  dsimp only [connesι, MixedComplex.connesSummandι, inclusionF]
  rw [Category.assoc, ι_totalDesc]
  dsimp only [inclusionCell, MixedComplex.connesDoubleData,
    MixedComplex.connesBicomplexCellIso]
  simp only [Nat.add_sub_cancel_right]
  rw [dif_pos (by omega)]
  simp only [← Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  omega

/-- The odd-column homotopy retains the original unit insertion. -/
@[reassoc]
theorem cyclicι_alternatingHomotopy (p q j : ℕ) (h : p + q = j) :
    cyclicι k A p q j h ≫ alternatingHomotopyF k A j =
      if hp : p % 2 = 1 then
        s k A q ≫ cyclicι k A p (q + 1) (j + 1) (by omega)
      else 0 :=
  Cyc.ι_totalDesc _ p q h

/-- The regular homotopy retains the original three unit insertions. -/
@[reassoc]
theorem connesι_regularHomotopy (p n j : ℕ) (h : 2 * p + n = j) :
    connesι k A p n j h ≫ regularHomotopyF k A j =
      regularHomotopyOriginal k A p n j h := by
  dsimp only [connesι, MixedComplex.connesSummandι, regularHomotopyF]
  rw [Category.assoc, ι_totalDesc]
  dsimp only [MixedComplex.connesDoubleData, MixedComplex.connesBicomplexCellIso]
  simp only [Nat.add_sub_cancel_right]
  rw [dif_pos (by omega)]
  simp only [← Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  omega

end ModuleCat.Algebra.Hochschild.CyclicConnes
