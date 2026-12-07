/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomology
public import Mathlib.CategoryTheory.Abelian.Projective.Basic

/-!
# Strict comparison lifts from split projective complexes

A split complex with projective terms and projective homology lifts strictly
against a map that is epimorphic on terms and cycles. The homology part lifts
cycle by cycle. The complementary part is null-homotopic, so its homotopy
components lift by projectivity of the original terms. The native
null-homotopic-map constructor turns those lifted components into a chain map.

This is the lifting property needed by CE projective rows. The resulting
chain map has the literal composition equation with the original target map;
no comparison map, homotopy equivalence or outcome isomorphism is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ComplexShape I}

/-- Lift a map from a zero-differential projective complex through the actual cycle epimorphisms. -/
def liftZeroDifferentialMap
    {Z L M : HomologicalComplex C c} (hZ : ∀ i j, Z.d i j = 0)
    [∀ i, Projective (Z.X i)] (u : L ⟶ M) [∀ i, Epi (cyclesMap u i)]
    (f : Z ⟶ M) : Z ⟶ L where
  f i := Projective.factorThru
    (M.liftCycles (f.f i) (c.next i) rfl (by rw [f.comm, hZ, Category.zero_comp]))
    (cyclesMap u i) ≫ L.iCycles i
  comm' i j hij := by
    rw [Category.assoc, L.iCycles_d, Category.comp_zero, hZ, Category.zero_comp]

/-- The lifted cycles retain the original map in every degree. -/
@[reassoc]
theorem liftZeroDifferentialMap_comp
    {Z L M : HomologicalComplex C c} (hZ : ∀ i j, Z.d i j = 0)
    [∀ i, Projective (Z.X i)] (u : L ⟶ M) [∀ i, Epi (cyclesMap u i)]
    (f : Z ⟶ M) : liftZeroDifferentialMap hZ u f ≫ u = f := by
  ext i
  simp only [liftZeroDifferentialMap, HomologicalComplex.comp_f, Category.assoc]
  rw [← cyclesMap_i, ← Category.assoc, Projective.factorThru_comp, liftCycles_i]

/-- The original split/projective complex admits a strict lift, combining its
actual homology projection with lifted null-homotopy components. -/
def liftFromSplitProjective
    {K L M : HomologicalComplex C c} (s : Splitting K)
    [∀ i, Projective (K.X i)] [∀ i, Projective (K.homology i)]
    (u : L ⟶ M) [∀ i, Epi (u.f i)] [∀ i, Epi (cyclesMap u i)]
    (f : K ⟶ M) : K ⟶ L :=
  s.homologyProjection ≫
    liftZeroDifferentialMap (homologyZeroComplex_d K) u (s.homologyInclusion ≫ f) +
      Homotopy.nullHomotopicMap (fun i j => Projective.factorThru
        (((s.homotopyIdHomologyProjectionInclusion).compRight f).hom i j) (u.f j))

/-- The constructed lift has the literal original composition equation. -/
@[reassoc]
theorem liftFromSplitProjective_comp
    {K L M : HomologicalComplex C c} (s : Splitting K)
    [∀ i, Projective (K.X i)] [∀ i, Projective (K.homology i)]
    (u : L ⟶ M) [∀ i, Epi (u.f i)] [∀ i, Epi (cyclesMap u i)]
    (f : K ⟶ M) : liftFromSplitProjective s u f ≫ u = f := by
  dsimp only [liftFromSplitProjective]
  rw [Preadditive.add_comp, Category.assoc, liftZeroDifferentialMap_comp,
    Homotopy.nullHomotopicMap_comp]
  have hfamilies :
      (fun i j => Projective.factorThru
        (((s.homotopyIdHomologyProjectionInclusion).compRight f).hom i j) (u.f j) ≫ u.f j) =
      ((s.homotopyIdHomologyProjectionInclusion).compRight f).hom := by
    funext i j
    exact Projective.factorThru_comp _ _
  rw [hfamilies]
  simpa only [Category.assoc, Category.id_comp] using
    (((s.homotopyIdHomologyProjectionInclusion).compRight f).eq_add_nullHomotopicMap).symm

end HomologicalComplex
