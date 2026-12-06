/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Homotopy.Columns
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesFunctoriality
public import MathlibExt.Algebra.Homology.TotalHomotopy
public import MathlibExt.Algebra.Homology.TotalComplexSymmetryDownNat

/-!
# Mixed homotopies on the actual Connes total

The signed column homotopies form chain maps in the other bicomplex direction.
They therefore give a horizontal homotopy after flipping the Connes bicomplex.
The existing total-homotopy construction transports this homotopy back through
the native total-flip isomorphisms.

This constructs a chain homotopy between the actual Connes maps. Its homology
comparison and homotopy equivalences are consequences of that construction.
No homology equivalence is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace MixedComplex.Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {M N : MixedComplex C} {f g : M ⟶ N}

local notation "c" => ComplexShape.down ℕ

/-- Every pair of row degrees has its actual column-homotopy chain map.
Off the homotopy relation, all components are zero. -/
@[implicit_reducible]
def connesFlipComponent (h : MixedComplex.Homotopy f g) (q q' : ℕ) :
    M.connesBicomplex.flip.X q ⟶ N.connesBicomplex.flip.X q' :=
  ChainComplex.ofHom
    (fun p => (ChainComplex.mixedColumnMapHomotopy h.underlying p).hom q q')
    (fun p => by
      by_cases hqq : q + 1 = q'
      · subst q'
        change
          (ChainComplex.mixedColumnMapHomotopy h.underlying (p + 1)).hom q (q + 1) ≫
              (N.connesBicomplex.d (p + 1) p).f (q + 1) =
            (M.connesBicomplex.d (p + 1) p).f q ≫
              (ChainComplex.mixedColumnMapHomotopy h.underlying p).hom q (q + 1)
        simpa only [MixedComplex.connesBicomplex, ChainComplex.mixedBicomplex,
          ChainComplex.of_d] using h.column_horizontal_comm p q
      · have hrel : ¬ c.Rel q' q := by
          change ¬ q + 1 = q'
          exact hqq
        rw [(ChainComplex.mixedColumnMapHomotopy h.underlying (p + 1)).zero q q' hrel,
          (ChainComplex.mixedColumnMapHomotopy h.underlying p).zero q q' hrel,
          zero_comp, comp_zero])

/-- A row-homotopy component is the signed native column component. -/
@[simp]
theorem connesFlipComponent_f (h : MixedComplex.Homotopy f g) (p q q' : ℕ) :
    (h.connesFlipComponent q q').f p =
      (ChainComplex.mixedColumnMapHomotopy h.underlying p).hom q q' :=
  rfl

/-- The component chain maps assemble into a homotopy of the flipped actual
Connes bicomplex maps. -/
@[implicit_reducible]
def connesFlip (h : MixedComplex.Homotopy f g) :
    _root_.Homotopy
      (HomologicalComplex₂.flipMap (M.connesBicomplexMap f))
      (HomologicalComplex₂.flipMap (M.connesBicomplexMap g)) where
  hom := h.connesFlipComponent
  zero q q' hqq := by
    apply HomologicalComplex.hom_ext
    intro p
    exact (ChainComplex.mixedColumnMapHomotopy h.underlying p).zero q q' hqq
  comm q := by
    apply HomologicalComplex.hom_ext
    intro p
    simp only [dNext_eq_dFrom_fromNext, dFrom, fromNext,
      prevD_eq_toPrev_dTo, toPrev, dTo, AddMonoidHom.mk'_apply,
      HomologicalComplex.comp_f, HomologicalComplex.add_f_apply]
    change (ChainComplex.mixedColumnMap f.underlying p).f q =
      (ChainComplex.mixedColumn M.underlying p).d q (c.next q) ≫
          (ChainComplex.mixedColumnMapHomotopy h.underlying p).hom (c.next q) q +
        (ChainComplex.mixedColumnMapHomotopy h.underlying p).hom q (c.prev q) ≫
          (ChainComplex.mixedColumn N.underlying p).d (c.prev q) q +
        (ChainComplex.mixedColumnMap g.underlying p).f q
    exact (ChainComplex.mixedColumnMapHomotopy h.underlying p).comm q

section Total

variable [M.connesBicomplex.HasTotal c] [N.connesBicomplex.HasTotal c]
  [M.connesBicomplex.flip.HasTotal c] [N.connesBicomplex.flip.HasTotal c]

/-- Native vertical totalization gives the homotopy between the two actual
Connes total maps, retaining the original total-sign convention. -/
@[implicit_reducible]
def connesTotal (h : MixedComplex.Homotopy f g) :
    _root_.Homotopy
      (HomologicalComplex₂.total.map (M.connesBicomplexMap f) c)
      (HomologicalComplex₂.total.map (M.connesBicomplexMap g) c) :=
  HomologicalComplex₂.totalMapHomotopy₂ c h.connesFlip

/-- The Connes homotopy component is the native totalized flipped homotopy
conjugated by the two actual total-flip maps. -/
theorem connesTotal_hom (h : MixedComplex.Homotopy f g) (j j' : ℕ) :
    h.connesTotal.hom j j' =
      (M.connesBicomplex.totalFlipIso c).inv.f j ≫
        (HomologicalComplex₂.totalMapHomotopy₁ h.connesFlip c).hom j j' ≫
          (N.connesBicomplex.totalFlipIso c).hom.f j' := by
  simp only [connesTotal, HomologicalComplex₂.totalMapHomotopy₂,
    _root_.Homotopy.trans, _root_.Homotopy.ofEq,
    _root_.Homotopy.compLeft, _root_.Homotopy.compRight,
    Pi.add_apply, zero_add, add_zero]

end Total

end MixedComplex.Homotopy

namespace MixedComplex.Homotopy

variable {C : Type u} [Category.{v} C] [Abelian C]
  {M N : MixedComplex C} {f g : M ⟶ N}

/-- Mixed-homotopic maps have equal induced cyclic-homology maps because their
actual Connes maps are chain-homotopic. -/
theorem connesHomologyMap_eq (h : MixedComplex.Homotopy f g) (n : ℕ) :
    (connesHomologyFunctor (C := C) n).map f =
      (connesHomologyFunctor (C := C) n).map g :=
  h.connesTotal.homologyMap_eq n

end MixedComplex.Homotopy

namespace MixedComplex.HomotopyEquiv

variable {C : Type u} [Category.{v} C] [Abelian C]
  {M N : MixedComplex C}

/-- The maps of a mixed homotopy equivalence become a native homotopy
equivalence of the actual Connes totals. -/
def connesTotalEquiv (e : MixedComplex.HomotopyEquiv M N) :
    _root_.HomotopyEquiv M.connesTotal N.connesTotal where
  hom := (connesTotalFunctor (C := C)).map e.hom
  inv := (connesTotalFunctor (C := C)).map e.inv
  homotopyHomInvId :=
    (_root_.Homotopy.ofEq
      ((connesTotalFunctor (C := C)).map_comp e.hom e.inv).symm).trans
      (e.homotopyHomInvId.connesTotal.trans
        (_root_.Homotopy.ofEq ((connesTotalFunctor (C := C)).map_id M)))
  homotopyInvHomId :=
    (_root_.Homotopy.ofEq
      ((connesTotalFunctor (C := C)).map_comp e.inv e.hom).symm).trans
      (e.homotopyInvHomId.connesTotal.trans
        (_root_.Homotopy.ofEq ((connesTotalFunctor (C := C)).map_id N)))

/-- Cyclic homology is invariant through the constructed Connes homotopy equivalence. -/
def connesHomologyIso (e : MixedComplex.HomotopyEquiv M N) (n : ℕ) :
    M.connesTotal.homology n ≅ N.connesTotal.homology n :=
  e.connesTotalEquiv.toHomologyIso n

@[simp]
theorem connesHomologyIso_hom (e : MixedComplex.HomotopyEquiv M N) (n : ℕ) :
    (e.connesHomologyIso n).hom = (connesHomologyFunctor (C := C) n).map e.hom :=
  rfl

@[simp]
theorem connesHomologyIso_inv (e : MixedComplex.HomotopyEquiv M N) (n : ℕ) :
    (e.connesHomologyIso n).inv = (connesHomologyFunctor (C := C) n).map e.inv :=
  rfl

end MixedComplex.HomotopyEquiv
