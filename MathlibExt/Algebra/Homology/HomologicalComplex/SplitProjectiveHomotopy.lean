/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitDegree
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Null homotopies from split sources with projective homology

For a split source complex, the original map is homotopic to its
homology inclusion followed by that map. If the induced homology map is
zero, this inclusion lands in the actual target boundaries. Projective
source homology lifts those maps through the exact boundary–cycles–homology
sequence and supplies a null homotopy, for every complex shape.

The target complex need not split. Its incoming differential is used
literally, including the case in which the shape has no incoming arrow.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}

private def boundaryCyclesHomologySequence (L : HomologicalComplex C c) (i : ι) :
    ShortComplex C :=
  ShortComplex.mk (L.toCycles (c.prev i) i) (L.homologyπ i)
    (L.toCycles_comp_homologyπ (c.prev i) i)

private theorem boundaryCyclesHomologySequence_exact
    (L : HomologicalComplex C c) (i : ι) :
    (boundaryCyclesHomologySequence L i).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (L.homologyIsCokernel (c.prev i) i rfl)

variable [∀ i, Projective (K.homology i)]

private def zeroHomologyBoundaryLift (s : Splitting K) (f : K ⟶ L)
    (hf : ∀ i, homologyMap f i = 0) (i : ι) : K.homology i ⟶ L.X (c.prev i) :=
  (boundaryCyclesHomologySequence_exact L i).liftFromProjective
    (s.homologyCycleSection i ≫ cyclesMap f i) (by
      change (s.homologyCycleSection i ≫ cyclesMap f i) ≫ L.homologyπ i = 0
      rw [Category.assoc, ← homologyπ_naturality f i, hf i, comp_zero, comp_zero])

private theorem zeroHomologyBoundaryLift_comp
    (s : Splitting K) (f : K ⟶ L) (hf : ∀ i, homologyMap f i = 0) (i : ι) :
    zeroHomologyBoundaryLift s f hf i ≫ L.toCycles (c.prev i) i =
      s.homologyCycleSection i ≫ cyclesMap f i := by
  exact (boundaryCyclesHomologySequence_exact L i).liftFromProjective_comp
    (s.homologyCycleSection i ≫ cyclesMap f i) (by
      change (s.homologyCycleSection i ≫ cyclesMap f i) ≫ L.homologyπ i = 0
      rw [Category.assoc, ← homologyπ_naturality f i, hf i, comp_zero, comp_zero])

private theorem zeroHomologyBoundaryLift_comp_d
    (s : Splitting K) (f : K ⟶ L) (hf : ∀ i, homologyMap f i = 0) (i : ι) :
    zeroHomologyBoundaryLift s f hf i ≫ L.d (c.prev i) i =
      s.homologyInclusionComponent i ≫ f.f i := by
  rw [← L.toCycles_i (c.prev i) i, ← Category.assoc,
    zeroHomologyBoundaryLift_comp, Category.assoc, cyclesMap_i f i,
    ← Category.assoc, s.homologyCycleSection_iCycles i]

/-- In an abelian category, let `K` split and have projective homology
objects. If `f : K → L` induces zero on every original homology object,
the map from `H(K)` across its splitting inclusion and then `f` has a
null homotopy. Its components lift the actual cycle maps through the
target incoming differentials, using their native cokernel sequence. -/
def Splitting.homologyInclusionNullHomotopy
    (s : Splitting K) (f : K ⟶ L) (hf : ∀ i, homologyMap f i = 0) :
    Homotopy (s.homologyInclusion ≫ f) 0 := by
  classical
  let h : ∀ i j, (homologyZeroComplex K).X i ⟶ L.X j := fun i j =>
    if hji : c.Rel j i then
      zeroHomologyBoundaryLift s f hf i ≫ eqToHom (congrArg L.X (c.prev_eq' hji))
    else 0
  refine { hom := h, zero := ?_, comm := ?_ }
  · intro i j hji
    dsimp only [h]
    rw [dif_neg hji]
  · intro i
    change s.homologyInclusionComponent i ≫ f.f i =
      (homologyZeroComplex K).d i (c.next i) ≫ h (c.next i) i +
        h i (c.prev i) ≫ L.d (c.prev i) i + 0
    rw [homologyZeroComplex_d K, zero_comp, zero_add, add_zero]
    by_cases hi : c.Rel (c.prev i) i
    · simpa only [h, dif_pos hi, eqToHom_refl, Category.comp_id] using
        (zeroHomologyBoundaryLift_comp_d s f hf i).symm
    · rw [h, dif_neg hi, zero_comp]
      simpa only [L.shape _ _ hi, comp_zero] using
        (zeroHomologyBoundaryLift_comp_d s f hf i).symm

/-- A map from a split complex with projective homology to an arbitrary
complex in an abelian category is null-homotopic when its actual induced
homology maps vanish. The source contraction and the constructed target
boundary lifts supply the homotopy without target splitting or bounds. -/
def Splitting.nullHomotopyOfHomologyZero
    (s : Splitting K) (f : K ⟶ L) (hf : ∀ i, homologyMap f i = 0) :
    Homotopy f 0 := by
  let hs : Homotopy f ((s.homologyProjection ≫ s.homologyInclusion) ≫ f) :=
    (s.homotopyIdHomologyProjectionInclusion.symm.compRightId f).symm
  let hb := (s.homologyInclusionNullHomotopy f hf).compLeft s.homologyProjection
  exact hs.trans ((Homotopy.ofEq (Category.assoc _ _ _)).trans
    (hb.trans (Homotopy.ofEq (by rw [comp_zero]))))

/-- For a split source with projective homology in an abelian category,
equal actual homology maps of `f`, `g : K → L` give a chain homotopy, even
when `L` has no splitting. The difference map has zero homology and its
actual boundary lifts give the native homotopy to zero. -/
def Splitting.homotopyOfHomologyEqOfProjectiveHomology
    (s : Splitting K) (f g : K ⟶ L)
    (h : ∀ i, homologyMap f i = homologyMap g i) : Homotopy f g :=
  Homotopy.equivSubZero.symm (s.nullHomotopyOfHomologyZero (f - g) (by
    intro i
    rw [homologyMap_sub, h i, sub_self]))

end HomologicalComplex
