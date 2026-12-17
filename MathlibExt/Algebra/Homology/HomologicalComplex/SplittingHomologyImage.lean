/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.Splitting
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# The homology image of a split complex

The normalized native splitting gives the chain endomorphism
`id - (dh + hd)`. It annihilates all differentials and is idempotent.
Its actual image in the abelian category of complexes has zero
differential and is homotopy equivalent to the original complex.
No degree bound or product hypothesis enters this construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.Splitting

variable {C : Type u} [Category.{v} C] {I : Type w} {c : ComplexShape I}

section Preadditive

variable [Preadditive C] {K : HomologicalComplex C c}

/-- The chain projector defined by the existing normalized splitting. -/
def homologyProjector (s : Splitting K) : K ⟶ K :=
  𝟙 K - Homotopy.nullHomotopicMap s.normalize.hom

/-- The projector annihilates the original outgoing differential. -/
@[reassoc]
theorem homologyProjector_comp_d (s : Splitting K) (i j : I) :
    (homologyProjector s).f i ≫ K.d i j = 0 := by
  by_cases hij : c.Rel i j
  · have hn : c.next i = j := c.next_eq' hij
    change (𝟙 (K.X i) - (K.d i (c.next i) ≫ s.normalize.hom (c.next i) i +
      s.normalize.hom i (c.prev i) ≫ K.d (c.prev i) i)) ≫ K.d i j = 0
    rw [hn]
    simp only [Preadditive.sub_comp, Category.id_comp, Preadditive.add_comp,
      Category.assoc, s.normalize.d_h_d, K.d_comp_d, comp_zero, add_zero, sub_self]
  · rw [K.shape _ _ hij, comp_zero]

/-- The original incoming differential is annihilated by the projector. -/
@[reassoc]
theorem d_comp_homologyProjector (s : Splitting K) (i j : I) :
    K.d i j ≫ (homologyProjector s).f j = 0 := by
  by_cases hij : c.Rel i j
  · have hp : c.prev j = i := c.prev_eq' hij
    change K.d i j ≫ (𝟙 (K.X j) -
      (K.d j (c.next j) ≫ s.normalize.hom (c.next j) j +
        s.normalize.hom j (c.prev j) ≫ K.d (c.prev j) j)) = 0
    rw [hp]
    simp only [Preadditive.comp_sub, Category.comp_id, Preadditive.comp_add,
      Category.assoc, K.d_comp_d_assoc, s.normalize.d_h_d, zero_add, sub_self]
  · rw [K.shape _ _ hij, zero_comp]

/-- Normalization makes the projector annihilate every contraction component. -/
@[reassoc]
theorem homologyProjector_comp_normalizeHom (s : Splitting K) (i j : I) :
    (homologyProjector s).f i ≫ s.normalize.hom i j = 0 := by
  by_cases hij : c.Rel j i
  · have hp : c.prev i = j := c.prev_eq' hij
    calc
      _ = s.normalize.hom i j -
          (K.d i (c.next i) ≫
            (s.normalize.hom (c.next i) i ≫ s.normalize.hom i j) +
              s.normalize.hom i j ≫ K.d j i ≫ s.normalize.hom i j) := by
        change (𝟙 (K.X i) -
          (K.d i (c.next i) ≫ s.normalize.hom (c.next i) i +
            s.normalize.hom i (c.prev i) ≫ K.d (c.prev i) i)) ≫ _ = _
        rw [hp]
        simp only [Preadditive.sub_comp, Category.id_comp, Preadditive.add_comp,
          Category.assoc]
      _ = 0 := by
        rw [s.normalize_hom_comp_hom, comp_zero, s.normalize_h_d_h, zero_add, sub_self]
  · rw [s.normalize.zero i j hij, comp_zero]

private theorem homologyProjector_comp_nullHomotopicMap (s : Splitting K) :
    homologyProjector s ≫ Homotopy.nullHomotopicMap s.normalize.hom = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  change (homologyProjector s).f i ≫
    (K.d i (c.next i) ≫ s.normalize.hom (c.next i) i +
      s.normalize.hom i (c.prev i) ≫ K.d (c.prev i) i) = 0
  simp only [Preadditive.comp_add, ← Category.assoc, homologyProjector_comp_d,
    homologyProjector_comp_normalizeHom, zero_comp, zero_add]

/-- The chain projector is idempotent in the original endomorphism ring. -/
theorem homologyProjector_idempotent (s : Splitting K) :
    homologyProjector s ≫ homologyProjector s = homologyProjector s := by
  change homologyProjector s ≫
    (𝟙 K - Homotopy.nullHomotopicMap s.normalize.hom) = homologyProjector s
  rw [Preadditive.comp_sub, Category.comp_id,
    homologyProjector_comp_nullHomotopicMap, sub_zero]

/-- The negative contraction is a native homotopy from the projector to the identity. -/
def homotopyProjectorId (s : Splitting K) : Homotopy (homologyProjector s) (𝟙 K) where
  hom i j := -s.normalize.hom i j
  zero i j hij := by rw [s.normalize.zero i j hij, neg_zero]
  comm i := by
    change 𝟙 (K.X i) -
      (Homotopy.dNext i s.normalize.hom + Homotopy.prevD i s.normalize.hom) =
        Homotopy.dNext i (-s.normalize.hom) + Homotopy.prevD i (-s.normalize.hom) + 𝟙 _
    rw [map_neg, map_neg]
    abel

end Preadditive

section Image

variable [Abelian C] {K : HomologicalComplex C c}

/-- The actual native image of the chain projector, without a chosen replacement complex. -/
def homologyImageModel (s : Splitting K) : HomologicalComplex C c :=
  image (homologyProjector s)

/-- Its differential is zero, as read through the original image factorization. -/
theorem homologyImageModel_d (s : Splitting K) (i j : I) :
    (homologyImageModel s).d i j = 0 := by
  let e : K ⟶ homologyImageModel s := factorThruImage (homologyProjector s)
  let m : homologyImageModel s ⟶ K := image.ι (homologyProjector s)
  haveI : Epi (e.f i) := by
    change Epi ((HomologicalComplex.eval C c i).map e)
    infer_instance
  haveI : Mono (m.f j) := by
    change Mono ((HomologicalComplex.eval C c j).map m)
    infer_instance
  have hfac : e.f j ≫ m.f j = (homologyProjector s).f j :=
    HomologicalComplex.congr_hom (image.fac (homologyProjector s)) j
  apply (cancel_epi (e.f i)).mp
  apply (cancel_mono (m.f j)).mp
  simp only [comp_zero, zero_comp]
  rw [e.comm i j, Category.assoc, hfac]
  exact d_comp_homologyProjector s i j

private theorem homologyImage_inv_hom (s : Splitting K) :
    image.ι (homologyProjector s) ≫ factorThruImage (homologyProjector s) =
      𝟙 (homologyImageModel s) := by
  let e : K ⟶ homologyImageModel s := factorThruImage (homologyProjector s)
  let m : homologyImageModel s ⟶ K := image.ι (homologyProjector s)
  change m ≫ e = 𝟙 _
  apply (cancel_epi e).mp
  apply (cancel_mono m).mp
  calc
    _ = (e ≫ m) ≫ (e ≫ m) := by simp only [Category.assoc]
    _ = homologyProjector s ≫ homologyProjector s := by rw [image.fac]
    _ = homologyProjector s := homologyProjector_idempotent s
    _ = (e ≫ 𝟙 _) ≫ m := by rw [Category.comp_id, image.fac]

/-- The original projector factorization gives an earned native homotopy equivalence. -/
def homologyImageEquiv (s : Splitting K) : HomotopyEquiv K (homologyImageModel s) where
  hom := factorThruImage (homologyProjector s)
  inv := image.ι (homologyProjector s)
  homotopyHomInvId :=
    (Homotopy.ofEq (image.fac (homologyProjector s))).trans (homotopyProjectorId s)
  homotopyInvHomId := Homotopy.ofEq (by exact homologyImage_inv_hom s)

end Image

end HomologicalComplex.Splitting
