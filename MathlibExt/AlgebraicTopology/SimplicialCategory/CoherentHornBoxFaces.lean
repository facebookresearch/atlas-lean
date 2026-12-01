/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHornOutsideIntervals
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHornMapAlgebra

/-!
# Path-face maps associated with an inner horn

An inner coherent-nerve horn Λ[n+2, i] determines Hom maps on every positive middle-vertex face
and on every negative omitted-vertex face except i. These faces cover the distinguished path
open box. Positive maps compose the two endpoint-face Hom maps; negative maps use the retained
ordinal-face chart.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HornBoxFaces
open SimplicialEnrichment
variable {n : ℕ}

/-- The interval path nerve from the first to the last vertex of [n+2]. -/
abbrev outerHom (n : ℕ) : SSet.{u} :=
  nerve (SimplicialThickening.Path (ULift.up.{u} (0 : Fin (n + 3))) (ULift.up.{u} (Fin.last
    (n + 2))))

/-- The strict interior vertices of the outer interval. -/
abbrev Interior (n : ℕ) := IntervalHom.Interior (ULift.up.{u} (0 : Fin (n + 3)))
  (ULift.up.{u} (Fin.last (n + 2)))

/-- The ordinal label of an interior vertex. -/
abbrev vertex (b : Interior.{u} n) : Fin (n + 3) := b.val.down

/-- An interior vertex differs from the first vertex. -/
theorem vertex_ne_zero (b : Interior.{u} n) : vertex b ≠ 0 :=
  ne_of_gt (show (0 : Fin (n + 3)) < vertex b from b.property.1)

/-- An interior vertex differs from the last vertex. -/
theorem vertex_ne_last (b : Interior.{u} n) : vertex b ≠ Fin.last (n + 2) :=
  ne_of_lt (show vertex b < Fin.last (n + 2) from b.property.2)

/-- For an inner horn index i, the corresponding strict interior vertex. -/
def inner (i : Fin (n + 3)) (hi₀ : i ≠ 0) (hiₙ : i ≠ Fin.last (n + 2)) : Interior.{u} n :=
  ⟨ULift.up i, Fin.pos_iff_ne_zero.mpr hi₀, Fin.lt_last_iff_ne_last.mpr hiₙ⟩

/-- The positive-face labels and the negative-face labels other than the missing horn label. -/
abbrev Index (i : Fin (n + 3)) := Interior.{u} n ⊕ {k : Interior.{u} n // vertex k ≠ i}

/-- The positive or negative outer path face selected by a face label. -/
def face (i : Fin (n + 3)) : Index.{u} i → (outerHom.{u} n).Subcomplex
  | .inl b => CompositionFace.positive (ULift.up 0) b.val (ULift.up (Fin.last (n + 2)))
  | .inr k => HomBoxDecomposition.negative (ULift.up 0) k.val.val (ULift.up (Fin.last (n + 2)))

/-- For an inner index i, the union of all positive and retained negative faces is the distinguished
i-open box.
-/
theorem cover (i : Fin (n + 3)) (hi₀ : i ≠ 0) (hiₙ : i ≠ Fin.last (n + 2)) :
    (⨆ x : Index.{u} i, face i x) = HomOpenBox.subcomplex (show (ULift.up.{u} (0 : Fin (n
      + 3))) ≤ ULift.up
      (Fin.last (n + 2)) from Fin.zero_le _) (inner i hi₀ hiₙ) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    rcases x with b | k
    · exact HomBoxDecomposition.positive_le (show (ULift.up.{u} (0 : Fin (n + 3))) ≤
      ULift.up (Fin.last (n +
      2)) from Fin.zero_le _) (inner i hi₀ hiₙ) b
    · apply HomBoxDecomposition.negative_le (show (ULift.up.{u} (0 : Fin (n + 3))) ≤
      ULift.up (Fin.last (n +
      2)) from Fin.zero_le _) (inner i hi₀ hiₙ) k.val
      intro h
      exact k.property (congrArg vertex h)
  · intro q p hp
    obtain hp | ⟨t, hp | hp⟩ := (HomBoxDecomposition.mem_iff (show (ULift.up.{u} (0 :
      Fin (n + 3))) ≤
      ULift.up (Fin.last (n + 2)) from Fin.zero_le _) (inner i hi₀ hiₙ) p).mp hp
    · exact (le_iSup (fun x : Index.{u} i => face i x) (.inl (inner i hi₀ hiₙ))) q hp
    · have ht : vertex t.val ≠ i := by
        intro h
        exact t.property (Subtype.ext (ULift.ext h))
      exact (le_iSup (fun x : Index.{u} i => face i x) (.inr ⟨t.val, ht⟩)) q hp
    · exact (le_iSup (fun x : Index.{u} i => face i x) (.inl t.val)) q hp

variable {C : Carrier.{u}} {i : Fin (n + 3)}
  (f : (Λ[n + 2, i] : SSet.{u}) ⟶ coherentNerveFunctor.obj C)
  (hi₀ : i ≠ 0) (hiₙ : i ≠ Fin.last (n + 2))

/-- For an inner horn, extract the Hom map from the first vertex to b from an endpoint face. -/
def leftMap (b : Interior.{u} n) :
    nerve (SimplicialThickening.Path (ULift.up.{u} (0 : Fin (n + 3))) b.val) ⟶
      (HornFaces.object f 0 ⟶[SSet.{u}] HornFaces.object f (vertex b)) :=
  HornOutsideIntervals.homMap f hi₀ hiₙ 0 (vertex b) (Fin.zero_le _) (Or.inr (vertex_ne_last b))

/-- For an inner horn, extract the Hom map from b to the last vertex from an endpoint face. -/
def rightMap (b : Interior.{u} n) :
    nerve (SimplicialThickening.Path b.val (ULift.up.{u} (Fin.last (n + 2)))) ⟶
      (HornFaces.object f (vertex b) ⟶[SSet.{u}] HornFaces.object f (Fin.last (n + 2))) :=
  HornOutsideIntervals.homMap f hi₀ hiₙ (vertex b) (Fin.last (n + 2)) (Fin.le_last _)
    (Or.inl (vertex_ne_zero b))

/-- For an inner horn, compose the two short-interval Hom maps on the positive face at b. -/
def positiveMap (b : Interior.{u} n) :
    (CompositionFace.positive (ULift.up.{u} (0 : Fin (n + 3))) b.val (ULift.up.{u} (Fin.last
      (n + 2))) : SSet.{u}) ⟶
      (HornFaces.object f 0 ⟶[SSet.{u}] HornFaces.object f (Fin.last (n + 2))) :=
  (CompositionFace.positiveIso (ULift.up 0) b.val (ULift.up (Fin.last (n + 2)))).inv ≫
    (leftMap f hi₀ hiₙ b ⊗ₘ rightMap f hi₀ hiₙ b) ≫
      eComp SSet.{u} (HornFaces.object f 0) (HornFaces.object f (vertex b))
        (HornFaces.object f (Fin.last (n + 2)))

/-- The positive-face chart sends the horn map to the enriched composite of its two short-interval
maps.
-/
theorem positiveMap_readback (b : Interior.{u} n) :
    (CompositionFace.positiveIso (ULift.up 0) b.val (ULift.up (Fin.last (n + 2)))).hom ≫
      positiveMap f hi₀ hiₙ b =
      (leftMap f hi₀ hiₙ b ⊗ₘ rightMap f hi₀ hiₙ b) ≫
        eComp SSet.{u} (HornFaces.object f 0) (HornFaces.object f (vertex b))
          (HornFaces.object f (Fin.last
          (n + 2))) := by
  let E := CompositionFace.positiveIso (ULift.up 0) b.val (ULift.up (Fin.last (n + 2)))
  let M := (leftMap f hi₀ hiₙ b ⊗ₘ rightMap f hi₀ hiₙ b) ≫
    eComp SSet.{u} (HornFaces.object f 0) (HornFaces.object f (vertex b)) (HornFaces.object
      f (Fin.last (n + 2)))
  exact (Category.assoc E.hom E.inv M).symm.trans
    ((congrArg (fun h => h ≫ M) E.hom_inv_id).trans (Category.id_comp _))

/-- Deleting an interior vertex preserves the first endpoint. -/
theorem source_zero (k : Interior.{u} n) : (vertex k).succAbove (0 : Fin (n + 2)) = 0 :=
  Fin.succAbove_ne_zero_zero (vertex_ne_zero k)

/-- Deleting an interior vertex preserves the last endpoint. -/
theorem target_last (k : Interior.{u} n) : (vertex k).succAbove (Fin.last (n + 1)) =
  Fin.last (n + 2) :=
  Fin.succAbove_ne_last_last (vertex_ne_last k)

/-- The path nerve of the ordinal face is isomorphic to the negative outer face omitting k. -/
def negativeChart (k : Interior.{u} n) :
    nerve (SimplicialThickening.Path (ULift.up.{u} (0 : Fin (n + 2))) (ULift.up.{u}
      (Fin.last (n + 1)))) ≅
      HomBoxDecomposition.negative (ULift.up 0) k.val (ULift.up (Fin.last (n + 2))) :=
  OrdinalFace.negativeIso (vertex k) (ULift.up 0) (ULift.up (Fin.last (n + 1))) ≪≫
    eqToIso (congrArg₂ (fun a b : ULift.{u} (Fin (n + 3)) =>
      (HomBoxDecomposition.negative a k.val b : SSet.{u}))
      (ULift.ext (source_zero k)) (ULift.ext (target_last k)))

/-- If the horn retains the face at k, extract its negative outer Hom map through the ordinal chart.
-/
def negativeMap (k : Interior.{u} n) (hk : vertex k ≠ i) :
    (HomBoxDecomposition.negative (ULift.up 0) k.val (ULift.up (Fin.last (n + 2))) : SSet.{u}) ⟶
      (HornFaces.object f 0 ⟶[SSet.{u}] HornFaces.object f (Fin.last (n + 2))) :=
  (negativeChart k).inv ≫ HornHomFaces.retargetMap (HornFaces.faceFunctor f (vertex k) hk)
    (.mk (ULift.up 0)) (.mk (ULift.up (Fin.last (n + 1))))
    ((HornFaces.faceFunctor_obj f (vertex k) hk (.mk (ULift.up 0))).trans
      (congrArg (HornFaces.object f) (source_zero k)))
    ((HornFaces.faceFunctor_obj f (vertex k) hk (.mk (ULift.up (Fin.last (n + 1))))).trans
      (congrArg (HornFaces.object f) (target_last k)))

/-- The negative chart followed by its horn Hom map is the retained face functor’s Hom map after
endpoint transport.
-/
theorem negativeMap_readback (k : Interior.{u} n) (hk : vertex k ≠ i) :
    (negativeChart k).hom ≫ negativeMap f k hk =
      HornHomFaces.retargetMap (HornFaces.faceFunctor f (vertex k) hk)
        (.mk (ULift.up 0)) (.mk (ULift.up (Fin.last (n + 1))))
        ((HornFaces.faceFunctor_obj f (vertex k) hk (.mk (ULift.up 0))).trans
          (congrArg (HornFaces.object f) (source_zero k)))
        ((HornFaces.faceFunctor_obj f (vertex k) hk (.mk (ULift.up (Fin.last (n + 1))))).trans
          (congrArg (HornFaces.object f) (target_last k))) := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h => h ≫ _) (negativeChart k).hom_inv_id).trans (Category.id_comp _))

/-- For an inner horn, the Hom map on each positive or retained negative face. -/
def maps : (x : Index.{u} i) → (face i x : SSet.{u}) ⟶
    (HornFaces.object f 0 ⟶[SSet.{u}] HornFaces.object f (Fin.last (n + 2)))
  | .inl b => positiveMap f hi₀ hiₙ b
  | .inr k => negativeMap f k.val k.property

end CategoryTheory.CoherentRealization.HornBoxFaces
