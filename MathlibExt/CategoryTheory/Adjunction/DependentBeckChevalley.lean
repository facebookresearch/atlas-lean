/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
/-
Adapted from
`SyntheticGeometry/CategoryTheory/Adjunction/DependentBeckChevalley.lean`
in SyntheticGeometry (Apache License 2.0). Original author: @toskua.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism
public import MathlibExt.CategoryTheory.Adjunction.MateUniqueness

/-!
# Beck--Chevalley for dependent products

For a pullback square

```
X' --i--> X
 |         |
 f'        f
 |         |
 v         v
Y' --g--> Y,
```

this file constructs the canonical base-change isomorphisms

```
f* g₊ ≅ i₊ f'*
g* Π_f ≅ Π_f' i*.
```

The first statement is proved directly from the universal property of pullbacks.  The second is
then obtained by uniqueness of right adjoints.  In particular, its proof does not unfold any
concrete implementation of dependent products.

The contravariant comparison between the two iterated pullbacks needs only a commutative square.
All pullback hypotheses are local to the indicated arrows; the two vertical arrows must be
exponentiable only for the dependent-product statements.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.DependentBeckChevalley

universe v u

variable {C : Type u} [Category.{v} C]
variable {X' X Y' Y : C} {i : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

section LeftBaseChange

variable [HasPullbacksAlong f]

/-- The map from the pullback of `E ⟶ Y' ⟶ Y` along `f` to the pullback object `X'`. -/
def baseChangeLift (h : IsPullback i f' f g) (E : Over Y') :
    pullback (E.hom ≫ g) f ⟶ X' :=
  h.lift (pullback.snd (E.hom ≫ g) f)
    (pullback.fst (E.hom ≫ g) f ≫ E.hom) (by
      simpa only [Category.assoc] using
        (pullback.condition :
          pullback.fst (E.hom ≫ g) f ≫ (E.hom ≫ g) =
            pullback.snd (E.hom ≫ g) f ≫ f).symm)

@[reassoc (attr := simp)]
theorem baseChangeLift_i (h : IsPullback i f' f g) (E : Over Y') :
    baseChangeLift h E ≫ i = pullback.snd (E.hom ≫ g) f :=
  h.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem baseChangeLift_f' (h : IsPullback i f' f g) (E : Over Y') :
    baseChangeLift h E ≫ f' =
      pullback.fst (E.hom ≫ g) f ≫ E.hom :=
  h.lift_snd _ _ _

/-- The source presentation of left base change is a pullback of `E.hom` along `f'`.
This is pullback cancellation for the original Cartesian square. -/
theorem leftBCSourceIsPullback
    (h : IsPullback i f' f g) (E : Over Y') :
    IsPullback (pullback.fst (E.hom ≫ g) f) (baseChangeLift h E) E.hom f' :=
  (IsPullback.of_right' (IsPullback.of_hasPullback (E.hom ≫ g) f).flip h).flip

variable [HasPullbacksAlong f']

/-- For a Cartesian square and `E : Over Y'`, the canonical forward map
`pullback (E.hom ≫ g) f ⟶ pullback E.hom f'` between the two limit-chosen pullback objects.
It preserves the projection to `E.left` and sends the other projection to `baseChangeLift h E`. -/
def leftBCHom (h : IsPullback i f' f g) (E : Over Y') :
    pullback (E.hom ≫ g) f ⟶ pullback E.hom f' :=
  ((leftBCSourceIsPullback h E).isoIsPullback E.left X'
    (IsPullback.of_hasPullback E.hom f')).hom

@[reassoc (attr := simp)]
theorem leftBCHom_fst (h : IsPullback i f' f g) (E : Over Y') :
    leftBCHom h E ≫ pullback.fst E.hom f' =
      pullback.fst (E.hom ≫ g) f :=
  IsPullback.isoIsPullback_hom_fst E.left X'
    (leftBCSourceIsPullback h E) (IsPullback.of_hasPullback E.hom f')

@[reassoc (attr := simp)]
theorem leftBCHom_snd (h : IsPullback i f' f g) (E : Over Y') :
    leftBCHom h E ≫ pullback.snd E.hom f' = baseChangeLift h E :=
  IsPullback.isoIsPullback_hom_snd E.left X'
    (leftBCSourceIsPullback h E) (IsPullback.of_hasPullback E.hom f')

/-- For a Cartesian square and `E : Over Y'`, the canonical inverse map
`pullback E.hom f' ⟶ pullback (E.hom ≫ g) f` between the two limit-chosen pullback objects.
Its projections are `pullback.fst E.hom f'` and `pullback.snd E.hom f' ≫ i`. -/
def leftBCInv (h : IsPullback i f' f g) (E : Over Y') :
    pullback E.hom f' ⟶ pullback (E.hom ≫ g) f :=
  ((leftBCSourceIsPullback h E).isoIsPullback E.left X'
    (IsPullback.of_hasPullback E.hom f')).inv

@[reassoc (attr := simp)]
theorem leftBCInv_fst (h : IsPullback i f' f g) (E : Over Y') :
    leftBCInv h E ≫ pullback.fst (E.hom ≫ g) f = pullback.fst E.hom f' :=
  IsPullback.isoIsPullback_inv_fst E.left X'
    (leftBCSourceIsPullback h E) (IsPullback.of_hasPullback E.hom f')

@[reassoc (attr := simp)]
theorem leftBCInv_snd (h : IsPullback i f' f g) (E : Over Y') :
    leftBCInv h E ≫ pullback.snd (E.hom ≫ g) f =
      pullback.snd E.hom f' ≫ i := by
  rw [← baseChangeLift_i h E, ← Category.assoc]
  exact congrArg (· ≫ i) (IsPullback.isoIsPullback_inv_snd E.left X'
    (leftBCSourceIsPullback h E) (IsPullback.of_hasPullback E.hom f'))

@[reassoc (attr := simp)]
theorem overPullbackMap_fst {A B : Over Y} (k : A ⟶ B) :
    ((Over.pullback f).map k).left ≫ pullback.fst B.hom f =
      pullback.fst A.hom f ≫ k.left :=
  pullback.lift_fst _ _ _

/-- For a Cartesian square and `E : Over Y'`, the objectwise isomorphism
`pullback (E.hom ≫ g) f ≅ pullback E.hom f'`. These are Mathlib's limit-chosen pullback
objects; the isomorphism has forward map `leftBCHom h E` and inverse `leftBCInv h E`. -/
def leftBCIso (h : IsPullback i f' f g) (E : Over Y') :
    pullback (E.hom ≫ g) f ≅ pullback E.hom f' :=
  (leftBCSourceIsPullback h E).isoIsPullback E.left X'
    (IsPullback.of_hasPullback E.hom f')

/-- For a Cartesian square and `E : Over Y'`, the comparison in `Over X` between
`(Over.map g ⋙ Over.pullback f).obj E` and `(Over.pullback f' ⋙ Over.map i).obj E` is an
isomorphism. Its underlying objectwise isomorphism is `leftBCIso h E`, using limit-chosen
pullbacks along `f` and `f'`. -/
def leftBCApp (h : IsPullback i f' f g) (E : Over Y') :
    ((Over.map g ⋙ Over.pullback f).obj E) ≅
      ((Over.pullback f' ⋙ Over.map i).obj E) :=
  Over.isoMk (leftBCIso h E) (show
      leftBCHom h E ≫ pullback.snd E.hom f' ≫ i =
        pullback.snd (E.hom ≫ g) f from
    (leftBCHom_snd_assoc h E i).trans (baseChangeLift_i h E))

/-- A Cartesian square gives the natural isomorphism
`Over.map g ⋙ Over.pullback f ≅ Over.pullback f' ⋙ Over.map i` from `Over Y'` to `Over X`.
The pullback functors are Mathlib's limit-chosen ones, and its component at `E` is `leftBCApp h E`.
No exponentiability or left adjointness of the pullback functors is required. -/
def leftBC (h : IsPullback i f' f g) :
    Over.map g ⋙ Over.pullback f ≅ Over.pullback f' ⋙ Over.map i :=
  NatIso.ofComponents (leftBCApp h) (by
    intro A B k
    let kf := ((Over.pullback f).map ((Over.map g).map k)).left
    let kf' := ((Over.pullback f').map k).left
    have hkf_fst : kf ≫ pullback.fst (B.hom ≫ g) f =
        pullback.fst (A.hom ≫ g) f ≫ k.left := by
      simpa only [kf, Over.map_map_left, Over.map_obj_left,
        Over.map_obj_hom] using
        overPullbackMap_fst (f := f) ((Over.map g).map k)
    have hkf_snd : kf ≫ pullback.snd (B.hom ≫ g) f =
        pullback.snd (A.hom ≫ g) f := by
      simpa only [kf, Over.map_obj_left, Over.map_obj_hom, Over.pullback_obj_hom] using
        Over.w ((Over.pullback f).map ((Over.map g).map k))
    have hkf'_fst : kf' ≫ pullback.fst B.hom f' =
        pullback.fst A.hom f' ≫ k.left :=
      overPullbackMap_fst (f := f') k
    have hright_fst :
        (leftBCHom h A ≫ kf') ≫ pullback.fst B.hom f' =
          pullback.fst (A.hom ≫ g) f ≫ k.left := by
      exact (Category.assoc _ _ _).trans <|
        (congrArg (fun q ↦ leftBCHom h A ≫ q) hkf'_fst).trans
          (leftBCHom_fst_assoc h A k.left)
    have hfst :
        (kf ≫ leftBCHom h B) ≫ pullback.fst B.hom f' =
          (leftBCHom h A ≫ kf') ≫ pullback.fst B.hom f' := by
      exact (Category.assoc _ _ _).trans <|
        (congrArg (fun q ↦ kf ≫ q) (leftBCHom_fst h B)).trans <|
          hkf_fst.trans hright_fst.symm
    have hsnd_i :
        ((kf ≫ leftBCHom h B) ≫ pullback.snd B.hom f') ≫ i =
          ((leftBCHom h A ≫ kf') ≫ pullback.snd B.hom f') ≫ i := by
      calc
        ((kf ≫ leftBCHom h B) ≫ pullback.snd B.hom f') ≫ i =
            kf ≫ (leftBCHom h B ≫ pullback.snd B.hom f' ≫ i) := by
          simp only [Category.assoc]
        _ = kf ≫ (baseChangeLift h B ≫ i) :=
          congrArg (fun q ↦ kf ≫ q) (leftBCHom_snd_assoc h B i)
        _ = kf ≫ pullback.snd (B.hom ≫ g) f :=
          congrArg (fun q ↦ kf ≫ q) (baseChangeLift_i h B)
        _ = pullback.snd (A.hom ≫ g) f := hkf_snd
        _ = leftBCHom h A ≫ pullback.snd A.hom f' ≫ i :=
          ((leftBCHom_snd_assoc h A i).trans (baseChangeLift_i h A)).symm
        _ = leftBCHom h A ≫ (kf' ≫ pullback.snd B.hom f' ≫ i) :=
          congrArg (fun q ↦ leftBCHom h A ≫ q)
            (Over.w_assoc ((Over.pullback f').map k) i).symm
        _ = ((leftBCHom h A ≫ kf') ≫ pullback.snd B.hom f') ≫ i := by
          simp only [Category.assoc]
    have hcondition {Z : C} (q : Z ⟶ pullback B.hom f') :
        (q ≫ pullback.snd B.hom f') ≫ f' =
          (q ≫ pullback.fst B.hom f') ≫ B.hom := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (fun r ↦ q ≫ r)
        (pullback.condition :
          pullback.fst B.hom f' ≫ B.hom =
            pullback.snd B.hom f' ≫ f').symm
    apply Over.OverMorphism.ext
    change kf ≫ leftBCHom h B = leftBCHom h A ≫ kf'
    apply pullback.hom_ext
    · exact hfst
    · apply h.hom_ext
      · exact hsnd_i
      · exact (hcondition (kf ≫ leftBCHom h B)).trans <|
          (congrArg (fun q ↦ q ≫ B.hom) hfst).trans
            (hcondition (leftBCHom h A ≫ kf')).symm)

end LeftBaseChange

section PullbackSquare

variable [HasPullbacksAlong f] [HasPullbacksAlong f']
  [HasPullbacksAlong g] [HasPullbacksAlong i]

/-- For a commutative square and `E : Over Y`, the canonical map
`pullback (pullback.snd E.hom f) i ⟶ pullback (pullback.snd E.hom g) f'`.
It uses the limit-chosen pullbacks and preserves the composite projection to `E.left` and the
projection to `X'`. Its mate is considered separately under the Cartesian-square hypothesis. -/
def pullbackSquareHom (h : CommSq i f' f g) (E : Over Y) :
    pullback (pullback.snd E.hom f) i ⟶
      pullback (pullback.snd E.hom g) f' :=
  pullback.lift
    (pullback.lift
      (pullback.fst (pullback.snd E.hom f) i ≫ pullback.fst E.hom f)
      (pullback.snd (pullback.snd E.hom f) i ≫ f') (by
        simp only [Category.assoc]
        rw [pullback.condition]
        simp only [← Category.assoc]
        rw [pullback.condition]
        simpa only [Category.assoc] using congrArg
          (fun q ↦ pullback.snd (pullback.snd E.hom f) i ≫ q) h.w))
    (pullback.snd (pullback.snd E.hom f) i)
    (pullback.lift_snd _ _ _)

/-- For a commutative square and `E : Over Y`, the inverse canonical map
`pullback (pullback.snd E.hom g) f' ⟶ pullback (pullback.snd E.hom f) i`.
The two iterated pullbacks are limit-chosen; the map preserves the composite projection to
`E.left` and the projection to `X'`. -/
def pullbackSquareInv (h : CommSq i f' f g) (E : Over Y) :
    pullback (pullback.snd E.hom g) f' ⟶
      pullback (pullback.snd E.hom f) i :=
  pullback.lift
    (pullback.lift
      (pullback.fst (pullback.snd E.hom g) f' ≫ pullback.fst E.hom g)
      (pullback.snd (pullback.snd E.hom g) f' ≫ i) (by
        simp only [Category.assoc]
        rw [pullback.condition]
        simp only [← Category.assoc]
        rw [pullback.condition]
        simpa only [Category.assoc] using congrArg
          (fun q ↦ pullback.snd (pullback.snd E.hom g) f' ≫ q) h.w.symm))
    (pullback.snd (pullback.snd E.hom g) f')
    (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
theorem pullbackSquareHom_fst_fst (h : CommSq i f' f g) (E : Over Y) :
    pullbackSquareHom h E ≫ pullback.fst (pullback.snd E.hom g) f' ≫
        pullback.fst E.hom g =
      pullback.fst (pullback.snd E.hom f) i ≫ pullback.fst E.hom f := by
  simp [pullbackSquareHom]

@[reassoc (attr := simp)]
theorem pullbackSquareHom_fst_snd (h : CommSq i f' f g) (E : Over Y) :
    pullbackSquareHom h E ≫ pullback.fst (pullback.snd E.hom g) f' ≫
        pullback.snd E.hom g =
      pullback.snd (pullback.snd E.hom f) i ≫ f' := by
  unfold pullbackSquareHom
  rw [pullback.lift_fst_assoc, pullback.lift_snd]

@[reassoc (attr := simp)]
theorem pullbackSquareHom_snd (h : CommSq i f' f g) (E : Over Y) :
    pullbackSquareHom h E ≫ pullback.snd (pullback.snd E.hom g) f' =
      pullback.snd (pullback.snd E.hom f) i := by
  simp [pullbackSquareHom]

@[reassoc (attr := simp)]
theorem pullbackSquareInv_fst_fst (h : CommSq i f' f g) (E : Over Y) :
    pullbackSquareInv h E ≫ pullback.fst (pullback.snd E.hom f) i ≫
        pullback.fst E.hom f =
      pullback.fst (pullback.snd E.hom g) f' ≫ pullback.fst E.hom g := by
  simp [pullbackSquareInv]

@[reassoc (attr := simp)]
theorem pullbackSquareInv_fst_snd (h : CommSq i f' f g) (E : Over Y) :
    pullbackSquareInv h E ≫ pullback.fst (pullback.snd E.hom f) i ≫
        pullback.snd E.hom f =
      pullback.snd (pullback.snd E.hom g) f' ≫ i := by
  unfold pullbackSquareInv
  rw [pullback.lift_fst_assoc, pullback.lift_snd]

@[reassoc (attr := simp)]
theorem pullbackSquareInv_snd (h : CommSq i f' f g) (E : Over Y) :
    pullbackSquareInv h E ≫ pullback.snd (pullback.snd E.hom f) i =
      pullback.snd (pullback.snd E.hom g) f' := by
  simp [pullbackSquareInv]

theorem pullbackSquareHom_inv (h : CommSq i f' f g) (E : Over Y) :
    pullbackSquareHom h E ≫ pullbackSquareInv h E = 𝟙 _ := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullbackSquareInv_fst_fst,
        pullbackSquareHom_fst_fst, Category.id_comp]
    · have q := congrArg (fun k ↦ pullbackSquareHom h E ≫ k)
          (pullbackSquareInv_fst_snd h E)
      have q' := q.trans (pullbackSquareHom_snd_assoc h E i)
      simp only [Category.assoc, Category.id_comp]
      exact q'.trans
        (pullback.condition :
          pullback.fst (pullback.snd E.hom f) i ≫ pullback.snd E.hom f =
            pullback.snd (pullback.snd E.hom f) i ≫ i).symm
  · have q := congrArg (fun k ↦ pullbackSquareHom h E ≫ k)
        (pullbackSquareInv_snd h E)
    have q' := q.trans (pullbackSquareHom_snd h E)
    simpa only [Category.assoc, Category.id_comp] using q'

theorem pullbackSquareInv_hom (h : CommSq i f' f g) (E : Over Y) :
    pullbackSquareInv h E ≫ pullbackSquareHom h E = 𝟙 _ := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullbackSquareHom_fst_fst,
        pullbackSquareInv_fst_fst, Category.id_comp]
    · have q := congrArg (fun k ↦ pullbackSquareInv h E ≫ k)
          (pullbackSquareHom_fst_snd h E)
      have q' := q.trans (pullbackSquareInv_snd_assoc h E f')
      simp only [Category.assoc, Category.id_comp]
      exact q'.trans
        (pullback.condition :
          pullback.fst (pullback.snd E.hom g) f' ≫ pullback.snd E.hom g =
            pullback.snd (pullback.snd E.hom g) f' ≫ f').symm
  · have q := congrArg (fun k ↦ pullbackSquareInv h E ≫ k)
        (pullbackSquareHom_snd h E)
    have q' := q.trans (pullbackSquareInv_snd h E)
    simpa only [Category.assoc, Category.id_comp] using q'

/-- For a commutative square and `E : Over Y`, the isomorphism in `Over X'` between
`(Over.pullback f ⋙ Over.pullback i).obj E` and
`(Over.pullback g ⋙ Over.pullback f').obj E`. Its underlying forward and inverse maps are
`pullbackSquareHom h E` and `pullbackSquareInv h E` on the limit-chosen pullback objects. -/
def pullbackSquareApp (h : CommSq i f' f g) (E : Over Y) :
    ((Over.pullback f ⋙ Over.pullback i).obj E) ≅
      ((Over.pullback g ⋙ Over.pullback f').obj E) :=
  Over.isoMk
    { hom := pullbackSquareHom h E
      inv := pullbackSquareInv h E
      hom_inv_id := pullbackSquareHom_inv h E
      inv_hom_id := pullbackSquareInv_hom h E }
    (pullbackSquareHom_snd h E)

/-- A commutative square gives the natural isomorphism
`Over.pullback f ⋙ Over.pullback i ≅ Over.pullback g ⋙ Over.pullback f'` from `Over Y` to
`Over X'`. These four pullback functors are limit-chosen, and the component at `E` is
`pullbackSquareApp h E`. Commutativity suffices without a Cartesian-square hypothesis. -/
def pullbackSquare (h : CommSq i f' f g) :
    Over.pullback f ⋙ Over.pullback i ≅
      Over.pullback g ⋙ Over.pullback f' :=
  NatIso.ofComponents (pullbackSquareApp h) (by
    intro E F k
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · have hHF :
            pullbackSquareHom h F ≫ pullback.fst (pullback.snd F.hom g) f' ≫
                pullback.fst F.hom g =
              pullback.fst (pullback.snd F.hom f) i ≫
                pullback.fst F.hom f := by
            simpa only [Functor.id_obj] using pullbackSquareHom_fst_fst
              (i := i) (f' := f') (f := f) (g := g) h F
        dsimp [pullbackSquareApp]
        slice_lhs 2 4 => erw [hHF]
        simp [Category.assoc]
      · have hHF :
            pullbackSquareHom h F ≫ pullback.fst (pullback.snd F.hom g) f' ≫
                pullback.snd F.hom g =
              pullback.snd (pullback.snd F.hom f) i ≫ f' := by
            simpa only [Functor.id_obj] using pullbackSquareHom_fst_snd
              (i := i) (f' := f') (f := f) (g := g) h F
        dsimp [pullbackSquareApp]
        slice_lhs 2 4 => erw [hHF]
        simp [Category.assoc]
    · have hHF :
          pullbackSquareHom h F ≫ pullback.snd (pullback.snd F.hom g) f' =
            pullback.snd (pullback.snd F.hom f) i := by
          simpa only [Functor.id_obj] using pullbackSquareHom_snd
            (i := i) (f' := f') (f := f) (g := g) h F
      dsimp [pullbackSquareApp]
      slice_lhs 2 3 => erw [hHF]
      simp [Category.assoc])

end PullbackSquare

section ChosenPullbacks

variable [ChosenPullbacksAlong f] [ChosenPullbacksAlong f']

/-- A Cartesian square gives the natural isomorphism
`Over.map g ⋙ ChosenPullbacksAlong.pullback f ≅
ChosenPullbacksAlong.pullback f' ⋙ Over.map i` from `Over Y'` to `Over X`.
Both vertical pullback functors are the caller's selected ones. The objectwise components are
transported from `leftBCApp h` through the canonical comparisons with limit-chosen pullbacks. -/
noncomputable def chosenLeftBC (h : IsPullback i f' f g) :
    Over.map g ⋙ ChosenPullbacksAlong.pullback f ≅
      ChosenPullbacksAlong.pullback f' ⋙ Over.map i :=
  Functor.isoWhiskerLeft (Over.map g)
      (ChosenPullbacksAlong.pullbackIsoOverPullback f) ≪≫
    leftBC h ≪≫
      Functor.isoWhiskerRight
        (ChosenPullbacksAlong.pullbackIsoOverPullback f').symm (Over.map i)

section HorizontalPullbacks

variable [HasPullbacksAlong g] [HasPullbacksAlong i]

/-- A commutative square gives the natural isomorphism
`ChosenPullbacksAlong.pullback f ⋙ Over.pullback i ≅
Over.pullback g ⋙ ChosenPullbacksAlong.pullback f'` from `Over Y` to `Over X'`.
The vertical pullbacks along `f` and `f'` are selected by the caller; the horizontal pullbacks
along `g` and `i` are Mathlib's limit-chosen ones. -/
noncomputable def chosenPullbackSquare (h : CommSq i f' f g) :
    ChosenPullbacksAlong.pullback f ⋙ Over.pullback i ≅
      Over.pullback g ⋙ ChosenPullbacksAlong.pullback f' :=
  Functor.isoWhiskerRight
      (ChosenPullbacksAlong.pullbackIsoOverPullback f) (Over.pullback i) ≪≫
    pullbackSquare h ≪≫
      Functor.isoWhiskerLeft (Over.pullback g)
        (ChosenPullbacksAlong.pullbackIsoOverPullback f').symm

/-- For a Cartesian square, the inverse comparison with selected vertical and limit-chosen
horizontal pullbacks satisfies
`(chosenPullbackSquare h.toCommSq).inv =
mateEquiv (Over.mapPullbackAdj g) (Over.mapPullbackAdj i) (chosenLeftBC h).inv`.
Thus the actual contravariant comparison is the vertical mate of left Beck--Chevalley. -/
theorem chosenPullbackSquare_inv_eq_mate (h : IsPullback i f' f g) :
    (chosenPullbackSquare h.toCommSq).inv =
      mateEquiv (Over.mapPullbackAdj g) (Over.mapPullbackAdj i)
        (chosenLeftBC h).inv := by
  apply NatTrans.ext
  funext E
  apply ((Over.mapPullbackAdj i).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit]
  erw [mateEquiv_counit (Over.mapPullbackAdj g) (Over.mapPullbackAdj i)
    (chosenLeftBC h).inv E]
  apply Over.OverMorphism.ext
  simp only [Functor.comp_obj, Over.map_obj_left, chosenPullbackSquare, pullbackSquare,
    Iso.trans_inv, Functor.isoWhiskerLeft_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv,
    Category.assoc, NatTrans.comp_app, Functor.whiskerLeft_app, NatIso.ofComponents_inv_app,
    pullbackSquareApp, Over.pullback_obj_left, Over.pullback_obj_hom, Functor.whiskerRight_app,
    Functor.map_comp, Over.mapPullbackAdj_counit_app, Over.comp_left, Over.map_map_left,
    Over.isoMk_inv_left, Over.pullback_map_left, Over.homMk_left, limit.lift_π,
    PullbackCone.mk_pt, PullbackCone.mk_π_app, Functor.id_obj, chosenLeftBC, Over.map_obj_hom]
  have hnat :
      (((Over.pullback f).map ((Over.mapPullbackAdj g).counit.app E)).left ≫
          ((ChosenPullbacksAlong.pullbackIsoOverPullback f).inv.app E).left) =
        (((ChosenPullbacksAlong.pullbackIsoOverPullback f).inv.app
            ((Over.map g).obj ((Over.pullback g).obj E))).left ≫
          ((ChosenPullbacksAlong.pullback f).map
            ((Over.mapPullbackAdj g).counit.app E)).left) := by
    simpa only [Over.comp_left, Functor.comp_obj, Functor.id_obj] using
      congrArg (fun q ↦ q.left)
        ((ChosenPullbacksAlong.pullbackIsoOverPullback f).inv.naturality
          ((Over.mapPullbackAdj g).counit.app E))
  simp only [Over.mapPullbackAdj_counit_app] at hnat
  erw [← hnat]
  apply congrArg (fun q ↦
    ((ChosenPullbacksAlong.pullbackIsoOverPullback f').hom.app
      ((Over.pullback g).obj E)).left ≫ q)
  simp only [← Category.assoc]
  apply congrArg (fun q ↦ q ≫
    ((ChosenPullbacksAlong.pullbackIsoOverPullback f).inv.app E).left)
  apply pullback.hom_ext
  · simp [pullbackSquareInv, leftBC, leftBCApp, leftBCIso, Category.assoc]
  · rw [Category.assoc]
    erw [pullbackSquareInv_fst_snd
      (i := i) (f' := f') (f := f) (g := g) h.toCommSq E]
    rw [Category.assoc]
    have hc := Over.w ((Over.pullback f).map ((Over.mapPullbackAdj g).counit.app E))
    simp only [Over.mapPullbackAdj_counit_app, Functor.id_obj, Over.pullback_obj_hom] at hc
    rw [hc]
    change _ = leftBCInv h ((Over.pullback g).obj E) ≫
      pullback.snd (pullback.snd E.hom g ≫ g) f
    exact (leftBCInv_snd h ((Over.pullback g).obj E)).symm

/-- A Cartesian square gives an exact mate square for `Over.map g ⊣ Over.pullback g` and
`Over.map i ⊣ Over.pullback i`. Its left cell is `(chosenLeftBC h).symm`, and its right cell
is `(chosenPullbackSquare h.toCommSq).symm`, with the given vertical pullbacks selected by the
caller and the horizontal pullbacks limit-chosen. -/
def exactMateSquare (h : IsPullback i f' f g) :
    Adjunction.ExactMateSquare
      (Over.mapPullbackAdj g) (Over.mapPullbackAdj i)
      (ChosenPullbacksAlong.pullback f)
      (ChosenPullbacksAlong.pullback f') where
  left := (chosenLeftBC h).symm
  right := (chosenPullbackSquare h.toCommSq).symm
  right_hom := chosenPullbackSquare_inv_eq_mate h

variable [ExponentiableMorphism f] [ExponentiableMorphism f']

/-- For a Cartesian square and exponentiable `f` and `f'`, dependent products satisfy
`g* Π_f ≅ Π_f' i*`, namely
`ExponentiableMorphism.pushforward f ⋙ Over.pullback g ≅
Over.pullback i ⋙ ExponentiableMorphism.pushforward f'` from `Over X` to `Over Y'`.
The dependent products are right adjoints to the selected vertical pullbacks, while the
horizontal pullbacks along `g` and `i` are limit-chosen. -/
noncomputable def dependentProduct (h : IsPullback i f' f g) :
    ExponentiableMorphism.pushforward f ⋙ Over.pullback g ≅
      Over.pullback i ⋙ ExponentiableMorphism.pushforward f' := by
  let adj₁ := (Over.mapPullbackAdj g).comp
    (ExponentiableMorphism.pullbackPushforwardAdj f)
  let adj₂ := (ExponentiableMorphism.pullbackPushforwardAdj f').comp
    (Over.mapPullbackAdj i)
  exact adj₁.rightAdjointUniq (adj₂.ofNatIsoLeft (chosenLeftBC h).symm)

/-- For a Cartesian square and the selected vertical dependent-product adjunctions,
the horizontal mate of `(chosenPullbackSquare h.toCommSq).inv` equals `(dependentProduct h).hom`.
Both maps go from `Π_f ⋙ g*` to `i* ⋙ Π_f'` in Lean's functor-composition convention; the
horizontal pullbacks are limit-chosen. -/
theorem mate_chosenPullbackSquare_eq_dependentProduct_hom
    (h : IsPullback i f' f g) :
    mateEquiv
        (ExponentiableMorphism.pullbackPushforwardAdj f)
        (ExponentiableMorphism.pullbackPushforwardAdj f')
        (chosenPullbackSquare h.toCommSq).inv =
      (dependentProduct h).hom := by
  let S := exactMateSquare h
  change mateEquiv
      (ExponentiableMorphism.pullbackPushforwardAdj f)
      (ExponentiableMorphism.pullbackPushforwardAdj f') S.right.hom = _
  simpa only [dependentProduct, S, exactMateSquare] using
    S.horizontalMate_eq_rightAdjointUniq_hom
      (ExponentiableMorphism.pullbackPushforwardAdj f)
      (ExponentiableMorphism.pullbackPushforwardAdj f')
      (Over.mapPullbackAdj g) (Over.mapPullbackAdj i)

/-- For a Cartesian square and exponentiable selected vertical arrows, the horizontal mate
of `(chosenPullbackSquare h.toCommSq).inv` is invertible as a map
`ExponentiableMorphism.pushforward f ⋙ Over.pullback g ⟶
Over.pullback i ⋙ ExponentiableMorphism.pushforward f'`.
The horizontal pullbacks are limit-chosen. -/
noncomputable instance mate_chosenPullbackSquare_isIso
    (h : IsPullback i f' f g) :
    IsIso (mateEquiv
      (ExponentiableMorphism.pullbackPushforwardAdj f)
      (ExponentiableMorphism.pullbackPushforwardAdj f')
      (chosenPullbackSquare h.toCommSq).inv) :=
  (exactMateSquare h).isIso_horizontalMate
    (ExponentiableMorphism.pullbackPushforwardAdj f)
    (ExponentiableMorphism.pullbackPushforwardAdj f')

/-- For a Cartesian square and exponentiable selected vertical arrows, the horizontal mate
gives `g* Π_f ≅ Π_f' i*`, using limit-chosen horizontal pullbacks. Its forward map is
`mateEquiv (ExponentiableMorphism.pullbackPushforwardAdj f)
(ExponentiableMorphism.pullbackPushforwardAdj f') (chosenPullbackSquare h.toCommSq).inv`. -/
noncomputable def dependentProductMateIso (h : IsPullback i f' f g) :
    ExponentiableMorphism.pushforward f ⋙ Over.pullback g ≅
      Over.pullback i ⋙ ExponentiableMorphism.pushforward f' := by
  letI := mate_chosenPullbackSquare_isIso h
  exact asIso (mateEquiv
    (ExponentiableMorphism.pullbackPushforwardAdj f)
    (ExponentiableMorphism.pullbackPushforwardAdj f')
    (chosenPullbackSquare h.toCommSq).inv)

/-- For a Cartesian square and exponentiable selected vertical arrows,
`dependentProductMateIso h = dependentProduct h` as natural isomorphisms
`ExponentiableMorphism.pushforward f ⋙ Over.pullback g ≅
Over.pullback i ⋙ ExponentiableMorphism.pushforward f'`, with limit-chosen horizontal pullbacks. -/
theorem dependentProductMateIso_eq_dependentProduct (h : IsPullback i f' f g) :
    dependentProductMateIso h = dependentProduct h := by
  apply Iso.ext
  exact mate_chosenPullbackSquare_eq_dependentProduct_hom h

/-- For a Cartesian square and exponentiable selected vertical arrows,
`(dependentProductMateIso h).inv = (dependentProduct h).inv`.
These inverse natural transformations go from `Over.pullback i ⋙ Π_f'` to
`Π_f ⋙ Over.pullback g`, where the horizontal pullbacks are limit-chosen. -/
theorem dependentProductMateIso_inv_eq_dependentProduct_inv
    (h : IsPullback i f' f g) :
    (dependentProductMateIso h).inv = (dependentProduct h).inv :=
  congrArg Iso.inv (dependentProductMateIso_eq_dependentProduct h)

end HorizontalPullbacks

variable [ChosenPullbacksAlong g] [ChosenPullbacksAlong i]
  [ExponentiableMorphism f] [ExponentiableMorphism f']

/-- For a Cartesian square and exponentiable `f` and `f'`, the fully selected version of
`g* Π_f ≅ Π_f' i*` is
`ExponentiableMorphism.pushforward f ⋙ ChosenPullbacksAlong.pullback g ≅
ChosenPullbacksAlong.pullback i ⋙ ExponentiableMorphism.pushforward f'`.
All four pullback functors, including the ones to which the dependent products are right
adjoints, are the caller's selected ones. -/
noncomputable def chosenDependentProduct (h : IsPullback i f' f g) :
    ExponentiableMorphism.pushforward f ⋙ ChosenPullbacksAlong.pullback g ≅
      ChosenPullbacksAlong.pullback i ⋙ ExponentiableMorphism.pushforward f' :=
  Functor.isoWhiskerLeft (ExponentiableMorphism.pushforward f)
      (ChosenPullbacksAlong.pullbackIsoOverPullback g) ≪≫
    dependentProduct h ≪≫
      Functor.isoWhiskerRight
        (ChosenPullbacksAlong.pullbackIsoOverPullback i).symm
        (ExponentiableMorphism.pushforward f')

end ChosenPullbacks

end CategoryTheory.DependentBeckChevalley
