/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.TopPair.HomotopyEquiv
public import MathlibExt.Topology.Category.TopPair.Range

/-! # Closure of the marked subspace and homotopy equivalence of pairs

Closing the marked subspace does not change the ambient map or the ambient homotopy.
The homotopy type of the closure gives an obstruction invisible to the separate
homotopy types of ambient and marked spaces.
-/

public noncomputable section
open CategoryTheory Set Topology ContinuousMap
universe u
namespace TopPair.ClosedMark

abbrev mark (P : TopPair.{u}) : Set P.fst := closure (range P.map)
abbrev obj (P : TopPair.{u}) : TopPair.{u} := TopPair.ofSubset (X := P.fst) (mark P)

variable {P Q : TopPair.{u}}
private theorem ranges (f : P ⟶ Q) : MapsTo (Hom.fst f) (range P.map) (range Q.map) := by
  rintro _ ⟨x, rfl⟩; exact ⟨Hom.snd f x, ConcreteCategory.congr_hom f.w x⟩

private theorem ext_fst {f g : P ⟶ Q} (h : Hom.fst f = Hom.fst g) : f = g := by
  apply MorphismProperty.Arrow.Hom.ext _ h
  apply (cancel_mono Q.map).mp
  exact f.w.trans ((congrArg (P.map ≫ ·) h).trans g.w.symm)

def closeMap (f : P ⟶ Q) : obj P ⟶ obj Q :=
  TopPair.ofHom (X := obj P) (Y := obj Q) (@Hom.fst P Q f)
    (AlgebraicTopology.subspaceMap (@Hom.fst P Q f)
      ((ranges f).closure (Hom.fst f).hom.continuous)) rfl

/-- **Closing the marked subspace of a topological pair is functorial.** Replace
$(X,A)$ by $(X,\overline A)$. A map of pairs induces one between these closed pairs
by the same ambient map, restricted to the closures on the marked spaces.

Source: Derived here from the closure observation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 27(b), p. 133. -/
@[expose] def closureFunctor : TopPair.{u} ⥤ TopPair.{u} where
  obj := obj
  map := closeMap
  map_id _ := by rfl
  map_comp _ _ := by rfl

@[simp] theorem map_fst (f : P ⟶ Q) : Hom.fst (closureFunctor.map f) = Hom.fst f := by rfl
@[simp] theorem map_snd_apply (f : P ⟶ Q) (x : mark P) :
    (Hom.snd (closureFunctor.map f) x).val = Hom.fst f x.val := by rfl

private def includeMark (P : TopPair) : P ⟶ obj P :=
  TopPair.ofHom (𝟙 P.fst) (TopCat.ofHom ⟨fun x ↦ ⟨P.map x, subset_closure (mem_range_self x)⟩,
    P.map.hom.continuous.subtype_mk _⟩) rfl

def inclusion : 𝟭 TopPair.{u} ⟶ closureFunctor where
  app := includeMark
  naturality _ _ _ := ext_fst rfl

@[simp] theorem inclusion_fst (P : TopPair) : Hom.fst (inclusion.app P) = 𝟙 P.fst := by rfl

/-- **Unique extension of pair maps into a closed marked subspace.** If $B$ is closed
in $Y$, a map $(X,A)\to(Y,B)$ factors uniquely through $(X,\overline A)$. This
changes neither the ambient source nor the ambient function and needs no separation
assumption on either space.

Source: Derived here for the closure construction suggested in the problem posed as an
exercise in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.1, Exercise 27(b), p. 133. -/
theorem existsUnique_extension (hQ : IsClosed (range Q.map)) (f : P ⟶ Q) :
    ∃! g : obj P ⟶ Q, inclusion.app P ≫ g = f := by
  let a := Hom.fst f
  let b := AlgebraicTopology.subspaceMap a ((ranges f).closure_left a.hom.continuous hQ)
  let g : obj P ⟶ Q := (TopPair.ofHom (Y := rangePair Q) a b rfl) ≫ (rangeIso Q).inv
  refine ⟨g, ext_fst rfl, fun z hz ↦ ext_fst ?_⟩
  exact congrArg (@Hom.fst P Q) hz

/-- **The closure inclusion is an isomorphism precisely for a closed marked subspace.**
The canonical map $(X,A)\to(X,\overline A)$ is an isomorphism of topological pairs
if and only if the image of $A$ is already closed in $X$.

Source: Derived here for the construction in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 27(b), p. 133. -/
theorem inclusion_isIso_iff (P : TopPair.{u}) :
    IsIso (inclusion.app P) ↔ IsClosed (range P.map) := by
  constructor
  · intro h; apply isClosed_of_closure_subset; intro x hx
    let y : mark P := ⟨x, hx⟩
    refine ⟨Hom.snd (inv (inclusion.app P)) y, ?_⟩
    have e := congrArg (fun f : obj P ⟶ obj P ↦ (Hom.snd f y).val)
      (IsIso.inv_hom_id (inclusion.app P))
    exact e
  · intro h
    obtain ⟨r, hr, _⟩ := existsUnique_extension h (𝟙 P)
    refine ⟨r, hr, ext_fst ?_⟩
    have e := congrArg (@Hom.fst P P) hr
    exact e

private lemma track_marks {f g : P ⟶ Q} (H : Homotopy f g) (t : unitInterval) :
    MapsTo (fun x ↦ H.fst (t, x)) (mark P) (mark Q) := by
  apply Set.MapsTo.closure _ (H.fst.continuous.comp (continuous_const.prodMk continuous_id))
  rintro _ ⟨a, rfl⟩
  exact ⟨H.snd (t, a), (H.w_apply' a t).symm⟩

/-- **Pair homotopies restrict to homotopies on the closures.** At each time the ambient
map of a homotopy of pairs carries the closure of the marked source into the closure of
the marked target. Restriction gives a continuous homotopy of pairs with these markings.

Source: The closure observation is suggested in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 27(b), p. 133. -/
def onHomotopy {f g : P ⟶ Q} (H : Homotopy f g) :
    Homotopy (closureFunctor.map f) (closureFunctor.map g) where
  fst := H.fst
  snd := {
    toFun := fun p ↦ ⟨H.fst (p.1, p.2.val), track_marks H p.1 p.2.property⟩
    continuous_toFun :=
      (H.fst.continuous.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _
    map_zero_left x := Subtype.ext (H.fst.apply_zero x.val)
    map_one_left x := Subtype.ext (H.fst.apply_one x.val) }
  w := rfl

/-- **An equivalence of pairs induces an equivalence after closing the marked subspaces.**
If $(X,A)$ and $(Y,B)$ are homotopy equivalent as pairs, then so are
$(X,\overline A)$ and $(Y,\overline B)$, with the same maps on the ambient spaces.

Source: This observation is suggested in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 27(b), p. 133. -/
def onEquiv (e : TopPair.HomotopyEquiv P Q) : TopPair.HomotopyEquiv (obj P) (obj Q) where
  hom := closureFunctor.map e.hom
  inv := closureFunctor.map e.inv
  homotopyHomInvId := by
    have h := onHomotopy e.homotopyHomInvId
    rw [closureFunctor.map_comp, closureFunctor.map_id] at h; exact h
  homotopyInvHomId := by
    have h := onHomotopy e.homotopyInvHomId
    rw [closureFunctor.map_comp, closureFunctor.map_id] at h; exact h

def markedEquiv (e : TopPair.HomotopyEquiv P Q) : mark P ≃ₕ mark Q where
  toFun := (Hom.snd (onEquiv e).hom).hom
  invFun := (Hom.snd (onEquiv e).inv).hom
  left_inv := ⟨(onEquiv e).homotopyHomInvId.snd⟩
  right_inv := ⟨(onEquiv e).homotopyInvHomId.snd⟩

/-- **A closed marking versus a dense marking.** If equivalent pairs have a closed
marked subspace on the source and a dense marked subspace on the target, then the
marked source is homotopy equivalent to the entire ambient target.

Source: Derived here from the obstruction suggested in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.1, Exercise 27(b), p. 133. -/
def closedDenseEquiv (e : TopPair.HomotopyEquiv P Q) (hP : IsClosed (range P.map))
    (hQ : DenseRange Q.map) : P.snd ≃ₕ Q.fst :=
  (P.isEmbedding_map.toHomeomorph.trans (.setCongr hP.closure_eq.symm)).toHomotopyEquiv.trans <|
    (markedEquiv e).trans <|
      ((Homeomorph.setCongr hQ.closure_eq).trans (Homeomorph.Set.univ _)).toHomotopyEquiv

@[simp] theorem onHomotopy_mark_apply {f g : P ⟶ Q} (H : Homotopy f g)
    (t : unitInterval) (x : mark P) :
    ((onHomotopy H).snd (t, x)).val = H.fst (t, x.val) := by rfl

@[simp] theorem markedEquiv_apply (e : TopPair.HomotopyEquiv P Q) (x : mark P) :
    (markedEquiv e x).val = Hom.fst e.hom x.val := by rfl

/-- **Closing the source preserves pair-homotopy classes into a closed marking.**
Suppose the target marking is closed. Two maps out of the closed source pair are
homotopic as pair maps exactly when their restrictions to the original marking are.

Source: Derived here from the closure observation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 27(b), p. 133. -/
theorem homotopy_extension_iff (hQ : IsClosed (range Q.map)) (f g : obj P ⟶ Q) :
    Nonempty (Homotopy (inclusion.app P ≫ f) (inclusion.app P ≫ g)) ↔ Nonempty (Homotopy f g) := by
  constructor
  · rintro ⟨H⟩
    obtain ⟨r, hr, _⟩ := existsUnique_extension hQ (𝟙 Q)
    have eq (k : obj P ⟶ Q) : closureFunctor.map (inclusion.app P ≫ k) ≫ r = k := by
      have rf : @Hom.fst (obj Q) Q r = 𝟙 Q.fst := congrArg (@Hom.fst Q Q) hr
      apply ext_fst
      change (@Hom.fst (obj P) Q k) ≫ (@Hom.fst (obj Q) Q r) = @Hom.fst (obj P) Q k
      rw [rf, Category.comp_id]
    have h := (Homotopy.refl r).comp (onHomotopy H)
    exact (congrArg₂ (fun a b : obj P ⟶ Q ↦ Nonempty (Homotopy a b)) (eq f) (eq g)).mp ⟨h⟩
  · rintro ⟨H⟩; exact ⟨H.comp (Homotopy.refl _)⟩

end TopPair.ClosedMark
