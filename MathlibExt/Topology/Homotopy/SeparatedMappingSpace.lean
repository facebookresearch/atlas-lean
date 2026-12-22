/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.KolmogorovReflection

/-!
# The Kolmogorov quotient of a compact-open mapping space

## References

* J. P. May,
  [*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
  Theorem 6.4 and proof, pp. 10–11.
-/

public noncomputable section

open Set Function Topology ContinuousMap
open scoped unitInterval

namespace SeparationQuotient

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **The map induced on Kolmogorov quotients.**
A continuous map sends an indistinguishability class to the class of the image of any
representative. The resulting map between the two quotient spaces is continuous.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Theorem 6.4, pp. 10–11, for finite spaces. The same construction applies to arbitrary spaces. -/
def descendMap (f : C(X, Y)) : C(SeparationQuotient X, SeparationQuotient Y) :=
  ⟨lift (mk ∘ f) (fun _ _ h => mk_eq_mk.mpr (h.map f.continuous)),
    continuous_lift (continuous_mk.comp f.continuous)⟩

@[simp] lemma descendMap_mk (f : C(X, Y)) (x : X) : descendMap f (mk x) = mk (f x) := by rfl

@[simp] lemma descendMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    descendMap (g.comp f) = (descendMap g).comp (descendMap f) := by
  ext a; obtain ⟨x, rfl⟩ := surjective_mk a; rfl

@[simp] lemma descendMap_id : descendMap (.id X) = .id (SeparationQuotient X) := by
  ext a; obtain ⟨x, rfl⟩ := surjective_mk a; rfl

private def repMap (X : Type*) [TopologicalSpace X] : C(SeparationQuotient X, X) :=
  ⟨Quotient.out, isInducing_mk.continuous_iff.mpr (by
    rw [show mk ∘ Quotient.out = @id (SeparationQuotient X) from funext Quotient.out_eq]
    exact continuous_id)⟩

private lemma mk_rep (a : SeparationQuotient X) : mk (repMap X a) = a := Quotient.out_eq a

/-- **Homotopy equivalence and uniqueness of the induced map between Kolmogorov quotients.**
The original space is homotopy equivalent to its $T_0$ quotient by the quotient projection.
For each continuous map into another space, exactly one continuous map between the two
quotients commutes with the projections.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Theorem 6.4, pp. 10–11, attributed there to McCord, for finite spaces. The result for
arbitrary spaces is derived here. -/
theorem homotopy_reflection (f : C(X, Y)) :
    (∃ e : X ≃ₕ SeparationQuotient X, ∀ x, e x = mk x) ∧
      ∃! g : C(SeparationQuotient X, SeparationQuotient Y),
        g.comp (projection X) = (projection Y).comp f := by
  refine ⟨⟨equivalenceOfSection (rightInverse_surjInv surjective_mk),
    equivalenceOfSection_apply _⟩,
    descendMap f, ContinuousMap.ext (descendMap_mk f), ?_⟩
  intro g eq; ext a; obtain ⟨x, rfl⟩ := surjective_mk a; exact DFunLike.congr_fun eq x

lemma continuous_descendMap : Continuous (descendMap (X := X) (Y := Y)) := by
  have eq : (descendMap (X := X) (Y := Y)) = fun f =>
      (projection Y).comp (f.comp (repMap X)) := by
    funext f; ext a; change descendMap f a = mk (f (repMap X a))
    exact (congrArg (descendMap f) (mk_rep a).symm).trans (descendMap_mk ..)
  rw [eq]; exact (continuous_postcomp _).comp (continuous_precomp _)

private lemma eq_descend_iff (f g : C(X, Y)) : descendMap f = descendMap g ↔ Inseparable f g := by
  rw [← ContinuousMap.inseparable_coe, inseparable_pi]; constructor
  · intro eq x; exact mk_eq_mk.mp (DFunLike.congr_fun eq (mk x))
  · intro h; ext a; obtain ⟨x, rfl⟩ := surjective_mk a; exact mk_eq_mk.mpr (h x)

/-- **Separating a compact-open mapping space is the same as mapping between the quotients.**
The Kolmogorov quotient of the space of continuous maps from $X$ to $Y$, with the
compact-open topology, is homeomorphic to the compact-open space of continuous maps
between their Kolmogorov quotients. The homeomorphism sends the class of a map to its
induced map. No compactness or separation axiom on either original space is required.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Theorem 6.4, pp. 10–11, for the map induced between finite Kolmogorov quotients. The
homeomorphism of compact-open mapping spaces is derived here. -/
def mappingHomeomorph (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    SeparationQuotient C(X, Y) ≃ₜ C(SeparationQuotient X, SeparationQuotient Y) := by
  let lower := lift (descendMap (X := X) (Y := Y)) (fun f g => (eq_descend_iff f g).mpr)
  let upper (g : C(SeparationQuotient X, SeparationQuotient Y)) :=
    (repMap Y).comp (g.comp (projection X))
  have cancel (g) : descendMap (upper g) = g := by
    ext a; obtain ⟨x, rfl⟩ := surjective_mk a; exact mk_rep _
  exact { toFun := lower, invFun := mk ∘ upper
          left_inv := by
            intro z; obtain ⟨f, rfl⟩ := surjective_mk z
            exact mk_eq_mk.mpr ((eq_descend_iff _ _).mp (cancel (descendMap f)))
          right_inv := cancel
          continuous_toFun := continuous_lift continuous_descendMap
          continuous_invFun :=
            continuous_mk.comp ((continuous_postcomp _).comp (continuous_precomp _)) }

@[simp] lemma mappingHomeomorph_mk (f : C(X, Y)) :
    mappingHomeomorph X Y (mk f) = descendMap f := by rfl

/-- **Naturality of the separated mapping space in both variables.**
Changing the source by precomposition and the target by postcomposition before taking
indistinguishability classes gives the same map as composing the three induced maps
after identifying the separated mapping space with maps between quotients.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Theorem 6.4, pp. 10–11, for the uniqueness of the map induced by a map of finite spaces.
The two-variable compact-open naturality statement is derived here. -/
theorem mappingHomeomorph_natural {W : Type*} [TopologicalSpace W] (u : C(W, X)) (v : C(Y, Z))
    (a : SeparationQuotient C(X, Y)) :
    let changeMaps : C(C(X, Y), C(W, Z)) := ⟨fun f => v.comp (f.comp u),
      (continuous_postcomp v).comp (continuous_precomp u)⟩
    mappingHomeomorph W Z (descendMap changeMaps a) =
      (descendMap v).comp ((mappingHomeomorph X Y a).comp (descendMap u)) := by
  intro changeMaps; obtain ⟨f, rfl⟩ := surjective_mk a
  rw [descendMap_mk, mappingHomeomorph_mk, mappingHomeomorph_mk]
  exact (descendMap_comp v (f.comp u)).trans (congrArg _ (descendMap_comp f u))

/-- **Relative homotopy is detected on the two Kolmogorov quotients with exact marked values.**
Two maps are homotopic relative to a subset if and only if they agree there and their
induced maps are homotopic relative to the image of that subset in the source quotient.
The marks need not be a separated subspace.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Theorem 6.4, pp. 10–11, for the finite-space homotopy equivalence and induced maps.
The relative detection criterion is derived here. -/
theorem homotopicRel_iff_descend (f g : C(X, Y)) (A : Set X) :
    f.HomotopicRel g A ↔ EqOn f g A ∧ (descendMap f).HomotopicRel (descendMap g) (mk '' A) := by
  constructor
  · rintro ⟨H⟩; refine ⟨fun _ hx => H.fst_eq_snd hx, ?_⟩
    let k : C(I × SeparationQuotient X, SeparationQuotient Y) :=
      (projection Y).comp <|
        H.toHomotopy.toContinuousMap.comp ((ContinuousMap.id I).prodMap (repMap X))
    have val (t : I) (x : X) : k (t, mk x) = mk (H (t, x)) :=
      mk_eq_mk.mpr ((mk_eq_mk.mp (mk_rep (mk x))).map (H.toHomotopy.curry t).continuous)
    refine ⟨⟨⟨k, ?_, ?_⟩, ?_⟩⟩
    · intro a; obtain ⟨x, rfl⟩ := surjective_mk a
      exact (val 0 x).trans (congrArg mk (H.apply_zero x))
    · intro a; obtain ⟨x, rfl⟩ := surjective_mk a
      exact (val 1 x).trans (congrArg mk (H.apply_one x))
    · rintro t _ ⟨x, hx, rfl⟩; exact (val t x).trans (congrArg mk (H.eq_fst t hx))
  · rintro ⟨eq, ⟨K⟩⟩
    have ind : IsInducing (projection Y) := isInducing_mk
    apply (ind.homotopicRel_iff_comp surjective_mk f g A).mpr; refine ⟨eq, ?_⟩
    let k := K.toHomotopy.toContinuousMap.comp ((ContinuousMap.id I).prodMap (projection X))
    exact ⟨⟨⟨k, fun x => (K.apply_zero (mk x)).trans (descendMap_mk f x),
      fun x => (K.apply_one (mk x)).trans (descendMap_mk g x)⟩,
      fun t x hx => (K.eq_fst t (mem_image_of_mem mk hx)).trans (descendMap_mk f x)⟩⟩

end SeparationQuotient
