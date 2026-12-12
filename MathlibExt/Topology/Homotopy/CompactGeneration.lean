/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial

/-!
# Compact generation preserves homotopy groups and singular simplices

We use the topology tested on all compact subspaces, including non-Hausdorff ones. Neither
the space nor its refinement is assumed Hausdorff. The inverse on representatives only needs
to be continuous from the compact parameter space, not on the entire original space.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Appendix,
  pp. 523–524, and Exercise 5 on p. 529. Page numbers here are those of that edition.
-/

public noncomputable section
open Function Set Topology CategoryTheory
open scoped CompactCoherentification unitInterval Topology.Homotopy

universe u v w

namespace CompactCoherentification
variable {X : Type u} [TopologicalSpace X] {K : Type v} [TopologicalSpace K]

/-- **The identity from the compactly generated refinement.** Give the same underlying set
a topology by testing openness on every compact subspace. Forgetting this finer topology is
a continuous bijection back to the original space, not necessarily a homeomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, pp. 523–524, for the compactly generated topology. -/
@[expose] def forget (X : Type*) [TopologicalSpace X] : C(𝐤X, X) :=
  ⟨(CompactCoherentification.mk X).symm, continuous_mk_symm⟩

@[simp] theorem forget_mk (x : X) : forget X (CompactCoherentification.mk X x) = x :=
  (CompactCoherentification.mk X).symm_apply_apply x

@[simp] theorem mk_forget (x : 𝐤X) : CompactCoherentification.mk X (forget X x) = x :=
  (CompactCoherentification.mk X).apply_symm_apply x

private def liftCompact [CompactSpace K] (f : C(K, X)) : C(K, 𝐤X) :=
  ⟨CompactCoherentification.mk X ∘ f, continuous_mk_comp_iff_of_compactSpace.mpr f.continuous⟩

/-- **Relative homotopies from compact domains survive compact generation.** If two maps
from a compact space land in the refined space, forgetting the refinement neither creates
nor destroys homotopies relative to a prescribed subset. The subset need not be closed.

Source: Derived here using agreement on compact subspaces in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, p. 524. -/
theorem homotopicRel_forget_iff [CompactSpace K] (f g : C(K, 𝐤X)) (A : Set K) :
    ((forget X).comp f).HomotopicRel ((forget X).comp g) A ↔ f.HomotopicRel g A := by
  constructor
  · rintro ⟨H⟩
    refine ⟨{ toContinuousMap := liftCompact H.toContinuousMap
              map_zero_left := fun x ↦ ?_
              map_one_left := fun x ↦ ?_
              prop' := fun t x hx ↦ ?_ }⟩
    · exact (congrArg (CompactCoherentification.mk X) (H.apply_zero x)).trans (mk_forget _)
    · exact (congrArg (CompactCoherentification.mk X) (H.apply_one x)).trans (mk_forget _)
    · exact (congrArg (CompactCoherentification.mk X) (H.prop' t x hx)).trans (mk_forget _)
  · rintro ⟨H⟩; exact ⟨H.compContinuousMap (forget X)⟩

private def liftPath {a b : 𝐤X} (p : Path (forget X a) (forget X b)) : Path a b where
  toContinuousMap := liftCompact p.toContinuousMap
  source' := (congrArg (CompactCoherentification.mk X) p.source).trans (mk_forget _)
  target' := (congrArg (CompactCoherentification.mk X) p.target).trans (mk_forget _)

/-- **Path classes with fixed endpoints do not change under compact generation.**
The identity from the refined space to the original induces a bijection on homotopy classes
of paths from any chosen point to any other point, with endpoints kept fixed.

Source: Derived here from the compact-subspace topology of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, p. 524. The based-loop result is posed as Exercise 5 on p. 529. -/
theorem pathClass_bijective (a b : 𝐤X) : Bijective (fun q : Path.Homotopic.Quotient a b ↦
    q.map (forget X)) := by
  constructor
  · rintro ⟨p⟩ ⟨q⟩ h
    apply Quotient.sound
    apply (homotopicRel_forget_iff p.toContinuousMap q.toContinuousMap {0, 1}).mp
    exact Quotient.exact h
  · rintro ⟨p⟩; refine ⟨⟦liftPath p⟧, congrArg Path.Homotopic.Quotient.mk ?_⟩
    exact Path.ext (funext fun t ↦ forget_mk (p t))

/-- **Compact generation preserves the fundamental group.** For every base point, the
identity from the refined space induces a group isomorphism on the fundamental group. Its
forward map sends a loop to that same loop with the original codomain topology.

Source: Posed as Exercise 5 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, p. 529. -/
@[expose] def fundamentalGroupEquiv (x : 𝐤X) :
    FundamentalGroup (𝐤X) x ≃* FundamentalGroup X (forget X x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (forget X) x)
    ⟨fun a b h ↦ CategoryTheory.End.ext ((pathClass_bijective x x).1 (congrArg (·.asHom) h)),
      fun a ↦ by
        obtain ⟨b, hb⟩ := (pathClass_bijective x x).2 a.asHom
        exact ⟨.of b, CategoryTheory.End.ext hb⟩⟩

@[simp] theorem fundamentalGroupEquiv_apply (x : 𝐤X) (a : FundamentalGroup (𝐤X) x) :
    fundamentalGroupEquiv x a = FundamentalGroup.map (forget X) x a := rfl

private def liftCube {N : Type v} {x : 𝐤X} (p : Ω^ N X (forget X x)) : Ω^ N (𝐤X) x :=
  ⟨liftCompact p.1, fun y hy ↦
    (congrArg (CompactCoherentification.mk X) (p.2 y hy)).trans (mk_forget _)⟩

/-- **Compact generation preserves all cubical homotopy classes.** The identity from the
refinement induces a bijection on based cubical homotopy classes. The claim includes degree
zero and allows a cube indexed by an arbitrary set, finite or infinite.

Source: The arbitrary-index comparison is derived here. The fundamental-group assertion is
posed as Exercise 5 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, p. 529; see p. 524 for the topology. -/
theorem homotopyGroup_bijective (N : Type v) (x : 𝐤X) :
    Bijective (HomotopyGroup.mapOfEq (N := N) (forget X) (x := x) rfl) := by
  constructor
  · rintro ⟨p⟩ ⟨q⟩ h; apply Quotient.sound
    exact (homotopicRel_forget_iff p.1 q.1 (Cube.boundary N)).mp (Quotient.exact h)
  · rintro ⟨p⟩; refine ⟨⟦liftCube p⟧, congrArg Quotient.mk'' ?_⟩
    exact GenLoop.ext _ _ fun t ↦ forget_mk (p t)

/-- **Compact generation preserves cubical homotopy groups for nonempty index sets.**
Let $N$ be any nonempty index set and fix a basepoint. The identity from the compactly
refined space to the original induces a group isomorphism on homotopy classes of maps
from $[0,1]^N$ taking the cubical boundary to the basepoint, with homotopies fixed there.
This includes every positive integer degree. No separation or local compactness is required.

Source: This extension is derived here. The fundamental-group case is posed as Exercise 5 in
A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, pp. 524 and 529. -/
@[expose] def homotopyGroupMulEquiv (N : Type v) [Nonempty N] [DecidableEq N] (x : 𝐤X) :
    HomotopyGroup N (𝐤X) x ≃* HomotopyGroup N X (forget X x) :=
  MulEquiv.ofBijective (HomotopyGroup.mapOfEqMonoidHom (N := N) (forget X) rfl)
    (homotopyGroup_bijective N x)

@[simp] theorem homotopyGroupMulEquiv_apply (N : Type v) [Nonempty N] [DecidableEq N]
    (x : 𝐤X) (a : HomotopyGroup N (𝐤X) x) :
    homotopyGroupMulEquiv N x a = HomotopyGroup.mapOfEq (forget X) rfl a := rfl

open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

/-- **The identity from the compactly generated refinement is a weak homotopy equivalence.**
It induces a bijection of path components, including for empty spaces, and isomorphisms of
all positive homotopy groups at every point. No homotopy inverse is asserted.

Source: Derived here by extending the fundamental-group exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Appendix, Exercise 5, p. 529; see p. 524 for the compact-subspace topology. -/
theorem isWeakHomotopyEquivalence_forget (X : Type u) [TopologicalSpace X] :
    IsWeakHomotopyEquivalence (TopCat.ofHom (forget X)) := by
  refine ⟨fun y ↦ ⟨CompactCoherentification.mk X y, ?_⟩, fun _ _ h ↦ ⟨liftPath h.some⟩,
    fun n _ x ↦ ⟨fun a ↦ ?_, fun a b h ↦ ?_⟩⟩
  · change Joined (forget X (CompactCoherentification.mk X _)) _
    rw [forget_mk]
  · exact ⟨liftCube a, congrArg Quotient.mk'' (GenLoop.ext _ _ fun t ↦ forget_mk (a t))⟩
  · exact (homotopyGroup_bijective (Fin n) x).injective (a₁ := ⟦a⟧) (a₂ := ⟦b⟧) h

-- An n-simplex is a map on a compact domain, so it lifts without changing its values.
private theorem singular_component_bijective (n : SimplexCategoryᵒᵖ) :
    Bijective ((TopCat.toSSet.map (TopCat.ofHom (forget X))).app n) := by
  constructor
  · intro a b h
    apply ((TopCat.of (𝐤X)).toSSetObjEquiv n).injective
    ext t
    exact (CompactCoherentification.mk X).symm.injective
      (congrArg (fun z ↦ (TopCat.toSSetObjEquiv (TopCat.of X) n z) t) h)
  · intro a
    let f := (TopCat.of X).toSSetObjEquiv n a
    refine ⟨((TopCat.of (𝐤X)).toSSetObjEquiv n).symm (liftCompact f), ?_⟩
    apply ((TopCat.of X).toSSetObjEquiv n).injective; ext t
    change forget X (((TopCat.of (𝐤X)).toSSetObjEquiv n
      (((TopCat.of (𝐤X)).toSSetObjEquiv n).symm (liftCompact f))) t) = f t
    rw [Equiv.apply_symm_apply]; exact forget_mk (f t)

/-- **Compact generation preserves the singular simplicial set.** The map induced by the
identity from the refinement is an isomorphism of simplicial sets, not merely an isomorphism
in homology. Its inverse lifts the same singular simplices to the refined space, respecting
all face and degeneracy maps.

Source: Derived here from agreement of the two topologies on compact subspaces in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, Appendix, p. 524, applied to the compact topological simplices. -/
def singularIso (X : Type u) [TopologicalSpace X] :
    TopCat.toSSet.obj (TopCat.of (𝐤X)) ≅ TopCat.toSSet.obj (TopCat.of X) := by
  let f := TopCat.toSSet.map (TopCat.ofHom (forget X))
  have (n : SimplexCategoryᵒᵖ) : IsIso (f.app n) := (isIso_iff_bijective _).mpr
    (singular_component_bijective n)
  have : IsIso f := NatIso.isIso_of_isIso_app _
  exact asIso f

@[simp] theorem singularIso_hom :
    (singularIso X).hom = TopCat.toSSet.map (TopCat.ofHom (forget X)) := by unfold singularIso; rfl

theorem singularIso_inv_apply (n : SimplexCategoryᵒᵖ) (a : (TopCat.toSSet.obj (TopCat.of X)).obj n)
    (t : Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) :
    (TopCat.of (𝐤X)).toSSetObjEquiv n ((singularIso X).inv.app n a) t =
      CompactCoherentification.mk X ((TopCat.of X).toSSetObjEquiv n a t) := by
  apply (CompactCoherentification.mk X).symm.injective
  rw [Equiv.symm_apply_apply]
  have h := NatTrans.congr_app (singularIso X).inv_hom_id n
  rw [singularIso_hom] at h
  exact congrArg (fun z ↦ (TopCat.of X).toSSetObjEquiv n z t) (ConcreteCategory.congr_hom h a)

/-- **The singular comparison under compact generation is natural.** For a continuous map,
applying it to singular simplices before forgetting the refined topology agrees with doing
so afterward. This gives a commuting square for every continuous map of spaces.

Source: Naturality is derived here for the comparison defined using the compact-subspace
topology of A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, p. 524. -/
theorem singularIso_naturality {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) :
    TopCat.toSSet.map (TopCat.ofHom (⟨CompactCoherentification.map f,
      continuous_map_of_continuous f.continuous⟩ : C(𝐤X, 𝐤Y))) ≫ (singularIso Y).hom =
    (singularIso X).hom ≫ TopCat.toSSet.map (TopCat.ofHom f) := by
  rw [singularIso_hom, singularIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  congr 1; ext t
  obtain ⟨z, rfl⟩ := (CompactCoherentification.mk X).surjective t
  change forget Y (CompactCoherentification.map f (CompactCoherentification.mk X z)) =
    f (forget X (CompactCoherentification.mk X z))
  have h := congrFun (CompactCoherentification.map_comp_mk (f := (f : X → Y))) z
  exact (congrArg (forget Y) h).trans ((forget_mk _).trans (congrArg f (forget_mk z).symm))

open AlgebraicTopology Limits

/-- **Compact generation preserves the singular chain complex.**
Let $X_c$ be the refinement of $X$ by all its compact subspaces. For any coefficient object
$R$ in a preadditive category with coproducts indexed by sets in the universe of $X$, the
identity $X_c\to X$ induces an isomorphism $C_*(X_c;R)\to C_*(X;R)$ of chain complexes.

Source: Derived here from the singular simplices on the compact-subspace topology of
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, Appendix, p. 524. -/
theorem isIso_singularChainMap (C : Type v) [Category.{w} C] [HasCoproducts.{u} C]
    [Preadditive C] (R : C) :
    IsIso (((singularChainComplexFunctor C).obj R).map (TopCat.ofHom (forget X))) := by
  have : IsIso (TopCat.toSSet.map (TopCat.ofHom (forget X))) := singularIso_hom (X := X) ▸
    (singularIso X).isIso_hom
  change IsIso (((SSet.chainComplexFunctor C).obj R).map (TopCat.toSSet.map (TopCat.ofHom _)))
  infer_instance

/-- **Compact generation induces isomorphisms on singular homology.** In each degree the
continuous identity from the compactly generated refinement induces an isomorphism on
singular homology, for coefficients in any preadditive category with the required coproducts
and homology.

Source: This consequence is derived here from the compact-subspace comparison in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, Appendix, p. 524. -/
theorem isIso_singularHomologyMap (C : Type v) [Category.{w} C] [HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (n : ℕ) :
    IsIso (((singularHomologyFunctor C n).obj R).map (TopCat.ofHom (forget X))) := by
  have := isIso_singularChainMap (X := X) C R
  change IsIso ((HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).map
    (((singularChainComplexFunctor C).obj R).map (TopCat.ofHom (forget X))))
  infer_instance

end CompactCoherentification
