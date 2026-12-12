/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.CompactlyGenerated.GeneratedBy
public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial
import MathlibExt.Topology.Compactness.CompactlyGeneratedProduct
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Cubical homotopy groups and compact generation

## References

* J. F. Davis and P. Kirk,
  [*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
  Definition 6.2 and §6.1.1(3)–(5), pp. 112–113.
-/

public noncomputable section

universe u v w

open Topology ContinuousMap
open scoped Topology.Homotopy unitInterval

namespace CompactlyGenerated.Kification

/-- **Compactly generated replacement of a topological space.**
Keep the points of the space, and give them the finest topology for which every continuous
map into the original space from a compact Hausdorff probe remains continuous.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
Definition 6.2, p. 112, for Hausdorff spaces using compact subspaces. Compact Hausdorff
probes allow the construction on arbitrary spaces. -/
abbrev Space (X : Type v) [TopologicalSpace X] :=
  WithGeneratedByTopology compactHausProbes.{u} X

abbrev points (X : Type v) [TopologicalSpace X] : Space.{u} X ≃ X := WithGeneratedByTopology.equiv

abbrev compare (X : Type v) [TopologicalSpace X] : C(Space.{u} X, X) :=
  ⟨points.{u} X, WithGeneratedByTopology.continuous_equiv⟩

variable {X : Type v} [TopologicalSpace X]

/-- **Compact subspaces detect closed sets of the Hausdorff compactly generated replacement.**
For a Hausdorff space, a set is closed in its compactly generated topology exactly when
its intersection with every compact subspace is closed in the original topology.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
Definition 6.2, p. 112. This identifies the compact-subspace and compact-probe descriptions. -/
theorem isClosed_preimage_iff [T2Space X] (S : Set X) :
    IsClosed ((compare.{v} X) ⁻¹' S) ↔ ∀ K : Set X, IsCompact K → IsClosed (S ∩ K) := by
  rw [WithGeneratedByTopology.isClosed_iff]; constructor
  · intro h K hK; let := isCompact_iff_compactSpace.mp hK
    have closed : IsClosed ((Subtype.val : K → X) ⁻¹' S) :=
      h (i := CompHaus.of K) ⟨Subtype.val, continuous_subtype_val⟩
    rw [Set.inter_comm, ← Subtype.image_preimage_coe]
    exact hK.isClosed.isClosedMap_subtype_val _ closed
  · intro h P f; change IsClosed (f ⁻¹' S)
    rw [← Set.preimage_inter_range]
    exact (h _ (isCompact_range f.continuous)).preimage f.continuous

-- Lifting maps out of a generated source is the existing coreflection property.
def liftProbe {P : Type w} [TopologicalSpace P] [UCompactlyGeneratedSpace.{u} P]
    (f : C(P, X)) : C(P, Space.{u} X) := by
  have : IsGeneratedBy compactHausProbes.{u} P :=
    isGeneratedBy_compactHausProbes_iff.mpr inferInstance
  exact ⟨(points.{u} X).symm ∘ f,
    (IsGeneratedBy.equiv_symm_comp_continuous_iff _ _).mpr f.continuous⟩

@[simp] lemma compare_liftProbe {P : Type w} [TopologicalSpace P] [UCompactlyGeneratedSpace.{u} P]
    (f : C(P, X)) (p : P) : compare.{u} X (liftProbe f p) = f p := by rfl

/-- **Compact generation preserves relative homotopies from compactly generated sources.**
If the source is compactly generated, projecting a homotopy between
two maps into the compactly generated replacement gives a bijection onto homotopies of
their projections. Any prescribed subset can be kept fixed throughout. The lift has the
same point values under the canonical bijection of the two targets.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§6.1.1(3),(5), pp. 112–113, for maps out of compactly generated spaces and homotopy
groups of Hausdorff spaces. The marked cylinder statement is derived here. -/
def homotopyRelEquiv {P : Type w} [TopologicalSpace P] [UCompactlyGeneratedSpace.{u} P]
    (f g : C(P, Space.{u} X)) (A : Set P) :
    f.HomotopyRel g A ≃ ((compare.{u} X).comp f).HomotopyRel ((compare.{u} X).comp g) A := by
  letI : UCompactlyGeneratedSpace.{u} (I × P) :=
    uCompactlyGeneratedSpace_prod_of_locallyCompact_left
  exact
    { toFun H := H.compContinuousMap (compare.{u} X)
      invFun H :=
        { toContinuousMap := liftProbe.{u} H.toHomotopy.toContinuousMap
          map_zero_left := fun x => (points.{u} X).injective
            ((compare_liftProbe.{u} ..).trans (H.apply_zero x))
          map_one_left := fun x => (points.{u} X).injective
            ((compare_liftProbe.{u} ..).trans (H.apply_one x))
          prop' := fun t _ hx => (points.{u} X).injective
            ((compare_liftProbe.{u} ..).trans (H.eq_fst t hx)) }
      left_inv _ := HomotopyWith.ext (fun _ => rfl)
      right_inv _ := HomotopyWith.ext (fun _ => rfl) }

@[simp] lemma homotopyRelEquiv_symm_apply {P : Type w} [TopologicalSpace P]
    [UCompactlyGeneratedSpace.{u} P] (f g : C(P, Space.{u} X)) (A : Set P)
    (H : ((compare.{u} X).comp f).HomotopyRel ((compare.{u} X).comp g) A) (t : I) (p : P) :
    compare.{u} X ((homotopyRelEquiv f g A).symm H (t, p)) = H (t, p) := by rfl

/-- **Cubical representatives lift uniquely to the compactly generated topology.**
For a finite-dimensional cube, the projection identifies the boundary-constant maps into
the replacement with those into the original space at the corresponding basepoint. This
includes the empty index set.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§6.1.1(3),(5), pp. 112–113, for Hausdorff targets and ordinary finite cubes. The
representative-level equivalence for targets without separation is derived here. -/
def loopEquiv (N : Type w) [Finite N] (x : Space.{u} X) :
    Ω^ N (Space.{u} X) x ≃ Ω^ N X (compare.{u} X x) where
  toFun := GenLoop.mapOfEq (compare.{u} X) rfl
  invFun p := ⟨liftProbe.{u} p.val, fun t ht => (points.{u} X).injective
    ((compare_liftProbe.{u} p.val t).trans (p.property t ht))⟩
  left_inv _ := GenLoop.ext _ _ (fun _ => rfl)
  right_inv _ := GenLoop.ext _ _ (fun _ => rfl)

/-- **The compact-generation projection induces bijections on all homotopy groups.**
At every basepoint, projecting cubical classes from the compactly generated replacement
to the original space is bijective, including degree zero. Relative homotopies between
boundary-constant cubes lift along the same comparison, not just the individual cubes.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§6.1.1(5), p. 113, for Hausdorff spaces and finite-dimensional homotopy groups. The
compact-Hausdorff probe formulation does not require a Hausdorff target. -/
theorem bijective_homotopyMap (N : Type w) [Finite N] (x : Space.{u} X) :
    Function.Bijective (HomotopyGroup.mapOfEq (N := N) (compare.{u} X) (x := x) rfl) := by
  constructor
  · rintro ⟨p⟩ ⟨q⟩ e
    exact Quotient.sound (((homotopyRelEquiv p.val q.val (Cube.boundary N)).symm.nonempty_congr).mp
      (Quotient.exact e))
  · rintro ⟨p⟩
    exact ⟨⟦(loopEquiv N x).symm p⟧, congrArg Quotient.mk'' ((loopEquiv N x).apply_symm_apply p)⟩

/-- **Positive homotopy groups are isomorphic by the induced comparison homomorphism.**
For a nonempty finite index set the homotopy-group bijection preserves multiplication. Its
forward map is postcomposition by the projection that leaves every point unchanged.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§6.1.1(5), p. 113, for positive finite degrees and Hausdorff spaces; the formulation
without separation is derived here. -/
def homotopyMulEquiv (N : Type w) [Finite N] [DecidableEq N] [Nonempty N] (x : Space.{u} X) :
    HomotopyGroup N (Space.{u} X) x ≃* HomotopyGroup N X (compare.{u} X x) :=
  MulEquiv.ofBijective (HomotopyGroup.mapOfEqMonoidHom (N := N) (compare.{u} X) rfl)
    (bijective_homotopyMap N x)

lemma homotopyMulEquiv_apply (N : Type w) [Finite N] [DecidableEq N] [Nonempty N]
    (x : Space.{u} X) (a : HomotopyGroup N (Space.{u} X) x) :
    homotopyMulEquiv N x a = HomotopyGroup.mapOfEq (compare.{u} X) rfl a := by rfl

@[simp] lemma homotopyMulEquiv_mk (N : Type w) [Finite N] [DecidableEq N] [Nonempty N]
    (x : Space.{u} X) (p : Ω^ N (Space.{u} X) x) :
    homotopyMulEquiv N x ⟦p⟧ = ⟦GenLoop.mapOfEq (compare.{u} X) rfl p⟧ := by rfl

end CompactlyGenerated.Kification
