/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.FiniteGroupTopology.Maps
import Mathlib.Tactic

/-!
# Maps of discrete quotient labels
-/

public noncomputable section
open Set Function Topology
namespace Topology.FiniteGroupTopology

variable {G H : Type*} [Group G] [Group H]

/-- **A function between coset topologies is continuous exactly when it descends on labels.**
For normal subgroups of two groups, give both groups the topologies pulled back from their
discrete quotients. A function between the groups is continuous exactly when it induces a
unique function on the quotient sets. Within each source coset its values may vary arbitrarily
inside the corresponding target coset; the function need not be a homomorphism.

Source: Derived here from the finite-group correspondence posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.18x, printed p. 149.
-/
theorem descends_iff (N : Normals G) (M : Normals H) (f : G → H) :
    Continuous[(partition N).1,(partition M).1] f ↔
    ∃! u : (G ⧸ N.val) → H ⧸ M.val, ∀ x, u (QuotientGroup.mk x) = QuotientGroup.mk (f x) := by
  rw [map_test]; constructor
  · intro h
    let u : (G ⧸ N.val) → H ⧸ M.val := Quotient.lift (fun x => QuotientGroup.mk (f x))
      (fun a b k => QuotientGroup.eq.mpr (h a b (QuotientGroup.leftRel_apply.mp k)))
    refine ⟨u,fun _ => rfl,?_⟩; intro v hv; funext q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q; exact hv x
  · rintro ⟨u,hu,_⟩ x y hxy
    exact QuotientGroup.eq.mp
      ((hu x).symm.trans ((congrArg u (QuotientGroup.eq.mpr hxy)).trans (hu y)))

lemma hom_descend (T : GroupTopology G) (S : GroupTopology H) (f : G →* H)
    (hf : Continuous[T.1, S.1] f) :
    letI := (kernel T).property; letI := (kernel S).property
    ∃! u : (G ⧸ (kernel T).val) →* H ⧸ (kernel S).val,
      ∀ x, u (QuotientGroup.mk x) = QuotientGroup.mk (f x) := by
  let _ := (kernel T).property; let _ := (kernel S).property
  refine ⟨QuotientGroup.map _ _ f (kernel_le_comap T S f hf),fun _ => rfl,?_⟩
  intro v hv; ext x; exact hv x

end Topology.FiniteGroupTopology
