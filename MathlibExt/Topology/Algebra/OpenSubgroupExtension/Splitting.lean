/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Cosets
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Instances.Discrete
import Mathlib.Tactic

/-!
# The marked decomposition into open cosets
-/

public noncomputable section
open Set Function Topology
namespace Topology.OpenSubgroupExtension

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def offset (H : Subgroup G) (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (g : G) : H := ⟨(s (QuotientGroup.mk g))⁻¹*g,QuotientGroup.eq.mp (hs _)⟩

/-- **Any choice of coset representatives gives a marked product chart for an open subgroup.**
As a space, a topological group with open subgroup is the product of the discrete left coset
space and the subgroup. For any chosen section of the coset projection the inverse chart sends
a coset and a subgroup element to the representative times that element. This is a statement
about spaces, not a splitting of groups, and the subgroup need not be normal.

Source: Derived here for the abelian topology-extension problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28, Problem 28.1x, printed p. 151. -/
def splitting (H : Subgroup G) (op : IsOpen (H : Set G)) (s : G ⧸ H → G)
    (hs : ∀ q, QuotientGroup.mk (s q) = q) : G ≃ₜ (G ⧸ H) × H := by
  let _ := QuotientGroup.discreteTopology op
  have sc : Continuous s := continuous_of_discreteTopology
  exact {
    toFun := fun g => (QuotientGroup.mk g,offset H s hs g)
    invFun := fun u => s u.1*u.2.val
    left_inv := fun g => mul_inv_cancel_left _ _
    right_inv := fun ⟨q,h⟩ => by
      have eq : QuotientGroup.mk (s q*h.val) = q :=
        (QuotientGroup.mk_mul_of_mem _ h.property).trans (hs q)
      apply Prod.ext eq; apply Subtype.ext; simp [offset,eq]
    continuous_toFun := QuotientGroup.continuous_mk.prodMk
      (((sc.comp QuotientGroup.continuous_mk).inv.mul continuous_id).subtype_mk _)
    continuous_invFun := (sc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd) }

lemma coset_read (H : Subgroup G) (op : IsOpen (H : Set G)) (s : G ⧸ H → G)
    (hs : ∀ q, QuotientGroup.mk (s q) = q) (g : G) :
    (splitting H op s hs g).1 = QuotientGroup.mk g ∧
      (splitting H op s hs g).2.val = (s (QuotientGroup.mk g))⁻¹*g := ⟨rfl,rfl⟩

lemma assemble_read (H : Subgroup G) (op : IsOpen (H : Set G)) (s : G ⧸ H → G)
    (hs : ∀ q, QuotientGroup.mk (s q) = q) (q : G ⧸ H) (h : H) :
    (splitting H op s hs).symm (q,h) = s q*h.val := by
  unfold splitting; rfl

/-- **Second countability of a group with an open subgroup also requires countable index.**
A topological group with an open subgroup is second countable exactly when its subgroup is
second countable and its set of left cosets is countable. No separation assumption is needed.

Source: Derived here for the abelian topology-extension problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28, Problem 28.1x, printed p. 151. -/
theorem second_countable (H : Subgroup G) (op : IsOpen (H : Set G)) : SecondCountableTopology G ↔
    SecondCountableTopology H ∧ Countable (G ⧸ H) := by
  let _ := QuotientGroup.discreteTopology op
  constructor
  · intro h; have := (QuotientGroup.isOpenQuotientMap_mk (N := H)).secondCountableTopology
    exact ⟨IsEmbedding.subtypeVal.secondCountableTopology,
      TopologicalSpace.separableSpace_iff_countable.mp inferInstance⟩
  · rintro ⟨_,_⟩; let e := splitting H op Quotient.out Quotient.out_eq'
    exact e.isEmbedding.secondCountableTopology

end Topology.OpenSubgroupExtension
