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
# Forgetting the group law in a coset topology
-/

public noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped Pointwise
namespace Topology.FiniteGroupTopology

variable {G H : Type*} [Group G] [Group H]

lemma block_iso (N : Normals G) (M : Normals H) (e : G ≃ H) :
    Continuous[(partition N).1,(partition M).1] e ∧
      Continuous[(partition M).1,(partition N).1] e.symm ↔
    ∀ x y, x⁻¹*y ∈ N.val ↔ (e x)⁻¹*e y ∈ M.val := by
  rw [map_test,map_test]; constructor
  · rintro ⟨a,b⟩ x y; exact ⟨a x y,fun h => by simpa using b (e x) (e y) h⟩
  · intro h; exact ⟨fun x y => (h x y).mp,fun x y k => (h _ _).mpr (by simpa using k)⟩

private lemma split_fst (N : Subgroup G) (x : G) :
    (N.groupEquivQuotientProdSubgroup x).1 = (QuotientGroup.mk x : G ⧸ N) := rfl

private lemma unsplit_fst (N : Subgroup G) (u : (G ⧸ N) × N) :
    QuotientGroup.mk (N.groupEquivQuotientProdSubgroup.symm u) = u.1 := by
  rw [← split_fst,Equiv.apply_symm_apply]

/-- **Relabeling bijection.** The bijection $G\to H$ that identifies $G$ with $G/N\times N$ and $H$
with $H/M\times M$, using Mathlib's `Subgroup.groupEquivQuotientProdSubgroup`, and applies $q$
to the first coordinate and $k$ to the second. -/
@[expose]
def relabel (N : Normals G) (M : Normals H) (q : (G ⧸ N.val) ≃ (H ⧸ M.val))
    (k : N.val ≃ M.val) : G ≃ H :=
  N.val.groupEquivQuotientProdSubgroup.trans ((q.prodCongr k).trans
    M.val.groupEquivQuotientProdSubgroup.symm)

lemma relabel_read (N : Normals G) (M : Normals H) (q : (G ⧸ N.val) ≃ (H ⧸ M.val))
    (k : N.val ≃ M.val) (x : G) : QuotientGroup.mk (relabel N M q k x) = q (QuotientGroup.mk x) :=
  (unsplit_fst M.val _).trans (congrArg q (split_fst N.val x))

private lemma count_equiv {X Y : Type*} [Finite X] [Finite Y] (h : Nat.card X = Nat.card Y) :
    Nonempty (X ≃ Y) := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y
  exact ⟨Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)⟩

/-- **The underlying finite spaces remember just the number of cosets and the size of each coset.**
Two finite groups carrying normal-coset topologies are homeomorphic as spaces exactly when the
numbers of cosets and the orders of the two normal subgroups agree. A homeomorphism need not
preserve either the group identity or multiplication.

Source: Derived here from the finite-group correspondence posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.18x, printed p. 149.
-/
theorem space_iso_iff [Finite G] [Finite H] (N : Normals G) (M : Normals H) :
    (letI := (partition N).1; letI := (partition M).1; Nonempty (G ≃ₜ H)) ↔
    Nat.card (G ⧸ N.val) = Nat.card (H ⧸ M.val) ∧ Nat.card N.val = Nat.card M.val := by
  let _ := (partition N).1; let _ := (partition M).1
  constructor
  · rintro ⟨e⟩; have h := (block_iso N M e.toEquiv).mp ⟨e.continuous,e.symm.continuous⟩
    have q : G ⧸ N.val ≃ H ⧸ M.val := Quotient.congr e.toEquiv (fun x y => by
      simpa only [QuotientGroup.leftRel_apply] using h x y)
    let k : N.val ≃ (e 1 • (M.val : Set H) : Set H) := e.toEquiv.subtypeEquiv (fun x => by
      rw [mem_leftCoset_iff]; simpa using h 1 x)
    exact ⟨Nat.card_congr q,Nat.card_congr (k.trans (M.val.leftCosetEquivSubgroup _))⟩
  · rintro ⟨hq,hk⟩; obtain ⟨q⟩ := count_equiv hq; obtain ⟨k⟩ := count_equiv hk
    let e := relabel N M q k
    have h (x y : G) : x⁻¹*y ∈ N.val ↔ (e x)⁻¹*e y ∈ M.val := by
      rw [← QuotientGroup.eq,← QuotientGroup.eq]; change _ ↔
        QuotientGroup.mk (relabel N M q k x) = QuotientGroup.mk (relabel N M q k y)
      rw [relabel_read,relabel_read,q.injective.eq_iff]
    obtain ⟨a,b⟩ := (block_iso N M e).mpr h
    exact ⟨{e with continuous_toFun := a, continuous_invFun := b}⟩

end Topology.FiniteGroupTopology
