/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Complement

import Mathlib.GroupTheory.NoncommCoprod

/-!
# Internal direct product of two subgroups

The multiplication map from the product of two subgroups is an isomorphism exactly when the
subgroups are normal, intersect trivially, and their setwise product is the ambient group.

## References

* J. S. Milne, [*Group Theory*, §1.10, Direct products](https://math.libretexts.org/Workbench/Group_Theory_4e_(Milne)/01%3A_Basic_Definitions_and_Results/1.10%3A_Direct_products).
-/

namespace MathlibExt.GroupTheory.InternalDirectProduct

open scoped Pointwise

variable {G : Type*} [Group G] {H K : Subgroup G}

private theorem left_normal (e : H × K ≃* G)
    (he : ∀ a : H, ∀ b : K, e (a, b) = (a : G) * (b : G)) : H.Normal := by
  let f := (MonoidHom.snd H K).comp e.symm.toMonoidHom
  have hf : f.ker = H := by
    ext g
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective g
    change (e.symm (e (a, b))).2 = 1 ↔ e (a, b) ∈ H
    rw [e.symm_apply_apply]
    constructor
    · rintro rfl
      simp [he]
    · intro hg
      have h : e ((⟨e (a, b), hg⟩ : H), 1) = e (a, b) := by simp [he]
      exact (congrArg Prod.snd (e.injective h)).symm
  rw [← hf]
  infer_instance

private theorem right_normal (e : H × K ≃* G)
    (he : ∀ a : H, ∀ b : K, e (a, b) = (a : G) * (b : G)) : K.Normal := by
  let f := (MonoidHom.fst H K).comp e.symm.toMonoidHom
  have hf : f.ker = K := by
    ext g
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective g
    change (e.symm (e (a, b))).1 = 1 ↔ e (a, b) ∈ K
    rw [e.symm_apply_apply]
    constructor
    · rintro rfl
      simp [he]
    · intro hg
      have h : e (1, (⟨e (a, b), hg⟩ : K)) = e (a, b) := by simp [he]
      exact (congrArg Prod.fst (e.injective h)).symm
  rw [← hf]
  infer_instance

/-- Multiplication identifies `H × K` with `G` as a group if and only if the setwise product
covers `G`, the subgroups are disjoint (their intersection is trivial), and each is normal. -/
public theorem exists_mulEquiv_prod_iff (H K : Subgroup G) :
    (∃ e : H × K ≃* G, ∀ a : H, ∀ b : K, e (a, b) = (a : G) * (b : G)) ↔
      (H : Set G) * (K : Set G) = Set.univ ∧ Disjoint H K ∧ H.Normal ∧ K.Normal := by
  constructor
  · rintro ⟨e, he⟩
    have hmul : (fun p : H × K => (p.1 : G) * (p.2 : G)) = e :=
      funext fun p => (he p.1 p.2).symm
    have hc : H.IsComplement' K := by
      change Function.Bijective (fun p : H × K => (p.1 : G) * (p.2 : G))
      rw [hmul]
      exact e.bijective
    refine ⟨Set.eq_univ_of_forall fun g => ?_, hc.disjoint, left_normal e he, right_normal e he⟩
    obtain ⟨⟨a, b⟩, hg⟩ := e.surjective g
    exact Set.mem_mul.mpr ⟨a, a.property, b, b.property, (he a b).symm.trans hg⟩
  · rintro ⟨hcover, hdisj, hH, hK⟩
    let f := H.subtype.noncommCoprod K.subtype fun a b =>
      Subgroup.commute_of_normal_of_disjoint H K hH hK hdisj a b a.property b.property
    have hf : Function.Bijective f :=
      Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj hcover
    exact ⟨MulEquiv.ofBijective f hf, fun _ _ => rfl⟩

end MathlibExt.GroupTheory.InternalDirectProduct
