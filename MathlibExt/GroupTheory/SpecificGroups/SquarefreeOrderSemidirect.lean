/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-!
# A group of squarefree order is a semidirect product of two cyclic groups

Let `G` be a finite group of squarefree order and `G'` its commutator subgroup. Then `G'` and
`G ⧸ G'` are cyclic of squarefree, coprime orders, and `G ≅ G' ⋊_φ (G ⧸ G')` for some
homomorphism `φ : G ⧸ G' →* MulAut G'`.

A group of squarefree order is a Z-group (`IsZGroup.of_squarefree`), so `G'` and `G ⧸ G'` are
cyclic (`IsZGroup.isCyclic_commutator`, `IsZGroup.isCyclic_abelianization`) and `G'` is a Hall
subgroup (`IsZGroup.coprime_commutator_index`). By the Schur–Zassenhaus theorem `G'` has a
complement `H` (`Subgroup.exists_right_complement'_of_coprime`), so `G ≅ G' ⋊ H`, and `H ≅ G ⧸ G'`.
The orders of `G'` and `G ⧸ G'` divide `|G|`, hence are squarefree.

## Main results

* `squarefree_card_semidirect_cyclic`

## References

* K. Conrad, *Semidirect products*, §10, Theorem 10.2 and its proof, pp. 22–23.
* O. Hölder, *Die Gruppen mit quadratfreier Ordnungszahl*, Nachrichten von der Gesellschaft der
  Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse (1895), 211–229, §4,
  pp. 215–218.
-/

@[expose] public section

/-- **A group of squarefree order is a semidirect product of two cyclic groups.** Let `G` be a
finite group whose order is squarefree, and `G'` its commutator subgroup. Then `G'` and `G ⧸ G'`
are cyclic, their orders are squarefree and coprime, and there is a homomorphism
`φ : G ⧸ G' →* MulAut G'` with `G ≃* G' ⋊[φ] (G ⧸ G')`.

Source: K. Conrad, *Semidirect products*, §10, Theorem 10.2 and its proof, pp. 22–23; O. Hölder,
*Die Gruppen mit quadratfreier Ordnungszahl*, Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1895),
211–229, §4. The proof is derived here from Mathlib's classification of finite Z-groups
(`isZGroup_iff_exists_mulEquiv`). -/
theorem squarefree_card_semidirect_cyclic {G : Type*} [Group G] [Finite G]
    (hG : Squarefree (Nat.card G)) :
    IsCyclic (commutator G) ∧ IsCyclic (G ⧸ commutator G) ∧
      Squarefree (Nat.card (commutator G)) ∧ Squarefree (Nat.card (G ⧸ commutator G)) ∧
      (Nat.card (commutator G)).Coprime (Nat.card (G ⧸ commutator G)) ∧
      ∃ φ : (G ⧸ commutator G) →* MulAut (commutator G),
        Nonempty (G ≃* commutator G ⋊[φ] (G ⧸ commutator G)) := by
  have hZ : IsZGroup G := IsZGroup.of_squarefree hG
  have hcop : (Nat.card (commutator G)).Coprime (commutator G).index :=
    IsZGroup.coprime_commutator_index G
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  refine ⟨IsZGroup.isCyclic_commutator G,
    inferInstanceAs (IsCyclic (Group.Abelianization G)),
    hG.squarefree_of_dvd (Subgroup.card_subgroup_dvd_card _),
    hG.squarefree_of_dvd (Subgroup.index_dvd_card _), hcop, _,
    ⟨(SemidirectProduct.mulEquivSubgroup hH).symm.trans
      (SemidirectProduct.congr' (MulEquiv.refl _) hH.symm.QuotientMulEquiv.symm)⟩⟩
