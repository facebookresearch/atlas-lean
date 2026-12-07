/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.GroupTheory.GroupAction.Quotient
public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared

import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Set

/-!
# Coset complexes of a group with a family of subgroups

For a finite group `G` and an arbitrary family `K₀, …, K_d` of subgroups, a vertex is a left
coset tagged by its subgroup index. A face is any set of these vertices with a common coset
representative. Thus the empty face is included, two vertices of the same type cannot share a
face, and every face extends to one with `d + 1` vertices. Left multiplication acts on the
complex, preserves the types, and is transitive on the faces of size `d + 1`.

## References

* Tali Kaufman and Izhar Oppenheim, *High dimensional expanders and coset geometries*,
  European Journal of Combinatorics 111 (2023), 103696, doi:10.1016/j.ejc.2023.103696.
  See §2.2 and the common-representative description in the proof of Proposition 2.6
  in [arXiv:1710.05304v4](https://arxiv.org/abs/1710.05304v4). Here that description is used as the
  definition for arbitrary subgroup families, rather than taking the clique complex of the
  pairwise-intersection graph as in the paper.
-/

public section

namespace MathlibExt.Combinatorics.CosetComplex

open RationalSimplicialHomologyShared

variable {G : Type*} [Group G] {d : ℕ} (K : Fin (d + 1) → Subgroup G)
  (label : (Σ i, G ⧸ K i) ↪ ℕ)

private def fullFace (g : G) : Finset ℕ :=
  Finset.univ.map ⟨fun i ↦ label ⟨i, (g : G ⧸ K i)⟩,
    fun _ _ h ↦ congrArg Sigma.fst (label.injective h)⟩

private theorem mem_fullFace {g : G} {x : ℕ} :
    x ∈ fullFace K label g ↔ ∃ i, label ⟨i, (g : G ⧸ K i)⟩ = x := by
  simp only [fullFace, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

private theorem card_fullFace (g : G) : (fullFace K label g).card = d + 1 := by
  simp [fullFace]

variable [Fintype G]

/-- **Coset complexes of a group with a family of subgroups.** For a finite group `G` and
subgroups $K_0,\ldots,K_d$, label the typed left cosets $(i,gK_i)$ injectively by natural numbers.
The coset complex consists of all subsets of the full faces $\{(i,gK_i) : 0 \le i \le d\}$ for
$g \in G$, with the vertices replaced by their labels. Equivalently, a face contains at most one
coset per type, and all its cosets have a nonempty common intersection. The empty face belongs
(the intersection of no cosets is `G`), and equal cosets at different types are distinct vertices.

See Kaufman and Oppenheim, *High dimensional expanders and coset geometries*, §2.2 and the proof of
Proposition 2.6 (arXiv:1710.05304v4). The common-representative rule is used for any subgroup
family; no normality or subgroup geometry system axioms are assumed. -/
def cosetComplex : {C : Finset (Finset ℕ) // IsSimplicialComplex C} :=
  ⟨Finset.univ.biUnion fun g ↦ (fullFace K label g).powerset, isSimplicialComplex_iff.mpr <| by
    intro s hs t ht
    obtain ⟨g, hg, hsg⟩ := Finset.mem_biUnion.mp hs
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_powerset.mpr
      (ht.trans (Finset.mem_powerset.mp hsg))⟩⟩

private theorem mem_cosetComplex_iff_subset {s : Finset ℕ} :
    s ∈ (cosetComplex K label).val ↔ ∃ g, s ⊆ fullFace K label g := by
  simp [cosetComplex, Finset.mem_biUnion]

/-- **Face membership in the coset complex.** In the common-intersection coset complex of a
finite group `G`, a finite set of labels is a face exactly when one element of `G` represents a
coset at every label in the set. -/
theorem mem_cosetComplex_iff {s : Finset ℕ} :
    s ∈ (cosetComplex K label).val ↔ ∃ g : G, ∀ x ∈ s, ∃ i, label ⟨i, (g : G ⧸ K i)⟩ = x := by
  simp only [mem_cosetComplex_iff_subset, Finset.subset_iff, mem_fullFace]

/-- **Vertices of a coset complex.** In the common-intersection coset complex of a finite group
`G`, a label is a vertex exactly when it labels a typed left coset. -/
theorem singleton_mem_cosetComplex_iff {x : ℕ} :
    {x} ∈ (cosetComplex K label).val ↔ x ∈ Set.range label := by
  simp only [mem_cosetComplex_iff_subset, Finset.singleton_subset_iff, mem_fullFace]
  constructor
  · rintro ⟨g, i, rfl⟩
    exact ⟨⟨i, (g : G ⧸ K i)⟩, rfl⟩
  · rintro ⟨⟨i, q⟩, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, i, rfl⟩

/-- **Types in a coset-complex face.** In the common-intersection coset complex of a finite
group `G`, distinct vertices of a face have distinct subgroup types. -/
theorem type_injOn_face {s : Finset ℕ} (hs : s ∈ (cosetComplex K label).val) :
    Set.InjOn Sigma.fst {v | label v ∈ s} := by
  obtain ⟨g, hg⟩ := (mem_cosetComplex_iff K label).mp hs
  intro v hv w hw h
  obtain ⟨i, hi⟩ := hg (label v) hv
  obtain ⟨j, hj⟩ := hg (label w) hw
  obtain rfl := label.injective hi
  obtain rfl := label.injective hj
  change i = j at h
  cases h
  rfl

/-- **Purity of the coset complex.** In the common-intersection coset complex of a finite group
`G` with `d + 1` subgroup types, every face is contained in a face of size `d + 1`. In particular,
the maximal faces have size `d + 1`, so the complex has dimension `d`. -/
theorem exists_face_superset_card {s : Finset ℕ} (hs : s ∈ (cosetComplex K label).val) :
    ∃ t ∈ (cosetComplex K label).val, s ⊆ t ∧ t.card = d + 1 := by
  obtain ⟨g, hg⟩ := (mem_cosetComplex_iff_subset K label).mp hs
  exact ⟨fullFace K label g, (mem_cosetComplex_iff_subset K label).mpr ⟨g, fun _ h ↦ h⟩,
    hg, card_fullFace K label g⟩

/-- **Left multiplication on the coset complex.** In the common-intersection coset complex of a
finite group `G` with `d + 1` subgroup types, left multiplication on typed cosets induces an action
by permutations of the labels. It fixes unused numbers, preserves face membership, and acts
transitively on the faces of size `d + 1`. -/
theorem exists_transitive_action :
    ∃ ρ : G →* Equiv.Perm ℕ,
      (∀ a v, ρ a (label v) = label (a • v)) ∧
      (∀ a x, x ∉ Set.range label → ρ a x = x) ∧
      (∀ a s, s.map (ρ a).toEmbedding ∈ (cosetComplex K label).val ↔
        s ∈ (cosetComplex K label).val) ∧
      ∀ s ∈ (cosetComplex K label).val, ∀ t ∈ (cosetComplex K label).val,
        s.card = d + 1 → t.card = d + 1 → ∃ a : G, s.map (ρ a).toEmbedding = t := by
  classical
  let e := Equiv.ofInjective label label.injective
  let ρ := (Equiv.Perm.extendDomainHom e).comp (MulAction.toPermHom G (Σ i, G ⧸ K i))
  have hρ (a : G) (v : Σ i, G ⧸ K i) : ρ a (label v) = label (a • v) :=
    Equiv.Perm.extendDomain_apply_image _ e v
  have hmap (a g : G) : (fullFace K label g).map (ρ a).toEmbedding = fullFace K label (a * g) := by
    simp only [fullFace, Finset.map_map]
    congr 1
    ext i
    exact (hρ a ⟨i, (g : G ⧸ K i)⟩).trans
      (by rw [Sigma.smul_mk, MulAction.Quotient.smul_coe, smul_eq_mul]; rfl)
  refine ⟨ρ, hρ, fun a x hx ↦ Equiv.Perm.extendDomain_apply_not_subtype _ e hx, ?_, ?_⟩
  · intro a s
    simp only [mem_cosetComplex_iff_subset]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨a⁻¹ * g, (Finset.map_subset_map (f := (ρ a).toEmbedding)).mp ?_⟩
      rwa [hmap, mul_inv_cancel_left]
    · rintro ⟨g, hg⟩
      exact ⟨a * g, hmap a g ▸ Finset.map_subset_map.mpr hg⟩
  · intro s hs t ht hsc htc
    obtain ⟨g, hg⟩ := (mem_cosetComplex_iff_subset K label).mp hs
    obtain ⟨h, hh⟩ := (mem_cosetComplex_iff_subset K label).mp ht
    have es := Finset.eq_of_subset_of_card_le hg (by rw [card_fullFace, hsc])
    have et := Finset.eq_of_subset_of_card_le hh (by rw [card_fullFace, htc])
    exact ⟨h * g⁻¹, by rw [es, et, hmap, inv_mul_cancel_right]⟩

end MathlibExt.Combinatorics.CosetComplex
