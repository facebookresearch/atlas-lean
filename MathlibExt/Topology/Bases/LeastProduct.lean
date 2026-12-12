/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Bases.Indispensable

/-!
# Least bases of product topologies

## References

* J. P. May,
  [*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
  Lemma 2.10, p. 4.
-/

public section

open Set Topology Function

namespace TopologicalSpace.LeastBasis

variable {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]

private lemma self_mem {X : Type*} [TopologicalSpace X] (x : X) : x ∈ nhdsKer {x} :=
  subset_nhdsKer (mem_singleton x)

private lemma image_ker (x : ∀ i, A i) (j : ι) :
    eval j '' nhdsKer {x} = nhdsKer {x j} := by
  rw [nhdsKer_singleton_pi]; exact eval_image_pi (mem_univ _) ⟨x, fun i _ => self_mem _⟩

/-- **When a point of an arbitrary product has a least open neighborhood.**
Its neighborhood kernel is open precisely when every coordinate kernel is open and only
finitely many of them are proper subsets of their factors. The latter condition is about
this point, not just the number of nontrivial factors.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Lemma 2.10, p. 4, for binary products of finite spaces. This criterion for arbitrary
products is derived here. -/
theorem isOpen_ker_pi_iff (x : ∀ i, A i) :
    IsOpen (nhdsKer {x}) ↔ (∀ i, IsOpen (nhdsKer {x i})) ∧
      {i | nhdsKer {x i} ≠ univ}.Finite := by
  classical
  constructor
  · intro ho
    refine ⟨fun i => image_ker x i ▸ isOpenMap_eval i _ ho, ?_⟩
    obtain ⟨F, U, ok, sub⟩ := isOpen_pi_iff.mp ho x (self_mem x)
    apply F.finite_toSet.subset
    intro i h; by_contra miss
    apply h; apply eq_univ_of_forall; intro a
    have upd : update x i a ∈ (F : Set ι).pi U := by
      intro j hj; rw [update_of_ne (show j ≠ i from fun e => miss (e ▸ hj))]; exact (ok j hj).2
    have mem := sub upd; rw [nhdsKer_singleton_pi] at mem
    simpa using mem i trivial
  · rintro ⟨o, fin⟩; rw [nhdsKer_singleton_pi]
    let F := {i | nhdsKer {x i} ≠ univ}
    have eq : univ.pi (fun i => nhdsKer {x i}) = F.pi (fun i => nhdsKer {x i}) := by
      ext f; refine ⟨fun h i _ => h i trivial, fun h i _ => ?_⟩
      by_cases hi : nhdsKer {x i} = univ
      · change f i ∈ nhdsKer {x i}; rw [hi]; trivial
      · exact h i hi
    rw [eq]; exact isOpen_set_pi fin fun i _ => o i

/-- **Indispensable opens of a binary product are rectangles.**
An open set that belongs to every basis of a product is exactly a rectangle whose two
factors each belong to every basis of the corresponding space. This also describes the
least basis of a binary product of finite spaces.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Lemma 2.10, p. 4, for finite spaces. The description of indispensable opens without
assuming either factor has a least basis is derived here. -/
theorem indispensable_prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    indispensable (X × Y) = image2 (· ×ˢ ·) (indispensable X) (indispensable Y) := by
  ext S; constructor
  · rintro ⟨op, ⟨x,y⟩, rfl⟩; rw [nhdsKer_pair] at op ⊢
    have a := op.preimage (continuous_id.prodMk (continuous_const (y := y)))
    have b := op.preimage ((continuous_const (y := x)).prodMk continuous_id)
    have ax : IsOpen (nhdsKer {x}) := by
      convert a using 1; ext z; exact ⟨fun hz => ⟨hz, self_mem y⟩, And.left⟩
    have by' : IsOpen (nhdsKer {y}) := by
      convert b using 1; ext z; exact ⟨fun hz => ⟨self_mem x, hz⟩, And.right⟩
    exact ⟨_, ⟨ax, x, rfl⟩, _, ⟨by', y, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨ox, x, rfl⟩, _, ⟨oy, y, rfl⟩, rfl⟩
    exact ⟨ox.prod oy, (x,y), nhdsKer_pair x y⟩

/-- **The least basis of a binary product is the product of the least bases.**
Given the least topological bases of two spaces, all rectangles with one side from each
of those bases form the least basis of their product. No finiteness is required.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Lemma 2.10, p. 4, for finite spaces. The assertion given least bases in general is
derived here. -/
theorem isLeast_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set (Set X)} {C : Set (Set Y)} (b : IsLeast {D | IsTopologicalBasis D} B)
    (c : IsLeast {D | IsTopologicalBasis D} C) :
    IsLeast {D | IsTopologicalBasis D} (image2 (· ×ˢ ·) B C) := by
  apply (isLeast_iff _).mpr
  exact ⟨b.1.prod c.1, by rw [((isLeast_iff _).mp b).2, ((isLeast_iff _).mp c).2,
    indispensable_prod]⟩

/-- **Existence of a least topological basis for an arbitrary nonempty product.**
A nonempty product has a least basis exactly when each factor has one and, except for
finitely many factors, some point has the whole factor as its least neighborhood.
The exceptional factors need not be finite spaces. The nonempty-product condition
matters: one empty factor makes the entire product empty.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Lemma 2.10, p. 4, for the finite-space binary product formula. The necessary and
sufficient conditions for infinite products are derived here. -/
theorem exists_least_pi_iff [Nonempty (∀ i, A i)] :
    (∃ B : Set (Set (∀ i, A i)), IsLeast {D | IsTopologicalBasis D} B) ↔
      (∀ i, ∃ B : Set (Set (A i)), IsLeast {D | IsTopologicalBasis D} B) ∧
      {i | ¬ ∃ a : A i, nhdsKer {a} = univ}.Finite := by
  classical
  rw [exists_least_iff]; simp_rw [exists_least_iff]
  let d : ∀ i, A i := Classical.choice inferInstance
  constructor
  · intro h; constructor
    · intro j z U hz o
      let f := update d j z
      have fj : f j = z := update_self ..
      obtain ⟨p, op, mem, sub⟩ := h f (eval j ⁻¹' U) (show f j ∈ U from fj.symm ▸ hz)
        (o.preimage (continuous_apply j))
      refine ⟨p j, ((isOpen_ker_pi_iff p).mp op).1 j, ?_, ?_⟩
      · rw [nhdsKer_singleton_pi] at mem; exact fj ▸ mem j trivial
      · rw [← image_ker p j]; exact image_subset_iff.mpr sub
    · obtain ⟨p, op, _, _⟩ := h d univ trivial isOpen_univ
      exact ((isOpen_ker_pi_iff p).mp op).2.subset (fun i hi eq => hi ⟨p i, eq⟩)
  · rintro ⟨h, fin⟩ f O hf ho
    obtain ⟨F, U, ok, sub⟩ := isOpen_pi_iff.mp ho f hf
    let J := {i | ¬ ∃ a : A i, nhdsKer {a} = univ} ∪ (F : Set ι)
    have one (i) : ∃ y : A i, IsOpen (nhdsKer {y}) ∧ f i ∈ nhdsKer {y} ∧
        (i ∈ F → nhdsKer {y} ⊆ U i) ∧ (i ∉ J → nhdsKer {y} = univ) := by
      by_cases hi : i ∈ F
      · obtain ⟨y, o, mem, le⟩ := h i (f i) (U i) (ok i hi).2 (ok i hi).1
        exact ⟨y, o, mem, fun _ => le, fun hj => (hj (Or.inr hi)).elim⟩
      · by_cases hj : ∃ a : A i, nhdsKer {a} = univ
        · obtain ⟨a, eq⟩ := hj
          exact ⟨a, eq ▸ isOpen_univ, eq ▸ mem_univ _, fun hi' => (hi hi').elim, fun _ => eq⟩
        · obtain ⟨y, o, mem, _⟩ := h i (f i) univ trivial isOpen_univ
          exact ⟨y, o, mem, fun hi' => (hi hi').elim, fun hm => (hm (Or.inl hj)).elim⟩
    choose p op mem inside outside using one
    refine ⟨p, (isOpen_ker_pi_iff p).mpr ⟨op, (fin.union F.finite_toSet).subset ?_⟩, ?_, ?_⟩
    · intro i hi; by_contra hj; exact hi (outside i hj)
    · rw [nhdsKer_singleton_pi]; exact fun i _ => mem i
    · rw [nhdsKer_singleton_pi]; exact fun g hg => sub fun i hi => inside i hi (hg i trivial)

end TopologicalSpace.LeastBasis
