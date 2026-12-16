/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite
public import MathlibExt.Combinatorics.Quiver.RoseCompletion
public import MathlibExt.GroupTheory.SolvableLERFBaumslagSolitarKourovka16Problem2
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finite Schreier certificates for finitely generated subgroups of free groups -/

public noncomputable section
open Function FreeGroup FiniteTrace MulAction
open MathlibExt.GroupTheory.SolvableLERFBaumslagSolitarKourovka16Problem2Wanted

namespace FreeGroup.RoseSeparation
universe u
variable {L : Type u} [DecidableEq L]

omit [DecidableEq L] in
private theorem state_bound {V : Type*} [MulAction (FreeGroup L) V] (o : V) (w : List (L × Bool)) :
    (states o w).card ≤ w.length + 1 := by
  classical
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [states_cons, List.length_cons]; exact (Finset.card_insert_le ..).trans (by omega)

omit [DecidableEq L] in
private lemma prefix_path {V : Type*} [MulAction (FreeGroup L) V] (o : V)
    (w : List (L × Bool)) {v : V}
    (hv : v ∈ states o w) :
    ∃ u : List (L × Bool), states o u ⊆ states o w ∧ FreeGroup.mk u • o = v := by
  classical
  induction w with
  | nil =>
    rw [states_nil, Finset.mem_singleton] at hv
    exact ⟨[], fun _ h ↦ h, by simp [← one_eq_mk, hv]⟩
  | cons a w ih =>
    rw [states_cons] at hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact ⟨a :: w, fun _ h ↦ h, rfl⟩
    · obtain ⟨u, hu, eq⟩ := ih h
      exact ⟨u, fun x hx ↦ by rw [states_cons]; exact Finset.mem_insert_of_mem (hu hx), eq⟩

private abbrev root (H : Subgroup (FreeGroup L)) : FreeGroup L ⧸ H :=
  ((1 : FreeGroup L) : FreeGroup L ⧸ H)

open Classical in
/- Count the common root only once. -/
def sample (H : Subgroup (FreeGroup L)) (T : Finset (FreeGroup L)) : Finset (FreeGroup L ⧸ H) :=
  insert (root H) (T.biUnion fun g ↦ (states (root H) g.toWord).erase (root H))

private lemma root_mem (H : Subgroup (FreeGroup L)) (T : Finset (FreeGroup L)) :
    root H ∈ sample H T := by
  classical exact Finset.mem_insert_self ..

private lemma trace_mem (H : Subgroup (FreeGroup L)) (T : Finset (FreeGroup L))
    {g : FreeGroup L} (hg : g ∈ T) :
    states (root H) g.toWord ⊆ sample H T := by
  classical
  intro x hx; by_cases h : x = root H
  · exact h ▸ root_mem H T
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_erase.mpr ⟨h, hx⟩⟩)

/-- **A finite sample of coset walks uses at most one plus the total reduced word length.**
Trace the reduced words in a finite set from the same root of a Schreier graph of a free
group. Each letter adds at most one vertex, even with inverse letters or backtracking.
Repeated visits and overlaps among different words do not count as new vertices.

Source: Bound derived for the finite graph construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercises 10 and 12, p. 87. -/
theorem sample_bound (H : Subgroup (FreeGroup L)) (T : Finset (FreeGroup L)) :
    (sample H T).card ≤ 1 + ∑ g ∈ T, g.norm := by
  classical
  apply (Finset.card_insert_le ..).trans
  rw [add_comm 1]; apply Nat.add_le_add_right
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ ↦ ?_)
  rw [Finset.card_erase_of_mem (FiniteTrace.first_mem (root H) g.toWord)]
  have := state_bound (root H) g.toWord; change _ ≤ g.toWord.length; omega

/-- **A finite permutation model reads the original endpoints of every sampled coset walk.**
Start at the identity coset of any subgroup $H$ of a free group. For any finite set of
group elements, one transitive action on the traced vertices reads the original coset
endpoint for every sampled word. Equalities and distinctions are preserved among those
endpoints; the original coset space itself can be infinite.

Source: Derived from the completion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 10, p. 87. -/
theorem finite_model (H : Subgroup (FreeGroup L)) (T : Finset (FreeGroup L)) :
    ∃ (σ : L → Equiv.Perm (sample H T)) (o : sample H T), o.val = (1 : FreeGroup L) ∧
      (Quiver.SchreierGraph.labelling (sample H T) σ).IsCovering ∧
      (∀ v, ∃ g : FreeGroup L, lift σ g o = v) ∧
      ∀ g ∈ T, (lift σ g o).val = (g : FreeGroup L ⧸ H) := by
  classical
  obtain ⟨σ, hs⟩ := FiniteTrace.complete (X := L) (sample H T)
  let o : sample H T := ⟨root H, root_mem H T⟩
  refine ⟨σ, o, rfl, Quiver.SchreierGraph.labelling_isCovering σ, ?_, fun g hg ↦ ?_⟩
  · intro v
    have hv : v.val ∈ insert (root H) (T.biUnion fun g ↦
        (states (root H) g.toWord).erase (root H)) := v.property
    rw [Finset.mem_insert] at hv
    rcases hv with h | h
    · exact ⟨1, by rw [_root_.map_one]; exact Subtype.ext h.symm⟩
    · obtain ⟨g, hg, hv⟩ := Finset.mem_biUnion.mp h
      obtain ⟨u, hu, endpt⟩ := prefix_path (root H) g.toWord (Finset.mem_of_mem_erase hv)
      exact ⟨FreeGroup.mk u, Subtype.ext ((FiniteTrace.read _ σ hs o u
        (hu.trans (trace_mem H T hg))).trans endpt)⟩
  · have e := FiniteTrace.read _ σ hs o g.toWord (trace_mem H T hg)
    rw [mk_toWord] at e; exact e.trans (by simp [o, root, MulAction.Quotient.smul_mk, smul_eq_mul])

omit [DecidableEq L] in
private lemma read_fix {H : Subgroup (FreeGroup L)} {D : Type*} [MulAction (FreeGroup L) D] {o : D}
    {ι : D ↪ (FreeGroup L ⧸ H)} (h0 : ι o = root H) {g : FreeGroup L}
    (hg : ι (g • o) = (g : FreeGroup L ⧸ H)) :
    g ∈ stabilizer (FreeGroup L) o ↔ g ∈ H := by
  have hs : g • root H = (g : FreeGroup L ⧸ H) := by
    simp [root, MulAction.Quotient.smul_mk, smul_eq_mul]
  conv_rhs => rw [← stabilizer_quotient H]
  change g • o = o ↔ g • root H = root H
  rw [← ι.injective.eq_iff, hg, h0, hs]

/-- **One finite-index overgroup excludes a finite family of outsiders with a sheet bound.**
Let $A$ generate a subgroup $H$ of a free group, with $A$ finite, and let $B$ be a finite
set disjoint from $H$. A single subgroup $K$ contains $H$, avoids all of $B$, and has index
at most one plus the sum of the reduced lengths of the words in $A\cup B$. The index counts
an orbit of the root, not the size of the permutation group. Normality of $K$ is not asserted.

Source: For a finitely generated ambient free group and one outsider the separation is
posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 12, p. 87, using Exercise 10. The simultaneous bound and the
arbitrary generator type are derived here. -/
theorem finite_overgroup (A B : Finset (FreeGroup L)) (H : Subgroup (FreeGroup L))
    (gen : Subgroup.closure (A : Set (FreeGroup L)) = H)
    (avoid : ∀ b ∈ B, b ∉ H) : ∃ K : Subgroup (FreeGroup L), H ≤ K ∧ K.FiniteIndex ∧
      (∀ b ∈ B, b ∉ K) ∧ K.index ≤ 1 + ∑ g ∈ A ∪ B, g.norm := by
  classical
  let T := A ∪ B
  obtain ⟨σ, o, ho, _, trans, read⟩ := finite_model H T
  let _ : MulAction (FreeGroup L) (sample H T) := MulAction.compHom _ (lift σ)
  let K := stabilizer (FreeGroup L) o
  have test (g : FreeGroup L) (h : g ∈ T) : g ∈ K ↔ g ∈ H :=
    read_fix (ι := Function.Embedding.subtype _) ho (read g h)
  refine ⟨K, ?_, ?_, fun b hb h ↦ avoid b hb ((test b (Finset.mem_union_right _ hb)).mp h), ?_⟩
  · rw [← gen]; apply (Subgroup.closure_le K).mpr
    intro g hg; exact (test g (Finset.mem_union_left _ hg)).mpr (gen ▸ Subgroup.subset_closure hg)
  · let _ : Finite (FreeGroup L ⧸ K) :=
      Finite.of_equiv _ (orbitEquivQuotientStabilizer (FreeGroup L) o)
    exact Subgroup.finiteIndex_of_finite_quotient
  · rw [show K.index = (orbit (FreeGroup L) o).ncard from index_stabilizer ..]
    have orb : orbit (FreeGroup L) o = Set.univ := Set.eq_univ_of_forall fun v ↦ trans v
    rw [orb, Set.ncard_univ]; simpa using sample_bound H T

omit [DecidableEq L] in
private theorem separated {H : Subgroup (FreeGroup L)} (hH : H.FG) (B : Finset (FreeGroup L))
    (hx : ∀ x ∈ B, x ∉ H) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (q : FreeGroup L →* Q),
      Surjective q ∧ ∀ x ∈ B, q x ∉ H.map q := by
  classical
  obtain ⟨A, gen⟩ := Subgroup.isMulFG_iff.mp hH
  obtain ⟨K, le, idx, out, _⟩ := finite_overgroup A B H gen hx
  let q := MulAction.toPermHom (FreeGroup L) ((FreeGroup L) ⧸ K)
  refine ⟨q.range, inferInstance, inferInstance, q.rangeRestrict, q.rangeRestrict_surjective,
    fun x hB ↦ ?_⟩
  rintro ⟨y, hy, eq⟩
  apply out x hB; rw [← stabilizer_quotient K]; change q x (root K) = root K
  have he : q y = q x := congrArg Subtype.val eq
  rw [← he]
  exact (show y ∈ stabilizer (FreeGroup L) (root K) by rw [stabilizer_quotient]; exact le hy)

/-- **One finite quotient keeps finitely many outsiders outside a free subgroup's image.**
Let $H$ be a finitely generated subgroup of a free group of any rank. Given a finite set
$B$ disjoint from $H$, there is a single surjection onto a finite group taking each member
of $B$ outside the image of $H$. The quotient is the image of the permutation action, not
a quotient by the generally nonnormal point stabilizer.

Source: Simultaneous version derived from the separation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 12, p. 87, for one outsider in a finitely generated free group. -/
theorem common_quotient {G : Type u} [Group G] [IsFreeGroup G] (H : Subgroup G) (hH : H.FG)
    (B : Finset G) (hb : ∀ b ∈ B, b ∉ H) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (q : G →* Q),
      Surjective q ∧ ∀ b ∈ B, q b ∉ H.map q := by
  classical
  let e := IsFreeGroup.toFreeGroup G
  have out : ∀ z ∈ B.map e.toEquiv.toEmbedding, z ∉ H.map e.toMonoidHom := by
    intro z hz; obtain ⟨b, hB, rfl⟩ := Finset.mem_map.mp hz
    rintro ⟨y, hy, eq⟩; exact hb b hB (e.injective eq ▸ hy)
  obtain ⟨Q, grp, fin, q, onto, h⟩ := separated (H := H.map e.toMonoidHom) inferInstance _ out
  refine ⟨Q, grp, fin, q.comp e.toMonoidHom, onto.comp e.surjective, fun x hx ↦ ?_⟩
  exact fun ⟨y, hy, eq⟩ ↦ h (e x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩) ⟨e y, ⟨y, hy, rfl⟩, eq⟩

/-- **Free groups are subgroup separable.**
For every finitely generated subgroup $H$ of a free group and every $x\notin H$, some
homomorphism to a finite group sends $x$ outside the entire image of $H$. The ambient group
may be free on infinitely many generators. Separating $x$ only from the identity would not
suffice when $H$ is nontrivial.

Source: Finite-index separation for finitely generated free groups is posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §1.A, Exercise 12, p. 87. The arbitrary-rank finite-quotient formulation
and proof by coset traces are derived here. -/
theorem free_groups_subgroup_separable (G : Type) [Group G] [IsFreeGroup G] :
    IsLocallySubgroupSeparable G := by
  classical
  intro H hH x hx
  obtain ⟨Q, grp, fin, q, _, h⟩ := common_quotient H hH {x} (by simpa using hx)
  exact ⟨Q, grp, fin, q, h x (Finset.mem_singleton_self _)⟩

end FreeGroup.RoseSeparation
end
