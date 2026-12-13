/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.Int

/-! # Countable character of a closed set and its collapsed point -/

public section
open Set Filter Topology Metric TopologicalSpace
namespace ClosedCollapse
variable {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] {A : Set X}

/-- **Countable outer character of a closed set detects its compact boundary.**
Let $A$ be closed in a metric space $X$. There is a countable family of neighborhoods of $A$
such that each neighborhood of $A$ contains a member of the family if and only if the boundary
of $A$ is compact. No compactness of $A$ or completeness of $X$ is assumed.

Source: Derived here in connection with the quotient example requested in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§21, Problem 21.6, p. 115. The exercise does not state this criterion. -/
theorem outer_iff (hA : IsClosed A) : (𝓝ˢ A).IsCountablyGenerated ↔ IsCompact (frontier A) := by
  classical
  constructor
  · intro H; apply isCompact_iff_isSeqCompact.mpr
    intro a ha; by_contra bad
    obtain ⟨B, hB⟩ := (𝓝ˢ A).exists_antitone_basis
    have pick (n : ℕ) : ∃ b ∈ Aᶜ, b ∈ B n ∧ dist b (a n) < 1 / ((n : ℝ) + 1) := by
      have hi := ha n
      rw [frontier_eq_closure_inter_closure, hA.closure_eq] at hi
      have hf := mem_closure_iff_frequently.mp hi.2
      have hn := mem_nhdsSet_iff_forall.mp (hB.mem n) (a n) hi.1
      obtain ⟨x, hx, hxb, hxd⟩ := (hf.and_eventually (inter_mem hn
        (ball_mem_nhds (a n) (by positivity : 0 < 1 / ((n : ℝ) + 1))))).exists
      exact ⟨x, hx, hxb, hxd⟩
    choose b outside inside near using pick
    have hd : Tendsto (fun n => dist (b n) (a n)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun n => (near n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have closed : IsClosed (range b) := isClosed_range_of_not_tendsto fun z φ hφ hb => by
      have lim : Tendsto (a ∘ φ) atTop (𝓝 z) := hb.congr_dist (hd.comp hφ.tendsto_atTop)
      exact bad ⟨z, isClosed_frontier.mem_of_tendsto lim (.of_forall fun n => ha (φ n)), φ, hφ, lim⟩
    have good : (range b)ᶜ ∈ 𝓝ˢ A := closed.isOpen_compl.mem_nhdsSet.mpr <| by
      rintro _ hx ⟨n, rfl⟩; exact outside n hx
    obtain ⟨n, sub⟩ := hB.mem_iff.mp good
    exact sub (inside n) (mem_range_self n)
  · intro hc
    have hh : (𝓝ˢ (frontier A)).HasBasis (fun _ : ℕ => True)
        (fun n => thickening (1 / ((n : ℝ) + 1)) (frontier A)) := by
      apply (hasBasis_nhdsSet_thickening hc).to_hasBasis
      · intro ε hε; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact ⟨n, trivial, thickening_mono hn.le _⟩
      · intro n _; exact ⟨_, by positivity, Subset.rfl⟩
    have := hh.isCountablyGenerated
    have eq := (closure_eq_interior_union_frontier A).symm.trans hA.closure_eq
    rw [← eq, nhdsSet_union, nhdsSet_interior]; infer_instance

private lemma closed_map {q : X → Y} (hq : IsQuotientMap q) (hA : IsClosed A)
    (ker : ∀ x y, q x = q y ↔ x = y ∨ x ∈ A ∧ y ∈ A) : IsClosedMap q := by
  intro S hS; apply hq.isClosed_preimage.mp
  by_cases dis : Disjoint S A
  · have e : q ⁻¹' (q '' S) = S := by
      refine Subset.antisymm ?_ (subset_preimage_image ..); rintro x ⟨y, hy, eq⟩
      rcases (ker y x).mp eq with rfl | ⟨h, _⟩
      · exact hy
      · exact (disjoint_left.mp dis hy h).elim
    rwa [e]
  · obtain ⟨y, hys, hya⟩ := not_disjoint_iff_nonempty_inter.mp dis
    have e : q ⁻¹' (q '' S) = S ∪ A := by
      ext x; constructor
      · rintro ⟨z, hz, he⟩; rcases (ker z x).mp he with rfl | ⟨_, hx⟩
        · exact Or.inl hz
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact mem_image_of_mem q hx
        · exact ⟨y, hys, (ker y x).mpr (.inr ⟨hya, hx⟩)⟩
    rw [e]; exact hS.union hA

/-- **The collapsed point has a countable neighborhood base exactly when the boundary is compact.**
Let $A$ be a nonempty closed subset of a metric space $X$. Give $X/A$ the quotient topology
obtained by identifying all of $A$ to one point and leaving every other point distinct. The
image of $A$ has a countable neighborhood base if and only if the boundary of $A$ in $X$ is
compact.

Source: Derived here for the example prompt posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§21, Problem 21.6, p. 115. Only an example of loss of second countability is requested there. -/
theorem at_point_iff {q : X → Y} (hq : IsQuotientMap q) (hA : IsClosed A)
    (ker : ∀ x y, q x = q y ↔ x = y ∨ x ∈ A ∧ y ∈ A) {a : X} (ha : a ∈ A) :
    (𝓝 (q a)).IsCountablyGenerated ↔ IsCompact (frontier A) := by
  have fiber : q ⁻¹' {q a} = A := by
    ext x; change q x = q a ↔ x ∈ A; rw [ker]; aesop
  have h := (closed_map hq hA ker).comap_nhds_eq hq.continuous (q a)
  rw [fiber] at h
  rw [← outer_iff hA, ← h]
  constructor
  · intro hc; infer_instance
  · intro hc; rw [← map_comap_of_surjective hq.surjective (𝓝 (q a))]; infer_instance

/-- **Collapsing a closed subset preserves second countability exactly for compact boundary.**
Let $A$ be a nonempty closed subset of a second-countable metric space $X$. The quotient formed
by identifying $A$ to a point, with no other identifications, is second countable if and only
if the boundary of $A$ in $X$ is compact.

Source: Derived here in connection with the example requested in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§21, Problem 21.6, p. 115. No general equivalence is asserted in that exercise. -/
theorem secondCountable_iff [SecondCountableTopology X] {q : X → Y} (hq : IsQuotientMap q)
    (hA : IsClosed A) (hne : A.Nonempty) (ker : ∀ x y, q x = q y ↔ x = y ∨ x ∈ A ∧ y ∈ A) :
    SecondCountableTopology Y ↔ IsCompact (frontier A) := by
  classical
  obtain ⟨a, ha⟩ := hne
  constructor
  · intro h; exact (at_point_iff hq hA ker ha).mp inferInstance
  · intro hc; have := (at_point_iff hq hA ker ha).mpr hc
    obtain ⟨V, hv, base⟩ := (nhds_basis_opens (q a)).exists_antitone_subbasis
    let outside (S : Set X) := q '' (S \ A)
    have sat (S : Set X) : q ⁻¹' outside S = S \ A := by
      refine Subset.antisymm ?_ (subset_preimage_image ..); rintro y ⟨x, hx, he⟩
      exact ((ker x y).mp he).elim (fun e => e ▸ hx) (fun h => (hx.2 h.1).elim)
    let B := range V ∪ outside '' countableBasis X
    apply IsTopologicalBasis.secondCountableTopology (b := B) ?_
      ((countable_range V).union ((countable_countableBasis X).image outside))
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ (⟨n, rfl⟩ | ⟨S, hS, rfl⟩)
      · exact (hv n).2
      · exact hq.isOpen_preimage.mp (sat S ▸ (isOpen_of_mem_countableBasis hS).sdiff hA)
    · rintro y O hy hO
      by_cases he : y = q a
      · subst y; obtain ⟨n, hn⟩ := base.mem_iff.mp (hO.mem_nhds hy)
        exact ⟨V n, .inl (mem_range_self n), (hv n).1, hn⟩
      · obtain ⟨x, rfl⟩ := hq.surjective y
        obtain ⟨S, hs, hx, inc⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hy
          (hO.preimage hq.continuous)
        have hxa : x ∉ A := fun h => he ((ker x a).mpr (.inr ⟨h, ha⟩))
        exact ⟨outside S, .inr ⟨S, hs, rfl⟩, ⟨x, ⟨hx, hxa⟩, rfl⟩,
          image_subset_iff.mpr fun t ht => inc ht.1⟩

/- Kept independent of the metric: the quotient identifies no points outside the chosen set. -/
def rel {T : Type*} (S : Set T) : Setoid T where
  r x y := x = y ∨ x ∈ S ∧ y ∈ S
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => .inl e.symm) (fun e => .inr e.symm),
    by
      rintro _ _ _ (rfl | h) h'
      · exact h'
      · rcases h' with rfl | k
        · exact .inr h
        · exact .inr ⟨h.1, k.2⟩⟩

lemma mk_eq {T : Type*} (S : Set T) (x y : T) :
    Quotient.mk (rel S) x = Quotient.mk (rel S) y ↔ x = y ∨ x ∈ S ∧ y ∈ S := Quotient.eq

/-- **Collapsing the integers or a closed ray has different countability outcomes.**
Start with the usual real line. If all integers are identified with one another and every
noninteger stays distinct, the common image of the integers has no countable neighborhood base
and the quotient is not second countable. If instead the closed ray $[0,\infty)$ is collapsed,
the quotient is second countable. Both spaces have the quotient topology, and the first
identification is not the additive quotient by integer translations.

Source: An example losing second countability is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§21, Problem 21.6, p. 115. The specific quotients and the comparison are derived here. -/
theorem real_line_contrast :
    let S := range ((↑) : ℤ → ℝ)
    ¬ (𝓝 (Quotient.mk (rel S) 0)).IsCountablyGenerated ∧ ¬ SecondCountableTopology
      (Quotient (rel S)) ∧ SecondCountableTopology (Quotient (rel (Ici (0 : ℝ)))) := by
  intro S
  have hc : IsClosed S := Int.isClosedEmbedding_coe_real.isClosed_range
  have hi : interior S = ∅ :=
    interior_eq_empty_iff_dense_compl.mpr ((countable_range _).dense_compl ℝ)
  have hn : ¬ IsCompact (frontier S) := by
    rw [frontier, hc.closure_eq, hi, sdiff_empty]
    intro h
    have hh : IsCompact ((fun n : ℤ => (n : ℝ)) ⁻¹' S) :=
      Int.isClosedEmbedding_coe_real.isCompact_preimage h
    exact noncompact_univ ℤ (by simpa [S] using hh)
  have h0 : (0 : ℝ) ∈ S := ⟨0, Int.cast_zero⟩
  refine ⟨fun h => hn ((at_point_iff isQuotientMap_quotient_mk' hc (mk_eq S) h0).mp h),
    fun h => hn ((secondCountable_iff isQuotientMap_quotient_mk' hc ⟨0, h0⟩ (mk_eq S)).mp h), ?_⟩
  apply (secondCountable_iff isQuotientMap_quotient_mk' isClosed_Ici nonempty_Ici (mk_eq _)).mpr
  rw [frontier_Ici]; exact isCompact_singleton

end ClosedCollapse
