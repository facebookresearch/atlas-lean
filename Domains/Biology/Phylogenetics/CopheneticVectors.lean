/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Cover
public import Mathlib.Order.Hom.Lattice
import Mathlib.Order.Preorder.Finite

/-!
# Cophenetic reconstruction of rooted phylogenetic trees

We use the ancestor order, with the root at the bottom. A vertex is either the root or the
meet of two (possibly equal) taxa. Comparing the depths of three meets then determines whether
one meet lies below another. This reconstructs the entire weighted, labelled tree without
assuming a tree-metric reconstruction theorem.
-/

@[expose] public section

namespace Phylogenetics

/-- A weighted phylogenetic tree on `n` taxa in ancestor-order coordinates. Its vertices form a
finite meet-semilattice with least element (the root), and the ancestors of each vertex form a
chain. Arcs are covers; their weights are the differences of strictly increasing real depths,
with root depth zero. Distinct taxa label distinct vertices. Every leaf is labelled; each
unlabelled nonroot has at least two children. Internal labels and a one-child unlabelled root
are allowed. The conditions exclude an empty taxon set, since a finite rooted tree has a leaf.

Sources: Cardona, Mir, Rosselló, Rotger and Sánchez, *Cophenetic metrics for phylogenetic trees,
after Sokal and Rohlf*, BMC Bioinformatics 14 (2013), 3, “Basic definitions and notations”,
https://doi.org/10.1186/1471-2105-14-3. -/
structure WeightedTree (n : ℕ) (V : Type*) [SemilatticeInf V] [OrderBot V] where
  finite_vertices : Finite V
  ancestors : ∀ {a b v : V}, a ≤ v → b ≤ v → a ≤ b ∨ b ≤ a
  depth : V → ℝ
  depth_root : depth ⊥ = 0
  depth_strictMono : StrictMono depth
  label : Fin n ↪ V
  leaf_label : ∀ v, IsMax v → ∃ i, label i = v
  branch : ∀ v, v ≠ ⊥ → (∀ i, label i ≠ v) → ∃ a b, v ⋖ a ∧ v ⋖ b ∧ a ≠ b

namespace WeightedTree

variable {n : ℕ} {V W : Type*} [SemilatticeInf V] [OrderBot V] [SemilatticeInf W] [OrderBot W]

/-- For a weighted rooted phylogenetic tree on `n` taxa and any two taxa `i,j`, their cophenetic
value is the depth of their lowest common ancestor; when `i = j` it is the taxon's own depth.

Sources: Cardona, Mir, Rosselló, Rotger and Sánchez, BMC Bioinformatics 14 (2013), 3,
“Cophenetic vectors”, https://doi.org/10.1186/1471-2105-14-3. -/
def copheneticValue (T : WeightedTree n V) (i j : Fin n) : ℝ :=
  T.depth (T.label i ⊓ T.label j)

/-- The cophenetic vector of a weighted rooted phylogenetic tree on `n` taxa has one real
coordinate per upper-triangular pair `i ≤ j`, the depth of the lowest common ancestor of
those taxa. The pair itself indexes the coordinate, rather than its lexicographic rank.

Sources: Cardona, Mir, Rosselló, Rotger and Sánchez, BMC Bioinformatics 14 (2013), 3,
“Cophenetic vectors”, https://doi.org/10.1186/1471-2105-14-3. -/
def copheneticVector (T : WeightedTree n V) (q : {q : Fin n × Fin n // q.1 ≤ q.2}) : ℝ :=
  T.copheneticValue q.val.1 q.val.2

/-- For two weighted rooted phylogenetic trees on the same `n` taxa and `p = 0` or `1 ≤ p`,
the cophenetic distance counts differing upper-triangular coordinates at `p = 0`; otherwise
it is the `p`-th root of the sum of the `p`-th powers of their absolute differences.

Sources: Cardona, Mir, Rosselló, Rotger and Sánchez, BMC Bioinformatics 14 (2013), 3,
“Cophenetic metrics”, https://doi.org/10.1186/1471-2105-14-3. -/
noncomputable def copheneticDist (p : {p : ℝ // p = 0 ∨ 1 ≤ p})
    (T : WeightedTree n V) (U : WeightedTree n W) : ℝ := by
  classical
  exact if p.val = 0 then ↑(Finset.univ.filter fun q => T.copheneticVector q ≠
    U.copheneticVector q).card else
    (∑ q, |T.copheneticVector q - U.copheneticVector q| ^ p.val) ^ p.val⁻¹

/-- Two weighted rooted phylogenetic trees on the same `n` taxa are isomorphic when there
is a bijection preserving and reflecting the ancestor order, taking each taxon to the same
taxon and preserving every vertex depth. This preserves the root and covers, and hence the
arc weights, which are differences of endpoint depths.

Sources: Cardona, Mir, Rosselló, Rotger and Sánchez, BMC Bioinformatics 14 (2013), 3,
“Basic definitions and notations”, https://doi.org/10.1186/1471-2105-14-3. -/
def Isomorphic (T : WeightedTree n V) (U : WeightedTree n W) : Prop :=
  ∃ e : V ≃o W, (∀ i, e (T.label i) = U.label i) ∧ ∀ v, U.depth (e v) = T.depth v

private theorem descendant_label (T : WeightedTree n V) (v : V) : ∃ i, v ≤ T.label i := by
  letI := T.finite_vertices
  obtain ⟨w, hvw, hw⟩ := (Set.toFinite (Set.Ici v)).exists_maximal ⟨v, le_rfl⟩
  obtain ⟨i, rfl⟩ := T.leaf_label w (fun h => hw (hvw.trans h) h)
  exact ⟨i, hvw⟩

-- On a single root-to-tip path no vertex lies strictly between a parent and child.
private theorem child_le (T : WeightedTree n V) {p a x v : V} (ha : p ⋖ a)
    (hav : a ≤ v) (hxv : x ≤ v) (hpx : p < x) : a ≤ x := by
  rcases T.ancestors hav hxv with h | h
  · exact h
  · exact ((ha.eq_or_eq hpx.le h).resolve_left hpx.ne').ge

private theorem meet_of_branches (T : WeightedTree n V) {p a b x y : V}
    (ha : p ⋖ a) (hb : p ⋖ b) (hab : a ≠ b) (hx : a ≤ x) (hy : b ≤ y) : x ⊓ y = p := by
  have hp : p ≤ x ⊓ y := le_inf (ha.le.trans hx) (hb.le.trans hy)
  apply Eq.symm
  apply hp.eq_of_not_lt
  intro h
  have hax := T.child_le ha hx (inf_le_left : x ⊓ y ≤ x) h
  have hby := T.child_le hb hy (inf_le_right : x ⊓ y ≤ y) h
  rcases T.ancestors hax hby with hle | hle
  · exact hab ((hb.eq_or_eq ha.le hle).resolve_left ha.lt.ne')
  · exact hab.symm ((ha.eq_or_eq hb.le hle).resolve_left hb.lt.ne')

-- Give the root its own auxiliary mark, even when it already carries a taxon.
private def marked (T : WeightedTree n V) : Option (Fin n) → V
  | none => ⊥
  | some i => T.label i

private def vertex (T : WeightedTree n V) (q : Option (Fin n) × Option (Fin n)) : V :=
  T.marked q.1 ⊓ T.marked q.2

private theorem vertex_surjective (T : WeightedTree n V) : Function.Surjective T.vertex := by
  intro v
  by_cases hr : v = ⊥
  · exact ⟨(none, none), by simp [vertex, marked, hr]⟩
  by_cases hl : ∃ i, T.label i = v
  · obtain ⟨i, rfl⟩ := hl
    exact ⟨(some i, some i), by simp [vertex, marked]⟩
  obtain ⟨a, b, ha, hb, hab⟩ := T.branch v hr (fun i hi => hl ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := T.descendant_label a
  obtain ⟨j, hj⟩ := T.descendant_label b
  exact ⟨(some i, some j), T.meet_of_branches ha hb hab hi hj⟩

private theorem depth_le_iff (T : WeightedTree n V) {a b v : V} (ha : a ≤ v) (hb : b ≤ v) :
    T.depth a ≤ T.depth b ↔ a ≤ b := by
  refine ⟨fun h => ?_, T.depth_strictMono.monotone⟩
  rcases T.ancestors ha hb with hab | hba
  · exact hab
  · exact (hba.eq_of_not_lt fun hlt => (T.depth_strictMono hlt).not_ge h).ge

private theorem meet_le_test (T : WeightedTree n V) (a b c d : V) :
    a ⊓ b ≤ c ⊓ d ↔ T.depth (a ⊓ b) ≤ T.depth (a ⊓ c) ∧
      T.depth (a ⊓ b) ≤ T.depth (c ⊓ d) := by
  constructor
  · intro h
    exact ⟨T.depth_strictMono.monotone (le_inf inf_le_left (h.trans inf_le_left)),
      T.depth_strictMono.monotone h⟩
  · rintro ⟨h₁, h₂⟩
    have hac := (T.depth_le_iff (inf_le_left : a ⊓ b ≤ a) (inf_le_left : a ⊓ c ≤ a)).mp h₁
    exact (T.depth_le_iff (hac.trans inf_le_right) inf_le_left).mp h₂

private theorem value_eq_of_vector_eq (T : WeightedTree n V) (U : WeightedTree n W)
    (h : T.copheneticVector = U.copheneticVector) (i j : Fin n) :
    T.copheneticValue i j = U.copheneticValue i j := by
  rcases le_total i j with hij | hji
  · exact congrFun h ⟨(i, j), hij⟩
  · simpa only [copheneticVector, copheneticValue, inf_comm] using congrFun h ⟨(j, i), hji⟩

/-- For two finite rooted phylogenetic trees with positive arc weights on the same `n` taxa,
the upper-triangular cophenetic vectors (including taxon depths on the diagonal) are equal
if and only if the trees are isomorphic as rooted, weighted, taxon-labelled trees. Internal
taxa and an unlabelled one-child root are allowed; all leaves and nonroot one-child vertices
must be labelled.

Sources: Cardona, Mir, Rosselló, Rotger and Sánchez, *Cophenetic metrics for phylogenetic trees,
after Sokal and Rohlf*, BMC Bioinformatics 14 (2013), 3, Theorem 1,
https://doi.org/10.1186/1471-2105-14-3. The converse is invariance under isomorphism. -/
theorem copheneticVector_eq_iff_isomorphic (T : WeightedTree n V) (U : WeightedTree n W) :
    T.copheneticVector = U.copheneticVector ↔ T.Isomorphic U := by
  constructor
  · intro hv
    have hd (i j : Option (Fin n)) : T.depth (T.marked i ⊓ T.marked j) =
        U.depth (U.marked i ⊓ U.marked j) := by
      cases i <;> cases j <;> simp only [marked, bot_inf_eq, inf_bot_eq, T.depth_root, U.depth_root]
      exact T.value_eq_of_vector_eq U hv _ _
    have ho (p q : Option (Fin n) × Option (Fin n)) : T.vertex p ≤ T.vertex q ↔
        U.vertex p ≤ U.vertex q := by
      unfold vertex
      rw [T.meet_le_test, U.meet_le_test, hd, hd, hd]
    choose rep hrep using T.vertex_surjective
    let f (x : V) := U.vertex (rep x)
    have hf (p : Option (Fin n) × Option (Fin n)) : f (T.vertex p) = U.vertex p := by
      apply le_antisymm
      · exact (ho _ _).mp (hrep (T.vertex p)).le
      · exact (ho _ _).mp (hrep (T.vertex p)).ge
    have horder (x y : V) : f x ≤ f y ↔ x ≤ y := by
      change U.vertex (rep x) ≤ U.vertex (rep y) ↔ x ≤ y
      rw [← ho, hrep, hrep]
    have hinj : Function.Injective f := fun x y h =>
      le_antisymm ((horder x y).mp h.le) ((horder y x).mp h.ge)
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨p, rfl⟩ := U.vertex_surjective y
      exact ⟨_, hf p⟩
    let e : V ≃o W := RelIso.ofBijective f ⟨hinj, hsurj⟩ horder
    refine ⟨e, fun i => ?_, fun x => ?_⟩
    · change f (T.label i) = U.label i
      simpa only [vertex, marked, inf_idem] using hf (some i, some i)
    · change U.depth (U.vertex (rep x)) = T.depth x
      exact (hd (rep x).1 (rep x).2).symm.trans (congrArg T.depth (hrep x))
  · rintro ⟨e, hl, hd⟩
    funext q
    change T.depth (T.label q.val.1 ⊓ T.label q.val.2) = _
    rw [← hd, map_inf, hl, hl]
    rfl

/-- In a finite rooted phylogenetic tree with unit arc weights, no internal taxon and at
least two taxa, the depth of each taxon `i` minus one is the greatest cophenetic value for
`i` paired with a different taxon. A one-child unlabelled root is allowed.

Sources: Cardona, Mir, Rosselló, Rotger and Sánchez, BMC Bioinformatics 14 (2013), 3,
proof of Corollary 1, https://doi.org/10.1186/1471-2105-14-3. The lower bound on `n`
ensures that the off-diagonal maximum exists. -/
theorem isGreatest_offDiagonal (T : WeightedTree n V) (hn : 2 ≤ n)
    (unit : ∀ ⦃p v⦄, p ⋖ v → T.depth v = T.depth p + 1)
    (leaves : ∀ i, IsMax (T.label i)) (i : Fin n) :
    IsGreatest {r | ∃ j ≠ i, T.copheneticValue i j = r} (T.depth (T.label i) - 1) := by
  letI := T.finite_vertices
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨k, hk⟩ := exists_ne i
  have hnotle {j : Fin n} (hj : j ≠ i) : ¬ T.label i ≤ T.label j := by
    intro h
    exact hj (T.label.injective (le_antisymm (leaves i h) h))
  have hroot : (⊥ : V) < T.label i := bot_lt_iff_ne_bot.mpr fun h =>
    hnotle hk (h ▸ bot_le)
  obtain ⟨p, hpi, hp⟩ := (Set.toFinite (Set.Iio (T.label i))).exists_maximal ⟨⊥, hroot⟩
  have hc : p ⋖ T.label i := ⟨hpi, fun hpx hxi => hpx.not_ge (hp hxi hpx.le)⟩
  have hall {j : Fin n} (hj : j ≠ i) : T.label i ⊓ T.label j ≤ p := by
    rcases T.ancestors (inf_le_left : T.label i ⊓ T.label j ≤ _) hc.le with h | h
    · exact h
    · rcases hc.eq_or_eq h inf_le_left with e | e
      · exact e.le
      · exact (hnotle hj (e.ge.trans inf_le_right)).elim
  have witness : ∃ j ≠ i, T.label i ⊓ T.label j = p := by
    by_cases hr : p = ⊥
    · exact ⟨k, hk, le_antisymm (hall hk) (by rw [hr]; exact bot_le)⟩
    have noLabel (j : Fin n) : T.label j ≠ p := by
      intro he
      have hj := leaves j
      rw [he] at hj
      exact hc.lt.not_ge (hj hc.le)
    obtain ⟨a, b, ha, hb, hab⟩ := T.branch p hr noLabel
    obtain ⟨b, hb, hbi⟩ : ∃ b, p ⋖ b ∧ T.label i ≠ b := by
      by_cases hi : T.label i = a
      · exact ⟨b, hb, hi ▸ hab⟩
      · exact ⟨a, ha, hi⟩
    obtain ⟨j, hj⟩ := T.descendant_label b
    have hm := T.meet_of_branches hc hb hbi le_rfl hj
    refine ⟨j, ?_, hm⟩
    rintro rfl
    exact hc.lt.ne' (by simpa using hm)
  have hdepth : T.depth p = T.depth (T.label i) - 1 := by rw [unit hc, add_sub_cancel_right]
  obtain ⟨j, hj, hm⟩ := witness
  refine ⟨⟨j, hj, (congrArg T.depth hm).trans hdepth⟩, ?_⟩
  rintro r ⟨k, hk, rfl⟩
  exact (T.depth_strictMono.monotone (hall hk)).trans hdepth.le

/-- For two finite unweighted rooted phylogenetic trees on the same `n ≥ 2` taxa, all labels
being on leaves and all leaves labelled, equality of the cophenetic coordinates `i < j`
already implies a rooted, label-preserving isomorphism. Both trees may have an unlabelled
one-child root. Unit weights and the absence of internal taxa are required of both trees.

Sources: Cardona, Mir, Rosselló, Rotger and Sánchez, BMC Bioinformatics 14 (2013), 3,
Corollary 1, https://doi.org/10.1186/1471-2105-14-3, with `n ≥ 2` as required for its maximum. -/
theorem isomorphic_of_offDiagonal_eq (T : WeightedTree n V) (U : WeightedTree n W) (hn : 2 ≤ n)
    (unitT : ∀ ⦃p v⦄, p ⋖ v → T.depth v = T.depth p + 1)
    (unitU : ∀ ⦃p v⦄, p ⋖ v → U.depth v = U.depth p + 1)
    (leafT : ∀ i, IsMax (T.label i)) (leafU : ∀ i, IsMax (U.label i))
    (h : ∀ i j, i < j → T.copheneticValue i j = U.copheneticValue i j) : T.Isomorphic U := by
  have hoff (i j : Fin n) (hji : j ≠ i) : T.copheneticValue i j = U.copheneticValue i j := by
    rcases lt_or_gt_of_ne hji with hj | hi
    · simpa only [copheneticValue, inf_comm] using h j i hj
    · exact h i j hi
  apply (T.copheneticVector_eq_iff_isomorphic U).mp
  funext ⟨⟨i, j⟩, hij⟩
  rcases hij.lt_or_eq with hlt | rfl
  · exact h i j hlt
  · have eqset : {r | ∃ j ≠ i, T.copheneticValue i j = r} =
          {r | ∃ j ≠ i, U.copheneticValue i j = r} := by
      ext r
      exact exists_congr fun j => and_congr_right fun hj => by rw [hoff i j hj]
    have ht := T.isGreatest_offDiagonal hn unitT leafT i
    rw [eqset] at ht
    have he := ht.unique (U.isGreatest_offDiagonal hn unitU leafU i)
    simpa only [copheneticVector, copheneticValue, inf_idem] using sub_left_inj.mp he

end WeightedTree
end Phylogenetics
