/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common ancestors in random recursive trees

Vertex 0 starts the tree. For each $r=1,\ldots,n$, vertex $r$ chooses a uniform
parent in $0,\ldots,r-1$. This is a uniform increasing tree, not a uniform Cayley
tree. We construct its parent chains and its connected acyclic graph; chain depth
equals graph distance to the root. The common branch of two vertices is the
branch leading to the largest label in the intersection of their chains.

For earlier label $i$ and later label $j$, conditioning on the parent of the
latest arrival gives an exact recursion for the common ancestor. Its label law
does not depend on $j$ or the final table size. Selecting label $k$ does not bias
its past: the conditional depth at that label has the ordinary vertex-depth law.
Averaging test functions gives a finite generating-function identity, the exact
mean and the harmonic exponential moment at base two. The same identity on point
indicators gives the geometric limiting probabilities without any interchange
of derivatives and limits.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §20.2,
pp. 452–453 for the uniform recursive attachment model; the label and depth
laws here are derived from it. The book's Theorem 20.8 concerns out-degree.
-/

noncomputable section
open Finset Filter Topology
namespace MathlibExt.Combinatorics.RecursiveTreeCommonAncestor

/-- **Parent tables of recursive trees.** A table with $n$ insertions represents
vertices $0,\ldots,n$, rooted at zero. Its final coordinate chooses one of the
$n$ earlier vertices as parent of the last arrival. Add one to each index to
recover the book's labels.

Source: Frieze–Karoński, [§20.2, pp. 452–453](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
@[expose, reducible] public def Table : ℕ → Type
  | 0 => Unit
  | n + 1 => Table n × Fin (n + 1)

/-- **Finite model of parent tables.** Enumerate the parent choices independently
at each insertion.

Source: uniform recursive construction in Frieze–Karoński,
[§20.2, p. 453](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public instance tableFintype : (n : ℕ) → Fintype (Table n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := tableFintype n
    inferInstanceAs (Fintype (Table n × Fin (n + 1)))

/-- **Number of recursive parent tables.** The $n$ independent choices have
$1,2,\ldots,n$ possibilities, respectively.

Source: Frieze–Karoński, [§20.2, p. 452](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
public theorem table_count (n : ℕ) : Fintype.card (Table n) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Table n × Fin (n + 1)) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, Nat.factorial_succ, mul_comm]

/-- **Uniform tree average.** Give each of the $n!$ increasing parent tables on
$n+1$ vertices equal weight; an indicator average is its event probability.

Source: Frieze–Karoński, [§20.2, p. 453](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
@[expose] public def average {n} (f : Table n → ℝ) := (∑ t, f t) / (n.factorial : ℝ)

private lemma avg0 (f : Table 0 → ℝ) : average f = f () := by
  let : Unique (Table 0) := inferInstanceAs (Unique Unit)
  unfold average
  rw [Fintype.sum_unique]
  simp

private lemma avg_add {n} (f g : Table n → ℝ) :
    average (fun t ↦ f t + g t) = average f + average g := by
  simp [average, sum_add_distrib, add_div]

private lemma avg_mul {n} (a : ℝ) (f : Table n → ℝ) :
    average (fun t ↦ a * f t) = a * average f := by
  rw [average, ← mul_sum, average, mul_div_assoc]

private lemma avg_const (n) (c : ℝ) : average (fun _ : Table n ↦ c) = c := by
  simp [average, table_count]
  field_simp

private lemma avg_succ (n) (f : Table (n + 1) → ℝ) :
    average f = (∑ q : Fin (n + 1), average (fun t : Table n ↦ f (t, q))) / (n + 1) := by
  let F (t : Table n × Fin (n + 1)) := f t
  change (∑ t, F t) / (n + 1).factorial = _
  rw [Fintype.sum_prod_type_right]
  simp only [average, ← sum_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, F]
  field_simp

private lemma avg_old {n} (f : Table n → ℝ) : average (n := n + 1) (fun t ↦ f t.1) = average f := by
  rw [avg_succ]
  simp
  field_simp

/-- **Ancestry lookup by label.** The parent chain includes both ends. A query above
the largest label returns the singleton root by convention. The graph and LCA
operations below take only labels in the tree.

Source: recursive parent model in Frieze–Karoński,
[§20.2, pp. 452–453](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
@[expose] public def ancestors : {n : ℕ} → Table n → ℕ → Finset ℕ
  | 0, _, _ => {0}
  | n + 1, t, i => if i = n + 1 then insert i (ancestors t.1 t.2.val) else ancestors t.1 i

private lemma old {n i : ℕ} (t : Table (n + 1)) (h : i ≤ n) : ancestors t i = ancestors t.1 i := by
  rw [ancestors, ite_eq_right (by omega)]

private lemma last {n : ℕ} (t : Table (n + 1)) :
    ancestors t (n + 1) = insert (n + 1) (ancestors t.1 t.2.val) := by
  rw [ancestors, ite_eq_left rfl]

private lemma le_label {n} (t : Table n) {i a : ℕ} (ha : a ∈ ancestors t i) : a ≤ i := by
  induction n generalizing i a with
  | zero =>
    have eq : a = 0 := mem_singleton.mp ha
    rw [eq]
    exact Nat.zero_le i
  | succ n ih =>
    rw [ancestors] at ha
    split_ifs at ha with h
    · rcases mem_insert.mp ha with e | m
      · exact e.le
      · exact (ih _ m).trans (h ▸ t.2.isLt.le)
    · exact ih _ ha

private lemma self {n i} (t : Table n) (hi : i ≤ n) : i ∈ ancestors t i := by
  induction n with
  | zero =>
    have e : i = 0 := by
      omega
    subst i
    exact mem_singleton_self _
  | succ n ih =>
    by_cases e : i = n + 1
    · subst i
      rw [last]
      exact mem_insert_self ..
    · rw [old t (by omega)]
      exact ih _ (by omega)

private lemma root {n} (t : Table n) (i : ℕ) : 0 ∈ ancestors t i := by
  induction n generalizing i with
  | zero =>
    exact mem_singleton_self _
  | succ n ih =>
    rw [ancestors]
    split_ifs
    · exact mem_insert_of_mem (ih _ _)
    · exact ih _ _

private def dep {n} (t : Table n) (i : ℕ) := (ancestors t i).card - 1

/-- **Depth in edges.** The root has depth zero. The other members of a vertex's
ancestor set are its strict ancestors, one for each edge on its branch.

Source: rooted increasing-tree model of Frieze–Karoński,
[§20.2, pp. 452–453](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
@[expose] public def depth {n} (t : Table n) (i : Fin (n + 1)) := (ancestors t i).card - 1

private lemma dep_old {n i} (t : Table (n + 1)) (hi : i ≤ n) : dep t i = dep t.1 i := by
  simp [dep, old t hi]

private lemma dep_last {n} (t : Table (n + 1)) : dep t (n + 1) = dep t.1 t.2.val + 1 := by
  have no : n + 1 ∉ ancestors t.1 t.2.val := fun h ↦ (Nat.not_le_of_gt t.2.isLt) (le_label _ h)
  rw [dep, last, card_insert_of_notMem no, dep]
  have p := card_pos.mpr ⟨0, root t.1 t.2.val⟩
  omega

private def meetAt {n} (t : Table n) (i j : ℕ) := (ancestors t i ∩ ancestors t j).sup id

private lemma meet_mem {n} (t : Table n) (i j : ℕ) :
    meetAt t i j ∈ ancestors t i ∩ ancestors t j := by
  let s := ancestors t i ∩ ancestors t j
  have pos : s.Nonempty := ⟨0, mem_inter.mpr ⟨root t i, root t j⟩⟩
  have h := s.max'_mem pos
  have e : s.sup id = s.max' pos := le_antisymm (Finset.sup_le (fun z hz ↦
      le_max' _ _ hz)) (le_sup (f := id) h)
  change s.sup id ∈ s
  rw [e]
  exact h

private lemma meet_comm {n} (t : Table n) (i j) : meetAt t i j = meetAt t j i := by
  simp [meetAt, inter_comm]

private lemma meet_old {n i j} (t : Table (n + 1)) (hi : i ≤ n) (hj : j ≤ n) :
    meetAt t i j = meetAt t.1 i j := by
  rw [meetAt, old _ hi, old _ hj]
  rfl

private lemma meet_self {n i} (t : Table n) (hi : i ≤ n) : meetAt t i i = i :=
  le_antisymm (le_label _ (mem_inter.mp (meet_mem t i i)).1)
    (le_sup (f := id) (mem_inter.mpr ⟨self _ hi, self _ hi⟩))

private lemma meet_last {n i} (t : Table (n + 1)) (hi : i ≤ n) :
    meetAt t i (n + 1) = meetAt t.1 i t.2.val := by
  rw [meetAt, old _ hi, last]
  have no : n + 1 ∉ ancestors t.1 i := fun h ↦ by
    have := le_label _ h
    omega
  have e : ancestors t.1 i ∩ insert (n + 1) (ancestors t.1 t.2.val) =
      ancestors t.1 i ∩ ancestors t.1 t.2.val := by
    ext x
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hx, eq | h⟩
      · exact (no (eq ▸ hx)).elim
      · exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, Or.inr h⟩
  rw [e]
  rfl

/-- **Ancestors have no larger label.** Parent indices decrease at each step.

Source: Frieze–Karoński, [§20.2, p. 452](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
public theorem ancestor_le {n} (t : Table n) (i : Fin (n + 1)) {k : ℕ} (h : k ∈ ancestors t i) :
    k ≤ i.val := le_label t h

/-- **Lowest common ancestor.** Labels increase strictly down a branch, so the
largest common ancestor label is the deepest common vertex.

Source: definition for the increasing tree of Frieze–Karoński,
[§20.2, p. 452](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
@[expose] public def lca {n} (t : Table n) (i j : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(ancestors t i ∩ ancestors t j).sup id,
    lt_of_le_of_lt (Finset.sup_le (fun _ h ↦ ancestor_le t i (mem_inter.mp h).1)) i.isLt⟩

/-- **Characterization of the common ancestor.** Its label belongs to both
parent chains, and every label in their intersection is at most its label.

Source: derived here for the increasing tree of Frieze–Karoński,
[§20.2, pp. 452–453](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
public theorem lca_spec {n} (t : Table n) (i j : Fin (n + 1)) :
    (lca t i j).val ∈ ancestors t i ∩ ancestors t j ∧
      ∀ k ∈ ancestors t i ∩ ancestors t j, k ≤ (lca t i j).val :=
  ⟨meet_mem .., fun _ h ↦ le_sup (f := id) h⟩


private def par : {n : ℕ} → Table n → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, t, i => if i = n + 1 then t.2.val else par t.1 i

private lemma par_lt {n i} (t : Table n) (pos : 0 < i) (le : i ≤ n) : par t i < i := by
  induction n with
  | zero =>
    omega
  | succ n ih =>
    rw [par]
    split_ifs with e
    · exact e ▸ t.2.isLt
    · exact ih _ (by omega)

private lemma chain_zero {n} (t : Table n) : ancestors t 0 = {0} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [old _ (Nat.zero_le _)]
    exact ih _

private lemma chain_parent {n i} (t : Table n) (pos : 0 < i) (le : i ≤ n) :
    ancestors t i = insert i (ancestors t (par t i)) := by
  induction n with
  | zero =>
    omega
  | succ n ih =>
    by_cases e : i = n + 1
    · subst i
      rw [last, par, ite_eq_left rfl, old _ (by omega : t.2.val ≤ n)]
    · have h : i ≤ n := by
        omega
      rw [old _ h, par, ite_eq_right e, old _ ((par_lt _ pos h).le.trans h), ih _ h]

/-- **Parent of a vertex.** A nonroot vertex points to the earlier label selected
at its insertion. The root points to itself by convention; this does not make a
loop in the undirected tree.

Source: Frieze–Karoński, [§20.2, pp. 452–453](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
public def parent {n} (t : Table n) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val = 0 then 0 else ⟨par t i.val, (par_lt t (Nat.pos_of_ne_zero h)
      (by omega)).trans i.isLt⟩

private lemma par_val {n} (t : Table n) {i : Fin (n + 1)} (ne : i ≠ 0) :
    (parent t i).val = par t i.val := by
  have h : i.val ≠ 0 := fun h ↦ ne (Fin.ext h)
  simp [parent, h]

private lemma down {n} (t : Table n) {i : Fin (n + 1)} (ne : i ≠ 0) : parent t i < i := by
  change (parent t i).val < i.val
  rw [par_val _ ne]
  exact par_lt t (Nat.pos_of_ne_zero (fun h ↦ ne (Fin.ext h))) (by omega)

/-- **The underlying labeled graph.** Join each nonroot vertex to its chosen
parent. The increasing-parent encoding, unlike a uniform Cayley tree, allows no
parent with a later label.

Source: Frieze–Karoński, [§20.2, pp. 452–453](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
@[expose] public def graph {n} (t : Table n) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel (fun i j ↦ parent t i = j)

private lemma adjacent {n} (t : Table n) {i : Fin (n + 1)} (ne : i ≠ 0) :
    (graph t).Adj i (parent t i) := by
  simp [graph, SimpleGraph.fromRel_adj, (down t ne).ne']

private lemma par0 {n} (t : Table n) : parent t 0 = 0 := by
  simp [parent]

private lemma root_path {n} (t : Table n) (i : Fin (n + 1)) : ∃ q :
    (graph t).Walk i 0, q.IsPath ∧ q.length = depth t i ∧ ∀ v, v ∈ q.support ↔
    v.val ∈ ancestors t i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases ne : i = 0
    · subst i
      refine ⟨.nil, by simp, ?_, ?_⟩
      · simp only [depth, Fin.val_zero, chain_zero, card_singleton, Nat.sub_self,
            SimpleGraph.Walk.length_nil]
      · intro v
        change v∈[(0 : Fin (n + 1))] ↔ v.val ∈ ancestors t 0
        rw [chain_zero, List.mem_singleton, mem_singleton]
        exact Fin.ext_iff
    · obtain ⟨q, hp, len, verts⟩ := ih _ (down t ne)
      have c : ancestors t i = insert i.val (ancestors t (parent t i)) := by
        rw [par_val t ne]
        exact chain_parent t (Nat.pos_of_ne_zero (fun h ↦ ne (Fin.ext h))) (by omega)
      have notin : i.val ∉ ancestors t (parent t i) :=
          fun hin ↦ (not_le.mpr (down t ne) (ancestor_le _ _ hin))
      have pos := card_pos.mpr ⟨0, root t (parent t i).val⟩
      refine ⟨.cons (adjacent t ne) q, hp.cons (mt (verts i).mp notin), ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_cons, len, depth, depth, c, card_insert_of_notMem notin]
        omega
      · intro v
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, c, mem_insert, verts, Fin.ext_iff]

/-- **A parent table gives a tree.** Every vertex reaches zero by following
its strict descent in labels, and the graph has exactly one edge per nonroot
vertex. Thus its branches are paths in an ordinary connected acyclic graph.

Source: Frieze–Karoński, [§20.2, pp. 452–453](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
public theorem graph_isTree {n} (t : Table n) : (graph t).IsTree := by
  classical
  let H := graph t
  have con : H.Connected := H.connected_iff_exists_forall_reachable.mpr ⟨0, fun i ↦
      (show H.Reachable i 0 from ⟨(root_path t i).choose⟩).symm⟩
  apply (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨con, ?_⟩)
  rw [Nat.card_eq_fintype_card, ← H.edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  let f (i : Fin (n + 1)) := Sym2.mk i (parent t i)
  have edges : H.edgeFinset = (univ.erase 0).image f := by
    ext e
    obtain ⟨a, b⟩ := e
    constructor
    · intro ha
      have aa : H.Adj a b := H.mem_edgeFinset.mp ha
      have ab := aa.ne
      rw [show H = graph t from rfl, graph, SimpleGraph.fromRel_adj] at aa
      rcases aa.2 with e | e
      · refine mem_image.mpr ⟨a, mem_erase.mpr ⟨fun z ↦ ab (by simpa [z, par0] using e),
            mem_univ _⟩, ?_⟩
        simp [f, e]
      · refine mem_image.mpr ⟨b, mem_erase.mpr ⟨fun z ↦ ab.symm (by simpa [z, par0] using e),
            mem_univ _⟩, ?_⟩
        simp [f, e, Sym2.eq_swap]
    · intro he
      obtain ⟨i, hi, eq⟩ := mem_image.mp he
      rw [← eq]
      exact H.mem_edgeFinset.mpr (adjacent t (mem_erase.mp hi).1)
  have inj : Set.InjOn f (↑((univ : Finset (Fin (n + 1))).erase 0) : Set (Fin (n + 1))) := by
    intro a ha b hb eq
    rcases Sym2.eq_iff.mp eq with h|⟨h, e⟩
    · exact h.1
    · have k := down t (mem_erase.mp ha).1
      have l := down t (mem_erase.mp hb).1
      rw [e] at k
      rw [← h] at l
      exact (k.asymm l).elim
  rw [edges, card_image_of_injOn inj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- **Parent-chain depth equals graph distance.** There is no shortcut through a
different branch: the parent walk is the unique simple path to zero.

Source: graph interpretation derived here in the rooted-tree model of
Frieze–Karoński, [§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem depth_eq_dist {n} (t : Table n) (i : Fin (n + 1)) :
    depth t i = (graph t).dist i 0 := by
  obtain ⟨p, hp, len, _⟩ := root_path t i
  obtain ⟨q, hq, dist⟩ := (show (graph t).Reachable i 0 from ⟨p⟩).exists_path_of_dist
  have eq := ((graph_isTree t).existsUnique_path i 0).unique hp hq
  rw [← len, eq, dist]


-- Ancestors of a vertex already on a branch are exactly its initial label segment.

private lemma branch_prefix {n} (t : Table n) (i b : Fin (n + 1)) (hb : b.val ∈ ancestors t i) :
    ancestors t b = (ancestors t i).filter (· ≤ b.val) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases eq : b = i
    · subst b
      exact (filter_true_of_mem (fun _ h ↦ ancestor_le t i h)).symm
    · have lt : b.val < i.val := lt_of_le_of_ne (ancestor_le t i hb) (fun h ↦ eq (Fin.ext h))
      have nz : i ≠ 0 := by
        intro h
        subst i
        simp at lt
      have step : ancestors t i = insert i.val (ancestors t (parent t i)) := by
        rw [par_val t nz]
        exact chain_parent t (Nat.pos_of_ne_zero (fun h ↦ nz (Fin.ext h))) (by omega)
      rw [step, mem_insert] at hb
      have smaller := ih (parent t i) (down t nz) (hb.resolve_left lt.ne)
      rw [step, smaller, filter_insert, ite_eq_right (not_le.mpr lt)]

/-- **The shared branch ends at the LCA.** Intersecting both ancestor sets gives
exactly the ancestors of their lowest common ancestor, not just a set with the
right maximum. In particular the common vertices form one branch from the root.

Source: structural interpretation derived here for Frieze–Karoński's increasing
trees, [§20.2, pp. 452–453](https://www.math.cmu.edu/~af1p/Book.pdf#page=462). -/
public theorem common_branch {n} (t : Table n) (i j : Fin (n + 1)) :
    ancestors t i ∩ ancestors t j = ancestors t (lca t i j) := by
  have s := lca_spec t i j
  have a := branch_prefix t i (lca t i j) (mem_inter.mp s.1).1
  have b := branch_prefix t j (lca t i j) (mem_inter.mp s.1).2
  ext k
  constructor
  · intro hk
    rw [a]
    exact mem_filter.mpr ⟨(mem_inter.mp hk).1, s.2 k hk⟩
  · intro hk
    exact mem_inter.mpr ⟨(mem_filter.mp (a ▸ hk)).1, (mem_filter.mp (b ▸ hk)).1⟩

private lemma at_threshold {n} (t u : Table n) (k : ℕ)
    (same : ∀ i : Fin (n + 1), k < i.val → parent t i = parent u i)
    (x : Fin (n + 1)) (a : ℕ) (ha : k ≤ a) :
    a ∈ ancestors t x ↔ a ∈ ancestors u x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases lt_trichotomy a x.val with lt | rfl | gt
    · have ne : x ≠ 0 := by
        intro e
        subst x
        simp at lt
      have step (v : Table n) : ancestors v x = insert x.val (ancestors v (parent v x)) := by
        rw [par_val v ne]
        exact chain_parent v (by omega) (by omega)
      have eq := same x (ha.trans_lt lt)
      rw [step t, step u, mem_insert, mem_insert, ← eq]
      exact or_congr Iff.rfl (ih _ (down t ne))
    · exact ⟨fun _ ↦ self _ (by omega), fun _ ↦ self _ (by omega)⟩
    · exact ⟨fun h ↦ (gt.not_ge (ancestor_le t x h)).elim, fun h ↦
          (gt.not_ge (ancestor_le u x h)).elim⟩

/-- **Only later parent choices decide the LCA label.** Changing arbitrarily the
parents at labels at most $k$, while preserving every later parent, cannot change
whether the LCA equals $k$. In particular its selection does not use the choices
that determine the depth of $k$ itself.

Source: derived here from the independent earlier-parent construction in
Frieze–Karoński, [§20.2, p. 453](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem later_parents {n} (t u : Table n) (i j k : Fin (n + 1))
    (same : ∀ a : Fin (n + 1), k < a → parent t a = parent u a) :
        lca t i j = k ↔ lca u i j = k := by
  have dir (t u : Table n) (eq : ∀ a : Fin (n + 1), k < a → parent t a =
      parent u a) (old : lca t i j = k) : lca u i j = k := by
    have spec := lca_spec t i j
    rw [old] at spec
    have new := lca_spec u i j
    have both (a : ℕ) (h : k.val ≤ a) :
        a ∈ ancestors t i ∩ ancestors t j ↔ a ∈ ancestors u i ∩ ancestors u j := by
      simp only [mem_inter]
      exact and_congr (at_threshold t u k.val eq i a h) (at_threshold t u k.val eq j a h)
    have le := new.2 k.val ((both _ le_rfl).mp spec.1)
    exact Fin.ext (le_antisymm (spec.2 _ ((both _ le).mpr new.1)) le)
  exact ⟨dir t u same, dir u t (fun a h ↦ (same a h).symm)⟩

private def D (i : ℕ) (f : ℕ → ℝ) := average (fun t : Table i ↦ f (dep t i))

private lemma fixedD (f : ℕ → ℝ) {n i} (hi : i ≤ n) :
    average (fun t : Table n ↦ f (dep t i)) = D i f := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by
      omega
    rfl
  | succ n ih =>
    by_cases e : i = n + 1
    · subst i
      rfl
    · have le : i ≤ n := by
        omega
      simp_rw [dep_old _ le]
      exact (avg_old (fun t : Table n ↦ f (dep t i))).trans (ih le)

private lemma depth0 (f : ℕ → ℝ) : D 0 f = f 0 := by
  unfold D
  rw [avg0]
  rfl

private lemma lastD (f : ℕ → ℝ) (n : ℕ) :
    (n + 1 : ℝ) * D (n + 1) f = ∑ i ∈ range (n + 1), D i (fun h ↦ f (h + 1)) := by
  rw [D, avg_succ]
  simp_rw [dep_last]
  have eq (i : Fin (n + 1)) : average (fun t : Table n ↦ f (dep t i.val + 1)) = D i.val (fun h ↦
      f (h + 1)) := fixedD (fun h ↦ f (h + 1)) (by omega : i.val ≤ n)
  simp only [eq]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ D j (fun h ↦ f (h + 1)))]
  field_simp

private lemma stepD (f : ℕ → ℝ) (i : ℕ) :
    (i + 1 : ℝ) * D (i + 1) f = i * D i f + D i (fun h ↦ f (h + 1)) := by
  rw [lastD, sum_range_succ]
  cases i with
  | zero =>
    simp
  | succ j =>
    rw [← lastD]
    push_cast
    rfl

/-- **LCA label weights.** With zero-based labels $i < j$, label $k < i$ has mass
$1/((k+1)(k+2))$, $k=i$ has mass $1/(i+1)$, and larger labels have mass zero.

Source: derived here from the uniform earlier-parent rule of Frieze–Karoński,
[§20.2, p. 453](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
@[expose] public def weight (i k : ℕ) : ℝ :=
    if k < i then 1 / ((k + 1 : ℝ) * (k + 2)) else if k = i then 1 / (i + 1 : ℝ) else 0

private lemma weight_sum (k n : ℕ) :
    (∑ r ∈ range n, weight r k) = (n + 1 : ℝ) * weight n k - (if k = n then 1 else 0) := by
  induction n with
  | zero =>
    by_cases e : k = 0 <;> simp [weight, e]
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases lt_trichotomy k n with a | rfl | b
    · simp [weight, a, a.ne, a.trans (Nat.lt_succ_self n), (show k ≠ n + 1 by omega)]
      ring
    · simp [weight]
      field_simp
      ring
    · by_cases c : k = n + 1
      · subst k
        simp [weight]
        field_simp
        ring
      · simp [weight, show ¬ k < n by omega, show k ≠ n by omega, show ¬ k < n + 1 by omega, c]

-- A parent below i yields a pair with a new earlier label. A parent equal to i
-- gives i itself; a parent above i leaves the same weights.
private def kernelW (i q k : ℕ) := if q < i then weight q k else if q = i then (if k =
    i then (1 : ℝ) else 0) else weight i k

private lemma row_sum {i n : ℕ} (hi : i ≤ n) (k) :
    (∑ q ∈ range (n + 1), kernelW i q k) = (n + 1 : ℝ) * weight i k := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [sum_range_succ, sum_congr rfl (g := fun q ↦ weight q k) (fun q h ↦ by simp [kernelW,
      mem_range.mp h]), weight_sum]
    simp [kernelW]
  | succ n le ih =>
    rw [sum_range_succ, ih]
    simp only [kernelW, ite_eq_right (by omega : ¬ n + 1 < i), ite_eq_right (by omega : n + 1 ≠ i),
      Nat.cast_add_one]
    ring

-- Keep the depth test attached to the selected label during the parent recursion.
private def pay {n} (t : Table n) (i j k : ℕ) (f : ℕ → ℝ) : ℝ :=
    if meetAt t i j = k then f (dep t (meetAt t i j)) else 0

private lemma pay_old {n i j} (t : Table (n + 1)) (hi : i ≤ n) (hj : j ≤ n) (k) (f) :
    pay t i j k f = pay t.1 i j k f := by
  unfold pay
  rw [meet_old t hi hj, dep_old t ((le_label _ (mem_inter.mp (meet_mem t.1 i j)).1).trans hi)]

private lemma pay_new {n i} (t : Table (n + 1)) (hi : i ≤ n) (k) (f) :
    pay t i (n + 1) k f = pay t.1 i t.2.val k f := by
  unfold pay
  rw [meet_last t hi, dep_old t ((le_label _ (mem_inter.mp (meet_mem t.1 i t.2.val)).1).trans hi)]

private lemma pay_comm {n} (t : Table n) (i j k) (f) : pay t i j k f = pay t j i k f := by
  unfold pay
  rw [meet_comm t i j]

private lemma weighted {n} (i j k : ℕ) (hij : i < j) (hj : j ≤ n) (f : ℕ → ℝ) :
    average (fun t : Table n ↦ pay t i j k f) = weight i k * D k f := by
  induction n generalizing i j with
  | zero =>
    omega
  | succ n ih =>
    by_cases last : j = n + 1
    · subst j
      have hi : i ≤ n := by
        omega
      rw [avg_succ]
      simp_rw [pay_new _ hi]
      have col (q : Fin (n + 1)) : average (fun t : Table n ↦ pay t i q.val k f) =
          kernelW i q.val k * D k f := by
        rcases lt_trichotomy q.val i with h | e | h
        · simp_rw [pay_comm _ i q.val]
          rw [ih _ _ h hi]
          simp [kernelW, h]
        · rw [e]
          simp_rw [pay, meet_self _ hi]
          by_cases ki : k = i
          · subst k
            simp only [ite_true, kernelW, lt_self_iff_false, ite_false, one_mul]
            exact fixedD _ hi
          · simp [Ne.symm ki, ki, kernelW, avg_const]
        · rw [ih _ _ h (by omega)]
          simp [kernelW, not_lt.mpr h.le, h.ne']
      rw [sum_congr rfl (fun q _ ↦ col q),
        Fin.sum_univ_eq_sum_range (fun q ↦ kernelW i q k * D k f), ← sum_mul, row_sum hi]
      field_simp
    · have le : j ≤ n := by
        omega
      simp_rw [pay_old _ (hij.le.trans le) le]
      exact (avg_old (fun t : Table n ↦ pay t i j k f)).trans (ih _ _ hij le)

/-- **Joint law of the common ancestor’s label and depth.** In a uniform recursive tree,
fix distinct zero-based labels $i<j$. Let $L$ be their lowest common ancestor and $H$
its depth. For any real function $f$, the expectation of $1_{L=k}f(H)$ equals
$\Pr(L=k)\,\mathbb E[f(D_k)]$, where $D_k$ is vertex $k$’s depth. Only for positive
label mass does division give a conditional law. It gives the depth law of vertex $k$,
not the unconditional law of $H$.

Source: derived here by conditioning on the latest parent in Frieze–Karoński's
[uniform recursive tree model, §20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem label_depth {n} (i j k : Fin (n + 1)) (hij : i < j) (f : ℕ → ℝ) :
    average (fun t : Table n ↦ if lca t i j = k then f (depth t (lca t i j)) else 0) =
      weight i.val k.val * average (fun t : Table n ↦ f (depth t k)) := by
  have hk : k.val ≤ n := by omega
  rw [show average (fun t : Table n ↦ f (depth t k)) = D k.val f from fixedD f hk]
  have eq (t : Table n) : (if lca t i j = k then f (depth t (lca t i j)) else 0) =
      pay t i.val j.val k.val f := by
    simp only [pay, Fin.ext_iff]
    rfl
  simp_rw [eq]
  exact weighted _ _ _ hij (by omega) _

/-- **Law of the LCA label.** In a uniform recursive tree with zero-based labels, fix
$i<j$. The probability that their lowest common ancestor is $k$ is $1/((k+1)(k+2))$
for $k<i$, $1/(i+1)$ for $k=i$, and zero for $k>i$. It is independent of the value of
the later label and of subsequent insertions.

Source: derived here from Frieze–Karoński,
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem label_law {n} (i j k : Fin (n + 1)) (hij : i < j) :
    average (fun t : Table n ↦ if lca t i j = k then 1 else 0) = weight i.val k.val := by
  simpa only [avg_const, mul_one] using label_depth i j k hij (fun _ ↦ 1)

-- Average the ordinary depth tests against the common-label distribution.

private def mix (i : ℕ) (f : ℕ → ℝ) :=
    ∑ k ∈ range i, (D k f) / ((k + 1 : ℝ) * (k + 2)) + (D i f) / (i + 1 : ℝ)

private lemma mixture {n} (i j : ℕ) (ij : i < j) (jn : j ≤ n) (f : ℕ → ℝ) :
    average (fun t : Table n ↦ f (dep t (meetAt t i j))) = mix i f := by
  have eq (t : Table n) : f (dep t (meetAt t i j)) = ∑ k ∈ range (i + 1), pay t i j k f := by
    have le := le_label t (mem_inter.mp (meet_mem t i j)).1
    classical simp [pay, Finset.sum_ite_eq, mem_range.mpr (Nat.lt_succ_of_le le)]
  simp_rw [eq]
  have swap (T : Finset ℕ) : average (fun t : Table n ↦ ∑ k ∈ T, pay t i j k f) = ∑ k ∈ T,
      average (fun t : Table n ↦ pay t i j k f) := by
    simp only [average, ← sum_div]
    rw [sum_comm]
  rw [swap]
  simp_rw [weighted i j _ ij jn]
  rw [sum_range_succ, mix]
  congr 1
  · apply sum_congr rfl
    intro k hk
    rw [weight, ite_eq_left (mem_range.mp hk)]
    ring
  · simp [weight, div_eq_mul_inv, mul_comm]

private lemma mix_succ (n : ℕ) (f : ℕ → ℝ) :
    mix (n + 1) f = mix n f + (D (n + 1) f - D n f) / (n + 2 : ℝ) := by
  unfold mix
  rw [sum_range_succ]
  push_cast
  field_simp
  ring

private def shift (f : ℕ → ℝ) (h : ℕ) := f (h + 1)

-- The identity for a general test and its shift avoids extracting polynomial coefficients.
private lemma functional (i : ℕ) (f : ℕ → ℝ) :
    2 * mix i f - mix i (shift f) = f 0 + (D i f - D i (shift f)) / (i + 1 : ℝ) := by
  induction i with
  | zero =>
    simp [mix, depth0, shift]
    ring
  | succ i ih =>
    have a := stepD f i
    change (i + 1 : ℝ) * D (i + 1) f = i * D i f + D i (shift f) at a
    rw [mix_succ, mix_succ]
    push_cast
    have A : (i + 1 : ℝ) ≠ 0 := by
      positivity
    have B : (i + 2 : ℝ) ≠ 0 := by
      positivity
    rw [show (i : ℝ) + 1 + 1 = i + 2 by ring]
    calc
      _ = (2 * mix i f - mix i (shift f)) +
          (2 * (D (i + 1) f - D i f) - (D (i + 1) (shift f) - D i (shift f))) / (i + 2) := by
        ring
      _ = _ := by
        rw [ih]
        field_simp
        linear_combination a

private def gen (i : ℕ) (z : ℝ) := ∏ k ∈ range i, (1 + (z - 1) / (k + 1 : ℝ))

private lemma pgf (i : ℕ) (z : ℝ) : D i (fun d ↦ z ^ d) = gen i z := by
  induction i with
  | zero =>
    simp [depth0, gen]
  | succ i ih =>
    have a := stepD (fun d ↦ z ^ d) i
    have e : D i (fun d ↦ z ^ (d + 1)) = z * D i (fun d ↦ z ^ d) := by
      unfold D
      simp_rw [pow_succ']
      rw [avg_mul]
    rw [e, ih] at a
    rw [gen, prod_range_succ]
    change _ = gen i z * _
    field_simp
    linear_combination a

/-- **Depth generating function of a named vertex.** The depth of vertex $i$
has generating function $\prod_{r=1}^{i}(1+(z-1)/r)$ in zero-based indexing.
This is a branch depth, not the vertex's out-degree.

Source: derived from the recursive attachment model of Frieze–Karoński,
[§20.2, p. 453](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem depth_pgf {n} (i : Fin (n + 1)) (z : ℝ) :
    average (fun t : Table n ↦ z ^ (depth t i)) = ∏ k ∈ range i.val, (1 + (z - 1) / (k + 1 : ℝ)) :=
  (fixedD (fun h ↦ z ^ h) (by omega : i.val ≤ n)).trans (pgf i.val z)

/-- **Common-ancestor depth identity.** With $H$ the LCA depth of $i < j$ and
$G_i$ the generating function of the depth of $i$, one has
$(2-z)\mathbb E[z^H]=1+(1-z)G_i(z)/(i+1)$. The identity without division by $2-z$
also holds at $z=2$. In one-based labels the denominator is $i$.

Source: derived here by combining the LCA label law and the ordinary depth
recurrence for the model of Frieze–Karoński,
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem common_depth_pgf {n} (i j : Fin (n + 1)) (ij : i < j) (z : ℝ) :
    (2 - z) * average (fun t : Table n ↦ z ^ (depth t (lca t i j))) =
      1 + (1 - z) * (∏ k ∈ range i.val, (1 + (z - 1) / (k + 1 : ℝ))) / (i.val + 1 : ℝ) := by
  let f (h : ℕ) := z ^ h
  have m := mixture (n := n) i.val j.val ij (by omega) f
  have s := mixture (n := n) i.val j.val ij (by omega) (shift f)
  have es : mix i.val (shift f) = z * mix i.val f := by
    rw [← s, ← m]
    unfold shift f
    simp_rw [pow_succ']
    rw [avg_mul]
  have ds : D i.val (shift f) = z * D i.val f := by
    unfold D shift f
    simp_rw [pow_succ']
    rw [avg_mul]
  have a := functional i.val f
  rw [ds, es, show f 0 = 1 by simp [f], show D i.val f = gen i.val z from pgf ..] at a
  change (2 - z) * average (fun t : Table n ↦ f (dep t (meetAt t i.val j.val))) = 1 + (1 - z) *
      gen i.val z / _
  rw [m]
  linear_combination a

/-- **Expected common-ancestor depth.** In a uniform recursive tree on $n+1$ vertices,
the mean depth of the lowest common ancestor of fixed zero-based labels $i<j$ is
$1-1/(i+1)$. This is zero when the earlier vertex is the root.

Source: derived here for the model of Frieze–Karoński,
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem common_depth_mean {n} (i j : Fin (n + 1)) (ij : i < j) :
    average (fun t : Table n ↦ (depth t (lca t i j) : ℝ)) = 1 - 1 / (i.val + 1 : ℝ) := by
  let f (h : ℕ) := (h : ℝ)
  have m := mixture (n := n) i.val j.val ij (by omega) f
  have s := mixture (n := n) i.val j.val ij (by omega) (shift f)
  have es : mix i.val (shift f) = mix i.val f + 1 := by
    rw [← s, ← m]
    unfold shift f
    push_cast
    rw [avg_add, avg_const]
  have ds : D i.val (shift f) = D i.val f + 1 := by
    unfold D shift f
    push_cast
    rw [avg_add, avg_const]
  have a := functional i.val f
  rw [es, ds, show f 0 = 0 by simp [f]] at a
  change average (fun t : Table n ↦ f (dep t (meetAt t i.val j.val))) = _
  rw [m]
  linear_combination a

/-- **Boundary exponential moment.** Even though the mean common depth stays
below one, its exponential moment at base two is the harmonic sum through $i+1$
(zero-based earlier label). The generating-function identity at $z=2$ cannot
be divided by $2-z$ to obtain this value.

Source: derived here from the label mixture and the ordinary depth generating
function for Frieze–Karoński's [§20.2 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem common_depth_two {n} (i j : Fin (n + 1)) (ij : i < j) :
    average (fun t : Table n ↦ (2 : ℝ) ^ (depth t (lca t i j))) =
      ∑ r ∈ range (i.val + 1), 1 / (r + 1 : ℝ) := by
  have d (k : ℕ) : D k (fun v ↦ (2 : ℝ) ^ v) = k + 1 := by
    rw [pgf]
    induction k with
    | zero =>
      simp [gen]
    | succ k ih =>
      unfold gen at ih ⊢
      rw [prod_range_succ, ih]
      push_cast
      field_simp
      ring
  change average (fun t : Table n ↦ (2 : ℝ) ^ (dep t (meetAt t i.val j.val))) = _
  rw [mixture i.val j.val ij (by omega) (fun v ↦ (2 : ℝ) ^ v), mix]
  simp_rw [d]
  rw [sum_range_succ']
  norm_num
  have e (r : ℕ) : (r + 1 : ℝ) / ((r + 1) * (r + 2)) = 1 / (↑(r + 1 : ℕ) + 1 : ℝ) := by
    push_cast
    field_simp
    ring
  simp_rw [e]
  simp [div_self (by positivity : (i.val + 1 : ℝ) ≠ 0), one_div]

private def atom (k h : ℕ) := if h = k then (1 : ℝ) else 0

private lemma atomD (i k : ℕ) : 0 ≤ D i (atom k) ∧ D i (atom k) ≤ 1 := by
  unfold D average
  constructor
  · apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg (fun _ _ ↦ by unfold atom; split_ifs <;> norm_num)
  · apply (div_le_one (by positivity)).mpr
    rw [← table_count i]
    calc
      _ ≤ ∑ _t : Table i, (1 : ℝ) := sum_le_sum (fun t _ ↦ by unfold atom; split_ifs <;> norm_num)
      _ = _ := by
        simp

private lemma zero_shift : shift (atom 0) = (fun _ ↦ 0) := by
  funext h
  simp [atom, shift]

private lemma succ_shift (k : ℕ) : shift (atom (k + 1)) = atom k := by
  funext h
  simp [atom, shift]

private lemma zero_mix (i) : mix i (fun _ ↦ 0) = 0 := by
  simp [mix, D, avg_const]

private lemma mix_limit (k : ℕ) :
    Tendsto (fun i ↦ mix i (atom k)) atTop (𝓝 ((1 / 2 : ℝ) ^ (k + 1))) := by
  have vanishes (h : ℕ) : Tendsto (fun i : ℕ ↦ D i (atom h) / (i + 1 : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i ↦ div_nonneg (atomD i h).1 (by positivity)) _
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    intro i
    exact div_le_div_of_nonneg_right (atomD i h).2 (by positivity)
  have err (a b : ℕ) :
      Tendsto (fun i : ℕ ↦ (D i (atom a) - D i (atom b)) / (i + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_div, sub_zero] using (vanishes a).sub (vanishes b)
  induction k with
  | zero =>
    have z := vanishes 0
    have e := ((tendsto_const_nhds (x := (1 : ℝ))).add z).div_const 2
    norm_num at e ⊢
    apply e.congr
    intro i
    have a := functional i (atom 0)
    rw [zero_shift, zero_mix, show D i (fun _ ↦ 0) = 0 from avg_const i 0] at a
    simp [atom] at a
    linarith only [a]
  | succ k ih =>
    have e := (ih.add (err (k + 1) k)).div_const 2
    have nextPow : (1 / 2 : ℝ) ^ (k + 1 + 1) = ((1 / 2 : ℝ) ^ (k + 1) + 0) / 2 := by
      rw [pow_succ (1 / 2 : ℝ) (k + 1)]; ring
    rw [nextPow]
    apply e.congr
    intro i
    have a := functional i (atom (k + 1))
    rw [succ_shift, show atom (k + 1) 0 = 0 by simp [atom]] at a
    linarith only [a]

/-- **Geometric limiting depth law.** At each size take a uniform random recursive
tree, and choose deterministic labels $i<j$ with the earlier index tending to infinity.
For each fixed $h\ge0$, the probability that their lowest common ancestor has depth $h$
tends to $2^{-(h+1)}$. The sizes and label sequences may vary; this is not a pathwise
claim for sequences of individually chosen trees.

Source: derived here from the depth identity in the recursive-tree model of
Frieze–Karoński, [§20.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=463). -/
public theorem common_depth_limit (N : ℕ → ℕ) (i j : (m : ℕ) → Fin (N m + 1))
    (ij : ∀ m, i m < j m) (hi : Tendsto (fun m ↦ (i m).val) atTop atTop) (h : ℕ) :
    Tendsto (fun m ↦ average (fun t : Table (N m) ↦
      if depth t (lca t (i m) (j m)) = h then (1 : ℝ) else 0))
      atTop (𝓝 ((1 / 2 : ℝ) ^ (h + 1))) := by
  apply ((mix_limit h).comp hi).congr
  intro m
  exact (mixture (n := N m) (i m).val (j m).val (ij m) (by have := (j m).isLt; omega) (atom h)).symm

end MathlibExt.Combinatorics.RecursiveTreeCommonAncestor
