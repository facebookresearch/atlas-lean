/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.PathsBetween
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Pair heights and rooted triplets

Edges run from parent to child and length counts edges, not vertices. A finite rooted DAG
need not be binary. Its pair heights use the *deepest* of the possibly several lowest common
ancestors; no choice of a particular ancestor enters the definition. Trees use the same
formula because they have just one lowest common ancestor.

A displayed triplet is witnessed by a parent selection in the original DAG: in the resulting
rooted tree some vertex subtends the two cherry leaves but not the outgroup. Equivalently one
can prune the tree to these three leaves and suppress unary vertices. Crucially, the parent
selection is existential and is not required to preserve the original pair heights.

Sources: H. Poormohammadi, C. Eslahchi and R. Tusserkani, *TripNet: A Method for Constructing
Rooted Phylogenetic Networks from Rooted Triplets*, PLoS ONE 9 (2014), e106531, §§2.1, 5.1,
<https://doi.org/10.1371/journal.pone.0106531>.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TripNet

open Finset Relation

/-- A height function on a taxon type assigns a natural number to each unordered two-element
subset. In particular there is no diagonal value to choose. This domain also works for an
empty or singleton taxon set, in which case there are no pairs.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Definition 2. -/
abbrev HeightFunction (X : Type*) := {s : Finset X // s.card = 2} → ℕ

variable {V : Type*}

section Paths

variable [Finite V]

/-- For vertices `r,v` of a finite digraph, the maximum number of edges of a directed simple
path from `r` to `v`, with zero for an empty path family. In a rooted DAG every vertex is
reachable from the root and every directed walk is simple.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, before Definition 5. -/
noncomputable def rootDepth (G : Digraph V) (r v : V) : ℕ :=
  (G.pathsBetween r v).sup fun p => p.length - 1

private theorem extend_path {G : Digraph V} (hG : G.IsAcyclic) {r u v : V} {p : List V}
    (hp : p ∈ G.pathsBetween r u) (e : G.Adj u v) : p ++ [v] ∈ G.pathsBetween r v := by
  obtain ⟨hc, _, hh, hl⟩ := Digraph.mem_pathsBetween.mp hp
  have hn : p ≠ [] := by rintro rfl; simp at hh
  have hc' : (p ++ [v]).IsChain G.Adj := by
    apply List.isChain_append.mpr
    exact ⟨hc, List.isChain_singleton _, by simpa [hl] using e⟩
  exact Digraph.mem_pathsBetween.mpr ⟨hc', hG.nodup_of_isChain hc', by
    cases p <;> simp_all, by simp⟩

private theorem paths_nonempty {G : Digraph V} (hG : G.IsAcyclic) {r v : V}
    (h : ReflTransGen G.Adj r v) : (G.pathsBetween r v).Nonempty := by
  induction h with
  | refl => exact ⟨[r], Digraph.mem_pathsBetween.mpr (by simp)⟩
  | tail _ e ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨_, extend_path hG hp e⟩

private theorem depth_lt_edge {G : Digraph V} {r u v : V} (hG : G.IsAcyclic)
    (hr : ReflTransGen G.Adj r u) (e : G.Adj u v) : rootDepth G r u < rootDepth G r v := by
  obtain ⟨p, hp, hm⟩ := Finset.exists_mem_eq_sup _ (paths_nonempty hG hr)
    (fun p : List V => p.length - 1)
  have hp0 : p ≠ [] := by
    intro h
    have := (Digraph.mem_pathsBetween.mp hp).2.2.1
    simp [h] at this
  have hpos := List.length_pos_iff.mpr hp0
  have hle := Finset.le_sup (f := fun q : List V => q.length - 1) (extend_path hG hp e)
  change _ < (G.pathsBetween r v).sup _
  change (G.pathsBetween r u).sup _ < _
  rw [hm]
  simp only [List.length_append, List.length_singleton] at hle
  omega

private theorem depth_lt_path {G : Digraph V} {r u v : V} (hG : G.IsAcyclic)
    (hr : ∀ w, ReflTransGen G.Adj r w) (h : TransGen G.Adj u v) :
    rootDepth G r u < rootDepth G r v := by
  induction h with
  | single e => exact depth_lt_edge hG (hr _) e
  | tail _ e ih => exact ih.trans (depth_lt_edge hG (hr _) e)

end Paths

variable [Fintype V]

/-- The common ancestors of a vertex set in a finite digraph are exactly the vertices from
which every member can be reached, including by a path of length zero.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, before Definition 5. -/
noncomputable def commonAncestors (G : Digraph V) (s : Finset V) : Finset V := by
  classical
  exact univ.filter fun c => ∀ v ∈ s, ReflTransGen G.Adj c v

private theorem mem_common {G : Digraph V} {s : Finset V} {c : V} :
    c ∈ commonAncestors G s ↔ ∀ v ∈ s, ReflTransGen G.Adj c v := by
  classical
  simp [commonAncestors]

/-- A lowest common ancestor of a set of vertices in a digraph reaches all of them, and no
strict descendant (a vertex reached by a positive-length walk) also reaches them all.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, before Definition 5. -/
def IsLowest {V : Type*} (G : Digraph V) (s : Finset V) (c : V) : Prop :=
  (∀ v ∈ s, ReflTransGen G.Adj c v) ∧
    ∀ d, TransGen G.Adj c d → ¬ ∀ v ∈ s, ReflTransGen G.Adj d v

/-- On a finite digraph the height of a vertex set is the largest root depth overall minus
its largest common-ancestor depth (an empty maximum is zero). For a pair in a rooted DAG
this is the minimum height over its lowest common ancestors, as `isLeast_height` proves.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Definitions 3 and 5. -/
noncomputable def height (G : Digraph V) (r : V) (s : Finset V) : ℕ :=
  univ.sup (rootDepth G r) - (commonAncestors G s).sup (rootDepth G r)

/-- The network height function takes an unordered two-element set of sinks of a finite
digraph to its height. For a rooted DAG the formula is the longest root-to-leaf distance
minus the largest depth of a lowest common ancestor.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Definitions 2 and 5. -/
noncomputable def networkHeight (G : Digraph V) (r : V) :
    HeightFunction {v : V // ∀ w, ¬ G.Adj v w} := fun s =>
  height G r (s.1.map (Function.Embedding.subtype _))

/-- In a finite acyclic digraph in which the root reaches every vertex, a leaf realizes the
maximum root depth. Thus maximizing over vertices gives the longest root-to-leaf length.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, before Definition 5;
finite maximum argument derived here. -/
theorem exists_leaf_max_depth {G : Digraph V} {r : V} (hG : G.IsAcyclic)
    (hr : ∀ v, ReflTransGen G.Adj r v) :
    ∃ v, (∀ w, ¬ G.Adj v w) ∧ rootDepth G r v = univ.sup (rootDepth G r) := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup univ ⟨r, mem_univ _⟩ (rootDepth G r)
  refine ⟨v, fun w e => ?_, hv.symm⟩
  have hlt := depth_lt_edge hG (hr _) e
  have hle := Finset.le_sup (s := univ) (f := rootDepth G r) (mem_univ w)
  omega

private theorem deepest {G : Digraph V} {r : V} (hG : G.IsAcyclic)
    (hr : ∀ v, ReflTransGen G.Adj r v) (s : Finset V) :
    ∃ c, IsLowest G s c ∧ (commonAncestors G s).sup (rootDepth G r) = rootDepth G r c := by
  have hne : (commonAncestors G s).Nonempty := ⟨r, mem_common.mpr fun v _ => hr v⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_mem_eq_sup _ hne (rootDepth G r)
  refine ⟨c, ⟨mem_common.mp hc, fun d hcd hd => ?_⟩, hmax⟩
  have hlt := depth_lt_path hG hr hcd
  have hle := Finset.le_sup (f := rootDepth G r) (mem_common.mpr hd)
  omega

/-- In a finite rooted DAG (acyclic, with every vertex reachable from `r`), the height of a
vertex set `s` is the least of `L - depth c` over its lowest common ancestors `c`, where `L`
is the longest root path. The least value is attained, even if there are several lowest
common ancestors. Taking a two-element set of leaves gives the network pair formula.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Definition 5 for leaf pairs;
the extension to arbitrary vertex sets is derived here. -/
theorem isLeast_height {G : Digraph V} {r : V} (hG : G.IsAcyclic)
    (hr : ∀ v, ReflTransGen G.Adj r v) (s : Finset V) :
    IsLeast ((fun c => univ.sup (rootDepth G r) - rootDepth G r c) '' {c | IsLowest G s c})
      (height G r s) := by
  obtain ⟨c, hc, hm⟩ := deepest hG hr s
  refine ⟨⟨c, hc, by simp [height, hm]⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact Nat.sub_le_sub_left (Finset.le_sup (f := rootDepth G r) (mem_common.mpr hd.1)) _

omit [Fintype V] in
private theorem comparable [Finite V] {G : Digraph V} {r : V} (hT : G.IsRootedTree r) (v : V) :
    ∀ {a b}, ReflTransGen G.Adj a v → ReflTransGen G.Adj b v →
      ReflTransGen G.Adj a b ∨ ReflTransGen G.Adj b a := by
  induction v using (Digraph.isAcyclic_iff_wellFounded.mp hT.1).induction with
  | h v ih =>
    intro a b ha hb
    obtain rfl | ⟨u, hau, eu⟩ := ha.cases_tail
    · exact Or.inr hb
    obtain rfl | ⟨w, hbw, ew⟩ := hb.cases_tail
    · exact Or.inl ha
    have hn : v ≠ r := fun h => hT.2.1 u (h ▸ eu)
    have huw := (hT.2.2.1 v hn).unique eu ew
    exact ih u eu hau (huw ▸ hbw)

/-- In a finite rooted tree the LCA of any two vertices exists uniquely, and their height
is the longest root path minus the depth of that LCA. Edges have unit length.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Definition 3 for distinct leaf
pairs; the extension to arbitrary vertices is derived here. -/
theorem tree_lca_height [DecidableEq V] {G : Digraph V} {r : V} (hT : G.IsRootedTree r)
    (i j : V) : ∃ c, IsLowest G {i,j} c ∧ (∀ d, IsLowest G {i,j} d → d = c) ∧
      height G r {i,j} = univ.sup (rootDepth G r) - rootDepth G r c := by
  obtain ⟨c, hc, hm⟩ := deepest hT.1 hT.2.2.2 {i,j}
  refine ⟨c, hc, ?_, by simp [height, hm]⟩
  intro d hd
  rcases comparable hT i (hc.1 i (by simp)) (hd.1 i (by simp)) with h | h
  · obtain h | h := reflTransGen_iff_eq_or_transGen.mp h
    · exact h
    · exact False.elim (hc.2 d h hd.1)
  · obtain h | h := reflTransGen_iff_eq_or_transGen.mp h
    · exact h.symm
    · exact False.elim (hd.2 c h hc.1)

/-- A digraph displays `ij|k` if the three vertices are distinct sinks and some spanning
rooted tree using only its edges has a vertex ancestral to `i,j` but not to `k`.
A spanning tree chooses one incoming edge per nonroot; unlabelled extra branches can be
pruned. No globally fixed parent selection is required.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §2.1 (display as a subdivision);
expressed here by a displayed tree and its cherry cluster. -/
def Displays {V : Type*} (G : Digraph V) (r i j k : V) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (∀ w, ¬ G.Adj i w) ∧ (∀ w, ¬ G.Adj j w) ∧ (∀ w, ¬ G.Adj k w) ∧
  ∃ T : Digraph V, (∀ a b, T.Adj a b → G.Adj a b) ∧ T.IsRootedTree r ∧
    ∃ u, ReflTransGen T.Adj u i ∧ ReflTransGen T.Adj u j ∧ ¬ ReflTransGen T.Adj u k

omit [Fintype V] in
private theorem switching [Finite V] {G : Digraph V} {r : V} (hG : G.IsAcyclic)
    (hr : ∀ v, ReflTransGen G.Adj r v) (u : V) :
    ∃ T : Digraph V, (∀ a b, T.Adj a b → G.Adj a b) ∧ T.IsRootedTree r ∧
      ∀ v, ReflTransGen G.Adj u v → ReflTransGen T.Adj u v := by
  classical
  have par : ∀ v, v ≠ r → ∃ p, G.Adj p v ∧
      (v ≠ u → ReflTransGen G.Adj u v → ReflTransGen G.Adj u p) := by
    intro v hv
    by_cases h : v ≠ u ∧ ReflTransGen G.Adj u v
    · obtain he | ⟨p, hp, e⟩ := h.2.cases_tail
      · exact False.elim (h.1 he)
      · exact ⟨p, e, fun _ _ => hp⟩
    · obtain he | ⟨p, _, e⟩ := (hr v).cases_tail
      · exact False.elim (hv he)
      · exact ⟨p, e, fun hn hw => False.elim (h ⟨hn, hw⟩)⟩
  let T : Digraph V := ⟨fun a b => ∃ hb : b ≠ r, a = (par b hb).choose⟩
  have sub : ∀ a b, T.Adj a b → G.Adj a b := by
    rintro a b ⟨hb, rfl⟩
    exact (par b hb).choose_spec.1
  have span : ∀ v, ReflTransGen T.Adj r v := by
    intro v
    induction v using (Digraph.isAcyclic_iff_wellFounded.mp hG).induction with
    | h v ih =>
      by_cases hv : v = r
      · subst v; exact .refl
      · exact (ih _ (par v hv).choose_spec.1).tail ⟨hv, rfl⟩
  refine ⟨T, sub, ⟨Digraph.isAcyclic_of_le sub hG, fun _ ⟨h, _⟩ => h rfl, ?_, span⟩, ?_⟩
  · intro v hv
    exact ⟨_, ⟨hv, rfl⟩, fun _ ⟨_, h⟩ => h⟩
  · intro v
    induction v using (Digraph.isAcyclic_iff_wellFounded.mp hG).induction with
    | h v ih =>
      intro huv
      obtain he | ht := reflTransGen_iff_eq_or_transGen.mp huv
      · subst v; exact .refl
      · have hn : v ≠ u := fun e => hG u (e ▸ ht)
        have hv : v ≠ r := by
          rintro rfl
          exact hG u (ht.trans_left (hr u))
        exact (ih _ (par v hv).choose_spec.1 ((par v hv).choose_spec.2 hn huv)).tail ⟨hv, rfl⟩

private theorem separates_of_lt [DecidableEq V] {G : Digraph V} {r i j k : V}
    (hG : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v)
    (hlt : height G r {i,j} < height G r {i,k}) :
    ∃ c, ReflTransGen G.Adj c i ∧ ReflTransGen G.Adj c j ∧ ¬ ReflTransGen G.Adj c k := by
  obtain ⟨c, hc, hm⟩ := deepest hG hr {i,j}
  have hi := hc.1 i (by simp)
  refine ⟨c, hi, hc.1 j (by simp), fun hk => ?_⟩
  have mem : c ∈ commonAncestors G {i,k} := mem_common.mpr (by simpa using And.intro hi hk)
  have hle := Finset.le_sup (f := rootDepth G r) mem
  simp only [height, hm] at hlt
  omega

/-- In a finite acyclic digraph reachable from `r`, let `i,j,k` be pairwise distinct leaves.
If the height of `ij` is strictly less than the height of `ik` **or** that of `jk`, then the
network displays `ij|k`. Neither equality of the two outgroup heights nor binarity is needed.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Theorem 2. -/
theorem displays_of_height_lt [DecidableEq V] {G : Digraph V} {r i j k : V}
    (hG : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∀ w, ¬ G.Adj i w) (hj : ∀ w, ¬ G.Adj j w) (hk : ∀ w, ¬ G.Adj k w)
    (hlt : height G r {i,j} < height G r {i,k} ∨ height G r {i,j} < height G r {j,k}) :
    Displays G r i j k := by
  have sep : ∃ c, ReflTransGen G.Adj c i ∧ ReflTransGen G.Adj c j ∧ ¬ ReflTransGen G.Adj c k := by
    rcases hlt with h | h
    · exact separates_of_lt hG hr h
    · rw [Finset.pair_comm i j] at h
      obtain ⟨c, hj, hi, hk⟩ := separates_of_lt hG hr h
      exact ⟨c, hi, hj, hk⟩
  obtain ⟨c, ci, cj, ck⟩ := sep
  obtain ⟨T, sub, tree, lift⟩ := switching hG hr c
  exact ⟨hij, hik, hjk, hi, hj, hk, T, sub, tree, c, lift i ci, lift j cj,
    fun h => ck (ReflTransGen.mono sub _ _ h)⟩

omit [Fintype V] in
private theorem tree_edges {G T : Digraph V} {r : V} (g : G.IsRootedTree r)
    (t : T.IsRootedTree r) (sub : ∀ a b, T.Adj a b → G.Adj a b) : T = G := by
  apply Digraph.ext
  funext a b
  apply propext
  refine ⟨sub a b, fun e => ?_⟩
  have hb : b ≠ r := fun he => g.2.1 a (he ▸ e)
  obtain ⟨p, hp, _⟩ := t.2.2.1 b hb
  exact (g.2.2.1 b hb).unique (sub _ _ hp) e ▸ hp

/-- In a finite tree rooted at `r`, for pairwise distinct leaves `i,j,k`, the tree displays
`ij|k` if and only if `h(ij) < h(ik)` or `h(ij) < h(jk)`. Unlike a network, a tree needs
no choice between competing parents.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, after Definition 3. -/
theorem tree_displays_iff_height_lt [DecidableEq V] {G : Digraph V} {r i j k : V}
    (hT : G.IsRootedTree r) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∀ w, ¬ G.Adj i w) (hj : ∀ w, ¬ G.Adj j w) (hk : ∀ w, ¬ G.Adj k w) :
    Displays G r i j k ↔
      height G r {i,j} < height G r {i,k} ∨ height G r {i,j} < height G r {j,k} := by
  refine ⟨?_, displays_of_height_lt hT.1 hT.2.2.2 hij hik hjk hi hj hk⟩
  rintro ⟨_, _, _, _, _, _, T, sub, tr, a, ai, aj, ak⟩
  obtain rfl := tree_edges hT tr sub
  obtain ⟨b, hb, hm⟩ := deepest hT.1 hT.2.2.2 {i,k}
  have bi := hb.1 i (by simp)
  have bk := hb.1 k (by simp)
  have hba : TransGen T.Adj b a := by
    rcases comparable hT i ai bi with h | h
    · exact False.elim (ak (h.trans bk))
    · obtain he | ht := reflTransGen_iff_eq_or_transGen.mp h
      · exact False.elim (ak (he ▸ bk))
      · exact ht
  have lt := depth_lt_path hT.1 hT.2.2.2 hba
  have mem : a ∈ commonAncestors T {i,j} := mem_common.mpr (by simpa using And.intro ai aj)
  have le := Finset.le_sup (f := rootDepth T r) mem
  have cap : (commonAncestors T {i,j}).sup (rootDepth T r) ≤ univ.sup (rootDepth T r) :=
    Finset.sup_mono (Finset.subset_univ _)
  left
  simp only [height, hm]
  omega

/-- The precedence digraph of a ternary relation on taxa has unordered distinct pairs as
vertices. Each input `ij|k` contributes the arcs `ij → ik` and `ij → jk`; for a triplet
family the three taxa in each input are distinct.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, definition of `Gτ`. -/
def precedence {X : Type*} [DecidableEq X] (τ : X → X → X → Prop) :
    Digraph {s : Finset X // s.card = 2} where
  Adj p q := ∃ i j k, τ i j k ∧ p.1 = {i,j} ∧ (q.1 = {i,k} ∨ q.1 = {j,k})

/-- Feasible integer heights at ceiling `s` assign values from `1` through `s` to vertices
and increase strictly on every arc. For the precedence digraph this imposes both unit-gap
constraints of every input triplet. Natural numbers suffice because the variables are positive.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, the constraints of IP. -/
def Feasible {V : Type*} (G : Digraph V) (s : ℕ) (f : V → ℕ) : Prop :=
  (∀ a, 0 < f a ∧ f a ≤ s) ∧ ∀ a b, G.Adj a b → f a < f b

/-- For finite rooted trees, in a displayed triplet `ij|k` both cross heights are equal
and the cherry height is strictly smaller. `Displays` requires pairwise distinct leaves.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Definition 3 and the
constraints preceding IP; equality of the cross heights is derived from the ancestor chains. -/
theorem tree_heights_of_display [DecidableEq V] {G : Digraph V} {r i j k : V}
    (hT : G.IsRootedTree r) (h : Displays G r i j k) :
    height G r {i,j} < height G r {i,k} ∧ height G r {i,k} = height G r {j,k} := by
  obtain ⟨hij, hik, hjk, hi, hj, hk, T, sub, tr, a, ai, aj, ak⟩ := h
  obtain rfl := tree_edges hT tr sub
  have below {x c} (ax : ReflTransGen T.Adj a x) (cx : ReflTransGen T.Adj c x)
      (ck : ReflTransGen T.Adj c k) : ReflTransGen T.Adj c a := by
    rcases comparable hT x ax cx with h | h
    · exact False.elim (ak (h.trans ck))
    · exact h
  have eq : commonAncestors T {i,k} = commonAncestors T {j,k} := by
    ext c
    simp only [mem_common, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun ⟨ci, ck⟩ => ⟨(below ai ci ck).trans aj, ck⟩,
      fun ⟨cj, ck⟩ => ⟨(below aj cj ck).trans ai, ck⟩⟩
  have eqh : height T r {i,k} = height T r {j,k} := by simp only [height, eq]
  have dis : Displays T r i j k :=
    ⟨hij, hik, hjk, hi, hj, hk, T, fun _ _ e => e, hT, a, ai, aj, ak⟩
  exact ⟨((tree_displays_iff_height_lt hT hij hik hjk hi hj hk).mp dis).elim id
    (fun lt => lt.trans_eq eqh.symm), eqh⟩

/-- If a finite rooted tree displays every input triplet on injectively labelled vertices,
its heights on unordered label pairs are IP-feasible at the longest root-path length. Each
reported triplet has three distinct labelled leaves. No density or binarity is required.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Definition 3 and the
two inequalities used to define IP. -/
theorem tree_feasible {X : Type*} [DecidableEq X] {G : Digraph V} {r : V}
    (hT : G.IsRootedTree r) (lab : X ↪ V) (τ : X → X → X → Prop)
    (input : ∀ i j k, τ i j k → Displays G r (lab i) (lab j) (lab k)) :
    Feasible (precedence τ) (univ.sup (rootDepth G r)) (fun p => height G r (p.1.map lab)) := by
  classical
  constructor
  · intro p
    obtain ⟨i, j, hne, he⟩ := card_eq_two.mp p.2
    obtain ⟨c, hc, hm⟩ := deepest hT.1 hT.2.2.2 (p.1.map lab)
    have pos {v : V} (hv : v ∈ p.1.map lab) (hn : v ≠ c) :
        rootDepth G r c < univ.sup (rootDepth G r) := by
      obtain h | h := reflTransGen_iff_eq_or_transGen.mp (hc.1 v hv)
      · exact False.elim (hn h)
      · exact (depth_lt_path hT.1 hT.2.2.2 h).trans_le (Finset.le_sup (mem_univ v))
    have gap : rootDepth G r c < univ.sup (rootDepth G r) := by
      by_cases h : lab i = c
      · exact pos (by simp [he]) (fun e => hne (lab.injective (h.trans e.symm)))
      · exact pos (by simp [he]) h
    exact ⟨by simpa only [height, hm] using Nat.sub_pos_of_lt gap, Nat.sub_le _ _⟩
  · rintro p q ⟨i, j, k, mem, hp, hq | hq⟩
    · simpa [hp, hq] using (tree_heights_of_display hT (input i j k mem)).1
    · obtain ⟨lt, eq⟩ := tree_heights_of_display hT (input i j k mem)
      simpa [hp, hq] using lt.trans_eq eq

/-- The longest number of edges on a simple directed path starting at a given vertex of a
finite digraph. A sink has length zero, from its one-vertex path.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Definition 4;
path-length formulation of the sink-deletion levels derived here. -/
noncomputable def suffixLength (G : Digraph V) (a : V) : ℕ := by
  classical
  exact (univ.biUnion (G.pathsBetween a)).sup fun p => p.length - 1

private theorem suffix_witness (G : Digraph V) (a : V) :
    ∃ b p, p ∈ G.pathsBetween a b ∧ suffixLength G a = p.length - 1 := by
  classical
  have hs : [a] ∈ G.pathsBetween a a := by simp [Digraph.pathsBetween_self]
  obtain ⟨p, hp, hm⟩ := Finset.exists_mem_eq_sup _
    (show (univ.biUnion (G.pathsBetween a)).Nonempty from
      ⟨[a], mem_biUnion.mpr ⟨a, mem_univ _, hs⟩⟩) (fun p : List V => p.length - 1)
  obtain ⟨b, _, hb⟩ := mem_biUnion.mp hp
  exact ⟨b, p, hb, hm⟩

private theorem suffix_lt_edge {G : Digraph V} (hG : G.IsAcyclic) {a b : V} (e : G.Adj a b) :
    suffixLength G b < suffixLength G a := by
  classical
  obtain ⟨c, p, hp, hm⟩ := suffix_witness G b
  obtain ⟨hc, _, hh, hl⟩ := Digraph.mem_pathsBetween.mp hp
  cases p with
  | nil => simp at hh
  | cons v l =>
    have heq : v = b := by simpa using hh
    subst v
    have ch : (a :: b :: l).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨e, hc⟩
    have mem : a :: b :: l ∈ G.pathsBetween a c :=
      Digraph.mem_pathsBetween.mpr ⟨ch, hG.nodup_of_isChain ch, rfl, by simpa using hl⟩
    have bound := Finset.le_sup (f := fun q : List V => q.length - 1)
      (mem_biUnion.mpr ⟨c, mem_univ c, mem⟩ : a :: b :: l ∈ univ.biUnion (G.pathsBetween a))
    change _ < (univ.biUnion (G.pathsBetween a)).sup _
    simp only [List.length_cons] at bound hm
    omega

/-- In a finite DAG a sink has suffix length zero. At every vertex the suffix length is
the maximum of one plus the suffix lengths of its children (empty maximum zero). Thus
removing sinks in rounds assigns round `suffixLength + 1`, starting at round one.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Definition 4;
longest-path recurrence for the sink rounds derived here. -/
theorem suffixLength_eq_sup_children {G : Digraph V} [DecidableRel G.Adj] (dag : G.IsAcyclic)
    (a : V) : suffixLength G a = (univ.filter (G.Adj a)).sup (fun b => suffixLength G b + 1) := by
  classical
  apply le_antisymm _ (Finset.sup_le fun b hb => suffix_lt_edge dag (mem_filter.mp hb).2)
  obtain ⟨z, p, hp, hm⟩ := suffix_witness G a
  obtain ⟨hc, _, hh, hl⟩ := Digraph.mem_pathsBetween.mp hp
  cases p with
  | nil => simp at hh
  | cons x l =>
    have eq : x = a := by simpa using hh
    subst x
    cases l with
    | nil => simp [hm]
    | cons b l =>
      obtain ⟨e, hc⟩ := List.isChain_cons_cons.mp hc
      have tailmem : b :: l ∈ G.pathsBetween b z :=
        Digraph.mem_pathsBetween.mpr ⟨hc, dag.nodup_of_isChain hc, rfl, by simpa using hl⟩
      have lo : (b :: l).length - 1 ≤ suffixLength G b :=
        Finset.le_sup (f := fun q : List V => q.length - 1)
          (mem_biUnion.mpr ⟨z, mem_univ _, tailmem⟩ : b :: l ∈ univ.biUnion (G.pathsBetween b))
      simp only [List.length_cons] at lo hm
      apply le_trans (show suffixLength G a ≤ suffixLength G b + 1 by omega)
      exact Finset.le_sup (f := fun v : V => suffixLength G v + 1) (b := b)
        (mem_filter.mpr ⟨mem_univ b, e⟩)

omit [Fintype V] in
private theorem path_bound {G : Digraph V} {f : V → ℕ} (inc : ∀ a b, G.Adj a b → f a < f b) :
    ∀ {a b : V} (l : List V), (a :: l).IsChain G.Adj → (a :: l).getLast? = some b →
      f a + l.length ≤ f b
  | a, b, [], _, he => by
    have h : a = b := by simpa using he
    simp [h]
  | a, b, c :: l, hc, hl => by
    obtain ⟨e, hc⟩ := List.isChain_cons_cons.mp hc
    have ih := path_bound inc (a := c) (b := b) l hc (by simpa using hl)
    have hi := inc _ _ e
    simp only [List.length_cons]
    omega

private theorem feasible_bound {G : Digraph V} {s : ℕ} {f : V → ℕ} (hf : Feasible G s f)
    (a : V) : f a + suffixLength G a ≤ s := by
  obtain ⟨b, p, hp, hm⟩ := suffix_witness G a
  obtain ⟨hc, _, hh, hl⟩ := Digraph.mem_pathsBetween.mp hp
  cases p with
  | nil => simp at hh
  | cons c l =>
    have heq : c = a := by simpa using hh
    subst c
    have hb := path_bound hf.2 l hc hl
    have hcap := (hf.1 b).2
    simp only [List.length_cons] at hm
    omega

private theorem feasible_suffix {G : Digraph V} (hG : G.IsAcyclic) {s : ℕ}
    (hs : univ.sup (suffixLength G) < s) : Feasible G s (fun v => s - suffixLength G v) := by
  constructor
  · intro v
    have := Finset.le_sup (f := suffixLength G) (mem_univ v)
    exact ⟨Nat.sub_pos_of_lt (lt_of_le_of_lt this hs), Nat.sub_le _ _⟩
  · intro a b e
    have := suffix_lt_edge hG e
    have := Finset.le_sup (f := suffixLength G) (mem_univ a)
    dsimp
    omega

/-- For any finite nonempty digraph, feasible positive integer heights at ceiling `s` exist
exactly when the graph is acyclic and `s` exceeds its maximum directed path length.
In the acyclic case, the least ceiling is one plus that length. The empty graph is excluded
because it needs no variable.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Theorem 3; the same
path argument applies to arbitrary nonempty finite digraphs. -/
theorem exists_feasible_iff [Nonempty V] (G : Digraph V) (s : ℕ) :
    (∃ f, Feasible G s f) ↔ G.IsAcyclic ∧ univ.sup (suffixLength G) < s := by
  constructor
  · rintro ⟨f, hf⟩
    have hinc : ∀ {a b}, TransGen G.Adj a b → f a < f b := by
      intro a b h
      induction h with
      | single e => exact hf.2 _ _ e
      | tail _ e ih => exact ih.trans (hf.2 _ _ e)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup univ Finset.univ_nonempty (suffixLength G)
    have hb := feasible_bound hf a
    have hp := (hf.1 a).1
    exact ⟨fun v h => (lt_irrefl (f v)) (hinc h), by omega⟩
  · rintro ⟨hG, hs⟩
    exact ⟨_, feasible_suffix hG hs⟩

/-- In a finite acyclic digraph, if `s` exceeds the longest path length, the sink-level
assignment `v ↦ s - suffixLength v` is feasible and uniquely maximizes the sum of the
heights. The optimum is a height of the precedence digraph, not in general the height of
the tree built from the same triplets. No tree-consistency hypothesis is necessary.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Definition 4 and the
objective of IP; the digraph optimum is derived here from path bounds. -/
theorem unique_optimal_heights {G : Digraph V} (hG : G.IsAcyclic) {s : ℕ}
    (hs : univ.sup (suffixLength G) < s) :
    let opt := fun v => s - suffixLength G v
    Feasible G s opt ∧ ∀ f, Feasible G s f → (∑ v, f v) ≤ ∑ v, opt v ∧
      (((∑ v, f v) = ∑ v, opt v) ↔ f = opt) := by
  refine ⟨feasible_suffix hG hs, fun f hf => ?_⟩
  have le (v : V) : f v ≤ s - suffixLength G v := by have := feasible_bound hf v; omega
  refine ⟨Finset.sum_le_sum (fun w _ => le w), ?_, fun he => by rw [he]⟩
  intro he
  funext v
  by_contra hn
  have hlt : f v < s - suffixLength G v := lt_of_le_of_ne (le v) hn
  have sumlt := Finset.sum_lt_sum (fun w (_ : w ∈ univ) => le w) ⟨v, mem_univ _, hlt⟩
  exact (ne_of_lt sumlt) he

omit [Fintype V] in
/-- A longest-path certificate on a finite digraph: suppose an integer level is zero at `r`,
strictly increases on every edge, and each other vertex has a parent of level exactly one
less. Then the longest-path depth at every vertex equals its certified level.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, depth in Definition 5;
certificate characterization derived here. -/
theorem rootDepth_eq_of_levels [Finite V] {G : Digraph V} {r : V} (f : V → ℕ) (h0 : f r = 0)
    (inc : ∀ a b, G.Adj a b → f a < f b)
    (par : ∀ v, v ≠ r → ∃ a, G.Adj a v ∧ f v = f a + 1) (v : V) :
    rootDepth G r v = f v := by
  have wf : WellFounded G.Adj := Subrelation.wf (fun {a b} => inc a b) (measure f).wf
  have dag := Digraph.isAcyclic_iff_wellFounded.mpr wf
  have low (w : V) : ReflTransGen G.Adj r w ∧ f w ≤ rootDepth G r w := by
    induction w using wf.induction with
    | h w ih =>
      by_cases e : w = r
      · subst w
        exact ⟨.refl, by simp [h0]⟩
      · obtain ⟨a, ha, hn⟩ := par w e
        obtain ⟨hr, hl⟩ := ih a ha
        exact ⟨hr.tail ha, by have := depth_lt_edge dag hr ha; omega⟩
  refine le_antisymm (Finset.sup_le fun p hp => ?_) (low v).2
  obtain ⟨ch, _, hh, hl⟩ := Digraph.mem_pathsBetween.mp hp
  cases p with
  | nil => simp at hh
  | cons a l =>
    have e : a = r := by simpa using hh
    subst a
    simpa [h0] using path_bound inc l ch hl

section Realization

universe u

variable {X : Type u} [Fintype X]

-- At each positive level use one vertex per active cluster: a singleton track for each
-- taxon, and a two-taxon track ending exactly one prescribed height below the final level.
private abbrev Layer (h : HeightFunction X) (M : ℕ) :=
  {p : Fin (M + 1) × Finset X // (p.1.val = 0 → p.2 = univ) ∧
    (0 < p.1.val → p.2.card = 1 ∨ ∃ hp : p.2.card = 2, p.1.val + (h ⟨p.2,hp⟩ + 1) ≤ M)}

private def lvl {h : HeightFunction X} {M : ℕ} (v : Layer h M) : ℕ := v.1.1.val

private def cl {h : HeightFunction X} {M : ℕ} (v : Layer h M) : Finset X := v.1.2

private def top (h : HeightFunction X) (M : ℕ) : Layer h M :=
  ⟨(0, univ), by simp⟩

private def tip (h : HeightFunction X) {M : ℕ} (hM : 0 < M) (x : X) : Layer h M :=
  ⟨(⟨M, by omega⟩, {x}), by simp [Nat.ne_of_gt hM]⟩

private def layerGraph (h : HeightFunction X) (M : ℕ) : Digraph (Layer h M) where
  Adj a b := lvl b = lvl a + 1 ∧ cl b ⊆ cl a

private theorem layer_ext {h : HeightFunction X} {M : ℕ} {a b : Layer h M}
    (hd : lvl a = lvl b) (hc : cl a = cl b) : a = b :=
  Subtype.ext (Prod.ext (Fin.ext hd) hc)

private theorem zero_top {h : HeightFunction X} {M : ℕ} {v : Layer h M} (hv : lvl v = 0) :
    v = top h M := layer_ext hv (v.2.1 hv)

private def earlier {h : HeightFunction X} {M : ℕ} (b : Layer h M) (n : ℕ)
    (hn : 0 < n) (hb : n ≤ lvl b) : Layer h M := by
  refine ⟨(⟨n, lt_of_le_of_lt hb b.1.1.isLt⟩, cl b), ?_, ?_⟩
  · exact fun hz => False.elim ((Nat.ne_of_gt hn) hz)
  · intro _
    obtain one | ⟨two, lim⟩ := b.2.2 (lt_of_lt_of_le hn hb)
    · exact Or.inl one
    · exact Or.inr ⟨two, le_trans (Nat.add_le_add_right hb _) lim⟩

private theorem layer_reach {h : HeightFunction X} {M : ℕ} (a b : Layer h M)
    (lt : lvl a < lvl b) (sub : cl b ⊆ cl a) : ReflTransGen (layerGraph h M).Adj a b := by
  induction b using (measure (fun v : Layer h M => lvl v)).wf.induction with
  | h b ih =>
    by_cases eq : lvl b = lvl a + 1
    · exact .single ⟨eq, sub⟩
    · have pos : 0 < lvl b - 1 := by omega
      let p := earlier b (lvl b - 1) pos (Nat.sub_le ..)
      have lp : lvl p = lvl b - 1 := rfl
      have prev : ReflTransGen (layerGraph h M).Adj a p :=
        ih p (show lvl p < lvl b by rw [lp]; omega) (by rw [lp]; omega) sub
      have one : 1 ≤ lvl b := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
      have unit : lvl b = lvl p + 1 := (Nat.sub_add_cancel one).symm
      have edge : (layerGraph h M).Adj p b := ⟨unit, Finset.Subset.refl _⟩
      exact prev.tail edge

private theorem layer_from_root {h : HeightFunction X} {M : ℕ} (b : Layer h M) :
    ReflTransGen (layerGraph h M).Adj (top h M) b := by
  by_cases hz : lvl b = 0
  · rw [zero_top hz]
  · exact layer_reach _ _ (by change 0 < lvl b; omega) (Finset.subset_univ _)

private theorem layer_reach_sub {h : HeightFunction X} {M : ℕ} {a b : Layer h M}
    (hab : ReflTransGen (layerGraph h M).Adj a b) : cl b ⊆ cl a := by
  induction hab with
  | refl => exact Finset.Subset.refl _
  | tail _ e ih => exact e.2.trans ih

private theorem layer_dag (h : HeightFunction X) (M : ℕ) : (layerGraph h M).IsAcyclic :=
  Digraph.isAcyclic_iff_wellFounded.mpr (Subrelation.wf
    (fun {a b} (e : (layerGraph h M).Adj a b) => show lvl a < lvl b by have := e.1; omega)
    (measure (fun v : Layer h M => lvl v)).wf)

omit [Fintype X] in
/-- Every height function on unordered distinct pairs of a **nonempty finite** taxon set is
realized, after adding one to every pair height, by a finite rooted DAG whose sinks are
bijectively labelled by the taxa. Unary vertices and nonbinary degrees are allowed. Nonemptiness
is necessary: a finite rooted DAG always has a sink. No phylogenetic degree constraints are
asserted for the realizing graph.

Sources: Poormohammadi–Eslahchi–Tusserkani, *TripNet* (2014), §5.1, Proposition 1 and the
qualification immediately following it; the construction here uses one track per pair. -/
theorem exists_network_height_succ [Finite X] [Nonempty X] (h : HeightFunction X) :
    ∃ (W : Type u) (fw : Fintype W) (G : Digraph W) (r : W) (lab : X ↪ W),
      G.IsAcyclic ∧ (∀ v, ReflTransGen G.Adj r v) ∧
      (∀ v, (∀ w, ¬ G.Adj v w) ↔ v ∈ Set.range lab) ∧
      ∀ p, @height W fw G r (p.1.map lab) = h p + 1 := by
  classical
  let _ := Fintype.ofFinite X
  let M := (univ : Finset {s : Finset X // s.card = 2}).sup h + 1
  have hM : 0 < M := Nat.zero_lt_succ _
  let W := Layer h M
  let _ : Fintype W := Fintype.ofFinite W
  let G := layerGraph h M
  let r := top h M
  let lab : X ↪ W := ⟨tip h hM, fun x y he => Finset.singleton_injective
    (show ({x} : Finset X) = {y} from congrArg cl he)⟩
  have dl (x : X) : lvl (lab x) = M := rfl
  have cs (x : X) : cl (lab x) = {x} := rfl
  have ub (v : W) : lvl v ≤ M := Nat.le_of_lt_succ v.1.1.isLt
  have inc (a b : W) (e : G.Adj a b) : lvl a < lvl b := by have := e.1; omega
  have dr (v : W) : rootDepth G r v = lvl v := by
    refine rootDepth_eq_of_levels _ (by rfl) inc ?_ v
    intro w hn
    obtain he | ⟨a, _, e⟩ := (layer_from_root w).cases_tail
    · exact False.elim (hn he)
    · exact ⟨_, e, e.1⟩
  have maxd : univ.sup (rootDepth G r) = M := by
    refine le_antisymm (Finset.sup_le fun v _ => (dr v).trans_le (ub v)) ?_
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ((dr (lab x)).trans (dl x)).symm.trans_le (Finset.le_sup (mem_univ _))
  have cmem (w : W) (p : {s : Finset X // s.card = 2}) (hw : w ∈ commonAncestors G (p.1.map lab)) :
      p.1 ⊆ cl w := by
    intro x hx
    have hp := mem_common.mp hw _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
    exact layer_reach_sub hp (show x ∈ cl (lab x) by simp [cs])
  refine ⟨W, inferInstance, G, r, lab, layer_dag h M, layer_from_root, ?_, ?_⟩
  · intro v
    constructor
    · intro sink
      have lv : lvl v = M := by
        by_contra ne
        have non : (cl v).Nonempty := by
          by_cases z : lvl v = 0
          · rw [show cl v = univ from v.2.1 z]; exact univ_nonempty
          · rcases v.2.2 (Nat.pos_of_ne_zero z) with one | ⟨two, _⟩
            · exact card_pos.mp (by change 0 < v.1.2.card; omega)
            · exact card_pos.mp (by change 0 < v.1.2.card; omega)
        obtain ⟨x,hx⟩ := non
        have ht := layer_reach v (lab x) (by rw [dl]; exact lt_of_le_of_ne (ub _) ne)
          (by rw [cs]; exact singleton_subset_iff.mpr hx)
        obtain e | ⟨w, e, _⟩ := ht.cases_head
        · exact ne (e ▸ dl x)
        · exact sink _ e
      obtain one | ⟨two, bad⟩ := v.2.2 (by change 0 < lvl v; omega)
      · obtain ⟨x, hx⟩ := card_eq_one.mp one
        exact ⟨x, layer_ext ((dl x).trans lv.symm) ((cs x).trans hx.symm)⟩
      · change lvl v + (h _ + 1) ≤ M at bad
        omega
    · rintro ⟨x, rfl⟩ w e
      have := inc _ _ e
      have := ub w
      have hd := dl x
      omega
  · intro p
    have hcap : h p + 1 ≤ M := Nat.succ_le_succ (Finset.le_sup (mem_univ p))
    let D := M - (h p + 1)
    have dsum : D + (h p + 1) = M := Nat.sub_add_cancel hcap
    have hm : (commonAncestors G (p.1.map lab)).sup (rootDepth G r) = D := by
      apply le_antisymm
      · apply Finset.sup_le
        intro w hw
        rw [dr]
        by_cases hz : lvl w = 0
        · omega
        obtain one | ⟨two, lim⟩ := w.2.2 (Nat.pos_of_ne_zero hz)
        · have hc := card_le_card (cmem w p hw)
          change (cl w).card = 1 at one
          have := p.2
          omega
        · have eq := eq_of_subset_of_card_le (cmem w p hw) (show (cl w).card ≤ p.1.card by
            change (cl w).card = 2 at two; rw [two, p.2])
          have se : (⟨w.1.2,two⟩ : {s : Finset X // s.card = 2}) = p := Subtype.ext eq.symm
          change lvl w + (h ⟨w.1.2,two⟩ + 1) ≤ M at lim
          rw [se] at lim
          omega
      · by_cases hz : D = 0
        · simp [hz]
        have pos : 0 < D := Nat.pos_of_ne_zero hz
        let c : W := ⟨(⟨D, by omega⟩, p.1), ⟨fun z => False.elim (hz z),
          fun _ => Or.inr ⟨p.2, dsum.le⟩⟩⟩
        have dc : lvl c = D := rfl
        have mem : c ∈ commonAncestors G (p.1.map lab) := by
          apply mem_common.mpr
          intro w hw
          obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hw
          exact layer_reach _ _ (by rw [dc, dl]; omega)
            (by rw [cs]; exact singleton_subset_iff.mpr hx)
        exact ((dr c).trans dc).symm.trans_le (Finset.le_sup mem)
    simp only [height, maxd, hm]
    omega

end Realization

end Domains.Biology.Phylogenetics.TripNet
