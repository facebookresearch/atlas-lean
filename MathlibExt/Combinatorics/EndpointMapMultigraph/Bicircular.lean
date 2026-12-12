/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq

/-!
# Bicircular independence and endpoint transversals

Keep the edge labels throughout: a loop has only one choice of representative, and distinct
parallel edges can choose distinct representatives. Components always retain isolated vertices.
-/
namespace EndpointMapMultigraph.Bicircular
open Finset Function Relation
variable {V E : Type*} (a b : E → V)

private abbrev Pick (I : Finset E) (f : E → V) : Prop :=
  Set.InjOn f (I : Set E) ∧ ∀ e ∈ I, f e = a e ∨ f e = b e

/-- **Partial transversal of the vertex stars.** Each selected edge chooses an incident
vertex, with distinct vertices for distinct edges. Values off the selected set are irrelevant.

Source: Gerry Toft, [*A new minor-closed class of transversal matroids*, §1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), explaining Matthews's vertex-star presentation. -/
@[expose] public def Transversal (I : Finset E) : Prop :=
  ∃ f : E → V, Set.InjOn f (I : Set E) ∧ ∀ e ∈ I, f e = a e ∨ f e = b e

private lemma restrictPick {I J : Finset E} (sub : I ⊆ J) {f : E → V} (p : Pick a b J f) :
    Pick a b I f := ⟨p.1.mono sub, fun _ he => p.2 _ (sub he)⟩

private lemma empty_pick : Transversal a b ∅ := ⟨a, by simp⟩

private abbrev Reach (S : Finset E) := ReflTransGen (AdjacentUsing a b S)

private lemma rev {S : Finset E} {x y : V} (h : Reach a b S x y) : Reach a b S y x := by
  induction h with
  | refl => exact .refl
  | tail _ adj ih => exact ih.head ((adjacentUsing_symm ..).mp adj)

/-- **Vertex component of a selected multigraph.** All vertices reachable from the root by
selected edges in either direction. The root of an isolated component is retained.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for connected subgraphs in the bicircular presentation. -/
@[expose] public noncomputable def block [Fintype V] (S : Finset E) (x : V) : Finset V := by
  classical exact univ.filter (ReflTransGen (AdjacentUsing a b S) x)

private lemma mem_block [Fintype V] {S : Finset E} {x y : V} :
    y ∈ block a b S x ↔ Reach a b S x y := by classical simp [block]

private lemma self_mem [Fintype V] (S : Finset E) (x : V) : x ∈ block a b S x :=
  (mem_block a b).mpr .refl

private lemma same [Fintype V] {S : Finset E} {x y : V} :
    block a b S x = block a b S y ↔ Reach a b S x y := by
  constructor
  · intro eq; exact (mem_block a b).mp (eq ▸ self_mem a b S y)
  · intro h; ext z; simp only [mem_block]; exact ⟨(rev a b h).trans, h.trans⟩

private lemma edge_block [Fintype V] {S : Finset E} {e : E} (he : e ∈ S) :
    block a b S (a e) = block a b S (b e) :=
  (same ..).mpr (.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)

/-- **Spanning component partition.** Distinct vertex components of a selected edge set,
including singleton components at vertices that are incident to no selected edge.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for the graph underlying the vertex-star presentation. -/
@[expose] public noncomputable def components [Fintype V] (S : Finset E) : Finset (Finset V) := by
  classical exact univ.image (block a b S)

/-- **Edge fiber of a vertex component.** Retain the labels in `I` whose first endpoint
belongs to `C`. When `I` lies in the edge set defining `C`, the other endpoint belongs too.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for the edge–vertex incidence presentation. -/
@[expose] public noncomputable def fiber (I : Finset E) (C : Finset V) : Finset E := by
  classical exact I.filter (fun e => a e ∈ C)

private lemma fiber_mem {I : Finset E} {C : Finset V} {e} :
    e ∈ fiber a I C ↔ e ∈ I ∧ a e ∈ C := by classical simp [fiber]

private lemma component_key [Fintype V] {S : Finset E} {C : Finset V}
    (hc : C ∈ components a b S) (x : V) : x ∈ C ↔ block a b S x = C := by
  classical
  obtain ⟨y, _, rfl⟩ := mem_image.mp hc
  exact (mem_block a b).trans ((same ..).symm.trans eq_comm)

private lemma ends_iff [Fintype V] {S : Finset E} {C : Finset V}
    (hc : C ∈ components a b S) {e : E} (he : e ∈ S) : a e ∈ C ↔ b e ∈ C := by
  rw [component_key a b hc, component_key a b hc, edge_block a b he]

private lemma count_vertices [Fintype V] (S : Finset E) :
    ∑ C ∈ components a b S, C.card = Fintype.card V := by
  classical
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := components a b S)
    (f := block a b S) (fun x _ => mem_image_of_mem _ (mem_univ x))
  rw [card_univ] at h; rw [h]; apply sum_congr rfl; intro C hc; congr 1; ext x
  simp [component_key a b hc]

private lemma count_edges [Fintype V] (S I : Finset E) :
    ∑ C ∈ components a b S, (fiber a I C).card = I.card := by
  classical
  rw [card_eq_sum_card_fiberwise (s := I) (t := components a b S) (f := fun e => block a b S (a e))
    (fun e _ => mem_image_of_mem _ (mem_univ (a e)))]; apply sum_congr rfl; intro C hc
  congr 1; ext e; simp [fiber_mem, component_key a b hc]

private lemma image_in [Fintype V] {S I : Finset E} {C : Finset V} (hc : C ∈ components a b S)
    (sub : I ⊆ S) {f : E → V} (p : Pick a b I f) {e} (he : e ∈ I) : f e ∈ C ↔ a e ∈ C := by
  rcases p.2 e he with eq | eq
  · rw [eq]
  · rw [eq]; exact (ends_iff a b hc (sub he)).symm

private lemma capacity [Fintype V] {S I : Finset E} {C : Finset V} (hc : C ∈ components a b S)
    (sub : I ⊆ S) (ok : Transversal a b I) :
    (fiber a I C).card ≤ min (fiber a S C).card C.card := by
  classical
  obtain ⟨f, p⟩ := ok; apply le_min
  · apply card_le_card; intro e he; obtain ⟨m, v⟩ := (fiber_mem a).mp he
    exact (fiber_mem a).mpr ⟨sub m, v⟩
  · have inj := p.1.mono (show (fiber a I C : Set E) ⊆ I from fun e h => ((fiber_mem a).mp h).1)
    rw [← card_image_of_injOn inj]; apply card_le_card; intro y hy
    obtain ⟨e, m, rfl⟩ := mem_image.mp hy
    obtain ⟨ie, ve⟩ := (fiber_mem a).mp m; exact (image_in a b hc sub p ie).mpr ve

private abbrev Vacant (I : Finset E) (x : V) := ∃ f : E → V, Pick a b I f ∧ ∀ e ∈ I, f e ≠ x

private lemma move {I : Finset E} {e : E} (ie : e ∈ I) {x y : V}
    (ends : (a e = x ∧ b e = y) ∨ (a e = y ∧ b e = x)) (free : Vacant a b I x) :
    Vacant a b I y := by
  classical
  obtain ⟨f, p, miss⟩ := free
  have xy : x = a e ∨ x = b e := by rcases ends with h | h <;> tauto
  have fy : f e = y := by have := p.2 e ie; have := miss e ie; grind
  have ne : x ≠ y := fun eq => miss e ie (fy.trans eq.symm)
  let g i := if i = e then x else f i
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro i hi j hj eq; by_cases a' : i = e <;> by_cases b' : j = e <;>
      simp_all [g, Set.InjOn, Pick] <;> grind
  · intro i hi; by_cases eq : i = e
    · subst i; simpa [g] using xy
    simpa [g, eq] using p.2 i hi
  · intro i hi; by_cases eq : i = e
    · subst i; simpa [g] using ne
    intro bad; exact eq (p.1 hi ie ((show f i = y by simpa [g, eq] using bad).trans fy.symm))

private lemma extend [DecidableEq E] {I : Finset E} {e : E} (newE : e ∉ I) {x : V}
    (ends : x = a e ∨ x = b e) (free : Vacant a b I x) : Transversal a b (insert e I) := by
  classical
  obtain ⟨f, p, miss⟩ := free; let g i := if i = e then x else f i
  refine ⟨g, ?_, ?_⟩
  · intro i hi j hj eq; change i ∈ insert e I at hi; change j ∈ insert e I at hj
    rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj <;>
      simp_all [g, Set.InjOn, Pick] <;> grind
  · intro i hi; rcases mem_insert.mp hi with rfl | m
    · simpa [g] using ends
    · simpa [g, ne_of_mem_of_not_mem m newE] using p.2 i m

private lemma max_fiber [Fintype V] [DecidableEq E] {S I : Finset E} (sub : I ⊆ S)
    (ok : Transversal a b I) (maxi : ∀ e ∈ S, e ∉ I → ¬Transversal a b (insert e I))
    {C : Finset V} (hc : C ∈ components a b S) :
    (fiber a I C).card = min (fiber a S C).card C.card := by
  classical
  apply le_antisymm (capacity a b hc sub ok)
  by_cases full : C.card ≤ (fiber a I C).card
  · exact le_trans (min_le_right ..) full
  obtain ⟨f, p⟩ := ok
  have existsFree : ∃ x ∈ C, Vacant a b I x := by
    have small : ((fiber a I C).image f).card < C.card := lt_of_le_of_lt card_image_le (by omega)
    obtain ⟨x, xc, free⟩ := exists_mem_notMem_of_card_lt_card small
    refine ⟨x, xc, f, p, ?_⟩; intro e ie eq; apply free; apply mem_image.mpr
    exact ⟨e, (fiber_mem a).mpr ⟨ie, (image_in a b hc sub p ie).mp (eq ▸ xc)⟩, eq⟩
  obtain ⟨x, xc, fx⟩ := existsFree
  have all {y} (hy : y ∈ C) : Vacant a b I y := by
    have reach := (same ..).mp
      (((component_key a b hc x).mp xc).trans ((component_key a b hc y).mp hy).symm)
    clear hy
    induction reach with
    | refl => exact fx
    | tail _ adj ih =>
      obtain ⟨e, se, ends⟩ := adj
      by_cases ie : e ∈ I
      · exact move a b ie ends ih
      · exfalso; apply maxi e se ie; exact extend a b ie (by rcases ends with h | h <;> grind) ih
  have cover : fiber a S C ⊆ fiber a I C := by
    intro e he; obtain ⟨se, ec⟩ := (fiber_mem a).mp he; apply (fiber_mem a).mpr; refine ⟨?_, ec⟩
    by_contra ie; exact maxi e se ie (extend a b ie (Or.inl rfl) (all ec))
  exact le_trans (min_le_left ..) (card_le_card cover)


private lemma augment [Finite V] [DecidableEq E] {I J : Finset E} (hi : Transversal a b I)
    (hj : Transversal a b J) (lt : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ Transversal a b (insert e I) := by
  classical
  let _ := Fintype.ofFinite V
  by_contra! no
  let S := I ∪ J
  have im : I ⊆ S := subset_union_left
  have jm : J ⊆ S := subset_union_right
  have maxi : ∀ e ∈ S, e ∉ I → ¬Transversal a b (insert e I) :=
    fun e he out => no e ((mem_union.mp he).resolve_left out) out
  apply Nat.not_le_of_lt lt
  rw [← count_edges a b S J, ← count_edges a b S I]
  exact sum_le_sum fun C hc => (capacity a b hc jm hj).trans_eq (max_fiber a b im hi maxi hc).symm

/-- **Bicircular matroid on labeled edges.** The ground set consists of all edge identities;
independence is partial transversality in the incidence presentation. Loops and parallel edges
are allowed. Only the vertex type needs to be finite for this finitary construction.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), crediting Simões-Pereira for the matroid and Matthews for its presentation by vertex stars. -/
public noncomputable def matroid [Finite V] : Matroid E := by
  classical
  exact (IndepMatroid.ofFinset Set.univ (Transversal a b) (empty_pick a b)
    (fun {_ _} ⟨f, p⟩ sub => ⟨f, restrictPick a b sub p⟩) (fun {_ _} i j lt => augment a b i j lt)
    (fun {_} _ => Set.subset_univ _)).matroid

/-- **Independence is partial transversality.** A finite set of labels is independent in the
bicircular matroid exactly when its edges admit distinct incident vertices.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for Matthews's presentation. -/
public theorem indep_iff [Finite V] (I : Finset E) :
    (matroid a b).Indep I ↔ Transversal a b I := by
  classical simp [matroid]

private lemma basis_fin [Finite V] (S : Finset E) : ∃ I : Finset E, (matroid a b).IsBasis I S := by
  classical
  have g : (matroid a b).E = Set.univ := rfl
  obtain ⟨K, basis⟩ := (matroid a b).exists_isBasis S (g ▸ Set.subset_univ _)
  let fin := S.finite_toSet.subset basis.subset
  exact ⟨fin.toFinset, by simpa using basis⟩

private lemma basis_count [Fintype V] {I S : Finset E} (basis : (matroid a b).IsBasis I S)
    {C : Finset V} (hc : C ∈ components a b S) :
    (fiber a I C).card = min (fiber a S C).card C.card := by
  classical
  apply max_fiber a b (coe_subset.mp basis.subset) ((indep_iff ..).mp basis.indep) _ hc
  intro e he out valid
  have eq := basis.eq_of_subset_indep ((indep_iff ..).mpr valid) (coe_subset.mpr (subset_insert ..))
    (coe_subset.mpr (insert_subset he (coe_subset.mp basis.subset)))
  exact out (show e ∈ (I : Set E) from eq.symm ▸
    (show e ∈ (↑(insert e I) : Set E) from mem_insert_self ..))

/-- **Bicircular rank is a sum of component capacities.** A component contributes the smaller
of its edge count and its vertex count. Thus maximal assignments never sacrifice capacity in
one component to gain capacity in another.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for the transversal presentation; the component rank formula is derived here. -/
public theorem rank_sum [Fintype V] (S : Finset E) : (matroid a b).eRk S =
    ↑(∑ C ∈ components a b S, min (fiber a S C).card C.card) := by
  classical
  obtain ⟨I, basis⟩ := basis_fin a b S
  rw [basis.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, ← count_edges a b S I]
  exact congrArg _ (sum_congr rfl fun _ hc => basis_count a b basis hc)

/-- **Component-count test for bicircular independence.** Independence holds exactly when no
connected component contains more edges than vertices. A global bound on edges alone does
not suffice, since a dense component cannot use the vertices of a different component.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for the bicircular interpretation; the component-count test follows from saturation. -/
public theorem indep_iff_counts [Fintype V] (S : Finset E) : (matroid a b).Indep S ↔
    ∀ C ∈ components a b S, (fiber a S C).card ≤ C.card := by
  classical
  constructor
  · intro ok C hc; exact (capacity a b hc (Subset.rfl : S ⊆ S) ((indep_iff ..).mp ok)).trans
      (min_le_right ..)
  · intro counts; obtain ⟨I, basis⟩ := basis_fin a b S
    have eq : I.card = S.card := by
      rw [← count_edges a b S I, ← count_edges a b S S]; apply sum_congr rfl; intro C hc
      rw [basis_count a b basis hc, min_eq_left (counts C hc)]
    exact eq_of_subset_of_card_le (coe_subset.mp basis.subset) eq.ge ▸ basis.indep


-- A rooted growth witness adds a fresh vertex and one crossing edge at each step. The root
-- is not part of its data: any vertex of the resulting tree may serve as the start of a route.
private inductive Tree [DecidableEq V] [DecidableEq E] : Finset V → Finset E → Prop where
  | single (x : V) : Tree {x} ∅
  | join {C T} (old : Tree C T) {x y e} (hx : x ∈ C) (hy : y ∉ C) (fresh : e ∉ T)
      (edge : (a e = x ∧ b e = y) ∨ (a e = y ∧ b e = x)) : Tree (insert y C) (insert e T)

private lemma tree_size [DecidableEq V] [DecidableEq E] {C : Finset V} {T : Finset E}
    (h : Tree a b C T) : T.card + 1 = C.card := by
  induction h with
  | single => simp
  | join _ _ hy new _ ih => simp [hy, new, ih]

private lemma tree_ends [DecidableEq V] [DecidableEq E] {C : Finset V} {T : Finset E}
    (h : Tree a b C T) : ∀ e ∈ T, a e ∈ C ∧ b e ∈ C := by
  induction h with
  | single => simp
  | join _ hx _ _ ends ih =>
    intro i hi; rcases mem_insert.mp hi with rfl | m
    · rcases ends with way | way <;> simp [way.1, way.2, hx]
    · exact ⟨mem_insert_of_mem (ih i m).1, mem_insert_of_mem (ih i m).2⟩

private lemma spanning [Fintype V] [DecidableEq V] [DecidableEq E] {S : Finset E} {C : Finset V}
    (hc : C ∈ components a b S) : ∃ T ⊆ fiber a S C, Tree a b C T := by
  classical
  obtain ⟨r, _, hr⟩ : ∃ r : V, r ∈ univ ∧ block a b S r = C := by
    simpa [components] using hc
  have root : r ∈ C := hr ▸ self_mem a b S r
  let P (n : ℕ) := ∃ (A : Finset V) (T : Finset E), A.card = n ∧ r ∈ A ∧ A ⊆ C ∧
    T ⊆ fiber a S C ∧ Tree a b A T
  have init : P 1 :=
    ⟨{r}, ∅, by simp, by simp, singleton_subset_iff.mpr root, empty_subset _, .single _⟩
  obtain ⟨A, T, size, ra, ac, ts, tree⟩ := Nat.findGreatest_spec
    (n := C.card) (show 1 ≤ C.card from card_pos.mpr ⟨r, root⟩) init
  suffices A = C by exact ⟨T, ts, this ▸ tree⟩
  apply Subset.antisymm ac; intro w wc
  by_contra out
  have walk : Reach a b S r w := (mem_block a b).mp (hr ▸ wc)
  have cross {w} (walk : Reach a b S r w) (out : w ∉ A) :
      ∃ x ∈ A, ∃ y ∉ A, AdjacentUsing a b S x y := by
    induction walk with
    | refl => exact (out ra).elim
    | @tail x y _ step ih =>
      by_cases inside : x ∈ A
      · exact ⟨x, inside, y, out, step⟩
      · exact ih inside
  obtain ⟨x, xa, y, ya, e, es, way⟩ := cross walk out
  have xy : Reach a b S x y := .single ⟨e, es, way⟩
  have yc : y ∈ C := (component_key a b hc y).mpr
    (((same a b).mpr xy).symm.trans ((component_key a b hc x).mp (ac xa)))
  have af : a e ∈ C := by rcases way with h | h <;> simp [h.1, ac xa, yc]
  have newE : e ∉ T := by intro m; have := tree_ends a b tree e m; rcases way with h | h <;> grind
  have bigger := Tree.join tree xa ya newE way
  have ins : insert y A ⊆ C := insert_subset yc ac
  have P' : P (insert y A).card := ⟨_, _, rfl, mem_insert_of_mem ra, ins,
    insert_subset ((fiber_mem a).mpr ⟨es, af⟩) ts, bigger⟩
  have bound := Nat.le_findGreatest (card_le_card ins) P'
  rw [← size, card_insert_of_notMem ya] at bound; omega

private lemma deg_insert [DecidableEq E] [DecidableEq V] {S : Finset E} {e : E}
    (h : e ∉ S) (z : V) :
    degreeWithin a b (insert e S) z = degreeWithin a b S z +
      (if a e = z then 1 else 0) + (if b e = z then 1 else 0) := by
  classical simp only [degreeWithin, filter_insert]; split_ifs <;> simp_all <;> omega

private lemma deg_pos {S : Finset E} {z : V} : 0 < degreeWithin a b S z ↔ z ∈ support a b S := by
  classical simp only [degreeWithin, mem_support, Nat.add_pos_iff_pos_or_pos, card_pos,
    filter_nonempty_iff]; grind

private lemma reach_mono {S T : Finset E} (h : S ⊆ T) {x y : V} (walk : Reach a b S x y) :
    Reach a b T x y := by
  apply ReflTransGen.mono (r := AdjacentUsing a b S) (p := AdjacentUsing a b T) _ x y walk
  rintro u v ⟨e, he, h'⟩; exact ⟨e, h he, h'⟩

-- A tree route includes its endpoints even when they coincide (the route then has no edges).
private structure Route [DecidableEq V] (Q : Finset E) (W : Finset V) (u v : V) : Prop where
  left : u ∈ W
  right : v ∈ W
  walk : ∀ w ∈ W, Reach a b Q u w
  degree : ∀ w, degreeWithin a b Q w + (if u = w then 1 else 0) + (if v = w then 1 else 0) =
    if w ∈ W then 2 else 0

private lemma trivial_route [DecidableEq V] (x : V) : Route a b ∅ {x} x x := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro w hw; obtain rfl := mem_singleton.mp hw; exact .refl
  · intro w; by_cases eq : x = w <;> simp [degreeWithin, eq, eq_comm (a := w)]

private lemma flip_route [DecidableEq V] {Q W u v} (h : Route a b Q W u v) : Route a b Q W v u :=
  ⟨h.right, h.left, fun w hw => (rev a b (h.walk v h.right)).trans (h.walk w hw),
    fun w => by simpa [Nat.add_right_comm] using h.degree w⟩

private lemma grow_route [DecidableEq E] [DecidableEq V] {Q W x y z e} (h : Route a b Q W x z)
    (yw : y ∉ W) (fresh : e ∉ Q) (way : (a e = x ∧ b e = y) ∨ (a e = y ∧ b e = x)) :
    Route a b (insert e Q) (insert y W) y z := by
  have step : Reach a b (insert e Q) x y := .single ⟨e, mem_insert_self .., way⟩
  refine ⟨mem_insert_self .., mem_insert_of_mem h.right, ?_, ?_⟩
  · intro w hw; rcases mem_insert.mp hw with rfl | ww
    · exact .refl
    · exact (rev a b step).trans (reach_mono a b (subset_insert ..) (h.walk w ww))
  · intro w; rw [deg_insert a b fresh]; have d := h.degree w
    by_cases wy : w = y
    · subst w; have xne := ne_of_mem_of_not_mem h.left yw
      have zne := ne_of_mem_of_not_mem h.right yw
      rcases way with eq | eq <;> simp_all
    · rcases way with eq | eq <;> simp_all [Ne.symm wy]

private lemma tree_route [DecidableEq V] [DecidableEq E] {C T} (tree : Tree a b C T)
    {u v} (hu : u ∈ C) (hv : v ∈ C) : ∃ Q ⊆ T, ∃ W ⊆ C, Route a b Q W u v := by
  induction tree generalizing u v with
  | single x => obtain rfl := mem_singleton.mp hu; obtain rfl := mem_singleton.mp hv
                exact ⟨∅, Subset.rfl, _, Subset.rfl, trivial_route a b _⟩
  | @join C T old x y e hx hy fresh edge ih =>
    have left {w} (hw : w ∈ C) : ∃ Q ⊆ insert e T, ∃ W ⊆ insert y C, Route a b Q W y w := by
      obtain ⟨Q, qt, W, wc, route⟩ := ih hx hw
      exact ⟨insert e Q, insert_subset_insert _ qt, insert y W, insert_subset_insert _ wc,
        grow_route a b route (fun m => hy (wc m)) (fun m => fresh (qt m)) edge⟩
    rcases mem_insert.mp hu with rfl | uC <;> rcases mem_insert.mp hv with rfl | vC
    · exact ⟨∅, empty_subset _, _, singleton_subset_iff.mpr (mem_insert_self ..), trivial_route ..⟩
    · exact left vC
    · obtain ⟨Q, qt, W, wc, route⟩ := left uC; exact ⟨Q, qt, W, wc, flip_route a b route⟩
    · obtain ⟨Q, qt, W, wc, route⟩ := ih uC vC
      exact ⟨Q, qt.trans (subset_insert ..), W, wc.trans (subset_insert ..), route⟩

private lemma fundamental [DecidableEq V] [DecidableEq E] {C T} (tree : Tree a b C T)
    {e} (fresh : e ∉ T) (ax : a e ∈ C) (bx : b e ∈ C) :
    ∃ K ⊆ insert e T, e ∈ K ∧ IsCircuit a b K := by
  classical
  obtain ⟨Q, qt, W, _, path⟩ := tree_route a b tree ax bx
  let K := insert e Q
  have deg (w : V) : degreeWithin a b K w = if w ∈ W then 2 else 0 := by
    rw [show K = insert e Q from rfl, deg_insert a b (fun h => fresh (qt h))]; exact path.degree w
  have supp (w : V) : w ∈ support a b K ↔ w ∈ W := by rw [← deg_pos, deg]; split <;> simp_all
  refine ⟨K, insert_subset_insert _ qt, mem_insert_self .., insert_nonempty .., ?_, ?_⟩
  · intro u hu v hv; apply reach_mono a b (subset_insert ..)
    exact (rev a b (path.walk u ((supp u).mp hu))).trans (path.walk v ((supp v).mp hv))
  · intro w hw; simp [deg, (supp w).mp hw]


private abbrev Agree (J K : Finset E) := ∀ w, degreeWithin a b J w ≡ degreeWithin a b K w [MOD 2]

private lemma deg_closed {K : Finset E} (h : IsCircuit a b K) (w : V) :
    degreeWithin a b K w ≡ 0 [MOD 2] := by
  by_cases supp : w ∈ support a b K
  · rw [h.2.2 w supp]; decide
  · have zero : degreeWithin a b K w = 0 := by have := (deg_pos a b).not.mpr supp; omega
    rw [zero]

private lemma del_degree [DecidableEq V] [DecidableEq E] (K : Finset E) (e : E) (w : V) :
    degreeWithin a b K w = degreeWithin a b (K.erase e) w +
      (if e ∈ K then (if a e = w then 1 else 0) + (if b e = w then 1 else 0) else 0) := by
  by_cases mem : e ∈ K
  · have eq := deg_insert a b (notMem_erase e K) w
    rw [insert_erase mem] at eq; simpa [mem, Nat.add_assoc] using eq
  · simp [mem]

private lemma del_agree [DecidableEq E] {J K : Finset E} {e : E}
    (sameE : e ∈ J ↔ e ∈ K) (agree : Agree a b J K) : Agree a b (J.erase e) (K.erase e) := by
  classical
  intro w; have eq := agree w
  rw [del_degree a b J e w, del_degree a b K e w] at eq
  simp only [sameE] at eq
  exact Nat.ModEq.add_right_cancel' _ eq

private lemma tree_rigid [DecidableEq V] [DecidableEq E] {C T} (tree : Tree a b C T) :
    ∀ {J K : Finset E}, J ⊆ T → K ⊆ T → Agree a b J K → J = K := by
  induction tree with
  | single => intro J K j k _; rw [subset_empty.mp j, subset_empty.mp k]
  | @join C T old x y e hx hy fresh way ih =>
    intro J K ji ki eq
    have rem {L : Finset E} (l : L ⊆ insert e T) : L.erase e ⊆ T := by
      intro i hi; obtain ⟨ne, m⟩ := mem_erase.mp hi; exact (mem_insert.mp (l m)).resolve_left ne
    have leaf {L : Finset E} (l : L ⊆ insert e T) :
        degreeWithin a b L y = if e ∈ L then 1 else 0 := by
      have zero : degreeWithin a b (L.erase e) y = 0 := by
        apply Nat.eq_zero_of_not_pos; rw [deg_pos, mem_support]; rintro ⟨i, im, h | h⟩
        · exact hy (h ▸ (tree_ends a b old i (rem l im)).1)
        · exact hy (h ▸ (tree_ends a b old i (rem l im)).2)
      have ne := ne_of_mem_of_not_mem hx hy
      rw [del_degree a b L e y, zero]; rcases way with h | h <;> simp [h.1, h.2, ne]
    have coord := eq y; rw [leaf ji, leaf ki] at coord
    have mem : e ∈ J ↔ e ∈ K := by
      by_cases j : e ∈ J <;> by_cases k : e ∈ K <;> simp_all [Nat.ModEq]
    have rest := ih (rem ji) (rem ki) (del_agree a b mem eq)
    ext i; by_cases h : i = e
    · simpa [h] using mem
    · simpa [h] using (Finset.ext_iff.mp rest i)

private lemma tree_no_cycle [DecidableEq V] [DecidableEq E] {C T} (tree : Tree a b C T)
    {K} (sub : K ⊆ T) (cyc : IsCircuit a b K) : False := by
  have eq : K = ∅ := tree_rigid a b tree sub (empty_subset _) fun w => by
    simpa [degreeWithin] using deg_closed a b cyc w
  exact cyc.1.ne_empty eq

private lemma unique_added [DecidableEq E] [DecidableEq V] {C T} (tree : Tree a b C T) {e : E}
    {J K : Finset E} (js : J ⊆ insert e T) (ks : K ⊆ insert e T)
    (j : IsCircuit a b J) (k : IsCircuit a b K) : J = K := by
  have contains {L} (ls : L ⊆ insert e T) (cyc : IsCircuit a b L) : e ∈ L := by
    by_contra no; exact tree_no_cycle a b tree (fun i hi => (mem_insert.mp (ls hi)).resolve_left
      (ne_of_mem_of_not_mem hi no)) cyc
  have je := contains js j; have ke := contains ks k
  have rem {L : Finset E} (ls : L ⊆ insert e T) : L.erase e ⊆ T := fun i hi =>
    (mem_insert.mp (ls (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  have eq := tree_rigid a b tree (rem js) (rem ks) (del_agree a b (by simp [je, ke])
    (fun w => (deg_closed a b j w).trans (deg_closed a b k w).symm))
  exact (insert_erase je).symm.trans ((congrArg (insert e) eq).trans (insert_erase ke))

private lemma two_iff [Fintype V] {S : Finset E} {C : Finset V} (hc : C ∈ components a b S) :
    C.card < (fiber a S C).card ↔ ∃ J ⊆ fiber a S C, ∃ K ⊆ fiber a S C,
      IsCircuit a b J ∧ IsCircuit a b K ∧ J ≠ K := by
  classical
  obtain ⟨T, sub, tree⟩ := spanning a b hc; have size := tree_size a b tree
  let F := fiber a S C; have sd := card_sdiff_add_card_eq_card sub
  have ends {e : E} (m : e ∈ F) : a e ∈ C ∧ b e ∈ C := by
    obtain ⟨se, ac⟩ := (fiber_mem a).mp m; exact ⟨ac, (ends_iff a b hc se).mp ac⟩
  constructor
  · intro lt; have large : 1 < (F \ T).card := by change 1 < (fiber a S C \ T).card; omega
    obtain ⟨e, em, f, fm, ne⟩ := one_lt_card.mp large
    obtain ⟨ef, et⟩ := mem_sdiff.mp em; obtain ⟨ff, ft⟩ := mem_sdiff.mp fm
    obtain ⟨J, js, ej, j⟩ := fundamental a b tree et (ends ef).1 (ends ef).2
    obtain ⟨K, ks, _, k⟩ := fundamental a b tree ft (ends ff).1 (ends ff).2
    exact ⟨J, js.trans (insert_subset ef sub), K, ks.trans (insert_subset ff sub), j, k,
      fun eq => et ((mem_insert.mp (ks (eq ▸ ej))).resolve_left ne)⟩
  · rintro ⟨J, js, K, ks, j, k, ne⟩; by_contra! small
    have few : (F \ T).card ≤ 1 := by change (fiber a S C \ T).card ≤ 1; omega
    by_cases empty : F \ T = ∅
    · have fs := sdiff_eq_empty_iff_subset.mp empty; exact tree_no_cycle a b tree (js.trans fs) j
    · obtain ⟨e, em⟩ := nonempty_iff_ne_empty.mpr empty
      have all : F ⊆ insert e T := by
        intro i hi; by_cases it : i ∈ T
        · exact mem_insert_of_mem it
        exact mem_insert.mpr (Or.inl ((card_le_one.mp few) _ (mem_sdiff.mpr ⟨hi, it⟩) _ em))
      exact ne (unique_added a b tree (js.trans all) (ks.trans all) j k)

/-- **Pseudoforest characterization by actual cycles.** Independent edge sets are exactly the
spanning pseudoforests: in each component any two labeled undirected cycles are equal as edge
sets. A cycle is `EndpointMapMultigraph.IsCircuit`, connected and of degree two on its support;
this counts loops and two-edge cycles and ignores alternative traversals of the same cycle.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for the two-cycle obstruction and the vertex-star representation. -/
public theorem indep_iff_pseudoforest [Fintype V] (S : Finset E) : (matroid a b).Indep S ↔
    ∀ C ∈ components a b S, ∀ J ⊆ fiber a S C, ∀ K ⊆ fiber a S C,
      IsCircuit a b J → IsCircuit a b K → J = K := by
  rw [indep_iff_counts]; apply forall₂_congr; intro C hc
  rw [← not_lt, two_iff a b hc]; push Not; rfl

private lemma tree_iff_count [Fintype V] {S : Finset E} {C : Finset V} (hc : C ∈ components a b S) :
    (¬∃ K ⊆ fiber a S C, IsCircuit a b K) ↔ (fiber a S C).card + 1 = C.card := by
  classical
  obtain ⟨T, ts, tree⟩ := spanning a b hc; have size := tree_size a b tree
  constructor
  · intro no; suffices T = fiber a S C by simpa [← this] using size
    apply Subset.antisymm ts; intro e m; by_contra et
    obtain ⟨es, ac⟩ := (fiber_mem a).mp m
    obtain ⟨K, ks, _, cyc⟩ := fundamental a b tree et ac ((ends_iff a b hc es).mp ac)
    exact no ⟨K, ks.trans (insert_subset m ts), cyc⟩
  · rintro n ⟨K, ks, cyc⟩; have eq := eq_of_subset_of_card_le ts (by omega)
    exact tree_no_cycle a b tree (eq ▸ ks) cyc

open scoped Classical in
/-- **Bicircular rank equals vertices minus tree components.** In the spanning subgraph on a
selected label set, count precisely the connected components with no undirected cycle. Rank
plus this number is the total vertex count. In particular an isolate contributes one tree
component, not one unit of rank.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for bicircular independence; this tree-component formula is derived here. -/
public theorem rank_add_trees [Fintype V] (S : Finset E) :
    (matroid a b).eRk S + ↑((components a b S).filter (fun C =>
      ¬∃ K ⊆ fiber a S C, IsCircuit a b K)).card = ↑(Fintype.card V) := by
  classical
  rw [rank_sum, ← Nat.cast_add]; congr 1
  have h := sum_boole (R := ℕ) (fun C => ¬∃ K ⊆ fiber a S C, IsCircuit a b K) (components a b S)
  simp only [Nat.cast_id] at h
  rw [← h, ← sum_add_distrib, ← count_vertices a b S]
  apply sum_congr rfl; intro C hc
  simp only [tree_iff_count a b hc]
  obtain ⟨T, ts, tree⟩ := spanning a b hc; have size := tree_size a b tree
  have le := card_le_card ts
  split_ifs <;> omega


/-- **Connected bicycles are the minimal dependencies.** A matroid circuit is connected on
its support, contains two distinct ordinary multigraph cycles, and deleting any of its labels
leaves a pseudoforest. Conversely, these three tests suffice. A bridge joining two disjoint
cycles can therefore belong to a matroid circuit although it lies on neither ordinary cycle.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for Simões-Pereira's minimal connected two-cycle obstruction. -/
public theorem circuit_iff [Finite V] [DecidableEq E] (S : Finset E) :
    (matroid a b).IsCircuit S ↔ IsConnectedOnSupport a b S ∧
      (∃ J ⊆ S, ∃ K ⊆ S, IsCircuit a b J ∧ IsCircuit a b K ∧ J ≠ K) ∧
      ∀ e ∈ S, Transversal a b (S.erase e) := by
  classical
  constructor
  · let _ := Fintype.ofFinite V
    intro circ
    have bad := circ.not_indep; rw [indep_iff_counts] at bad; push Not at bad
    obtain ⟨C, hc, over⟩ := bad
    have sub : fiber a S C ⊆ S := fun _ he => ((fiber_mem a).mp he).1
    have no : ¬(matroid a b).Indep (fiber a S C) := by
      intro ok; have bound := capacity a b hc sub ((indep_iff ..).mp ok)
      have idm : fiber a (fiber a S C) C = fiber a S C := by ext; simp [fiber_mem]
      rw [idm] at bound; exact (not_le_of_gt over) (bound.trans (min_le_right ..))
    have eq : fiber a S C = S := coe_injective (circ.eq_of_not_indep_subset no sub)
    have inside {x} (m : x ∈ support a b S) : x ∈ C := by
      obtain ⟨e, he, hx | hx⟩ := (mem_support ..).mp m
      · exact hx ▸ ((fiber_mem a).mp (eq ▸ he)).2
      · exact hx ▸ (ends_iff a b hc he).mp ((fiber_mem a).mp (eq ▸ he)).2
    refine ⟨fun u hu v hv => (same a b).mp (((component_key a b hc u).mp (inside hu)).trans
      ((component_key a b hc v).mp (inside hv)).symm), eq ▸ (two_iff a b hc).mp over, ?_⟩
    intro e he; apply (indep_iff ..).mp
    simpa using circ.sdiff_singleton_indep (show e ∈ (S : Set E) from he)
  · let _ := Fintype.ofFinite V
    rintro ⟨connected, ⟨J, js, K, ks, j, k, ne⟩, minimal⟩
    obtain ⟨e, ej⟩ := j.1
    let C := block a b S (a e)
    have hc : C ∈ components a b S := by classical exact mem_image_of_mem _ (mem_univ _)
    have all (i : E) (hi : i ∈ S) : a i ∈ C := (mem_block a b).mpr
      (connected _ ((mem_support ..).mpr ⟨e, js ej, Or.inl rfl⟩) _
        ((mem_support ..).mpr ⟨i, hi, Or.inl rfl⟩))
    have sub : S ⊆ fiber a S C := fun i m => (fiber_mem a).mpr ⟨m, all i m⟩
    apply Matroid.isCircuit_iff_forall_ssubset.mpr
    refine ⟨⟨fun good => ne ((indep_iff_pseudoforest ..).mp good C hc J (js.trans sub) K
      (ks.trans sub) j k), by change _ ⊆ Set.univ; exact Set.subset_univ _⟩, ?_⟩
    intro D lt; obtain ⟨e, es, out⟩ := Set.exists_of_ssubset lt
    apply ((indep_iff ..).mpr (minimal e es)).subset
    intro i mem; exact mem_erase.mpr ⟨fun h => out (h ▸ mem), lt.le mem⟩

private noncomputable abbrev nodes (S : Finset E) : Finset V := by
  classical exact S.image a ∪ S.image b

private lemma mem_nodes {S : Finset E} {v : V} : v ∈ nodes a b S ↔ v ∈ support a b S := by
  classical
  simp only [nodes, mem_union, mem_image, mem_support, exists_or, and_or_left]

private lemma nodes_card (S : Finset E) : (nodes a b S).card = (support a b S).ncard := by
  have h : (nodes a b S : Set V) = support a b S := Set.ext fun _ => mem_nodes a b
  rw [← h, Set.ncard_coe_finset]

private lemma bicycle_size [Finite V] {S : Finset E}
    (h : (matroid a b).IsCircuit S) : S.card = (nodes a b S).card + 1 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨connected, _, del⟩ := (circuit_iff a b S).mp h
  have bad := h.not_indep; rw [indep_iff_counts] at bad; push Not at bad
  obtain ⟨C, hc, lt⟩ := bad
  obtain ⟨e, he⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) lt)
  obtain ⟨es, ac⟩ := (fiber_mem a).mp he
  have sub : nodes a b S ⊆ C := by
    intro v hv; rw [component_key a b hc, ← (component_key a b hc (a e)).mp ac, same]
    exact connected _ ((mem_nodes a b).mp hv) _ ((mem_support ..).mpr ⟨e, es, Or.inl rfl⟩)
  have low := (card_le_card sub).trans_lt lt
  have cap := card_le_card (show fiber a S C ⊆ S from fun i hi => ((fiber_mem a).mp hi).1)
  obtain ⟨f, inj, ends⟩ := del e es
  have im : (S.erase e).image f ⊆ nodes a b S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact (mem_nodes a b).mpr ((mem_support ..).mpr ⟨i, mem_of_mem_erase hi,
      (ends i hi).imp Eq.symm Eq.symm⟩)
  have high := card_le_card im; rw [card_image_of_injOn inj, card_erase_of_mem es] at high
  omega

private lemma bicycle_min_degree [Finite V] {S : Finset E}
    (h : (matroid a b).IsCircuit S) {v : V} (hv : v ∈ support a b S) :
    2 ≤ degreeWithin a b S v := by
  classical
  obtain ⟨e, es, ends⟩ := (mem_support ..).mp hv
  by_contra! small
  have drop := del_degree a b S e v; simp only [es, ite_true] at drop
  have zero : degreeWithin a b (S.erase e) v = 0 := by rcases ends with l | r <;> simp_all <;> omega
  have absent := (deg_pos a b).not.mp (show ¬ 0 < degreeWithin a b (S.erase e) v by omega)
  obtain ⟨f, inj, choices⟩ := ((circuit_iff a b S).mp h).2.2 e es
  have free : Vacant a b (S.erase e) v := ⟨f, ⟨inj, choices⟩, fun i m eq => absent
    ((mem_support ..).mpr ⟨i, m, (choices i m).imp (fun z => z.symm.trans eq)
      (fun z => z.symm.trans eq)⟩)⟩
  have ext := extend a b (notMem_erase e S) (ends.imp Eq.symm Eq.symm) free
  rw [insert_erase es] at ext; exact h.not_indep ((indep_iff ..).mpr ext)

-- A nonempty proper label set in a connected graph touches an omitted edge at its support.
private lemma touches [DecidableEq E] {S R : Finset E} (conn : IsConnectedOnSupport a b S)
    (proper : R ⊂ S) (non : R.Nonempty) : ∃ e ∈ S \ R, a e ∈ nodes a b R ∨ b e ∈ nodes a b R := by
  classical
  obtain ⟨i, ir⟩ := non; obtain ⟨j, js, jr⟩ := exists_of_ssubset proper
  by_contra! no
  have walk := conn (a i) ((mem_support ..).mpr ⟨i, proper.le ir, Or.inl rfl⟩) (a j)
    ((mem_support ..).mpr ⟨j, js, Or.inl rfl⟩)
  have closed {v} (p : Reach a b S (a i) v) : v ∈ nodes a b R := by
    induction p with
    | refl => exact (mem_nodes a b).mpr ((mem_support ..).mpr ⟨i, ir, Or.inl rfl⟩)
    | tail _ adj ih =>
      obtain ⟨e, es, ends⟩ := adj
      by_cases er : e ∈ R
      · apply (mem_nodes a b).mpr; apply (mem_support ..).mpr
        exact ⟨e, er, ends.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩
      · obtain ⟨l,r⟩ := no e (mem_sdiff.mpr ⟨es, er⟩)
        rcases ends with h | h
        · exact (l (h.1 ▸ ih)).elim
        · exact (r (h.2 ▸ ih)).elim
  exact (no j (mem_sdiff.mpr ⟨js, jr⟩)).1 (closed walk)

private lemma proper_count {S R : Finset E} (proper : R ⊂ S) (non : R.Nonempty)
    (conn : IsConnectedOnSupport a b S) (size : S.card = (nodes a b S).card + 1)
    (deg : ∀ v ∈ support a b S, 2 ≤ degreeWithin a b S v) : R.card ≤ (nodes a b R).card := by
  classical
  let U := nodes a b S \ nodes a b R
  let L := S \ R
  have ns : nodes a b R ⊆ nodes a b S := union_subset_union (image_subset_image proper.le)
    (image_subset_image proper.le)
  have nu := card_sdiff_add_card_eq_card ns
  have ne := card_sdiff_add_card_eq_card proper.le
  have inL (f : E → V) (endpt : f = a ∨ f = b) : S.filter (fun i => f i ∈ U) ⊆ L := by
    intro i hi; obtain ⟨ms,mu⟩ := mem_filter.mp hi; apply mem_sdiff.mpr; refine ⟨ms,fun mr => ?_⟩
    apply (mem_sdiff.mp mu).2; exact (mem_nodes a b).mpr ((mem_support ..).mpr
      ⟨i, mr, endpt.imp (fun eq => congrFun eq.symm i) (fun eq => congrFun eq.symm i)⟩)
  have ha := inL a (Or.inl rfl); have hb := inL b (Or.inr rfl)
  have sum : ∑ v ∈ U, degreeWithin a b S v = (S.filter (fun i => a i ∈ U)).card +
      (S.filter (fun i => b i ∈ U)).card := by
    simp only [degreeWithin, sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_card_fiberwise_eq_card_filter S U a)
      (sum_card_fiberwise_eq_card_filter S U b)
  have lower := sum_le_sum (s := U) (f := fun _ => 2) (g := degreeWithin a b S)
    (fun v hv => deg v ((mem_nodes ..).mp (mem_sdiff.mp hv).1))
  rw [sum_const, nsmul_eq_mul, sum] at lower
  simp only [Nat.cast_id] at lower
  obtain ⟨e, el, ends⟩ := touches a b conn proper non
  change e ∈ L at el
  have strict (f : E → V) (sub : S.filter (fun i => f i ∈ U) ⊆ L) (inside : f e ∈ nodes a b R) :
      (S.filter (fun i => f i ∈ U)).card < L.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨sub, fun eq => by
          have he : e ∈ S.filter (fun i => f i ∈ U) := eq.symm ▸ el
          have hu : f e ∈ U := (mem_filter.mp he).2
          exact (mem_sdiff.mp hu).2 inside⟩)
  change U.card + (nodes a b R).card = (nodes a b S).card at nu
  change L.card + R.card = S.card at ne
  rcases ends with l | r
  · have := strict a ha l; have := card_le_card hb; omega
  · have := strict b hb r; have := card_le_card ha; omega

/-- **Leafless bicyclic cores.** A labeled edge set is a bicircular matroid circuit exactly
when its support is connected, it has one more edge than support vertices, and every such
vertex has degree at least two (a loop counts twice). This tests the shape without testing
all single-edge deletions. Degree-two subdivisions are allowed; a pendant tree is not.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089v1#page=2), for Simões-Pereira's
minimal connected two-cycle description. The degree-and-size criterion is derived here. -/
public theorem circuit_iff_bicyclic_core [Finite V] (S : Finset E) :
    (matroid a b).IsCircuit S ↔ IsConnectedOnSupport a b S ∧
      S.card = (support a b S).ncard + 1 ∧ ∀ v ∈ support a b S, 2 ≤ degreeWithin a b S v := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · intro h; exact ⟨((circuit_iff a b S).mp h).1, (bicycle_size a b h).trans
      (congrArg (· + 1) (nodes_card a b S)), fun _ => bicycle_min_degree a b h⟩
  · rintro ⟨conn,sz,deg⟩; rw [← nodes_card] at sz
    have bad : (matroid a b).Dep S := by
      refine ⟨fun ok => ?_, Set.subset_univ _⟩
      obtain ⟨f, inj, ends⟩ := (indep_iff ..).mp ok
      have sub : S.image f ⊆ nodes a b S := by
        intro v m; obtain ⟨e, es,rfl⟩ := mem_image.mp m
        exact (mem_nodes ..).mpr ((mem_support ..).mpr ⟨e,es,(ends e es).imp Eq.symm Eq.symm⟩)
      have le := card_le_card sub; rw [card_image_of_injOn inj] at le; omega
    obtain ⟨T,sub,hT⟩ := bad.exists_isCircuit_subset
    let R := (S.finite_toSet.subset sub).toFinset
    have eq : (R : Set E) = T := Set.Finite.coe_toFinset _
    have circ : (matroid a b).IsCircuit R := eq ▸ hT
    have rs : R ⊆ S := coe_subset.mp (eq ▸ sub)
    by_cases same : R = S
    · exact same ▸ circ
    have small := proper_count a b (Finset.ssubset_iff_subset_ne.mpr ⟨rs,same⟩)
      (by simpa only [← Finset.coe_nonempty] using circ.nonempty) conn sz deg
    have large := bicycle_size a b circ; omega


/-- **Branching excess of a bicycle.** Adding $\deg(v)-2$ at all vertices of a bicircular
circuit gives two (using truncated subtraction at isolates). Thus the non-degree-two vertices
on its support are either one degree-four junction or two degree-three junctions. These are
the junction counts for tight handcuffs and for loose handcuffs or theta graphs, respectively.

Source: derived by counting both ends of each edge in the minimal connected two-cycle
obstructions described by Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089v1#page=2). -/
public theorem circuit_branch_excess [Fintype V] {S : Finset E} (h : (matroid a b).IsCircuit S) :
    ∑ v, (degreeWithin a b S v - 2) = 2 := by
  classical
  let U := nodes a b S
  have incid (f : E → V) (maps : (S : Set E).MapsTo f U) := card_eq_sum_card_fiberwise maps
  have left := incid a (fun i hi => (mem_nodes ..).mpr ((mem_support ..).mpr ⟨i,hi,Or.inl rfl⟩))
  have right := incid b (fun i hi => (mem_nodes ..).mpr ((mem_support ..).mpr ⟨i,hi,Or.inr rfl⟩))
  have total : ∑ v ∈ U, degreeWithin a b S v = S.card + S.card := by
    simp only [degreeWithin, sum_add_distrib]; exact congrArg₂ (· + ·) left.symm right.symm
  have le (v) (hv : v ∈ U) := bicycle_min_degree a b h ((mem_nodes ..).mp hv)
  have count : (∑ v ∈ U, (degreeWithin a b S v - 2)) + U.card * 2 = S.card + S.card := by
    calc
      _ = ∑ v ∈ U, ((degreeWithin a b S v - 2) + 2) := by simp [sum_add_distrib]
      _ = _ := (sum_congr rfl fun v hv => Nat.sub_add_cancel (le v hv)).trans total
  have all : ∑ v, (degreeWithin a b S v - 2) = ∑ v ∈ U, (degreeWithin a b S v - 2) := by
    apply (sum_subset (subset_univ U) ?_).symm
    intro v _ hv
    have z := (deg_pos a b).not.mpr (fun hs => hv ((mem_nodes ..).mpr hs)); omega
  have sz : S.card = U.card + 1 := bicycle_size a b h
  rw [all]; omega

/-- **Endpoint assignment certificate.** A mask marks the edges that choose their second
endpoint. Accept exactly when all selected representatives are distinct; entries of the mask
off the input have no effect. Parallel edges and loops do not require special cases.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for the endpoint transversal presentation. -/
@[expose] public def verify [DecidableEq E] [DecidableEq V] (I mask : Finset E) : Bool :=
  decide ((I.image (fun e => if e ∈ mask then b e else a e)).card = I.card)

/-- **Finite bicircular independence test.** Search for a mask certifying distinct endpoints.
This finite evaluator enumerates masks; no efficient implementation is claimed.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for the incidence presentation. -/
@[expose] public def check [DecidableEq E] [DecidableEq V] (I : Finset E) : Bool :=
  decide ((I.powerset.filter fun D => verify a b I D).Nonempty)

/-- **Correctness of the endpoint-mask test.** A positive result is equivalent to an actual
partial transversal, without any finiteness requirement on the ambient vertex or edge type.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for the endpoint representation; the encoding by a mask is derived here. -/
public theorem check_spec [DecidableEq E] [DecidableEq V] (I : Finset E) :
    check a b I = true ↔ Transversal a b I := by
  simp only [check, decide_eq_true_eq, filter_nonempty_iff, mem_powerset, verify, card_image_iff]
  constructor
  · rintro ⟨D, _, inj⟩; refine ⟨_, inj, fun e _ => ?_⟩; split_ifs <;> simp
  · rintro ⟨f, p⟩
    let D := I.filter fun e => f e = b e
    have chooses (e : E) (ie : e ∈ I) : (if e ∈ D then b e else a e) = f e := by
      by_cases eq : f e = b e
      · simp [D, ie, eq]
      · have out : e ∉ D := fun he => eq (mem_filter.mp he).2
        rw [ite_eq_right out]; exact ((p.2 e ie).resolve_right eq).symm
    exact ⟨D, filter_subset .., fun i hi j hj eq => p.1 hi hj
      ((chooses i hi).symm.trans (eq.trans (chooses j hj)))⟩

/-- **Executable rank on a label subset.** Maximize the size of a verified partial
transversal inside the input. This counts rank, not the number of valid orientations.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for transversal independence; maximization implements its finite rank. -/
@[expose] public def rankEval [DecidableEq E] [DecidableEq V] (S : Finset E) : ℕ :=
  S.powerset.sup fun I => if check a b I then I.card else 0

/-- **Correctness of the finite rank evaluation.** The exhaustive endpoint test produces
the rank of the actual bicircular matroid, including on nonspanning or empty edge sets.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2); the evaluator follows from the incidence model. -/
public theorem rankEval_spec [Finite V] [DecidableEq E] [DecidableEq V] (S : Finset E) :
    (rankEval a b S : ℕ∞) = (matroid a b).eRk S := by
  obtain ⟨I, basis⟩ := basis_fin a b S
  rw [basis.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]; congr 1
  apply le_antisymm
  · apply Finset.sup_le; intro J mem; split_ifs with ok
    · have ind := (indep_iff ..).mpr ((check_spec ..).mp ok)
      have le := (matroid a b).eRk_mono (coe_subset.mpr (mem_powerset.mp mem))
      rw [ind.eRk_eq_encard, basis.eRk_eq_encard] at le; exact_mod_cast le
    · exact Nat.zero_le _
  · have ok := (check_spec ..).mpr ((indep_iff ..).mp basis.indep)
    simpa only [rankEval, ok, ite_true] using (Finset.le_sup (s := S.powerset)
      (f := fun J => if check a b J then J.card else 0)
      (mem_powerset.mpr (coe_subset.mp basis.subset)))


/-- **Finite bicycle circuit test.** Reject independent inputs and require every single-edge
deletion to be independent. This tests minimal dependence, not just the presence of two cycles.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2), for the minimal two-cycle obstructions. -/
@[expose] public def circuitCheck [DecidableEq E] [DecidableEq V] (S : Finset E) : Bool :=
  !check a b S && decide (∀ e ∈ S, check a b (S.erase e) = true)

/-- **Correctness of bicycle circuit testing.** The executable deletion predicate detects
exactly the circuits of the constructed Mathlib matroid.

Source: Toft, [§1, p. 2](https://arxiv.org/pdf/2511.13089#page=2); the deletion test is a direct verification of minimal dependence. -/
public theorem circuitCheck_spec [Finite V] [DecidableEq E] [DecidableEq V] (S : Finset E) :
    circuitCheck a b S = true ↔ (matroid a b).IsCircuit S := by
  have form : circuitCheck a b S = true ↔ ¬(matroid a b).Indep S ∧
      ∀ e ∈ S, (matroid a b).Indep (S.erase e) := by
    simp only [circuitCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      ← Bool.not_eq_true, check_spec, indep_iff]
  rw [form]; constructor
  · rintro ⟨bad, all⟩; apply Matroid.isCircuit_iff_forall_ssubset.mpr
    refine ⟨⟨bad, Set.subset_univ _⟩, ?_⟩; intro D lt
    obtain ⟨e, es, out⟩ := Set.exists_of_ssubset lt
    apply (all e es).subset; intro i m; exact mem_erase.mpr ⟨fun eq => out (eq ▸ m), lt.le m⟩
  · intro c; exact ⟨c.not_indep, fun e he => by
      simpa using c.sdiff_singleton_indep (show e ∈ (S : Set E) from he)⟩

end EndpointMapMultigraph.Bicircular
