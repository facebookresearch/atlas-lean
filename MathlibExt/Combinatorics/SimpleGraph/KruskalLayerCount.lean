/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.KirchhoffEffectiveResistance
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting minimum spanning trees by weight layers

At weight `i`, contract the components formed by *all* strictly lighter edges. Retain
all labels of weight `i`, even when contraction gives them the same endpoints. A
minimum spanning tree consists of independent choices of one labeled tree per component
of each such quotient. `count_by_components` proves the product of their cardinalities;
`count_cofactors` gives the equivalent product of multiplicity-weighted determinants.

The optimality proof compares sublevel edge counts at *every* threshold. Summing
those counts recovers total weight. Equality forces every sublevel set to be a
spanning forest of its prefix. `choices` tests this locally by counting components;
`treeCount` enumerates only within weight classes and skips weights that do not occur.
-/
namespace SimpleGraph.KruskalLayers
open Finset Function
section Abstract
variable {V E : Type*} [DecidableEq E] (a b : E → V)

/-- **Underlying graph of a set of edge labels.** Parallel edges retain distinct labels
in edge subsets, although reachability uses the simple graph on their endpoints. Loops
are allowed and do not contribute adjacency.

Source: David Eppstein, *Representing all Minimum Spanning Trees with Applications to Counting and Generation*, [§2](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=4). -/
@[expose] public def graph (S : Finset E) : SimpleGraph V :=
  fromEdgeSet ((fun e => s(a e, b e)) '' (S : Set E))
omit [DecidableEq E] in
private lemma monoG {S D : Finset E} (h : S ⊆ D) : graph a b S ≤ graph a b D :=
  fromEdgeSet_mono (Set.image_mono h)
omit [DecidableEq E] in
private lemma edgeReach (S : Finset E) {e : E} (m : e ∈ S) : (graph a b S).Reachable (a e)
    (b e) := by
  classical
  by_cases eq : a e = b e
  · exact eq ▸ Reachable.refl _
  · exact (show (graph a b S).Adj (a e) (b e) from ⟨⟨e, m, rfl⟩, eq⟩).reachable
omit [DecidableEq E] in
private lemma constant {A : Type*} {S : Finset E} (f : V → A) (h : ∀ e ∈ S, f (a e) = f (b e))
    {x y} (r : (graph a b S).Reachable x y) : f x = f y := by
  classical
  obtain ⟨p⟩ := r; induction p with
  | nil => rfl
  | cons adj p ih =>
    obtain ⟨⟨e, m, eq⟩, _⟩ := (fromEdgeSet_adj ..).mp adj
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (h e m).trans ih
    · exact (h e m).symm.trans ih
private abbrev cc (S : Finset E) := (graph a b S).connectedComponentMk
/-- **Number of connected components on a finite vertex type.** Count components on all
vertices, including isolated vertices. The definition uses `Nat.card`, which returns zero
if there are infinitely many components; that zero is not a component count.

Source: Eppstein, [§2.2, Lemma 4](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5), connected components in the forest decomposition. -/
public noncomputable abbrev componentNumber (S : Finset E) := Nat.card
    (graph a b S).ConnectedComponent
-- Contracting all edges in S identifies exactly their reachability classes.
-- Adding X before or after this quotient therefore gives equivalent component types.
private lemma union_cc (S X : Finset E) :
    componentNumber (cc a b S ∘ a) (cc a b S ∘ b) X = componentNumber a b (S ∪ X) := by
  let q := cc a b S; let t := cc a b (S ∪ X); let k := cc (q ∘ a) (q ∘ b) X
  let f : (graph a b S).ConnectedComponent → (graph a b (S ∪ X)).ConnectedComponent :=
    Quot.lift t (fun _ _ r => ConnectedComponent.sound (r.mono (monoG a b subset_union_left)))
  let F : (graph (q ∘ a) (q ∘ b) X).ConnectedComponent → (graph a b (S ∪ X)).ConnectedComponent :=
    Quot.lift f (fun _ _ r => constant _ _ f (fun e m => ConnectedComponent.sound (edgeReach a b _
      (mem_union_right S m))) r)
  let B : (graph a b (S ∪ X)).ConnectedComponent → (graph (q ∘ a) (q ∘ b) X).ConnectedComponent :=
    Quot.lift (k ∘ q) (fun _ _ r => constant a b (k ∘ q) (fun e m => by
      rcases mem_union.mp m with m | m
      · exact congrArg k (ConnectedComponent.sound (edgeReach a b S m))
      · exact ConnectedComponent.sound (edgeReach (q ∘ a) (q ∘ b) X m)) r)
  exact Nat.card_congr (show _ ≃ _ from ⟨F, B, Quot.ind (Quot.ind (fun _ => rfl)), Quot.ind
    (fun _ => rfl)⟩)
omit [DecidableEq E] in
private lemma same_num {S D : Finset E} (sub : S ⊆ D) (span : ∀ e ∈ D, (graph a b S).Reachable
    (a e) (b e)) : componentNumber a b S = componentNumber a b D := by
  classical
  let f := ConnectedComponent.map (Hom.ofLE (monoG a b sub))
  let g : (graph a b D).ConnectedComponent → (graph a b S).ConnectedComponent :=
    Quot.lift (cc a b S) (fun _ _ r => constant a b _ (fun e m => ConnectedComponent.sound
      (span e m)) r)
  exact Nat.card_congr (show _ ≃ _ from ⟨f, g, Quot.ind (fun _ => rfl), Quot.ind (fun _ => rfl)⟩)
private lemma span_union {S D : Finset E} (sub : S ⊆ D) (span : ∀ e ∈ D,
    (graph a b S).Reachable (a e) (b e)) (X : Finset E) :
    componentNumber a b (S ∪ X) = componentNumber a b (D ∪ X) := by
  apply same_num a b (union_subset_union_left sub)
  intro e m; rcases mem_union.mp m with m | m
  · exact (span e m).mono (monoG a b subset_union_left)
  · exact edgeReach a b _ (mem_union_right S m)
omit [DecidableEq E] in
private lemma mono_num [Finite V] {S D : Finset E} (sub : S ⊆ D) :
    componentNumber a b D ≤ componentNumber a b S :=
  Nat.card_le_card_of_surjective _ (ConnectedComponent.surjective_map_ofLE (monoG a b sub))
omit [DecidableEq E] in
private lemma span_of_num [Finite V] {S D : Finset E} (sub : S ⊆ D) (eq :
    componentNumber a b S = componentNumber a b D) :
    ∀ e ∈ D, (graph a b S).Reachable (a e) (b e) := by
  classical
  let f := ConnectedComponent.map (Hom.ofLE (monoG a b sub))
  classical
  let _ := Fintype.ofFinite (graph a b S).ConnectedComponent
  let _ := Fintype.ofFinite (graph a b D).ConnectedComponent
  have inj : Injective f := ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨ConnectedComponent.surjective_map_ofLE _, by simpa only [Nat.card_eq_fintype_card] using eq⟩).1
  intro e m
  apply ConnectedComponent.exact; apply inj; exact ConnectedComponent.sound (edgeReach a b D m)

/-- **Labeled spanning forests of a finite graph.** The subset connects exactly the
components of the ambient edge set and uses one fewer label than vertices within each
component. A loop or redundant parallel label cannot belong to such a forest.

Source: Eppstein, [§2.2, Lemmas 3–4](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5); the formulation by component counts is derived here. -/
@[expose] public def Forest (S F : Finset E) :=
  F ⊆ S ∧ componentNumber a b F = componentNumber a b S ∧ F.card + componentNumber a b S =
    Nat.card V
omit [DecidableEq E] in
private lemma exists_forest [Finite V] (S : Finset E) : ∃ F, Forest a b S F := by
  classical
  obtain ⟨H, sub, ac, rel⟩ := (graph a b S).exists_isAcyclic_reachable_eq_le
  let f (e : E) := s(a e, b e)
  -- Lift one label for each edge of an ordinary spanning forest.
  have subset : H.edgeSet ⊆ f '' (S : Set E) := by
    intro e m; have h := edgeSet_mono sub m
    change e ∈ (fromEdgeSet (f '' (S : Set E))).edgeSet at h
    rw [edgeSet_fromEdgeSet] at h; exact h.1
  obtain ⟨U, us, inj, image⟩ := (show Set.SurjOn f (S : Set E) H.edgeSet from
    subset).exists_subset_injOn_image_eq
  let finite := S.finite_toSet.subset us
  let F := finite.toFinset
  have uf : (F : Set E) = U := finite.coe_toFinset
  have hg : graph a b F = H := by
    unfold graph; change fromEdgeSet (f '' (F : Set E)) = H; rw [uf, image, fromEdgeSet_edgeSet]
  have eq : componentNumber a b F = componentNumber a b S := by
    apply same_num a b (fun e m => us (finite.mem_toFinset.mp m))
    intro e m; rw [hg, rel]; exact edgeReach a b S m
  refine ⟨F, (fun e m => us (finite.mem_toFinset.mp m)), eq, ?_⟩
  have card : F.card = H.edgeSet.ncard := by
    rw [← image, inj.ncard_image]; exact (Set.ncard_eq_toFinset_card U finite).symm
  rw [← eq]
  change F.card + Nat.card (graph a b F).ConnectedComponent = _
  rw [card, hg]; exact ac.ncard_edgeSet_add_card_connectedComponent
omit [DecidableEq E] in
private lemma enough [Finite V] (S : Finset E) : Nat.card V ≤ S.card + componentNumber a b S := by
  classical
  obtain ⟨F, sub, _, card⟩ := exists_forest a b S; have := card_le_card sub; omega
private lemma incremental [Finite V] (S X : Finset E) :
    componentNumber a b S ≤ X.card + componentNumber a b (S ∪ X) := by
  rw [← union_cc]; exact enough _ _ X
omit [DecidableEq E] in
private lemma subforest [Finite V] {F S : Finset E} (sub : S ⊆ F) (free :
    F.card + componentNumber a b F = Nat.card V) :
    S.card + componentNumber a b S = Nat.card V := by
  classical
  have inc := incremental a b S (F \ S)
  rw [union_sdiff_of_subset sub, card_sdiff_of_subset sub] at inc
  have low := enough a b S; have sc := card_le_card sub; omega


variable (w : E → ℕ)
/-- **Strictly lighter edges.** Contractions at weight `k` use all edges of weight
strictly below `k`, never an arbitrary tie order within weight `k`.

Source: Eppstein, [§2, pp. 3–4](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=4), strict weight comparisons. -/
@[expose] public def lighter (S : Finset E) (k : ℕ) := S.filter fun e => w e < k

/-- **A single weight class.** Labels survive this filter: equal endpoint pairs
and equal weights do not identify two distinct edges.

Source: Eppstein, [§2.2, Lemmas 3–4](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5). -/
@[expose] public def level (S : Finset E) (k : ℕ) := S.filter fun e => w e = k
private lemma split (S : Finset E) (k : ℕ) : lighter w S (k + 1) = lighter w S k ∪ level w S k := by
  ext e; simp only [lighter, level, mem_filter, mem_union]; grind
omit [DecidableEq E] in
private lemma nested (S : Finset E) {i j : ℕ} (le : i ≤ j) : lighter w
    (lighter w S j) i = lighter w S i := by
  classical
  ext e; simp only [lighter, mem_filter]; grind
private lemma cut_union {S A B : Finset E} {k : ℕ} (lo : A ⊆ lighter w S k) (hi : B ⊆ level w S k) :
    lighter w (A ∪ B) k = A ∧ level w (A ∪ B) k = B ∧ Disjoint A B := by
  have al {e} (m : e ∈ A) := (mem_filter.mp (lo m)).2
  have bh {e} (m : e ∈ B) := (mem_filter.mp (hi m)).2
  constructor
  · ext e; simp only [lighter, mem_filter, mem_union]; grind
  · constructor
    · ext e; simp only [level, mem_filter, mem_union]; grind
    · apply Finset.disjoint_left.mpr; intro e am bm; have := bh bm; have := al am; omega
private lemma parts {T S : Finset E} {k} (ts : T ⊆ lighter w S (k + 1)) :
    lighter w T k ⊆ lighter w S k ∧ level w T k ⊆ level w S k ∧ T = lighter w T k ∪ level w T k :=
      by
  have sub : T ⊆ S := ts.trans (filter_subset ..)
  refine ⟨filter_subset_filter _ sub, filter_subset_filter _ sub, ?_⟩
  rw [← split]
  ext e; simp only [lighter, mem_filter]; exact ⟨fun m => ⟨m, (mem_filter.mp (ts m)).2⟩, And.left⟩

/-- **One Kruskal layer after contraction.** Map both endpoints to the components
of the strictly lighter graph. The choice at this weight is any labeled spanning
forest of the resulting multigraph. Edges that became loops cannot be chosen.

Source: Eppstein, [§2.2, Lemmas 3–4 and Corollary 1](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5), weight-class structure; the quotient-layer formulation is derived here. -/
@[expose] public def Layer (S : Finset E) (k : ℕ) (B : Finset E) :=
  let q := (graph a b (lighter w S k)).connectedComponentMk
  Forest (q ∘ a) (q ∘ b) (level w S k) B
private def Sat (S : Finset E) (k : ℕ) (T : Finset E) :=
  T ⊆ lighter w S k ∧ ∀ j ≤ k, Forest a b (lighter w S j) (lighter w T j)
omit [DecidableEq E] in
private lemma cut_self (T : Finset E) {S : Finset E} {k} (ts : T ⊆ lighter w S k) :
    lighter w T k = T := by
  classical
  ext e
  simp only [lighter, mem_filter, and_iff_left_iff_imp]; exact fun m => (mem_filter.mp (ts m)).2
private lemma layer_glue [Finite V] {S T B : Finset E} {k} (lo : Sat a b w S k T) (hi :
    Layer a b w S k B) :
    Sat a b w S (k + 1) (T ∪ B) := by
  have lower := lo.2 k le_rfl; rw [cut_self w T lo.1] at lower
  obtain ⟨bs, eq, card⟩ := hi
  have cu := cut_union w lo.1 bs
  have total : T ∪ B ⊆ lighter w S (k + 1) := by rw [split]; exact union_subset_union lo.1 bs
  refine ⟨total, fun j le => ?_⟩; by_cases top : j = k + 1
  · subst j; rw [cut_self w _ total, split]
    rw [union_cc, union_cc] at eq; rw [union_cc] at card
    have count := span_union a b lower.1 (span_of_num a b lower.1 lower.2.1) B
    refine ⟨union_subset_union lo.1 bs, count.trans eq, ?_⟩; rw [card_union_of_disjoint cu.2.2]
    have c := lower.2.2
    change B.card + componentNumber a b (lighter w S k ∪ level w S k) =
      componentNumber a b (lighter w S k) at card
    omega
  · have jk : j ≤ k := by omega
    rw [← nested w (T ∪ B) jk, cu.1]; exact lo.2 j jk
omit [DecidableEq E] in
private lemma layer_split [Finite V] {S T : Finset E} {k} (sat : Sat a b w S (k + 1) T) :
    Sat a b w S k (lighter w T k) ∧ Layer a b w S k (level w T k) := by
  classical
  obtain ⟨ls, bs, partition⟩ := parts w sat.1
  refine ⟨⟨ls, fun j le => by rw [nested w T le]; exact sat.2 j (by omega)⟩, ?_⟩
  have low := sat.2 k (by omega); have full := sat.2 (k + 1) le_rfl
  rw [cut_self w T sat.1, split] at full
  have eq := span_union a b ls (span_of_num a b ls low.2.1) (level w T k)
  have d := (cut_union w ls bs).2.2
  have cardT := congrArg card partition; rw [card_union_of_disjoint d] at cardT
  refine ⟨bs, ?_, ?_⟩
  · rw [union_cc, union_cc, ← eq, ← partition]; exact full.2.1
  · rw [union_cc]
    change (level w T k).card + componentNumber a b (lighter w S k ∪ level w S k) =
      componentNumber a b (lighter w S k)
    have c := low.2.2; have c' := full.2.2; omega
omit [DecidableEq E] in
private lemma num_empty : componentNumber a b ∅ = Nat.card V := by
  classical
  have eq : graph a b ∅=⊥ := by simp [graph]
  unfold componentNumber
  rw [eq]
  exact Nat.card_eq_of_bijective _ ⟨fun u v h => (reachable_bot).mp (ConnectedComponent.exact h),
    Quot.mk_surjective⟩ |>.symm
omit [DecidableEq E] in
private lemma sat_zero (S T : Finset E) : Sat a b w S 0 T ↔ T = ∅ := by
  classical
  simp [Sat, lighter, Forest, num_empty]
omit [DecidableEq E] in
private lemma exists_sat [Finite V] (S : Finset E) (k : ℕ) : ∃ T, Sat a b w S k T := by
  classical
  induction k with
  | zero => exact ⟨∅, (sat_zero a b w S ∅).mpr rfl⟩
  | succ k ih =>
    obtain ⟨T, h⟩ := ih
    let q := cc a b (lighter w S k)
    obtain ⟨B, f⟩ := exists_forest (q ∘ a) (q ∘ b) (level w S k)
    exact ⟨_, layer_glue a b w h f⟩

/-- **Weight of a labeled edge set.** Each edge's nonnegative integer cost is
summed once, independently of how many input labels have the same endpoints.

Source: Eppstein, [§1, p. 1](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=2). -/
@[expose] public def cost (T : Finset E) := ∑ e ∈ T, w e

/-- **A minimum spanning forest.** Minimize total weight among actual forests
spanning every component. On a nonempty connected graph these are spanning trees.

Source: Eppstein, [§1, p. 1](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=2), minimum total weight. -/
@[expose] public def Minimum (S T : Finset E) :=
    Forest a b S T ∧ ∀ U, Forest a b S U → cost w T ≤ cost w U
omit [DecidableEq E] in
-- Summation by weight: an edge of weight t occurs in exactly k - t prefixes.
private lemma layer_cake (T : Finset E) (n : ℕ) (cap : ∀ e ∈ T, w e < n) :
    cost w T + ∑ j ∈ range n, (lighter w T (j + 1)).card = n * T.card := by
  classical
  have cut (j) : (lighter w T (j + 1)).card = ∑ e ∈ T, (if w e ≤ j then 1 else 0 : ℕ) := by
    simp [lighter]
  simp_rw [cut]; rw [sum_comm]; unfold cost; rw [← sum_add_distrib]
  calc
    _ = ∑ _e ∈ T, n := by
      apply sum_congr rfl; intro e m
      have p := cap e m
      have count : (range n).filter (fun j => w e ≤ j) = range n \ range (w e) := by ext j; simp
      rw [sum_boole, count, card_sdiff_of_subset (range_mono p.le), card_range, card_range]
      change w e + (n - w e) = n; omega
    _ = _ := by simp [Nat.mul_comm]
omit [DecidableEq E] in
private lemma sat_iff_min [Finite V] (S : Finset E) (k : ℕ) (T : Finset E) :
    Sat a b w S k T ↔ Minimum a b w (lighter w S k) T := by
  classical
  obtain ⟨A, hA⟩ := exists_sat a b w S k
  have compare {F : Finset E} (f : Forest a b (lighter w S k) F) {A : Finset E}
    (s : Sat a b w S k A) :
      cost w A ≤ cost w F ∧ (cost w A = cost w F → Sat a b w S k F) := by
    have fa := s.2 k le_rfl; rw [cut_self w A s.1] at fa
    have cap {U : Finset E} (u : U ⊆ lighter w S k) (e) (m : e ∈ U) := (mem_filter.mp (u m)).2
    have sumA := layer_cake w A k (cap s.1); have sumF := layer_cake w F k (cap f.1)
    have cards : A.card = F.card := by have := f.2.2; have := fa.2.2; omega
    rw [cards] at sumA
    have free : F.card + componentNumber a b F = Nat.card V := f.2.1 ▸ f.2.2
    have atj (j : ℕ) (le : j ≤ k) : (lighter w F j).card ≤ (lighter w A j).card ∧
        ((lighter w F j).card = (lighter w A j).card →
          Forest a b (lighter w S j) (lighter w F j)) := by
      have sub : lighter w F j ⊆ lighter w S j := filter_subset_filter _ (f.1.trans
        (filter_subset ..))
      have bal := subforest a b (filter_subset (w · < j) F) free
      have nle := mono_num a b sub; have ac := (s.2 j le).2.2
      change (lighter w F j).card + componentNumber a b (lighter w F j) = Nat.card V at bal
      exact ⟨by omega, fun eq => ⟨sub, by omega, by omega⟩⟩
    have bounds (j) (m : j ∈ range k) := (atj (j + 1) (mem_range.mp m)).1
    have le := sum_le_sum bounds
    refine ⟨by omega, ?_⟩; intro eq; refine ⟨f.1, fun j jle => ?_⟩
    cases j with
    | zero => simp [lighter, Forest, num_empty]
    | succ j =>
      apply (atj _ jle).2; by_contra ne
      have lt := sum_lt_sum bounds ⟨j, mem_range.mpr jle, lt_of_le_of_ne (bounds j
        (mem_range.mpr jle)) ne⟩
      omega
  constructor
  · intro h; have f := h.2 k le_rfl; rw [cut_self w T h.1] at f
    exact ⟨f, fun U g => (compare g h).1⟩
  · intro m; have f := hA.2 k le_rfl; rw [cut_self w A hA.1] at f
    have h := compare m.1 hA; exact h.2 (Nat.le_antisymm h.1 (m.2 A f))


private def satPair [Finite V] (S : Finset E) (k : ℕ) :
    {T // Sat a b w S (k + 1) T} ≃ {A // Sat a b w S k A} × {B // Layer a b w S k B} where
  toFun T := (⟨_, (layer_split a b w T.prop).1⟩, ⟨_, (layer_split a b w T.prop).2⟩)
  invFun P := ⟨_, layer_glue a b w P.1.prop P.2.prop⟩
  left_inv T := Subtype.ext (parts w T.prop.1).2.2.symm
  right_inv P := by
    have h := cut_union w P.1.prop.1 P.2.prop.1
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2.1)
private def satChoices [Finite V] (S : Finset E) (k : ℕ) :
    {T // Sat a b w S k T} ≃ ((i : Fin k) → {B // Layer a b w S i B}) := by
  induction k with
  | zero =>
    let e : {T // Sat a b w S 0 T} ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨∅, (sat_zero a b w _ _).mpr rfl⟩
      left_inv := fun T => Subtype.ext ((sat_zero a b w _ _).mp T.prop).symm
      right_inv := fun _ => rfl }
    exact e.trans (Equiv.ofUnique _ _)
  | succ k ih =>
    let snoc := Fin.snocEquiv (fun i : Fin (k + 1) => {B // Layer a b w S i B})
    exact (satPair a b w S k).trans
      ((ih.prodCongr (Equiv.refl _)).trans ((Equiv.prodComm _ _).trans snoc))

omit [DecidableEq E] in
/-- **Saturation of all weight prefixes.** Choose a cutoff strictly greater than every
input weight. A spanning forest is minimum if and only if, at every threshold up to that
cutoff, its chosen lighter edges already span the lighter input. A smaller cutoff can miss
an entire class. Total cost is compared against every spanning forest.

Source: Eppstein, [§2.2, Lemmas 3–4](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5); here the prefix test is proved by summing the cardinalities of all sublevel sets. -/
public theorem minimum_iff_prefix [Finite V] (S T : Finset E) (k : ℕ) (cap : ∀ e ∈ S, w e < k) :
    Minimum a b w S T ↔ T ⊆ S ∧ ∀ j ≤ k, Forest a b (lighter w S j) (lighter w T j) := by
  classical
  have eq : lighter w S k = S := filter_true_of_mem cap
  simpa [Sat, eq] using (sat_iff_min a b w S k T).symm

/-- **Independent Kruskal choices, in bijection with all minimum spanning forests.** For
a finite vertex type, take a cutoff strictly above every weight in the supplied edge set.
Choose a labeled spanning forest in each weight's quotient. Union recovers the selected
minimizing forest, not necessarily the full input edge set. Splitting by weight is the
inverse. On connected input these forests are spanning trees.

Source: Eppstein, [§2.2, Corollary 1](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5), bijective reduction to unweighted choices; this is the weight-layer construction rather than Eppstein's edge-sliding construction. -/
public def minimumEquiv [Finite V] (S : Finset E) (k : ℕ) (cap : ∀ e ∈ S, w e < k) :
    {T // Minimum a b w S T} ≃ ((i : Fin k) → {B // Layer a b w S i B}) := by
  refine (Equiv.subtypeEquivRight (fun T => ?_)).trans (satChoices a b w S k)
  have eq : lighter w S k = S := filter_true_of_mem cap
  rw [sat_iff_min, eq]

omit [DecidableEq E] in
/-- **Product formula for the number of minimum spanning forests.** The factor at
weight `i` is the ordinary number of spanning forests on the strictly-lighter quotient,
using only edges of weight `i`. An absent weight has factor one. The same product counts
all minimum spanning trees when the input is connected and nonempty.

Source: Eppstein, [§3.1, Theorem 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7), counting via an unweighted equivalent graph; the layer factorization is derived here. -/
public theorem count_minimum [Finite V] (S : Finset E) (k : ℕ) (cap : ∀ e ∈ S, w e < k) :
    Nat.card {T // Minimum a b w S T} = ∏ i : Fin k, Nat.card {B // Layer a b w S i B} := by
  classical
  rw [Nat.card_congr (minimumEquiv a b w S k cap), Nat.card_pi]

omit [DecidableEq E] in
private lemma image_count [Finite V] (F : Finset E) :
    (graph a b F).edgeSet.ncard ≤ F.card := by
  classical
  let _ := Fintype.ofFinite V
  have sub : (graph a b F).edgeFinset ⊆ F.image (fun e => s(a e, b e)) := by
    intro e m
    have h := mem_edgeFinset.mp m; rw [graph, edgeSet_fromEdgeSet] at h; exact mem_image.mpr h.1
  exact (Set.ncard_eq_toFinset_card' _).trans_le ((card_le_card sub).trans card_image_le)

omit [DecidableEq E] in
/-- **Spanning trees on a connected input.** A labeled spanning forest of a connected
graph is precisely a subset whose underlying simple graph is a tree, whose endpoint
pairs are all distinct, and which contains no loop. Thus parallel input edges are
alternatives, not multiplicities inside any one tree.

Source: Eppstein, [§2, pp. 3–4](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=4), labeled edges and loops in the representation. -/
public theorem forest_iff_tree [Finite V] (S F : Finset E) (conn : (graph a b S).Connected) :
    Forest a b S F ↔ F ⊆ S ∧ (graph a b F).IsTree ∧ Set.InjOn (fun e => s(a e, b e)) (F : Set E) ∧
      ∀ e ∈ F, a e ≠ b e := by
  classical
  let _ := Fintype.ofFinite V
  let f (e : E) := s(a e, b e)
  let H := graph a b F
  have one : componentNumber a b S = 1 := card_connectedComponent_eq_one_iff.mpr conn
  have seteq : H.edgeFinset = (F.image f).filter fun e => ¬e.IsDiag := by
    ext e; rw [mem_filter, mem_edgeFinset]; change e ∈ (fromEdgeSet (f '' (F : Set E))).edgeSet ↔ _
    rw [edgeSet_fromEdgeSet]; simp [Set.mem_sdiff, Sym2.mem_diagSet]
  have cnt : H.edgeSet.ncard = H.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  constructor
  · rintro ⟨sub, eq, sz⟩; rw [one] at eq sz
    have con := card_connectedComponent_eq_one_iff.mp eq
    have le := con.card_vert_le_card_edgeSet_add_one; have up := image_count a b F
    change Nat.card V ≤ H.edgeSet.ncard + 1 at le
    have e : H.edgeSet.ncard = F.card := by change H.edgeSet.ncard ≤ F.card at up; omega
    have uu : H.edgeFinset = F.image f := eq_of_subset_of_card_le (seteq ▸ filter_subset ..)
      (by rw [← cnt, e]; exact card_image_le)
    have inj := card_image_iff.mp (show (F.image f).card = F.card by rw [← uu, ← cnt, e])
    have balanced : H.edgeSet.ncard + 1 = Nat.card V := by omega
    refine ⟨sub, isTree_iff_connected_and_card.mpr ⟨con, balanced⟩, inj, ?_⟩
    intro d m eq
    have mem := uu ▸ (mem_image_of_mem f m)
    exact H.not_isDiag_of_mem_edgeFinset mem (Sym2.mk_isDiag_iff.mpr eq)
  · rintro ⟨sub, tr, inj, nl⟩
    have e : H.edgeFinset = F.image f := by
      rw [seteq]
      apply filter_true_of_mem
      rintro _ m
      obtain ⟨d, md, rfl⟩ := mem_image.mp m; exact fun diag => nl d md (Sym2.mk_isDiag_iff.mp diag)
    have sz := tr.ncard_edgeSet_add_one; rw [cnt, e, card_image_of_injOn inj] at sz
    exact ⟨sub, (card_connectedComponent_eq_one_iff.mpr tr.connected).trans one.symm, one ▸ sz⟩


private noncomputable def part (S F : Finset E) (c : (graph a b S).ConnectedComponent) :
    Finset E := by
  classical exact F.filter fun e => cc a b S (a e) = c
omit [DecidableEq E] in
private lemma part_mem {S F : Finset E} {c} {e} : e ∈ part a b S F c ↔ e ∈ F ∧ cc a b S
    (a e) = c := by
  classical exact mem_filter
omit [DecidableEq E] in
private lemma restrict_reach {S F : Finset E} (sub : F ⊆ S) {c} {x y : V} (xc : cc a b S x = c)
    (r : (graph a b F).Reachable x y) :
    (graph a b (part a b S F c)).Reachable x y := by
  classical
  obtain ⟨p⟩ := r; induction p with
  | nil => exact .refl _
  | cons edge p ih =>
    obtain ⟨⟨e, m, eq⟩, _⟩ := (fromEdgeSet_adj ..).mp edge
    have ab := ConnectedComponent.sound (edgeReach a b S (sub m))
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (edgeReach a b _ ((part_mem a b).mpr ⟨m, xc⟩)).trans (ih (ab.symm.trans xc))
    · exact (edgeReach a b _ ((part_mem a b).mpr ⟨m, ab.trans xc⟩)).symm.trans (ih (ab.trans xc))
omit [DecidableEq E] in
-- Away from one component every vertex is isolated. The other vertices account
-- for one component, including when this component itself is a singleton.
private lemma local_num [Finite V] (S : Finset E) (c : (graph a b S).ConnectedComponent) :
    componentNumber a b (part a b S S c) + Nat.card c.supp = Nat.card V + 1 := by
  classical
  let q := cc a b S; let L := part a b S S c; let out := {v : V // q v ≠ c}
  let rep : V := Quot.out c
  have rc : q rep = c := Quot.out_eq _
  let f (v : V) : Option out := if h : q v = c then none else some ⟨v, h⟩
  let F : (graph a b L).ConnectedComponent → Option out :=
    Quot.lift f (fun _ _ r => constant a b f (fun e m => by
    obtain ⟨em, eq⟩ := (part_mem a b).mp m
    have both := ConnectedComponent.sound (edgeReach a b S em)
    change q (a e) = c at eq; have eq' : q (b e) = c := both.symm.trans eq; simp [f, eq, eq']) r)
  let g : Option out → (graph a b L).ConnectedComponent
    | none => cc a b L rep
    | some v => cc a b L v.val
  have left : LeftInverse g F := by
    apply Quot.ind; intro v; change g (f v) = cc a b L v
    by_cases eq : q v = c
    · simp only [f, eq, dite_true]
      exact ConnectedComponent.sound (restrict_reach a b (S :=
        S) Subset.rfl rc (ConnectedComponent.exact (rc.trans eq.symm)))
    · simp [f, eq, g]
  have right : RightInverse g F := by
    intro o; cases o with
    | none => change f rep = none; simp [f, rc]
    | some v => change f v.val = some v; simp [f, v.prop]
  let _ := Fintype.ofFinite V
  have eq := Nat.card_congr (show _ ≃ _ from ⟨F, g, left, right⟩)
  have cv := Nat.card_congr (Equiv.sumCompl (fun v : V => q v = c))
  rw [Nat.card_sum] at cv
  change Nat.card {v : V // q v = c} + Nat.card out = Nat.card V at cv
  change componentNumber a b L = Nat.card (Option out) at eq
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at eq
  change componentNumber a b L + Nat.card {v : V // q v = c}=Nat.card V + 1; omega

/-- **A labeled tree in one component.** Choose only labels of the component, join
all its edge endpoints, and use one fewer label than the component has vertices.
In particular an isolated vertex has just one tree, with no labels.

Source: Eppstein, [§2.2, Lemma 4](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5), forests inside the equal-weight components. -/
@[expose] public def ComponentTree (S : Finset E) (c : (graph a b S).ConnectedComponent) (F :
    Finset E) :=
  (∀ e ∈ F, e ∈ S ∧ (graph a b S).connectedComponentMk (a e) = c) ∧
  (∀ e ∈ S, (graph a b S).connectedComponentMk (a e) = c → (graph a b F).Reachable (a e) (b e)) ∧
  F.card + 1 = Nat.card c.supp
omit [DecidableEq E] in
private lemma componentTree_iff [Finite V] (S F : Finset E) (c : (graph a b S).ConnectedComponent) :
    ComponentTree a b S c F ↔ Forest a b (part a b S S c) F := by
  classical
  have cnt := local_num a b S c
  constructor
  · rintro ⟨h, span, sz⟩; have sub : F ⊆ part a b S S c := fun e m => (part_mem a b).mpr (h e m)
    exact ⟨sub, same_num a b sub (fun e m => span e ((part_mem a b).mp m).1
      ((part_mem a b).mp m).2), by omega⟩
  · rintro ⟨sub, eq, size⟩; have span := span_of_num a b sub eq
    exact ⟨fun e m => (part_mem a b).mp (sub m), fun e m h => span e ((part_mem a b).mpr ⟨m, h⟩),
      by omega⟩
omit [DecidableEq E] in
private lemma part_tree [Finite V] {S F : Finset E} (h : Forest a b S F) (c :
    (graph a b S).ConnectedComponent) :
    ComponentTree a b S c (part a b S F c) := by
  classical
  apply (componentTree_iff a b ..).mpr
  have sub : part a b S F c ⊆ part a b S S c := fun e em => (part_mem a b).mpr ⟨h.1
    ((part_mem a b).mp em).1, ((part_mem a b).mp em).2⟩
  have eq := same_num a b sub (fun e m => restrict_reach a b h.1 ((part_mem a b).mp m).2
    (span_of_num a b h.1 h.2.1 e ((part_mem a b).mp m).1))
  have inc : part a b S F c ⊆ F := fun e m => ((part_mem a b).mp m).1
  have bal := subforest a b inc (h.2.1 ▸ h.2.2); exact ⟨sub, eq, eq ▸ bal⟩
private noncomputable def combine [Finite V] {S : Finset E} (P : ∀ c :
    (graph a b S).ConnectedComponent, {F // ComponentTree a b S c F}) : Finset E := by
  classical
  let _ := Fintype.ofFinite (graph a b S).ConnectedComponent
  exact univ.biUnion fun c => (P c).val
private lemma combine_mem [Finite V] {S : Finset E} {P : ∀ c :
    (graph a b S).ConnectedComponent, {F // ComponentTree a b S c F}} {e : E} :
    e ∈ combine a b P ↔ ∃ c, e ∈ (P c).val := by classical simp [combine]
private lemma part_combine [Finite V] {S : Finset E} (P : ∀ c :
    (graph a b S).ConnectedComponent, {F // ComponentTree a b S c F}) (c) :
    part a b S (combine a b P) c = (P c).val := by
  ext e; rw [part_mem, combine_mem]; constructor
  · rintro ⟨⟨j, m⟩, eq⟩; have k : j = c := ((P j).prop.1 e m).2.symm.trans eq; exact k ▸ m
  · exact fun h => ⟨⟨c, h⟩, ((P c).prop.1 e h).2⟩
private lemma combine_forest [Finite V] {S : Finset E} (P : ∀ c :
    (graph a b S).ConnectedComponent, {F // ComponentTree a b S c F}) : Forest a b S
      (combine a b P) := by
  classical
  let _ := Fintype.ofFinite (graph a b S).ConnectedComponent
  have sub : combine a b P ⊆ S := by
    intro e m; obtain ⟨c, m⟩ := (combine_mem a b).mp m; exact ((P c).prop.1 e m).1
  refine ⟨sub, same_num a b sub ?_, ?_⟩
  · intro e m; let c := cc a b S (a e)
    exact ((P c).prop.2.1 e m rfl).mono (monoG a b (fun f fm => (combine_mem a b).mpr ⟨c, fm⟩))
  · obtain ⟨F, h⟩ := exists_forest a b S
    have splitCard (X : Finset E) : X.card = ∑ c : (graph a b S).ConnectedComponent,
      (part a b S X c).card := by
      exact card_eq_sum_card_fiberwise (f := cc a b S ∘ a) (t := univ) (fun _ _ => mem_univ _)
    have eq : (combine a b P).card = F.card := by
      rw [splitCard (combine a b P), splitCard F]; apply sum_congr rfl; intro c _; rw [part_combine]
      have u := (P c).prop.2.2; have v := (part_tree a b h c).2.2; omega
    rw [eq]; exact h.2.2

/-- **Factor a labeled spanning forest by connected component.** Restriction and
union identify the spanning forests with independent choices of one spanning tree per
component. Edge labels, including parallel alternatives, are preserved in both directions.

Source: Eppstein, [§2.2, Lemma 4](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5), componentwise tree choices. -/
public noncomputable def componentEquiv [Finite V] (S : Finset E) : {F // Forest a b S F} ≃
    ((c : (graph a b S).ConnectedComponent) → {F // ComponentTree a b S c F}) where
  toFun F c := ⟨_, part_tree a b F.prop c⟩
  invFun P := ⟨combine a b P, combine_forest a b P⟩
  left_inv F := by
    apply Subtype.ext; ext e; rw [combine_mem]; change (∃ c, e ∈ part a b S F.val c) ↔ _
    exact ⟨fun ⟨c, m⟩ => ((part_mem a b).mp m).1, fun m => ⟨_, (part_mem a b).mpr ⟨m, rfl⟩⟩⟩
  right_inv P := funext (fun c => Subtype.ext (part_combine a b P c))

omit [DecidableEq E] in
/-- **The Kruskal product over weights and components.** Contract all strictly
lighter edges at each weight and multiply the unweighted labeled spanning-tree counts
of every component of that weight's quotient multigraph. This counts distinct edge
sets, not processing orders; no factorial for permuting equal-weight edges appears.

Source: Eppstein, [§2.2, Corollary 1 and §3.1, Theorem 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7); the displayed weight-by-component product is the Kruskal-layer form proved here. -/
public theorem count_by_components [Finite V] (S : Finset E) (k : ℕ) (cap : ∀ e ∈ S, w e < k) :
    Nat.card {T // Minimum a b w S T} = ∏ i : Fin k,
      let q := (graph a b (lighter w S i)).connectedComponentMk
      let H := graph (q ∘ a) (q ∘ b) (level w S i)
      letI := Fintype.ofFinite H.ConnectedComponent
      ∏ c : H.ConnectedComponent, Nat.card {B // ComponentTree (q ∘ a) (q ∘ b)
        (level w S i) c B} := by
  classical
  rw [count_minimum a b w S k cap]; apply prod_congr rfl; intro i _
  let q := cc a b (lighter w S i); let U := level w S i
  let _ := Fintype.ofFinite (graph (q ∘ a) (q ∘ b) U).ConnectedComponent
  exact (Nat.card_congr (componentEquiv (q ∘ a) (q ∘ b) U)).trans Nat.card_pi


/-- **Component representatives by successive merges.** Start from the identity
partition of the vertices. For each labeled edge merge the classes of its endpoints,
leaving the partition unchanged if the edge was a loop in the current quotient.

Source: Eppstein, [§1, p. 1](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=2), Kruskal's algorithm; the finite merge implementation is derived here. -/
@[expose] public def representative [DecidableEq V] : List E → V → V
  | [] => id
  | e :: l => let f := representative l
              let old := f (b e); let new := f (a e)
              fun x => if f x = old then new else f x
private lemma rep_props [DecidableEq V] (l : List E) :
    (∀ x, (graph a b l.toFinset).Reachable x (representative a b l x)) ∧
    ∀ e ∈ l, representative a b l (a e) = representative a b l (b e) := by
  induction l with
  | nil => exact ⟨fun _ => .refl _, fun e m => (List.not_mem_nil m).elim⟩
  | cons e l ih =>
    let f := representative a b l; let H := graph a b (e :: l).toFinset
    have inc : graph a b l.toFinset ≤ H := monoG a b
      (by rw [List.toFinset_cons]; exact subset_insert ..)
    have reach (x : V) : H.Reachable x (f x) := (ih.1 x).mono inc
    have edge : H.Reachable (a e) (b e) := edgeReach a b _ (by simp)
    constructor
    · intro x; by_cases h : f x = f (b e)
      · have toB : H.Reachable x (f (b e)) := h ▸ reach x
        simpa [H, representative, f, h] using (toB.trans (reach
          (b e)).symm |>.trans edge.symm |>.trans (reach (a e)))
      · simpa [H, representative, f, h] using reach x
    · intro d md; rcases List.mem_cons.mp md with rfl | m
      · change (if f (a d) = f (b d) then f (a d) else f (a d)) = _; simp [representative, f]
      · simp only [representative, ih.2 d m]

/-- **Representative equality is graph reachability.** The edge order affects the
name of a class but not which pairs of vertices it identifies.

Source: Eppstein, [§1, p. 1](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=2); correctness of the partition implementation is derived here. -/
public theorem representative_eq [DecidableEq V] (l : List E) (x y : V) :
    representative a b l x = representative a b l y ↔ (graph a b l.toFinset).Reachable x y := by
  have h := rep_props a b l
  exact ⟨fun eq => (h.1 x).trans (eq ▸ (h.1 y).symm), constant a b _ (fun e m => h.2 e
    (List.mem_toFinset.mp m))⟩

end Abstract
section Compute
variable {V E : Type*} (a b : E → V) (w : E → ℕ) [Fintype V] [DecidableEq V] [DecidableEq E]
private lemma list_components (l : List E) : (univ.image
    (representative a b l)).card = componentNumber a b l.toFinset := by
  let f := representative a b l
  let lift : (graph a b l.toFinset).ConnectedComponent → ↥(univ.image f) :=
    Quot.lift (fun x => ⟨f x, mem_image_of_mem _ (mem_univ x)⟩) (fun x y r => Subtype.ext
      ((representative_eq a b l x y).mpr r))
  have inj : Injective lift := by
    intro u v
    refine Quot.induction_on₂ u v ?_
    intro x y h
    exact ConnectedComponent.sound ((representative_eq a b l x y).mp (congrArg Subtype.val h))
  have sur : Surjective lift := by
    rintro ⟨y, m⟩; obtain ⟨x, _, rfl⟩ := mem_image.mp m; exact ⟨cc a b l.toFinset x, rfl⟩
  have h := Nat.card_eq_of_bijective _ ⟨inj, sur⟩
  change (univ.image f).card = Nat.card (graph a b l.toFinset).ConnectedComponent
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h.symm

/-- **Compute the component count.** This counts distinct representatives of all
vertices, including isolated vertices. The traversal order changes representative names but not
their number. No ordering of the label type is needed.

Source: Eppstein, [§1, p. 1](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=2); representative counting is derived here. -/
@[expose] public def components (S : Finset E) : ℕ := Quotient.liftOn S.val
  (fun l => (univ.image (representative a b l)).card) (fun l r (p : l.Perm r) => by
    rw [list_components, list_components]; congr 1; ext e; simpa using p.mem_iff (a := e))
private lemma components_eq (S : Finset E) : components a b S = componentNumber a b S := by
  obtain ⟨m, nd⟩ := S; induction m using Quotient.inductionOn with | _ l =>
    change (univ.image (representative a b l)).card = _; rw [list_components]; congr 1
    ext e; simp

/-- **Compute a Kruskal layer's admissible label sets.** Enumerate the subsets of this
weight class. Two integer tests check that the same lower components get joined and no chosen
label is redundant. With just one weight the class is the whole input, so this search does
examine every subset of the input.

Source: Eppstein, [§2.2, Corollary 1](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5); the quotient-free numerical check is derived here. -/
@[expose] public def choices (S : Finset E) (k : ℕ) :=
  let L := lighter w S k
  let U := level w S k; let before := components a b L; let after := components a b (L ∪ U)
  U.powerset.filter fun B => components a b (L ∪ B) = after ∧ B.card + after = before

/-- **Correctness of the local enumeration.** The component-count tests on the
original vertex type agree with spanning forests on the actual contracted vertices.

Source: Eppstein, [§2.2](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5); verification of the layer check is derived here. -/
public theorem mem_choices (S B : Finset E) (k : ℕ) : B ∈ choices a b w S k ↔ Layer a b w S k B :=
    by
  unfold choices Layer Forest; simp only [mem_filter, mem_powerset, components_eq, union_cc]

/-- **Count only over weights that occur.** Multiply the layer counts without
iterating up to the maximum weight. Gaps in weights cost nothing; an edgeless forest
has count one, the empty product. Work inside a layer is exhaustive, not polynomial.

Source: Eppstein, [§3.1, Theorem 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7), counting all minimizers; the executable product uses the Kruskal layers rather than a determinant. -/
@[expose] public def count (S : Finset E) := ∏ k ∈ S.image w, (choices a b w S k).card
private lemma choice_card (S : Finset E) (k : ℕ) : (choices a b w S k).card = Nat.card
    {B // Layer a b w S k B} := by
  let e := Equiv.subtypeEquivRight (fun B => mem_choices a b w S B k)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_congr e

/-- **Correctness of the executable count.** The weight-layer product counts every
minimum labeled spanning forest exactly once. The label type itself need not be finite;
only the supplied ground set of edges is used.

Source: Eppstein, [§3.1, Theorem 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7); correctness of this particular product follows from the layer bijection. -/
public theorem count_eq (S : Finset E) : count a b w S = Nat.card {T // Minimum a b w S T} := by
  let k := S.sup w + 1; have cap (e) (m : e ∈ S) : w e < k := Nat.lt_succ_of_le (le_sup m)
  rw [count_minimum a b w S k cap, Fin.prod_univ_eq_prod_range (fun i => Nat.card
    {B // Layer a b w S i B})]
  unfold count
  simp_rw [← choice_card a b w S]
  apply prod_subset
  · intro i m; obtain ⟨e, em, eq⟩ := mem_image.mp m; exact eq ▸ mem_range.mpr (cap e em)
  intro i _ out
  have u : level w S i = ∅ := filter_eq_empty_iff.mpr (fun e m eq => out (mem_image.mpr ⟨e, m, eq⟩))
  have eq : choices a b w S i={∅} := by ext B; by_cases eq : B = ∅ <;> simp [choices, u, eq]
  simp [eq]
end Compute


section Cofactor
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
open MathlibExt.GraphTheory.KirchhoffEffectiveResistanceWanted
variable {V E : Type*} (a b : E → V)
private abbrev ends (e : E) := s(a e, b e)
private abbrev Label (S : Finset E) (z : Sym2 V) := {e : E // e ∈ S ∧ ends a b e = z}
private abbrev Shape (S : Finset E) := {T : (graph a b S).Subgraph // IsSpanningTree T}
private abbrev Pick (S : Finset E) (T : Shape a b S) := (z : T.val.edgeSet) → Label a b S z.val
private noncomputable def pack [Finite V] {S : Finset E} {T : Shape a b S} (p : Pick a b S T) :
    Finset E := by
  classical
  let _ := Fintype.ofFinite T.val.edgeSet
  exact univ.image fun z => (p z).val
private lemma pack_mem [Finite V] {S : Finset E} {T : Shape a b S} (p : Pick a b S T) {e} :
    e ∈ pack a b p ↔ ∃ z, (p z).val = e := by classical simp [pack]
private lemma pack_image [Finite V] {S : Finset E} {T : Shape a b S} (p : Pick a b S T) :
    ends a b '' (pack a b p : Set E) = T.val.edgeSet := by
  ext z; constructor
  · rintro ⟨e, m, rfl⟩; obtain ⟨z, rfl⟩ := (pack_mem a b p).mp m; rw [(p z).prop.2]; exact z.prop
  · intro m
    let k : T.val.edgeSet := ⟨z, m⟩; exact ⟨(p k).val, (pack_mem a b p).mpr ⟨k, rfl⟩, (p k).prop.2⟩
private lemma pack_forest [Finite V] {S : Finset E} (con : (graph a b S).Connected) {T :
    Shape a b S} (p : Pick a b S T) : Forest a b S (pack a b p) := by
  classical
  have hg : graph a b (pack a b p) = T.val.spanningCoe := by
    change fromEdgeSet (ends a b '' (pack a b p : Set E)) = _
    rw [pack_image, ← Subgraph.edgeSet_spanningCoe, fromEdgeSet_edgeSet]
  refine (forest_iff_tree a b S _ con).mpr ⟨?_, hg ▸ ?_, ?_, ?_⟩
  · intro e m; obtain ⟨z, rfl⟩ := (pack_mem a b p).mp m; exact (p z).prop.1
  · exact (T.val.spanningCoeEquivCoeOfSpanning T.prop.1).isTree_iff.mpr T.prop.2
  · intro e em d dm eq
    obtain ⟨z, rfl⟩ := (pack_mem a b p).mp em; obtain ⟨t, rfl⟩ := (pack_mem a b p).mp dm
    have same : z = t := Subtype.ext ((p z).prop.2.symm.trans (eq.trans (p t).prop.2))
    exact same ▸ rfl
  · intro e em eq; obtain ⟨z, rfl⟩ := (pack_mem a b p).mp em
    exact (graph a b S).not_isDiag_of_mem_edgeSet (T.val.edgeSet_subset z.prop)
      ((p z).prop.2 ▸ Sym2.mk_isDiag_iff.mpr eq)
private lemma shape_eq {S : Finset E} {T U : Shape a b S} (eq : T.val.edgeSet = U.val.edgeSet) :
    T = U := by
  apply Subtype.ext; apply Subgraph.ext
  · exact (Subgraph.isSpanning_iff.mp T.prop.1).trans (Subgraph.isSpanning_iff.mp U.prop.1).symm
  · funext x y; exact propext (show s(x, y) ∈ T.val.edgeSet ↔ s(x, y) ∈ U.val.edgeSet by rw [eq])
-- Over a fixed simple tree shape, a labeled lift is a section of its endpoint map.
private noncomputable def labeledEquiv [Finite V] (S : Finset E) (con : (graph a b S).Connected) :
    (Σ T : Shape a b S, Pick a b S T) ≃ {F // Forest a b S F} := by
  classical
  let g (x : Σ T : Shape a b S, Pick a b S T) : {F // Forest a b S F} :=
    ⟨pack a b x.2, pack_forest a b con x.2⟩
  apply Equiv.ofBijective g; constructor
  · rintro ⟨T, p⟩ ⟨U, q⟩ eq; have h : pack a b p = pack a b q := congrArg Subtype.val eq
    have eqT := shape_eq a b ((pack_image a b p).symm.trans (h ▸ pack_image a b q)); subst U
    suffices pq : p = q by rw [pq]
    funext z; apply Subtype.ext
    have m := (pack_mem a b p).mpr ⟨z, rfl⟩; rw [h] at m
    obtain ⟨t, e⟩ := (pack_mem a b q).mp m
    have eqz : t = z := Subtype.ext ((q t).prop.2.symm.trans ((congrArg (ends a b) e).trans
      (p z).prop.2))
    subst t; exact e.symm
  · rintro ⟨F, h⟩; obtain ⟨sub, tr, inj, nl⟩ := (forest_iff_tree a b S F con).mp h
    let H := graph a b F; let U := SimpleGraph.toSubgraph H (monoG a b sub)
    have span := SimpleGraph.toSubgraph.isSpanning H (monoG a b sub)
    have eh : U.spanningCoe = H := by ext x y; exact Iff.rfl
    let T : Shape a b S := ⟨U, span, U.spanningCoeEquivCoeOfSpanning span |>.isTree_iff.mp
      (eh ▸ tr)⟩
    have sur (z : T.val.edgeSet) : ∃ e ∈ F, ends a b e = z.val := by
      have m : z.val ∈ H.edgeSet := by rw [← eh, Subgraph.edgeSet_spanningCoe]; exact z.prop
      change z.val ∈ (fromEdgeSet (ends a b '' (F : Set E))).edgeSet at m
      rw [edgeSet_fromEdgeSet] at m; exact m.1
    choose pick pm pe using sur
    let p : Pick a b S T := fun z => ⟨pick z, sub (pm z), pe z⟩
    refine ⟨⟨T, p⟩, Subtype.ext ?_⟩; ext e; change e ∈ pack a b p ↔ e ∈ F; rw [pack_mem]
    constructor
    · rintro ⟨z, rfl⟩; exact pm z
    · intro m; have zmem : ends a b e ∈ T.val.edgeSet := by
        change ends a b e ∈ U.edgeSet
        rw [← Subgraph.edgeSet_spanningCoe, eh]
        exact (show H.Adj (a e) (b e) from ⟨⟨e, m, rfl⟩, nl e m⟩)
      exact ⟨⟨_, zmem⟩, inj (pm _) m (pe _)⟩

/-- **A multiplicity-weighted Kirchhoff cofactor.** Give each simple edge conductance
equal to its number of available labels. On the two opposite darts use half of that
conductance apiece. Strike one row and column of the resulting Laplacian; loops have
no dart in the underlying simple graph.

Source: Eppstein, [§3.1, p. 6, Theorem 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7), Kirchhoff counting of unweighted choices. -/
public noncomputable def cofactor [Fintype V] [DecidableEq V] (S : Finset E) (r : V) : ℝ := by
  classical
  let G := graph a b S
  exact ((EndpointMapMultigraph.laplacian (fun d : G.Dart => d.fst) (fun d : G.Dart => d.snd)
    (fun d => ((S.filter fun e => ends a b e = d.edge).card : ℝ) / 2)).submatrix
    (Subtype.val : {x : V // x ≠ r} → V) Subtype.val).det

/-- **Kirchhoff counts labeled choices, not just simple tree shapes.** For a connected
multigraph the cofactor is the number of its labeled spanning trees. Over a fixed
simple tree shape, one chooses precisely one original edge label over each tree edge.

Source: Eppstein, [§3.1, p. 6, Theorem 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7); the transfer from edge labels to multiplicity conductances is proved here. -/
public theorem cofactor_eq [Fintype V] [DecidableEq V] (S : Finset E) (r : V) (con :
    (graph a b S).Connected) :
    cofactor a b S r = (Nat.card {F // Forest a b S F} : ℝ) := by
  classical
  let G := graph a b S; let c (z : Sym2 V) : ℝ := (S.filter fun e => ends a b e = z).card
  have det := weighted_matrix_tree G c r; change _ = cofactor a b S r at det
  let _ : Fintype (Shape a b S) := Fintype.ofFinite _
  have ce (z : Sym2 V) : Nat.card (Label a b S z) = (S.filter fun e => ends a b e = z).card := by
    let e := Equiv.subtypeEquivRight (fun e => (mem_filter : e ∈ S.filter (fun e => ends a b e =
      z) ↔ _).symm)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_congr e
  let _ (T : Shape a b S) (z : T.val.edgeSet) : Finite (Label a b S z.val) :=
    Finite.of_injective (fun d : Label a b S z.val => (⟨d.val, d.prop.1⟩ : S))
      (fun _ _ h => Subtype.ext (congrArg (fun z : S => z.val) h))
  let _ (T : Shape a b S) : Fintype T.val.edgeSet := Fintype.ofFinite _
  have sum := Nat.card_congr (labeledEquiv a b S con)
  rw [Nat.card_sigma] at sum
  rw [← sum, ← det, finsum_eq_sum_of_fintype, Nat.cast_sum]; apply sum_congr rfl; intro T _
  change (∏ᶠ e ∈ T.val.edgeSet, c e) = (Nat.card ((z : T.val.edgeSet) → Label a b S z.val) : ℝ)
  rw [Nat.card_pi, Nat.cast_prod, finprod_mem_eq_toFinset_prod]; simp_rw [ce]
  exact Finset.prod_subtype _ (by simp) c
end Cofactor


section LocalCofactor
variable {V E : Type*} (a b : E → V) [Finite V] (S : Finset E)
private noncomputable def retract (c : (graph a b S).ConnectedComponent) (r : c.supp) (x : V) :
    c.supp := by
  classical exact if h : x ∈ c.supp then ⟨x, h⟩ else r
omit [Finite V] in
private lemma retract_val {c : (graph a b S).ConnectedComponent} (r : c.supp) {x} (xm :
    x ∈ c.supp) : (retract a b S c r x).val = x := by
  classical simp [retract, xm]
omit [Finite V] in
private lemma ends_in {c : (graph a b S).ConnectedComponent} {e} (m : e ∈ part a b S S c) :
    a e ∈ c.supp ∧ b e ∈ c.supp := by
  classical
  have s := (part_mem a b).mp m
  exact ⟨s.2, (ConnectedComponent.sound (edgeReach a b S s.1)).symm.trans s.2⟩
omit [Finite V] in
private lemma local_reach {c : (graph a b S).ConnectedComponent} (r : c.supp) {F : Finset E}
    (sub : F ⊆ part a b S S c) (x y : c.supp) :
    (graph (retract a b S c r ∘ a) (retract a b S c r ∘ b) F).Reachable x y ↔
      (graph a b F).Reachable x.val y.val := by
  classical
  let d := retract a b S c r
  let L := graph (d ∘ a) (d ∘ b) F
  have fixed (x : c.supp) : d x.val = x := Subtype.ext (retract_val a b S r x.prop)
  constructor
  · intro p; apply ConnectedComponent.exact (G := graph a b F)
    apply constant (d ∘ a) (d ∘ b) (cc a b F ∘ Subtype.val) _ p
    intro e m; obtain ⟨u, v⟩ := ends_in a b S (sub m)
    change cc a b F (d (a e)).val = cc a b F (d (b e)).val
    rw [retract_val a b S r u, retract_val a b S r v]
    exact ConnectedComponent.sound (edgeReach a b F m)
  · intro p; apply ConnectedComponent.exact (G := L)
    rw [← fixed x, ← fixed y]
    exact constant a b (L.connectedComponentMk ∘ d) (fun e m => ConnectedComponent.sound
      (edgeReach (d ∘ a) (d ∘ b) F m)) p
omit [Finite V] in
private lemma local_connected {c : (graph a b S).ConnectedComponent} (r : c.supp) :
    (graph (retract a b S c r ∘ a) (retract a b S c r ∘ b) (part a b S S c)).Connected := by
  classical
  let _ : Nonempty c.supp := ⟨r⟩
  exact ⟨fun x y => (local_reach a b S r Subset.rfl x y).mpr (restrict_reach a b (S :=
    S) Subset.rfl x.prop (ConnectedComponent.exact (x.prop.trans y.prop.symm)))⟩
private lemma local_iff (c : (graph a b S).ConnectedComponent) (r : c.supp) (F : Finset E) :
    ComponentTree a b S c F ↔ Forest (retract a b S c r ∘ a) (retract a b S c r ∘ b)
      (part a b S S c) F := by
  classical
  let d := retract a b S c r; let U := part a b S S c
  have one : componentNumber (d ∘ a) (d ∘ b) U = 1 :=
    card_connectedComponent_eq_one_iff.mpr (local_connected a b S r)
  constructor
  · rintro ⟨sub, span, sz⟩; have h : F ⊆ U := fun e m => (part_mem a b).mpr (sub e m)
    have size : F.card + componentNumber (d ∘ a) (d ∘ b) U = Nat.card c.supp := one ▸ sz
    refine ⟨h, same_num _ _ h ?_, size⟩
    intro e m; obtain ⟨u, v⟩ := ends_in a b S m
    apply (local_reach a b S r h (d (a e)) (d (b e))).mpr
    rw [retract_val a b S r u, retract_val a b S r v]
    obtain ⟨em, ec⟩ := (part_mem a b).mp m; exact span e em ec
  · rintro ⟨sub, eq, sz⟩; refine ⟨fun e m => (part_mem a b).mp (sub m), ?_, one ▸ sz⟩
    intro e m eq'; have em := (part_mem a b).mpr ⟨m, eq'⟩; obtain ⟨u, v⟩ := ends_in a b S em
    have re := span_of_num _ _ sub eq e em
    have orig := (local_reach a b S r sub (d (a e)) (d (b e))).mp re
    rwa [retract_val a b S r u, retract_val a b S r v] at orig

/-- **One component's Kirchhoff factor.** Restrict the equal-weight labels to this
component and take its multiplicity-weighted reduced Laplacian determinant. Any vertex
of the component may serve as the deleted row and column, even for a singleton.

Source: Eppstein, [§3.1, p. 6, Theorem 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7). -/
public noncomputable def componentFactor (c : (graph a b S).ConnectedComponent) (r : c.supp) :
    ℝ := by
  classical
  let _ := Fintype.ofFinite c.supp
  classical
  let d := retract a b S c r; exact cofactor (d ∘ a) (d ∘ b) (part a b S S c) r

/-- **The determinant counts the labeled trees in the component.** The value does
not depend on the grounding vertex. In particular deleting a singleton's sole row
and column yields the empty determinant, one.

Source: Eppstein, [§3.1, p. 6, Theorem 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7). -/
public theorem componentFactor_eq (c : (graph a b S).ConnectedComponent) (r : c.supp) :
    componentFactor a b S c r = (Nat.card {F // ComponentTree a b S c F} : ℝ) := by
  classical
  let _ := Fintype.ofFinite c.supp
  unfold componentFactor; rw [cofactor_eq _ _ _ _ (local_connected a b S r)]
  exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr (Equiv.subtypeEquivRight fun F =>
    (local_iff a b S c r F).symm))

/-- **Determinant product for minimum spanning trees.** At each weight contract
the strictly lighter graph. For every component of that weight's quotient, take a
Laplacian cofactor with the original label multiplicities. Their product counts all
minimum spanning forests, hence all minimum spanning trees on connected input.

Source: Eppstein, [§3.1, p. 6, Theorem 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7), Kirchhoff counting; the weight-layer cofactor product is derived here. -/
public theorem count_cofactors (w : E → ℕ) (k : ℕ) (cap : ∀ e ∈ S, w e < k) :
    (Nat.card {T // Minimum a b w S T} : ℝ) = ∏ i : Fin k,
      let q := (graph a b (lighter w S i)).connectedComponentMk
      let H := graph (q ∘ a) (q ∘ b) (level w S i)
      letI := Fintype.ofFinite H.ConnectedComponent
      ∏ c : H.ConnectedComponent, componentFactor (q ∘ a) (q ∘ b) (level w S i) c
        (⟨c.nonempty_supp.choose, c.nonempty_supp.choose_spec⟩) := by
  classical
  rw [count_by_components a b w S k cap, Nat.cast_prod]; apply prod_congr rfl; intro i _
  dsimp only
  rw [Nat.cast_prod]; apply prod_congr rfl; intro c _; exact (componentFactor_eq ..).symm
end LocalCofactor


section Trees
variable {V E : Type*} (a b : E → V) (w : E → ℕ)
/-- **An actual labeled spanning tree.** On the full vertex type, the chosen labels
must form a Mathlib tree with no loop or repeated unordered endpoint pair. Distinct
choices of parallel input labels give distinct trees even if the simple shape agrees.

Source: Eppstein, [§2, pp. 3–4](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=4), correspondence by edge identities. -/
@[expose] public def Tree (S F : Finset E) := F ⊆ S ∧ (graph a b F).IsTree ∧
  Set.InjOn (fun e => s(a e, b e)) (F : Set E) ∧ ∀ e ∈ F, a e ≠ b e

/-- **A minimum spanning tree of the input multigraph.** Compare the total weight
with every actual labeled spanning tree, not with one favored ordering of the edges.
A disconnected input has no such tree, even though it has a minimum spanning forest.

Source: Eppstein, [§1, p. 1](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=2). -/
@[expose] public def MinimumTree (S F : Finset E) :=
    Tree a b S F ∧ ∀ T, Tree a b S T → cost w F ≤ cost w T
private lemma minimum_tree_iff [Finite V] (S F : Finset E) (con : (graph a b S).Connected) :
    MinimumTree a b w S F ↔ Minimum a b w S F := by
  classical
  unfold MinimumTree Minimum; simp_rw [forest_iff_tree a b S _ con]; rfl

/-- **Exact spanning-tree count, with disconnected inputs returning zero.** Compute
one component count first, then the weight-layer product. A one-vertex graph counts
its empty tree once, regardless of the number or weights of its loops.

Source: Eppstein, [§3.1, p. 6](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7); the separate disconnected-input convention is derived here. -/
@[expose] public def treeCount [Fintype V] [DecidableEq V] [DecidableEq E] (S : Finset E) :=
  if components a b S = 1 then count a b w S else 0

/-- **Correctness without a connectivity promise.** The computed result counts
the labeled minimum trees themselves, including all ties; it does not count minimum
forests on disconnected input or the number of Kruskal tie permutations.

Source: Eppstein, [§3.1, p. 6, Theorem 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=7); the exhaustive local algorithm and its correctness are derived here. -/
public theorem treeCount_eq [Fintype V] [DecidableEq V] [DecidableEq E] (S : Finset E) :
    treeCount a b w S = Nat.card {T // MinimumTree a b w S T} := by
  unfold treeCount; rw [components_eq]; split_ifs with one
  · rw [count_eq]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun F => (minimum_tree_iff a b w S F
      (card_connectedComponent_eq_one_iff.mp one)).symm
  · have void : IsEmpty {T // MinimumTree a b w S T} :=
      ⟨fun T => one (card_connectedComponent_eq_one_iff.mpr (T.prop.1.2.1.connected.mono
        (monoG a b T.prop.1.1)))⟩
    simp
end Trees


section Reweight
variable {V E : Type*} (a b : E → V) (w : E → ℕ)
private lemma limit_sum (f : ℕ → ℝ) (T : Finset E) (k : ℕ) (cap : ∀ e ∈ T, w e < k) :
    (∑ e ∈ T, f (w e)) + ∑ j ∈ range k, (f (j + 1) - f j) * (lighter w T (j + 1)).card =
      f k * T.card := by
  classical
  have cut (j) : ((lighter w T (j + 1)).card : ℝ)=∑ e ∈ T, if w e ≤ j then 1 else 0 := by
    simp [lighter]
  simp_rw [cut, mul_sum]; rw [sum_comm, ← sum_add_distrib]
  calc
    _ = ∑ _e ∈ T, f k := by
      apply sum_congr rfl; intro e m
      have eval (n : ℕ) : f (w e) + ∑ j ∈ range n, (f (j + 1) - f j) * (if w e ≤
        j then 1 else 0) = f (max n (w e)) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ, ← add_assoc, ih]; by_cases le : w e ≤ n
          · simp [le, max_eq_left (show w e ≤ n + 1 by omega)]
          · simp [le, max_eq_right (show n + 1 ≤ w e by omega), max_eq_right (show n ≤
              w e by omega)]
      simpa [max_eq_left (cap e m).le] using eval k
    _ = _ := by simp [mul_comm]

/-- **Strictly increasing costs do not change the minimizing forests.** Assign real
cost `f i` to each edge of integer level `i`, where `f` is strictly increasing. The
minimizers of the real sum are exactly those of the level sum, even if some costs are
negative or the gaps between successive costs are unequal.

Source: Eppstein, [§1 and §2.2, Lemma 3](https://ics.uci.edu/~eppstein/pubs/Epp-TR-95-50.pdf#page=5), comparison-based structure and weight classes. -/
public theorem minimum_reweight [Finite V] (S T : Finset E) (f : ℕ → ℝ) (strict : StrictMono f) :
    Minimum a b w S T ↔ Forest a b S T ∧ ∀ U, Forest a b S U → ∑ e ∈ T, f (w e) ≤
      ∑ e ∈ U, f (w e) := by
  classical
  let k := S.sup w + 1; have cap (e) (m : e ∈ S) : w e < k := Nat.lt_succ_of_le (le_sup m)
  obtain ⟨A, sat⟩ := exists_sat a b w S k
  have ma := (sat_iff_min a b w S k A).mp sat
  rw [show lighter w S k = S from filter_true_of_mem cap] at ma
  have cmp {A F : Finset E} (m : Minimum a b w S A) (g : Forest a b S F) :
      (∑ e ∈ A, f (w e)) ≤ ∑ e ∈ F, f (w e) ∧ ((∑ e ∈ A, f (w e)) = ∑ e ∈ F, f (w e) →
        Minimum a b w S F) := by
    have satA := ((minimum_iff_prefix a b w S A k cap).mp m).2
    have ac := limit_sum w f A k (fun e h => cap e (m.1.1 h))
    have fc := limit_sum w f F k (fun e h => cap e (g.1 h))
    have card : F.card = A.card := by have := m.1.2.2; have := g.2.2; omega
    rw [card] at fc
    have prefBound (j) (le : j ≤ k) : (lighter w F j).card ≤ (lighter w A j).card ∧
        ((lighter w F j).card = (lighter w A j).card →
          Forest a b (lighter w S j) (lighter w F j)) := by
      have sub : lighter w F j ⊆ lighter w S j := filter_subset_filter _ g.1
      have bal := subforest a b (filter_subset (w · < j) F) (g.2.1 ▸ g.2.2)
      change (lighter w F j).card + componentNumber a b (lighter w F j) = Nat.card V at bal
      have bound := mono_num a b sub; have ref := (satA j le).2.2
      exact ⟨by omega, fun eq => ⟨sub, by omega, by omega⟩⟩
    have step (j) (jm : j ∈ range k) : (f (j + 1) - f j) * ((lighter w F (j + 1)).card : ℝ) ≤
      (f (j + 1) - f j) * ((lighter w A (j + 1)).card : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (strict.monotone (Nat.le_succ j)))
      exact_mod_cast (prefBound _ (mem_range.mp jm)).1
    have hi := sum_le_sum step; refine ⟨by linarith, ?_⟩
    intro eq; apply (minimum_iff_prefix a b w S F k cap).mpr; refine ⟨g.1, fun j jm => ?_⟩
    cases j with
    | zero => simp [lighter, Forest, num_empty]
    | succ j =>
      apply (prefBound _ jm).2; by_contra ne
      have lt : ((lighter w F (j + 1)).card : ℝ) < (lighter w A (j + 1)).card := by
        exact_mod_cast lt_of_le_of_ne (prefBound _ jm).1 ne
      have less := sum_lt_sum step ⟨j, mem_range.mpr jm, mul_lt_mul_of_pos_left lt (sub_pos.mpr
        (strict (Nat.lt_succ_self j)))⟩
      linarith
  constructor
  · intro m; exact ⟨m.1, fun U u => (cmp m u).1⟩
  · rintro ⟨g, opt⟩; have h := cmp ma g; exact h.2 (le_antisymm h.1 (opt A ma.1))
end Reweight

end SimpleGraph.KruskalLayers
