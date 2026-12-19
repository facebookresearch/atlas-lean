/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import MathlibExt.Combinatorics.Matroid.MatroidIntersection
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Fintype.Powerset

/-!
# Rainbow forests and Suzuki's spanning tree criterion

All subgraphs selected by edge labels below keep the entire vertex set. The graphic matroid
counts independent edges by subtracting the number of components from the vertex count;
the color matroid counts distinct colors. In the intersection bound it suffices to delete
whole color classes. This produces matching forest and color-deletion certificates.
-/
namespace SimpleGraph.RainbowForest
open Set Function
variable {V C : Type*} {G : SimpleGraph V}

/-- **Spanning subgraph selected by edge labels.** Keep all ambient vertices, even those
incident to no selected edge. The labels themselves are actual edges of the input graph.

Source: K. Suzuki, [*A generalization of heterochromatic graphs*, p. 2](https://arxiv.org/pdf/1102.4802v1#page=2), spanning edge deletion. -/
@[expose] public def spanning (X : Set G.edgeSet) : SimpleGraph V := fromEdgeSet (Subtype.val '' X)

/-- **Number of spanning components.** When the component type is finite, count the
connected components of the selected edges on all original vertices, including isolates.
For infinitely many components this natural-cardinality definition returns zero.

Source: Suzuki, [§1, p. 2](https://arxiv.org/pdf/1102.4802v1#page=2), component count. -/
@[expose] public noncomputable def components (X : Set G.edgeSet) := Nat.card
    (spanning X).ConnectedComponent

/-- **Rainbow forest.** Its selected edges are acyclic and no two distinct selected edges
have the same color. There is no proper-coloring assumption on the ambient graph.

Source: Suzuki, [§1, pp. 1–3](https://arxiv.org/pdf/1102.4802v1#page=1), heterochromatic spanning forests. -/
@[expose] public def Rainbow (color : G.edgeSet → C) (X : Set G.edgeSet) :=
    (spanning X).IsAcyclic ∧ X.InjOn color

private lemma spans_edges (X : Set G.edgeSet) : (spanning X).edgeSet = Subtype.val '' X := by
  rw [spanning, edgeSet_fromEdgeSet]; ext e; constructor
  · exact And.left
  · intro h; refine ⟨h, ?_⟩; obtain ⟨a, _, rfl⟩ := h; exact G.not_isDiag_of_mem_edgeSet a.property

private lemma span_mono {X Y : Set G.edgeSet} (sub : X ⊆ Y) : spanning X ≤ spanning Y :=
    fromEdgeSet_mono (image_mono sub)

private lemma forest_count [Finite V] {X : Set G.edgeSet} (acy : (spanning X).IsAcyclic) :
    X.ncard + components X = Nat.card V := by
  have h := acy.ncard_edgeSet_add_card_connectedComponent
  rw [spans_edges, Set.ncard_image_of_injective _ Subtype.val_injective] at h; exact h

private lemma walk_same {K : SimpleGraph V} {f : V → C} (h : ∀ {u v}, K.Adj u v → f u = f v)
    {a b : V} (p : K.Walk a b) : f a = f b := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

private lemma component_le [Finite V] {A B : SimpleGraph V} (h : ∀
    {u v}, A.Adj u v → B.Reachable u v) : Nat.card B.ConnectedComponent ≤
      Nat.card A.ConnectedComponent := by
  let f : A.ConnectedComponent → B.ConnectedComponent :=
    ConnectedComponent.lift B.connectedComponentMk (fun _ _ p _ => walk_same
      (fun e => ConnectedComponent.sound (h e)) p)
  apply Nat.card_le_card_of_surjective f; intro c; induction c using ConnectedComponent.ind with
  | h v => exact ⟨A.connectedComponentMk v, rfl⟩

private lemma comp_anti [Finite V] {X Y : Set G.edgeSet} (h : X ⊆ Y) :
    components Y ≤ components X := component_le (fun e => (span_mono h e).reachable)

private lemma adj_span {X : Set G.edgeSet} {u v : V} : (spanning X).Adj u v ↔ ∃ h : G.Adj u v,
    (⟨s(u, v), h⟩ : G.edgeSet) ∈ X := by
  rw [← mem_edgeSet, spans_edges]; constructor
  · rintro ⟨⟨e, he⟩, hx, eq⟩; change e = s(u, v) at eq; subst e; exact ⟨he, hx⟩
  · rintro ⟨h, m⟩; exact ⟨⟨_, h⟩, m, rfl⟩

private lemma add_link {X : Set G.edgeSet} {u v : V} (h : G.Adj u v) (notReach :
    ¬(spanning X).Reachable u v) (acy : (spanning X).IsAcyclic) : (spanning (insert (⟨s(u, v),
      h⟩ : G.edgeSet) X)).IsAcyclic := by
  have eq : spanning (insert (⟨s(u, v), h⟩ : G.edgeSet) X) = spanning X ⊔ edge u v := by
    unfold spanning edge; rw [← fromEdgeSet_union, image_insert_eq]; congr 1; ext z; simp
  rw [eq]; exact acy.sup_edge_of_not_reachable notReach

private lemma augment [Finite V] {X Y : Set G.edgeSet} (hx : (spanning X).IsAcyclic) (hy :
    (spanning Y).IsAcyclic) (lt : X.ncard < Y.ncard) : ∃ e ∈ Y, e ∉ X ∧
      (spanning (insert e X)).IsAcyclic := by
  -- If no edge joins different components, each second-forest component stays inside
  -- a first-forest component. The two forest counts contradict strict size increase.
  by_contra! none
  have le : components X ≤ components Y := by
    apply component_le
    intro u v edge
    obtain ⟨h, m⟩ := adj_span.mp edge
    by_contra r
    have outside : (⟨s(u, v), h⟩ : G.edgeSet) ∉ X := fun mem => r (adj_span.mpr ⟨h, mem⟩).reachable
    exact none _ m outside (add_link h r hx)
  have a := forest_count hx; have b := forest_count hy; omega

private noncomputable def graphic [Finite V] (G : SimpleGraph V) : Matroid G.edgeSet :=
  (IndepMatroid.ofFinite (Set.toFinite (Set.univ : Set G.edgeSet))
    (fun X => (spanning X).IsAcyclic) (by simp [spanning])
    (fun {_ _} h sub => h.anti (span_mono sub)) (fun {_ _} hx hy lt => augment hx hy lt)
    (fun {_} _ => subset_univ _)).matroid

private lemma gind [Finite V] (X : Set G.edgeSet) : (graphic G).Indep X ↔
    (spanning X).IsAcyclic := Iff.rfl

private lemma grank [Finite V] (X : Set G.edgeSet) : (graphic G).eRk X =
    (↑(Nat.card V - components X) : ℕ∞) := by
  classical
  obtain ⟨B, hB⟩ := (graphic G).exists_isBasis X (by change X ⊆ Set.univ; simp)
  have acy := (gind B).mp hB.indep
  have le : components B ≤ components X := by
    apply component_le
    intro u v ed
    obtain ⟨h, m⟩ := adj_span.mp ed
    by_contra no
    have yes := hB.mem_of_insert_indep m ((gind _).mpr (add_link h no acy))
    exact no (adj_span.mpr ⟨h, yes⟩).reachable
  have rev := comp_anti hB.subset
  have count := forest_count acy; rw [hB.eRk_eq_encard, ← B.toFinite.cast_ncard_eq]; congr 1; omega

private lemma comp_cap [Finite V] (X : Set G.edgeSet) : components X ≤ Nat.card V :=
    Nat.card_le_card_of_surjective (spanning X).connectedComponentMk
      (fun c => ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c)

/-- **Retained edges after deleting colors.** Remove every edge whose color is in `S`,
not one chosen representative. Taking the spanning graph of this set does not delete vertices.

Source: Suzuki, [Theorem 1.3, p. 2](https://arxiv.org/pdf/1102.4802v1#page=2), deletion of color classes. -/
@[expose] public def retained (color : G.edgeSet → C) (S : Set C) : Set G.edgeSet :=
    {e | color e ∉ S}

private lemma intersection [Finite V] (c : G.edgeSet → C) (k : ℕ) : (∃ F :
    Finset G.edgeSet, Rainbow c (F : Set G.edgeSet) ∧ k ≤ F.card) ↔ ∀ X : Set G.edgeSet, k ≤
      (Nat.card V - components X) + (c '' Xᶜ).ncard := by
  classical
  let M := (Matroid.freeOn (Set.univ : Set C)).comap c
  have col (I : Set G.edgeSet) : M.Indep I ↔ I.InjOn c := by simp [M, Matroid.comap_indep_iff]
  have rank (I : Set G.edgeSet) : M.eRk I = (↑(c '' I).ncard : ℕ∞) := by
    dsimp only [M]
    rw [Matroid.eRk_comap, Matroid.eRk_freeOn (subset_univ _)]
    exact (I.toFinite.image c).cast_ncard_eq.symm
  have eq :=
    MathlibExt.Combinatorics.Matroid.MatroidIntersectionWanted.edmonds_matroid_intersection'
      (M₁ := graphic G) (M₂ := M) (k := k)
  simp only [gind, col, grank, rank, ← Nat.cast_add, ENat.natCast_le_natCast] at eq
  simpa only [Rainbow, and_assoc] using eq

/-- **Color deletion criterion for a rainbow forest.** A spanning forest with at most `b`
components and no repeated edge color exists exactly when deletion of any set of used colors
leaves at most `b` plus the size of that set components. The color type need not be finite.

Source: Suzuki, [Theorems 1.4–1.5, pp. 2–3](https://arxiv.org/pdf/1102.4802v1#page=3), Jin–Li forest form; here allowing disconnected graphs and boundary component counts. -/
public theorem forest_iff [Finite V] (c : G.edgeSet → C) (b : ℕ) : (∃ F :
    Finset G.edgeSet, Rainbow c (F : Set G.edgeSet) ∧ components (F : Set G.edgeSet) ≤ b) ↔
      ∀ S : Set C, S ⊆ range c → components (retained c S) ≤ b + S.ncard := by
  classical
  have convertF (F : Finset G.edgeSet) (h : Rainbow c (F : Set G.edgeSet)) : components
    (F : Set G.edgeSet) ≤ b ↔ Nat.card V - b ≤ F.card := by
    have cnt := forest_count h.1; rw [ncard_coe_finset] at cnt; omega
  simp_rw [show ∀ F : Finset G.edgeSet, (Rainbow c (F : Set G.edgeSet) ∧
    components (F : Set G.edgeSet) ≤ b) ↔ (Rainbow c (F : Set G.edgeSet) ∧ Nat.card V - b ≤
      F.card) from fun F => and_congr_right (convertF F)]
  rw [intersection]; constructor
  · intro h S sub; let X := retained c S; have bound := h X; have incl : c '' Xᶜ ⊆ S := by
      rintro _ ⟨e, he, rfl⟩; exact not_not.mp he
    have le := Set.ncard_le_ncard incl ((Set.finite_range c).subset sub)
    have cap := comp_cap X; change components X ≤ _; omega
  -- Complete an arbitrary matroid-intersection cut to a deletion of whole color classes.
  · intro h X
    let S := c '' Xᶜ; have inc : S ⊆ range c := image_subset_range ..; have bound := h S inc
    have sub : retained c S ⊆ X := by intro e he; by_contra no; exact he ⟨e, no, rfl⟩
    have le := comp_anti sub; have cap := comp_cap X; change _ ≤ _ + S.ncard; omega

/-- **Attained rainbow forest min–max.** There are an actual spanning rainbow forest `F`
and a set `S` of used colors whose deletion leaves exactly `components(F)+|S|` components.
Every other rainbow forest has at least as many components, and every color deletion gives
a lower bound no larger than this value. Thus minimum components equals maximum deficiency.

Source: Suzuki, [Theorem 1.5, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3); joint attainment and color certificate derived here. -/
public theorem optimal_pair [Finite V] (c : G.edgeSet → C) : ∃ (F : Finset G.edgeSet) (S :
    Finset C), Rainbow c (F : Set G.edgeSet) ∧ (S : Set C) ⊆ range c ∧ components (retained c S) =
      components (F : Set G.edgeSet) + S.card ∧ (∀ Y : Finset G.edgeSet, Rainbow c
        (Y : Set G.edgeSet) → components (F : Set G.edgeSet) ≤ components (Y : Set G.edgeSet)) ∧
          ∀ R : Set C, R ⊆ range c → components (retained c R) - R.ncard ≤
            components (F : Set G.edgeSet) := by
  classical
  let colors := (Set.finite_range c).toFinset
  let val (R : Finset C) := components (retained c R) - R.card
  obtain ⟨S, sm, maximum⟩ := Finset.exists_max_image colors.powerset val
    (Finset.powerset_nonempty _)
  have used : (S : Set C) ⊆ range c := by
    intro x hx; exact (Set.Finite.mem_toFinset _).mp (Finset.mem_powerset.mp sm hx)
  have bd (R : Set C) (r : R ⊆ range c) : components (retained c R) ≤ val S + R.ncard := by
    let R' := ((Set.finite_range c).subset r).toFinset
    have mem : R' ∈ colors.powerset := by
      apply Finset.mem_powerset.mpr; intro x hx
      exact (Set.Finite.mem_toFinset _).mpr (r ((Set.Finite.mem_toFinset _).mp hx))
    have eq : (R' : Set C) = R := Set.Finite.coe_toFinset _
    have num : R'.card = R.ncard := eq ▸ (Set.ncard_coe_finset R').symm
    have b := maximum R' mem
    dsimp only [val] at b
    rw [eq, num] at b; change _ ≤ components (retained c S) - S.card + R.ncard; omega
  obtain ⟨F, hF, hb⟩ := (forest_iff c (val S)).mpr bd
  have pert (Y : Finset G.edgeSet) (ok : Rainbow c (Y : Set G.edgeSet)) :=
    (forest_iff c (components (Y : Set G.edgeSet))).mp ⟨Y, ok, le_rfl⟩ S used
  have lower := pert F hF
  rw [ncard_coe_finset] at lower; have tight : components (F : Set G.edgeSet) = val S := by
    dsimp [val] at *; omega
  by_cases pos : 0 < val S
  · refine ⟨F, S, hF, used, ?_, ?_, ?_⟩
    · dsimp [val] at tight pos; omega
    · intro Y ok; have l := pert Y ok; rw [ncard_coe_finset] at l; dsimp [val] at tight; omega
    · intro R sub; have r := bd R sub; omega
  -- If the optimum is zero the vertex type is empty: use the empty tight deletion.
  · have none : IsEmpty V := by
      by_contra! non
      have _ : Nonempty V := non
      have := Nat.card_pos (α := (spanning (F : Set G.edgeSet)).ConnectedComponent)
      change 0 < components (F : Set G.edgeSet) at this; omega
    let _ := none; refine ⟨F, ∅, hF, by simp, ?_, ?_, ?_⟩
    · change Nat.card _ = Nat.card _ + Finset.card ∅; simp
    · intro Y _; omega
    · intro R sub; have h := bd R sub; omega

/-- **Suzuki's rainbow spanning tree criterion.** On a nonempty vertex set a rainbow
spanning tree exists if and only if deleting any set of used colors leaves at most one
more component than the number of colors removed. Disconnected inputs fail already at
the empty deletion.

Source: K. Suzuki, [Theorem 1.3, p. 2](https://arxiv.org/pdf/1102.4802v1#page=2), restating Suzuki's heterochromatic spanning tree theorem. -/
public theorem tree_iff_delete [Finite V] [Nonempty V] (c : G.edgeSet → C) : (∃ F :
    Finset G.edgeSet, (spanning (F : Set G.edgeSet)).IsTree ∧ (F : Set G.edgeSet).InjOn c) ↔
      ∀ S : Set C, S ⊆ range c → components (retained c S) ≤ 1 + S.ncard := by
  rw [← forest_iff]
  apply exists_congr
  intro F
  have pos := Nat.card_pos (α := (spanning (F : Set G.edgeSet)).ConnectedComponent)
  change 0 < components (F : Set G.edgeSet) at pos
  change (_ ∧ _) ↔ ((spanning (F : Set G.edgeSet)).IsAcyclic ∧ _) ∧ _
  rw [isTree_iff, ← card_connectedComponent_eq_one_iff]
  change (components (F : Set G.edgeSet) = 1 ∧ _) ∧ _ ↔ _
  have equiv : components (F : Set G.edgeSet) = 1 ↔ components (F : Set G.edgeSet) ≤ 1 := by
    omega
  tauto

/-- **Crossing colors of a vertex partition.** A color is counted once if some edge of that
color has endpoints in different blocks. The partition is an equivalence relation on all
vertices, so its quotient counts only nonempty blocks.

Source: Suzuki, [Theorem 1.6, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3), Akbari–Alipour's partition criterion. -/
@[expose] public def crossing (color : G.edgeSet → C) (P : Setoid V) : Set C := {col | ∃ a b :
    V, ∃ e : G.Adj a b, ¬P.r a b ∧ color ⟨s(a, b), e⟩ = col}

private lemma used_cross (c : G.edgeSet → C) (P : Setoid V) : crossing c P ⊆ range c := by
  rintro _ ⟨a, b, e, _, rfl⟩; exact ⟨⟨s(a, b), e⟩, rfl⟩

private lemma parts_le [Finite V] (c : G.edgeSet → C) (P : Setoid V) : Nat.card
    (Quotient P) ≤ components (retained c (crossing c P)) := by
  let H := spanning (retained c (crossing c P)); let q := @Quotient.mk V P
  have constant {a b} (edge : H.Adj a b) : q a = q b := by
    obtain ⟨e, keep⟩ := adj_span.mp edge
    apply Quotient.sound; by_contra no; exact keep ⟨a, b, e, no, rfl⟩
  let f : H.ConnectedComponent → Quotient P := ConnectedComponent.lift q
    (fun _ _ p _ => walk_same constant p)
  apply Nat.card_le_card_of_surjective f; intro z; induction z using Quotient.ind with
  | _ v => exact ⟨H.connectedComponentMk v, rfl⟩

private lemma cross_del (c : G.edgeSet → C) (S : Set C) : crossing c (spanning
    (retained c S)).reachableSetoid ⊆ S := by
  rintro _ ⟨a, b, e, no, rfl⟩; by_contra outside; exact no (adj_span.mpr ⟨e, outside⟩).reachable

private lemma dual_iff [Finite V] (c : G.edgeSet → C) (b : ℕ) : (∀ S :
    Set C, S ⊆ range c → components (retained c S) ≤ b + S.ncard) ↔
      ∀ P : Setoid V, Nat.card (Quotient P) ≤ b + (crossing c P).ncard := by
  constructor
  · intro h P; exact (parts_le c P).trans (h _ (used_cross c P))
  · intro h S used
    have bound := h (spanning (retained c S)).reachableSetoid
    change components (retained c S) ≤ _ at bound
    exact bound.trans (Nat.add_le_add_left (Set.ncard_le_ncard (cross_del c S)
      ((Set.finite_range c).subset used)) b)

/-- **Rainbow forests versus vertex partitions.** A rainbow forest can leave at most `b`
components exactly when every partition has at most `b` more blocks than distinct crossing
colors. This tests the original graph and does not take a forest or a coloring of its vertices
as input.

Source: Suzuki, [Theorems 1.5–1.6, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3); arbitrary component bound via whole-color deletion. -/
public theorem forest_iff_partition [Finite V] (c : G.edgeSet → C) (b : ℕ) : (∃ F :
    Finset G.edgeSet, Rainbow c (F : Set G.edgeSet) ∧ components (F : Set G.edgeSet) ≤ b) ↔
      ∀ P : Setoid V, Nat.card (Quotient P) ≤ b + (crossing c P).ncard :=
        (forest_iff c b).trans (dual_iff c b)

/-- **Akbari–Alipour rainbow spanning tree criterion.** A finite graph on a nonempty
vertex set has a rainbow spanning tree if and only if every partition into `k` nonempty
blocks has at least `k−1` distinct crossing colors. Counting crossing edges alone does
not suffice. The nonempty hypothesis is needed for a tree, not for the forest criterion.

Source: Suzuki, [Theorem 1.6, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3), attributed there to Akbari and Alipour. -/
public theorem tree_iff_partition [Finite V] [Nonempty V] (c : G.edgeSet → C) : (∃ F :
    Finset G.edgeSet, (spanning (F : Set G.edgeSet)).IsTree ∧ (F : Set G.edgeSet).InjOn c) ↔
      ∀ P : Setoid V, Nat.card (Quotient P) - 1 ≤ (crossing c P).ncard := by
  rw [tree_iff_delete, dual_iff]; exact forall_congr' fun P => by omega

/-- **Exact component count.** For `b ≤ |V|` the same deletion inequalities give a forest
with exactly `b` components. If the optimum has fewer, discard selected edges: this does
not repeat any color and each discarded forest edge raises the component count by one.

Source: Suzuki, [Theorem 1.5, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3), Jin–Li exact forest criterion. -/
public theorem exact_iff [Finite V] (c : G.edgeSet → C) {b : ℕ} (cap : b ≤ Nat.card V) : (∃ F :
    Finset G.edgeSet, Rainbow c (F : Set G.edgeSet) ∧ components (F : Set G.edgeSet) = b) ↔
      ∀ S : Set C, S ⊆ range c → components (retained c S) ≤ b + S.ncard := by
  rw [← forest_iff]; constructor
  · rintro ⟨F, h, eq⟩; exact ⟨F, h, eq.le⟩
  · rintro ⟨F, h, le⟩
    have count := forest_count h.1
    rw [ncard_coe_finset] at count
    obtain ⟨Y, sub, card⟩ := Finset.exists_subset_card_eq (s := F) (show Nat.card V - b ≤
      F.card by omega)
    have ok : Rainbow c (Y : Set G.edgeSet) := ⟨h.1.anti (span_mono sub), h.2.mono sub⟩
    refine ⟨Y, ok, ?_⟩; have num := forest_count ok.1; rw [ncard_coe_finset, card] at num; omega

private lemma acyclic_iff_count [Finite V] (X : Set G.edgeSet) :
    (spanning X).IsAcyclic ↔ X.ncard + components X = Nat.card V := by
  refine ⟨forest_count, ?_⟩
  intro h
  obtain ⟨B, hB⟩ := (graphic G).exists_isBasis X (by change X ⊆ Set.univ; simp)
  have rk := hB.encard_eq_eRk; rw [← B.toFinite.cast_ncard_eq, grank, ENat.natCast_inj] at rk
  have eq : B = X := Set.eq_of_subset_of_ncard_le hB.subset (by omega)
  exact eq ▸ (gind _).mp hB.indep

private lemma span_le (X : Set G.edgeSet) : spanning X ≤ G := by
  apply edgeSet_subset_edgeSet.mp; rw [spans_edges]; rintro _ ⟨e, _, rfl⟩; exact e.property

private lemma labels_of_le {T : SimpleGraph V} (h : T ≤ G) : ∃ X :
    Set G.edgeSet, spanning X = T := by
  let X : Set G.edgeSet := {e | e.val ∈ T.edgeSet}
  refine ⟨X, ?_⟩; apply edgeSet_inj.mp; rw [spans_edges]; ext e; constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro he; exact ⟨⟨e, edgeSet_mono h he⟩, he, rfl⟩

/-- **Jin–Li colorful spanning tree criterion.** In a connected graph there is a spanning
tree using at least `k` distinct colors precisely when deletion of any set `S` of used
colors leaves at most `|V|−k+|S|` components, for `k ≤ |V|`. Extending a rainbow forest
preserves its colors; taking one edge per color from a tree gives a rainbow forest.

Source: Suzuki, [Theorem 1.4, p. 2](https://arxiv.org/pdf/1102.4802v1#page=2),
Jin and Li's theorem for `1 ≤ k ≤ |V|−1`; the endpoint cases here follow from the
finite forest criterion. -/
public theorem tree_colors_iff [Finite V] (conn : G.Connected) (c : G.edgeSet → C) {k : ℕ} (cap :
    k ≤ Nat.card V) : (∃ T : Set G.edgeSet, (spanning T).IsTree ∧ k ≤ (c '' T).ncard) ↔
      ∀ S : Set C, S ⊆ range c → components (retained c S) ≤ Nat.card V - k + S.ncard := by
  classical
  rw [← forest_iff]; constructor
  · rintro ⟨T, tree, le⟩
    obtain ⟨B, sub, inj, eq⟩ := (show Set.SurjOn c T (c '' T) from
      Subset.rfl).exists_subset_injOn_image_eq
    have size := inj.ncard_image; rw [eq] at size
    let F := B.toFinite.toFinset
    have coe : (F : Set G.edgeSet) = B := B.toFinite.coe_toFinset
    refine ⟨F, ?_⟩
    rw [coe]
    have ac := tree.isAcyclic.anti (span_mono sub)
    have cnt := forest_count ac; exact ⟨⟨ac, inj⟩, by omega⟩
  · rintro ⟨F, ok, le⟩
    obtain ⟨T, fT, tG, t⟩ := conn.exists_isTree_le_of_le_of_isAcyclic (span_le
      (F : Set G.edgeSet)) ok.1
    obtain ⟨S, eq⟩ := labels_of_le tG
    have sub : (F : Set G.edgeSet) ⊆ S := by
      intro e he
      have m : e.val ∈ (spanning (F : Set G.edgeSet)).edgeSet := (spans_edges _).symm ▸ ⟨e, he, rfl⟩
      have n := edgeSet_mono fT m
      rw [← eq, spans_edges] at n; obtain ⟨a, ha, eq'⟩ := n; exact (Subtype.ext eq') ▸ ha
    refine ⟨S, eq ▸ t, ?_⟩
    have bound := Set.ncard_le_ncard (image_mono (f := c) sub) (S.toFinite.image c)
    rw [ok.2.ncard_image] at bound; have cnt := forest_count ok.1; omega

/-- **Attained partition certificate.** A minimum-component rainbow forest has an explicit
vertex partition whose number of blocks equals the forest component count plus the number
of crossing colors. This partition is induced by deleting a tight set of colors.

Source: Suzuki, [Theorems 1.5–1.6, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3); tight partition certificate derived here. -/
public theorem optimal_partition [Finite V] (c : G.edgeSet → C) : ∃ (F : Finset G.edgeSet) (P :
    Setoid V), Rainbow c (F : Set G.edgeSet) ∧ Nat.card (Quotient P) =
      components (F : Set G.edgeSet) + (crossing c P).ncard ∧
        ∀ Y : Finset G.edgeSet, Rainbow c (Y : Set G.edgeSet) → components (F : Set G.edgeSet) ≤
          components (Y : Set G.edgeSet) := by
  obtain ⟨F, S, ok, _, eq, least, _⟩ := optimal_pair c
  let P := (spanning (retained c S)).reachableSetoid
  have sub := cross_del c (S : Set C)
  have less := Set.ncard_le_ncard sub S.finite_toSet; rw [ncard_coe_finset] at less
  have upper := (forest_iff_partition c (components (F : Set G.edgeSet))).mp ⟨F, ok, le_rfl⟩ P
  change components (retained c S) ≤ _ at upper
  refine ⟨F, P, ok, ?_, least⟩
  change components (retained c S) = _; change (crossing c P).ncard ≤ S.card at less; omega

section Evaluation
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- **Finite component counter.** Compute reachability in the spanning edge subset and
count its quotient classes. This keeps all vertices, including isolated vertices.

Source: Suzuki, [§1, p. 2](https://arxiv.org/pdf/1102.4802v1#page=2), the component count in the deletion test. -/
@[expose] public def count (F : Finset G.edgeSet) : ℕ := by
  let _ : DecidableRel (spanning (F : Set G.edgeSet)).Adj :=
    fun a b => decidable_of_iff (∃ e ∈ F, e.val = s(a, b)) (by
    rw [← mem_edgeSet, spans_edges]; rfl)
  exact Fintype.card (spanning (F : Set G.edgeSet)).ConnectedComponent

omit [DecidableRel G.Adj] in
/-- **Component counter agrees with the graph.** The computed number counts precisely the
components used by the min–max theorem, on the full original vertex set.

Source: Suzuki, [§1, p. 2](https://arxiv.org/pdf/1102.4802v1#page=2); finite component enumeration. -/
public theorem count_components (F : Finset G.edgeSet) : count F = components (F :
    Set G.edgeSet) := by
  let _ : DecidableRel (spanning (F : Set G.edgeSet)).Adj :=
    fun a b => decidable_of_iff (∃ e ∈ F, e.val = s(a, b)) (by rw [← mem_edgeSet, spans_edges]; rfl)
  change Fintype.card (spanning (F : Set G.edgeSet)).ConnectedComponent = _
  exact Nat.card_eq_fintype_card.symm
variable [DecidableEq C]

private def remaining (c : G.edgeSet → C) (S : Finset C) := Finset.univ.filter (fun e => c e ∉ S)

omit [DecidableEq V] in
private lemma remaining_set (c : G.edgeSet → C) (S : Finset C) : (remaining c S :
    Set G.edgeSet) = retained c S := by
  ext e; simp [remaining, retained]

/-- **Check a primal forest and a dual color set.** Validate acyclicity by the forest edge
count, check distinct colors on the forest and membership of the deleted colors in the
palette, then test equality in the component lower bound. Neither argument is presumed optimal.

Source: Suzuki, [Theorems 1.3–1.5, pp. 2–3](https://arxiv.org/pdf/1102.4802v1#page=3); finite joint certificate derived here. -/
@[expose] public def checkPair (c : G.edgeSet → C) (F : Finset G.edgeSet) (S : Finset C) : Bool :=
    decide (F.card + count F = Fintype.card V ∧ (∀ a ∈ F, ∀ b ∈ F, c a = c b → a = b) ∧
      S ⊆ Finset.univ.image c ∧ count (Finset.univ.filter (fun e => c e ∉ S)) = count F + S.card)

private lemma check_ok (c : G.edgeSet → C) (F : Finset G.edgeSet) (S : Finset C) :
    checkPair c F S = true ↔ Rainbow c (F : Set G.edgeSet) ∧ (S : Set C) ⊆ range c ∧
      components (retained c S) = components (F : Set G.edgeSet) + S.card := by
  unfold checkPair; rw [decide_eq_true_eq]; change (_ ∧ _ ∧ _ ∧ count (remaining c S) = _) ↔ _
  simp only [count_components, remaining_set, Rainbow, acyclic_iff_count, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card]
  have use : S ⊆ Finset.univ.image c ↔ (S : Set C) ⊆ range c := by
    simp [Finset.subset_iff, Set.subset_def]
  rw [use]; simp only [Set.InjOn, and_assoc, Finset.mem_coe]

/-- **A tight pair certifies both optima.** Any passing pair certifies a minimum-component
rainbow forest, and no used-color deletion has greater deficiency. No search or comparison
to other forests is needed to verify this particular certificate.

Source: Suzuki, [Theorem 1.5, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3); optimality by a matching upper and lower bound. -/
public theorem checkPair_optimal (c : G.edgeSet → C) {F : Finset G.edgeSet} {S : Finset C}
    (pass : checkPair c F S = true) : Rainbow c (F : Set G.edgeSet) ∧
      (∀ Y : Finset G.edgeSet, Rainbow c (Y : Set G.edgeSet) → count F ≤ count Y) ∧
        ∀ R : Set C, R ⊆ range c → components (retained c R) - R.ncard ≤ count F := by
  obtain ⟨ok, used, eq⟩ := (check_ok ..).mp pass; refine ⟨ok, ?_, ?_⟩
  · intro Y hY
    have bound := (forest_iff c (components (Y : Set G.edgeSet))).mp ⟨Y, hY, le_rfl⟩ S used
    rw [eq, Set.ncard_coe_finset] at bound; simp only [count_components]; omega
  · intro R hR
    have bound := (forest_iff c (components (F : Set G.edgeSet))).mp ⟨F, ok, le_rfl⟩ R hR
    rw [count_components]; omega

/-- **All tight certificate pairs on finite data.** Enumerate edge subsets and subsets of
the colors actually used, and return the pairs passing the independent certificate check.
No finiteness assumption on the color type is required. This is an exhaustive solver.

Source: Suzuki, [Theorems 1.3–1.6, pp. 2–3](https://arxiv.org/pdf/1102.4802v1#page=3); finite attainment and verification derived here. -/
@[expose] public def certificates (c : G.edgeSet → C) : Finset (Finset G.edgeSet × Finset C) :=
    ((Finset.univ : Finset G.edgeSet).powerset ×ˢ (Finset.univ.image c).powerset).filter
      (fun p => checkPair c p.1 p.2 = true)

/-- **Exact membership in the certificate inventory.** For a fixed forest and color set,
the local check alone decides membership; in particular it rejects colors outside the palette.

Source: Suzuki, [Theorem 1.5, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3); finite enumeration of tight pairs. -/
public theorem mem_certificates_iff (c : G.edgeSet → C) (F : Finset G.edgeSet) (S : Finset C) :
    (F, S) ∈ certificates c ↔ checkPair c F S = true := by
  unfold certificates; rw [Finset.mem_filter]; apply and_iff_right_of_imp; intro ok
  have used := ((check_ok ..).mp ok).2.1
  refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    Finset.mem_powerset.mpr ?_⟩
  intro s hs; obtain ⟨e, rfl⟩ := used hs; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- **The exhaustive search always returns an optimum and a tight obstruction.** This
includes the graph on no vertices and inputs with isolated vertices or no edges.

Source: Suzuki, [Theorem 1.5, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3); exact certificate attainment in the finite enumeration. -/
public theorem certificates_nonempty (c : G.edgeSet → C) : (certificates c).Nonempty := by
  obtain ⟨F, S, ok, used, eq, _, _⟩ := optimal_pair c
  refine ⟨(F, S), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
    (Finset.subset_univ _), Finset.mem_powerset.mpr ?_⟩, (check_ok ..).mpr ⟨ok, used, eq⟩⟩⟩
  intro s hs; obtain ⟨e, rfl⟩ := used hs; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- **Maximum color-deletion deficiency.** Enumerate only subsets of the used colors and
maximize the number of components left after deletion minus the number of colors deleted.
The subtraction is in the naturals; the empty deletion ensures truncation cannot raise the
optimum above the true minimum number of forest components.

Source: Suzuki, [Theorem 1.5, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3), forest criterion in min–max form. -/
@[expose] public def maxDefect (c : G.edgeSet → C) : ℕ := (Finset.univ.image c).powerset.sup
    (fun S => count (Finset.univ.filter (fun e => c e ∉ S)) - S.card)

private lemma value (c : G.edgeSet → C) {F : Finset G.edgeSet} {S : Finset C} (pass :
    checkPair c F S = true) : maxDefect c = count F := by
  obtain ⟨_, used, tight⟩ := (check_ok ..).mp pass; obtain ⟨_, _, upper⟩ := checkPair_optimal c pass
  unfold maxDefect
  change ((Finset.univ.image c).powerset.sup (fun R => count (remaining c R) - R.card)) = _
  have val (R : Finset C) : count (remaining c R) - R.card =
    components (retained c R) - (R : Set C).ncard := by
    rw [count_components, remaining_set, ncard_coe_finset]
  apply le_antisymm
  · apply Finset.sup_le
    intro R m
    rw [val]; apply upper _; intro col hc; have k := Finset.mem_powerset.mp m hc; simpa using k
  · have m : S ∈ (Finset.univ.image c).powerset :=
      Finset.mem_powerset.mpr (by intro col hc; simpa using used hc)
    have le := Finset.le_sup (f := fun R => count (remaining c R) - R.card) m
    rw [val S, tight, ncard_coe_finset, Nat.add_sub_cancel] at le; rw [count_components]; exact le

/-- **Minimum rainbow forest components from color deletions alone.** The maximum computed
over color sets is attained by a rainbow forest on the original vertices, and no such
forest has fewer components. Equivalently the maximum number of rainbow forest edges is
the vertex count minus this value.

Source: Suzuki, [Theorem 1.5, p. 3](https://arxiv.org/pdf/1102.4802v1#page=3); numerical optimization formula and attainment derived here. -/
public theorem maxDefect_isLeast (c : G.edgeSet → C) : IsLeast {b | ∃ F :
    Finset G.edgeSet, Rainbow c (F : Set G.edgeSet) ∧ count F = b} (maxDefect c) := by
  obtain ⟨⟨F, S⟩, mem⟩ := certificates_nonempty c
  have pass := (mem_certificates_iff ..).mp mem
  rw [value c pass]
  obtain ⟨ok, least, _⟩ := checkPair_optimal c pass
  exact ⟨⟨F, ok, rfl⟩, fun _ ⟨Y, hY, eq⟩ => eq ▸ least Y hY⟩

/-- **Maximum attainable rainbow forest size.** The optimum edge count is the number of
vertices minus the maximum color-deletion deficiency. The optimum is attained by actual
edges with pairwise distinct colors, even on a disconnected or edgeless input.

Source: Suzuki, [Theorems 1.4–1.5, pp. 2–3](https://arxiv.org/pdf/1102.4802v1#page=2); maximum-size form derived here. -/
public theorem maximum_edges (c : G.edgeSet → C) : IsGreatest {k | ∃ F :
    Finset G.edgeSet, Rainbow c (F : Set G.edgeSet) ∧ F.card =
      k} (Fintype.card V - maxDefect c) := by
  obtain ⟨⟨F, ok, eq⟩, least⟩ := maxDefect_isLeast c
  have card (Y : Finset G.edgeSet) (h : Rainbow c (Y : Set G.edgeSet)) : Y.card + count Y =
    Fintype.card V := by
    simpa only [Set.ncard_coe_finset, count_components, Nat.card_eq_fintype_card] using
      forest_count h.1
  refine ⟨⟨F, ok, by have h := card F ok; omega⟩, ?_⟩
  rintro k ⟨Y, hY, rfl⟩
  have b := least (show count Y ∈ _ from ⟨Y, hY, rfl⟩); have h := card Y hY; omega

end Evaluation

end SimpleGraph.RainbowForest
