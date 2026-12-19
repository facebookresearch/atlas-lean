/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
public import CSLibExt.Bioinformatics.Assembly.RowDiff
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Backward sink-basin anchors for RowDiff

In the first stage of RowDiff anchor assignment, start at every sink and traverse incoming
links only when they reverse the chosen RowDiff successor. This computes the distance to a
sink in layers, with an indexed table that also records discovery. The backward frontier
uses ordered incoming lists, removes repeated discoveries, and never re-enters a painted
vertex. For positive spacing `M`, the marks are at distance `0, M, 2 * M, …` from a sink.
The proof covers exactly the sink basins. It does not cover the three forward stages, their
merge heuristic, anchor optimality, memory consumption, or the running time of Algorithm 2.

Source: D. Danciu, M. Karasikov, H. Mustafa, A. Kahles, and G. Rätsch, *Topology-based
sparsification of graph annotations*, Bioinformatics 37 (Suppl. 1), 2021, i169–i176,
<https://doi.org/10.1093/bioinformatics/btab330>, Section 2.3 and Algorithm 2 (first stage).
This finite indexed implementation and its layer proofs are introduced here.
-/

public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Assembly.RowDiff.SinkBasins

open Cslib.Algorithms.Lean (DirectedAdjacency)
open Relation (RelatesInSteps)

/-- A finite successor choice with ordered lists of candidate incoming neighbors. Every chosen
successor arc occurs backwards in the corresponding list. Other arcs and repeated list entries
are allowed; only the chosen successor controls the pass.

Source: Danciu et al. (2021), Section 2.3, Algorithm 2; this input representation is new. -/
structure Input (n : ℕ) where
  /-- The chosen RowDiff successor, absent at a sink. -/
  succ : Fin n → Option (Fin n)
  /-- The ordered incoming adjacency, viewed in reverse. -/
  incoming : DirectedAdjacency (Fin n)
  /-- The reverse lists contain all chosen arcs. -/
  complete : ∀ {v w}, succ v = some w → v ∈ incoming.adjacency w

/-- An input using exactly the selected arcs in its reverse index. Each list is built from the
finite vertex enumeration, in index order.

Source: Danciu et al. (2021), Section 2.3, Algorithm 2; this index construction is new. -/
def ofSuccessor {n : ℕ} (succ : Fin n → Option (Fin n)) : Input n :=
  let table := Vector.ofFn fun (w : Fin n) => (List.finRange n).filter (succ · == some w)
  ⟨succ, ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange, table.get⟩,
    fun {v w} h => by
      change v ∈ (Vector.ofFn (fun (z : Fin n) => (List.finRange n).filter (succ · == some z)))[w]
      simp [h]⟩

/-- The ordered predecessor list of `w` filtered by the chosen successor test.

Source: Danciu et al. (2021), Section 2.3 and Figure 1, top; the list operation is new. -/
def predecessors {n : ℕ} (g : Input n) (w : Fin n) : List (Fin n) :=
  (g.incoming.adjacency w).filter (g.succ · == some w)

/-- The selected reverse list contains precisely the vertices whose successor is `w`.

Source: Danciu et al. (2021), Section 2.3 and Figure 1, top; this list proof is new. -/
theorem mem_predecessors {n : ℕ} (g : Input n) (v w : Fin n) :
    v ∈ predecessors g w ↔ g.succ v = some w := by
  simp only [predecessors, List.mem_filter, beq_iff_eq]
  exact ⟨And.right, fun h => ⟨g.complete h, h⟩⟩

/-- A path of exactly `d` chosen successor edges from `v` ends at a sink. The definition uses
length-zero paths, so the distance from a sink to a sink is zero.

Source: Danciu et al. (2021), Section 2.3; this length-indexed predicate is new. -/
def SinkDistance {V : Type*} (succ : V → Option V) (v : V) (d : ℕ) : Prop :=
  ∃ w, RelatesInSteps (fun a b => b ∈ succ a) v w d ∧ succ w = none

private theorem sink_zero {V : Type*} (succ : V → Option V) (v : V) :
    SinkDistance succ v 0 ↔ succ v = none := by
  simp [SinkDistance, RelatesInSteps.zero_iff]

private theorem sink_succ {V : Type*} (succ : V → Option V) (v : V) (d : ℕ) :
    SinkDistance succ v (d + 1) ↔ ∃ u, succ v = some u ∧ SinkDistance succ u d := by
  simp only [SinkDistance, RelatesInSteps.succ'_iff, Option.mem_def]
  constructor
  · rintro ⟨w, ⟨u, h, path⟩, hs⟩
    exact ⟨u, h, w, path, hs⟩
  · rintro ⟨u, h, w, path, hs⟩
    exact ⟨w, ⟨u, h, path⟩, hs⟩

private theorem sink_unique {V : Type*} (succ : V → Option V) (v : V) {d e : ℕ}
    (hd : SinkDistance succ v d) (he : SinkDistance succ v e) : d = e := by
  induction d generalizing v e with
  | zero =>
    obtain rfl | e := e
    · rfl
    · obtain ⟨u, hu, -⟩ := (sink_succ succ v e).mp he
      rw [(sink_zero succ v).mp hd] at hu
      contradiction
  | succ d ih =>
    obtain ⟨u, hu, hd'⟩ := (sink_succ succ v d).mp hd
    obtain rfl | e := e
    · rw [(sink_zero succ v).mp he] at hu
      contradiction
    · obtain ⟨w, hw, he'⟩ := (sink_succ succ v e).mp he
      have h : u = w := Option.some.inj (hu.symm.trans hw)
      subst w
      exact congrArg Nat.succ (ih u hd' he')

private theorem suffix_at {V : Type*} (succ : V → Option V) (q : ℕ) (v : V) {d : ℕ}
    (hq : q ≤ d) (hd : SinkDistance succ v d) :
    ∃ w, RelatesInSteps (fun a b => b ∈ succ a) v w q ∧ SinkDistance succ w (d - q) := by
  induction q generalizing d v with
  | zero =>
    exact ⟨v, RelatesInSteps.zero_iff.mpr rfl, by simpa using hd⟩
  | succ q ih =>
    obtain rfl | d := d
    · omega
    · obtain ⟨u, hu, hs⟩ := (sink_succ succ v d).mp hd
      obtain ⟨w, hp, hw⟩ := ih u (by omega) hs
      exact ⟨w, RelatesInSteps.succ'_iff.mpr ⟨u, Option.mem_def.mpr hu, hp⟩, by simpa using hw⟩

private theorem sink_bound {n : ℕ} (succ : Fin n → Option (Fin n)) (v : Fin n) {d : ℕ}
    (hd : SinkDistance succ v d) : d < n := by
  classical
  have hw (i : Fin (d + 1)) : ∃ w, SinkDistance succ w i.val := by
    obtain ⟨w, -, h⟩ := suffix_at succ (d - i.val) v (Nat.sub_le _ _) hd
    exact ⟨w, by convert h using 1; omega⟩
  choose f hf using hw
  have hi : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    exact sink_unique succ (f a) (hf a) (hab ▸ hf b)
  have h := Fintype.card_le_of_injective f hi
  simpa using h

private structure State (n : ℕ) where
  frontier : List (Fin n)
  distance : Vector (Option ℕ) n

private def setDepth {n : ℕ} (v : Fin n) (d : ℕ) (t : Vector (Option ℕ) n) :
    Vector (Option ℕ) n := t.set v.val (some d) v.isLt

private def paint {n : ℕ} (d : ℕ) (vs : List (Fin n)) (t : Vector (Option ℕ) n) :
    Vector (Option ℕ) n := vs.foldr (fun v => setDepth v d) t

private def start {n : ℕ} (g : Input n) : State n :=
  ⟨(List.finRange n).filter (fun v => (g.succ v).isNone), Vector.replicate n none⟩

private def advance {n : ℕ} (g : Input n) (d : ℕ) (s : State n) : State n :=
  let t := paint d s.frontier s.distance
  let next := (s.frontier.flatMap (predecessors g)).dedup
  ⟨next.filter (fun v => (t.get v).isNone), t⟩

private def layers {n : ℕ} (g : Input n) (d : ℕ) : State n :=
  Nat.fold d (fun i _ => advance g i) (start g)

/-- The depth table after `n` backward layers on `n` vertices. A missing depth is stored
as `none`. The table doubles as the discovery mask; depths are written from the current layer.

Source: Danciu et al. (2021), Section 2.3, Algorithm 2; this layered implementation is new. -/
def distances {n : ℕ} (g : Input n) : Vector (Option ℕ) n := (layers g n).distance

/-- Mark each stored depth divisible by `M` and leave missing depths unmarked. This returns the
indexed mask from one backward pass. Use positive `M` for the spacing convention.

Source: Danciu et al. (2021), Section 2.3, Algorithm 2; this indexed mask is new. -/
def anchors {n : ℕ} (g : Input n) (M : ℕ) : Vector Bool n :=
  (distances g).map fun x => match x with
    | none => false
    | some d => d % M == 0

private theorem get_paint {n : ℕ} (d : ℕ) (vs : List (Fin n)) (t : Vector (Option ℕ) n)
    (v : Fin n) : (paint d vs t).get v = if v ∈ vs then some d else t.get v := by
  induction vs with
  | nil => simp [paint]
  | cons w ws ih =>
    by_cases h : v = w
    · subst w
      simp only [List.mem_cons, true_or, ↓reduceIte]
      exact Vector.getElem_set_self _
    · have hval : w.val ≠ v.val := fun e => h (Fin.ext e.symm)
      have he : (paint d (w :: ws) t).get v = (paint d ws t).get v :=
        Vector.getElem_set_ne w.isLt v.isLt hval
      rw [he, ih]
      simp [h]

private def LayerInvariant {n : ℕ} (g : Input n) (d : ℕ) (s : State n) : Prop :=
  (∀ v, v ∈ s.frontier ↔ SinkDistance g.succ v d) ∧
    (∀ v k, s.distance.get v = some k ↔ k < d ∧ SinkDistance g.succ v k) ∧ s.frontier.Nodup

private theorem start_spec {n : ℕ} (g : Input n) : LayerInvariant g 0 (start g) := by
  constructor
  · intro v
    simp [start, sink_zero, Option.isNone_iff_eq_none]
  · constructor
    · intro v k
      simp [start, Vector.get]
    · exact (List.nodup_finRange n).filter _

private theorem advance_spec {n : ℕ} (g : Input n) (d : ℕ) (s : State n)
    (hs : LayerInvariant g d s) : LayerInvariant g (d + 1) (advance g d s) := by
  obtain ⟨hf, hd, -⟩ := hs
  let t := paint d s.frontier s.distance
  have ht (v : Fin n) (k : ℕ) : t.get v = some k ↔ k < d + 1 ∧ SinkDistance g.succ v k := by
    change (paint d s.frontier s.distance).get v = _ ↔ _
    rw [get_paint]
    by_cases hv : v ∈ s.frontier
    · rw [ite_eq_left hv, Option.some.injEq]
      have hvd := (hf v).1 hv
      exact ⟨fun h => h ▸ ⟨Nat.lt_succ_self d, hvd⟩, fun h => sink_unique g.succ v hvd h.2⟩
    · rw [ite_eq_right hv, hd]
      constructor
      · rintro ⟨hk, hs'⟩
        exact ⟨by omega, hs'⟩
      · rintro ⟨hk, hs'⟩
        have hne : k ≠ d := by
          rintro rfl
          exact hv ((hf v).2 hs')
        exact ⟨by omega, hs'⟩
  refine ⟨?_, ht, (List.nodup_dedup _).filter _⟩
  intro v
  change v ∈ (s.frontier.flatMap (predecessors g)).dedup.filter
    (fun v => (t.get v).isNone) ↔ _
  simp only [List.mem_filter, List.mem_dedup, List.mem_flatMap, hf, mem_predecessors,
    Option.isNone_iff_eq_none]
  rw [sink_succ]
  constructor
  · rintro ⟨⟨w, hw, he⟩, -⟩
    exact ⟨w, he, hw⟩
  · rintro ⟨w, hw, hs'⟩
    refine ⟨⟨w, hs', hw⟩, ?_⟩
    cases he : t.get v with
    | none => rfl
    | some k =>
      have h := (ht v k).1 he
      have hdist := (sink_succ g.succ v d).2 ⟨w, hw, hs'⟩
      have heq := sink_unique g.succ v hdist h.2
      omega

private theorem layers_spec {n : ℕ} (g : Input n) (d : ℕ) :
    LayerInvariant g d (layers g d) := by
  induction d with
  | zero =>
    simpa only [layers, Nat.fold_zero] using start_spec g
  | succ d ih =>
    have he : layers g (d + 1) = advance g d (layers g d) := by simp [layers, Nat.fold_succ]
    rw [he]
    exact advance_spec g d _ ih

/-- The pending list of the same backward traversal after `d` iterations, before painting layer `d`.

Source: Danciu et al. (2021), Section 2.3 and Algorithm 2; this layer interface is new. -/
def frontier {n : ℕ} (g : Input n) (d : ℕ) : List (Fin n) := (layers g d).frontier

/-- The actual frontier has no duplicates and consists exactly of the vertices at sink distance
`d`. A vertex on that frontier was not present at any distinct layer.

Source: Danciu et al. (2021), Section 2.3 and Algorithm 2 (backward stage);
these exact layer guarantees are proved here. -/
theorem frontier_spec {n : ℕ} (g : Input n) (d : ℕ) :
    (frontier g d).Nodup ∧ (∀ v, v ∈ frontier g d ↔ SinkDistance g.succ v d) ∧
      ∀ v ∈ frontier g d, ∀ e, v ∈ frontier g e → d = e := by
  have h := layers_spec g d
  exact ⟨h.2.2, h.1, fun v hv e he =>
    sink_unique g.succ v ((h.1 v).1 hv) (((layers_spec g e).1 v).1 he)⟩

/-- An indexed depth entry is `some d` exactly when `d` chosen successor steps reach a sink.
The finite bound on sink distance is proved, not supplied as a property of the input.

Source: Danciu et al. (2021), Section 2.3, Algorithm 2 (backward stage);
this exact depth characterization is proved here. -/
theorem distances_get_eq_some_iff {n : ℕ} (g : Input n) (v : Fin n) (d : ℕ) :
    (distances g).get v = some d ↔ SinkDistance g.succ v d := by
  change (layers g n).distance.get v = some d ↔ _
  rw [(layers_spec g n).2.1 v d]
  exact ⟨And.right, fun h => ⟨sink_bound g.succ v h, h⟩⟩

/-- The backward pass discovers precisely those vertices from which the chosen successor
relation reaches a sink.

Source: Danciu et al. (2021), Section 2.3, Algorithm 2 (backward stage);
this discovery characterization is proved here. -/
theorem discovered_iff {n : ℕ} (g : Input n) (v : Fin n) :
    (distances g).get v ≠ none ↔ ∃ w, StateTransition.Reaches g.succ v w ∧ g.succ w = none := by
  constructor
  · intro h
    cases he : (distances g).get v with
    | none => exact (h he).elim
    | some d =>
      obtain ⟨w, hw, hs⟩ := (distances_get_eq_some_iff g v d).1 he
      exact ⟨w, hw.reflTransGen, hs⟩
  · rintro ⟨w, hw, hs⟩
    obtain ⟨d, hd⟩ := Relation.ReflTransGen.relatesInSteps hw
    have h := (distances_get_eq_some_iff g v d).2 ⟨w, hd, hs⟩
    simp [h]

/-- A mark is present exactly at a sink distance divisible by the spacing, with zero spacing
interpreted by Lean's convention `d % 0 = d`.

Source: Danciu et al. (2021), Section 2.3, Algorithm 2 (backward stage for positive spacing);
this exact characterization is proved here. -/
theorem anchors_iff {n : ℕ} (g : Input n) (M : ℕ) (v : Fin n) :
    (anchors g M).get v = true ↔ ∃ d, SinkDistance g.succ v d ∧ d % M = 0 := by
  rw [anchors]
  change ((distances g).map fun x => match x with
    | none => false
    | some d => d % M == 0)[v.val] = true ↔ _
  rw [Vector.getElem_map]
  simp only [← distances_get_eq_some_iff g v]
  change (match (distances g).get v with | none => false | some d => d % M == 0) = true ↔ _
  cases he : (distances g).get v <;> simp

/-- If the backward pass discovers `v` and `M > 0`, there is a marked vertex reached from `v`
by strictly fewer than `M` chosen successor edges. No claim is made for undiscovered vertices.

Source: Danciu et al. (2021), Section 2.3, Algorithm 2 (backward stage);
this bounded-path statement is proved here. -/
theorem exists_anchor_steps_lt {n : ℕ} (g : Input n) {M : ℕ} (hM : 0 < M) (v : Fin n)
    (hv : (distances g).get v ≠ none) :
    ∃ (w : Fin n) (i : ℕ), i < M ∧ RelatesInSteps (fun a b => b ∈ g.succ a) v w i ∧
      (anchors g M).get w = true := by
  obtain ⟨w, hw, hws⟩ := (discovered_iff g v).1 hv
  obtain ⟨d, hd⟩ := Relation.ReflTransGen.relatesInSteps hw
  have hmod := Nat.mod_lt d hM
  obtain ⟨a, ha, hd'⟩ := suffix_at g.succ (d % M) v (Nat.mod_le _ _) ⟨w, hd, hws⟩
  have hm : d - d % M = M * (d / M) := by have h := Nat.mod_add_div d M; omega
  exact ⟨a, d % M, hmod, ha, (anchors_iff g M a).2 ⟨_, hd', by simp [hm]⟩⟩

end Cslib.Bioinformatics.Assembly.RowDiff.SinkBasins
