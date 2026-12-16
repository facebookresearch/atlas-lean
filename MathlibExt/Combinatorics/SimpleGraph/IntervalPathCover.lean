/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup

/-!
# Minimum path covers and vertex separators in interval graphs

Paths are ordinary simple paths, not induced paths. For an interval representation the
earliest-finishing neighbor rule constructs disjoint paths. Removing selected long intervals
from each path leaves separated pieces. These pieces certify its optimality even in the
presence of coincident endpoints, nested intervals, isolated vertices and disconnected graphs.
-/
namespace SimpleGraph.IntervalPathCover
open Finset Function
variable {V A : Type*}

/-- **Closed interval representation.** Two different labels are adjacent exactly when
their nonempty closed intervals intersect. Entries and endpoints need not be distinct.

Source: Broersma et al., [*Linear-Time Algorithms for Scattering Number and Hamilton-Connectivity of Interval Graphs*, §1.1, p. 3](https://arxiv.org/pdf/1301.5953v1#page=3), interval graph model. -/
@[expose] public def Model [LinearOrder A] (G : SimpleGraph V) (l r : V → A) :=
    (∀ x, l x ≤ r x) ∧ ∀ x y, G.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x

/-- **A vertex-disjoint path cover.** Every row is a nonempty list of adjacent consecutive
vertices. No vertex occurs twice, even across different rows, and every vertex occurs.
Singleton rows are allowed; nonconsecutive vertices may have edges between them.

Source: Broersma et al., [§1.1, p. 2](https://arxiv.org/pdf/1301.5953v1#page=2), definition of path cover. -/
@[expose] public def Cover (G : SimpleGraph V) (P : List (List V)) :=
    (∀ p ∈ P, p ≠ [] ∧ p.IsChain G.Adj) ∧ P.flatten.Nodup ∧ ∀ x, x ∈ P.flatten

-- Using the induced graph means deleted vertices do not contribute isolated components.
/-- **Number of components surviving a vertex deletion.** `surviving G X` is `Nat.card` of the
connected components of the graph induced on the vertices not in `X`; if infinitely many components
remain, the value is `0`, as for `Nat.card`.

Source: Broersma et al., [§1.1, p. 3](https://arxiv.org/pdf/1301.5953v1#page=3), component term in the scattering number. -/
@[expose] public noncomputable def surviving (G : SimpleGraph V) (X : Finset V) := Nat.card
    (G.induce {x | x ∉ X}).ConnectedComponent

private noncomputable abbrev cc (G : SimpleGraph V) (S : Finset V) := Nat.card (G.induce (S :
    Set V)).ConnectedComponent

private lemma walk_eq {G : SimpleGraph V} {f : V → A} (step : ∀ {x y}, G.Adj x y → f x = f y)
    {x y : V} (p : G.Walk x y) : f x = f y := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (step e).trans ih

private lemma glue [Finite V] [DecidableEq V] (G : SimpleGraph V) (S T : Finset V) (dis :
    Disjoint S T) (no : ∀ x ∈ S, ∀ y ∈ T, ¬G.Adj x y) : cc G S + cc G T ≤ cc G (S ∪ T) := by
  classical
  let H := G.induce (↑(S ∪ T : Finset V) : Set V)
  let L := G.induce (S : Set V); let R := G.induce (T : Set V)
  let tag (x : ↥(S ∪ T : Finset V)) : L.ConnectedComponent ⊕ R.ConnectedComponent :=
    if h : x.val ∈ S then .inl (L.connectedComponentMk ⟨x, h⟩) else .inr (R.connectedComponentMk
      ⟨x, (mem_union.mp x.property).resolve_left h⟩)
  have step {x y : ↥(S ∪ T : Finset V)} (edge : H.Adj x y) : tag x = tag y := by
    by_cases xs : x.val ∈ S <;> by_cases ys : y.val ∈ S
    · simp only [tag, dite_eq_left xs, dite_eq_left ys]
      exact congrArg Sum.inl (ConnectedComponent.sound (show L.Adj ⟨_, xs⟩ ⟨_, ys⟩ from
        edge).reachable)
    · exact (no x xs y ((mem_union.mp y.property).resolve_left ys) edge).elim
    · exact (no y ys x ((mem_union.mp x.property).resolve_left xs) edge.symm).elim
    · simp only [tag, dite_eq_right xs, dite_eq_right ys]
      apply congrArg Sum.inr
      exact ConnectedComponent.sound (show R.Adj ⟨x.val,
        (mem_union.mp x.property).resolve_left xs⟩ ⟨y.val,
          (mem_union.mp y.property).resolve_left ys⟩ from edge).reachable
  let f : H.ConnectedComponent → L.ConnectedComponent ⊕ R.ConnectedComponent :=
    ConnectedComponent.lift tag (fun _ _ p _ => walk_eq step p)
  have onto : Surjective f := by
    rintro (i | j)
    · induction i using ConnectedComponent.ind with
      | h x => exact ⟨H.connectedComponentMk ⟨x, mem_union_left _ x.property⟩, by simp [f, tag]⟩
    · induction j using ConnectedComponent.ind with
      | h y =>
        have n := Finset.disjoint_right.mp dis y.property
        exact ⟨H.connectedComponentMk ⟨y, mem_union_right _ y.property⟩, by simp [f, tag, n]⟩
  simpa only [Nat.card_sum] using Nat.card_le_card_of_surjective f onto

private lemma cc_pos [Finite V] (G : SimpleGraph V) {S : Finset V} (non : S.Nonempty) :
    1 ≤ cc G S := by
  obtain ⟨x, h⟩ := non; let _ : Nonempty S := ⟨⟨x, h⟩⟩; exact Nat.card_pos

-- A greedy extension skips a shorter interval only if that interval lies to the right of
-- the old tip. Record this as a property of every consecutive pair and its later vertices.

private def Rule [LinearOrder A] (l r : V → A) (p : List V) := ∀ (u : List V) (a b : V) (v :
    List V), p = u ++ a :: b :: v → ∀ z ∈ v, r z < r b → r a < l z

private lemma rule_cons [LinearOrder A] {l r : V → A} {a b : V} {p : List V} (here :
    ∀ z ∈ p, r z < r b → r a < l z) (tail : Rule l r (b :: p)) : Rule l r (a :: b :: p) := by
  intro u x y v eq; cases u with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq; exact here
  | cons h t => exact tail t x y v (List.cons.inj eq).2

private lemma rule_prefix [LinearOrder A] {l r : V → A} {p q : List V} (h : Rule l r (p ++ q)) :
    Rule l r p := by
  intro u a b v eq z mem smaller
  exact h u a b (v ++ q) (by simp [eq]) z (List.mem_append_left _ mem) smaller

private lemma rightmost {P : V → Prop} (xs : List V) (h : ∃ x ∈ xs, P x) : ∃ (pre : List V) (u :
    V) (suf : List V), xs = pre ++ u :: suf ∧ P u ∧ ∀ z ∈ suf, ¬P z := by
  induction xs with
  | nil => simp at h
  | cons a p ih =>
    by_cases more : ∃ x ∈ p, P x
    · obtain ⟨pre, u, suf, eq, hi, no⟩ := ih more; exact ⟨a :: pre, u, suf, by simp [eq], hi, no⟩
    · have pa : P a := by
        obtain ⟨x, m, px⟩ := h; rcases List.mem_cons.mp m with rfl | m
        · exact px
        · exact (more ⟨x, m, px⟩).elim
      exact ⟨[], a, p, rfl, pa, fun z m pz => more ⟨z, m, pz⟩⟩

private lemma islands [Finite V] [DecidableEq V] [LinearOrder A] {G : SimpleGraph V} {l r :
    V → A} (model : Model G l r) (p : List V) (nd : p.Nodup) (rule : Rule l r p) (s t : V)
      (head : p.head? = some s) (last : p.getLast? = some t) (low : ∀ x ∈ p, r s ≤
        r x) : ∃ X : Finset V, X ⊆ p.toFinset ∧ X.card + 1 ≤ cc G (p.toFinset \ X) ∧
          ∀ x ∈ p.toFinset \ X, r x ≤ r t := by
  classical
  have pn : p ≠ [] := by rintro rfl; simp at last
  have tm : t ∈ p := by
    rw [List.getLast?_eq_some_getLast pn, Option.some.injEq] at last
    exact last ▸ List.getLast_mem pn
  -- Cut at the last interval that overhangs the terminal interval. The greedy rule
  -- then puts the entire suffix strictly to the right of the preceding tip.
  by_cases long : ∃ v ∈ p, r t < r v
  · obtain ⟨pre, u, B, eq, hi, bound⟩ := rightmost p long
    have bm : B ≠ [] := by
      rintro rfl
      have et : u = t := by simpa [eq] using last
      exact lt_irrefl _ (et ▸ hi)
    have pm : pre ≠ [] := by
      rintro rfl
      have es : u = s := by simpa [eq] using head
      exact hi.not_ge (es.symm ▸ low t tm)
    let a := pre.getLast pm
    have pl : pre.getLast? = some a := List.getLast?_eq_some_getLast pm
    have hd : pre.head? = some s := by
      cases pre with
      | nil => contradiction
      | cons x xs => simpa [eq] using head
    have preRule : Rule l r pre := rule_prefix (eq ▸ rule)
    have split : p = pre.dropLast ++ a :: u :: B := by
      rw [eq, ← List.dropLast_append_getLast pm]; simp [a]
    have cut (z : V) (m : z ∈ B) : r a < l z := rule _ a u B split z m ((le_of_not_gt
      (bound z m)).trans_lt hi)
    have small (z : V) (m : z ∈ pre) := low z (eq ▸ List.mem_append_left _ m)
    have len : pre.length < p.length := by simp [eq]
    have nd' := List.nodup_append'.mp (eq ▸ nd)
    obtain ⟨P, inc, num, cap⟩ := islands model pre nd'.1 preRule s a hd pl small
    have up : u ∉ pre := fun hu => nd'.2.2 hu (by simp)
    have ub : u ∉ B := (List.nodup_cons.mp nd'.2.1).1
    have apart {x : V} (m : x ∈ B) : x ∉ pre := fun h => nd'.2.2 h (List.mem_cons_of_mem _ m)
    have seteq : p.toFinset \ insert u P = (pre.toFinset \ P) ∪ B.toFinset := by
      ext x
      simp only [eq, List.toFinset_append, List.toFinset_cons, mem_sdiff, mem_union,
        Finset.mem_insert, List.mem_toFinset]
      constructor
      · rintro ⟨(m | e | m), n⟩
        · exact Or.inl ⟨m, fun h => n (.inr h)⟩
        · exact (n (.inl e)).elim
        · exact Or.inr m
      · rintro (⟨m, n⟩ | m)
        · exact ⟨Or.inl m, fun h => h.elim (fun e => up (e ▸ m)) n⟩
        · exact ⟨Or.inr (.inr m), fun h => h.elim (fun e => ub (e ▸ m)) (fun h => apart m
            (List.mem_toFinset.mp (inc h)))⟩
    have dis : Disjoint (pre.toFinset \ P) B.toFinset :=
      Finset.disjoint_left.mpr fun _ x y => apart (List.mem_toFinset.mp y) (List.mem_toFinset.mp
        (mem_sdiff.mp x).1)
    have no (x : V) (m : x ∈ pre.toFinset \ P) (y : V) (b : y ∈ B.toFinset) : ¬G.Adj x y :=
      fun edge => ((cap x m).trans_lt (cut y (List.mem_toFinset.mp b))).not_ge
        ((model.2 x y).mp edge).2.2
    have sum := glue G (pre.toFinset \ P) B.toFinset dis no
    obtain ⟨z, zm⟩ := List.exists_mem_of_ne_nil B bm
    have pos := cc_pos G (show B.toFinset.Nonempty from ⟨z, List.mem_toFinset.mpr zm⟩)
    refine ⟨insert u P, ?_, ?_, ?_⟩
    · intro x h; rw [eq, List.mem_toFinset, List.mem_append]
      rcases Finset.mem_insert.mp h with rfl | k
      · exact Or.inr (by simp)
      · exact Or.inl (List.mem_toFinset.mp (inc k))
    · rw [seteq, card_insert_of_notMem (fun h => up (List.mem_toFinset.mp (inc h)))]; omega
    · rw [seteq]; intro x h; rcases mem_union.mp h with m | m
      · exact (cap x m).trans (((cut z zm).le.trans (model.1 z)).trans (le_of_not_gt (bound z zm)))
      · exact le_of_not_gt (bound _ (List.mem_toFinset.mp m))
  · refine ⟨∅, empty_subset _, ?_, ?_⟩
    · simpa using cc_pos G (show p.toFinset.Nonempty from ⟨t, List.mem_toFinset.mpr tm⟩)
    · intro x h
      exact le_of_not_gt (fun gt => long ⟨x, List.mem_toFinset.mp (mem_sdiff.mp h).1, gt⟩)
termination_by p.length

/-- **Select an earliest ending label.** Among all minimum right endpoints in a nonempty
finite set, use the least vertex label as the deterministic tie break.

Source: Ćustić and Lendl, [§3, p. 3](https://arxiv.org/pdf/1802.08577v1#page=3), minimum-endpoint rule. -/
@[expose] public def firstEnding [LinearOrder V] [LinearOrder A] (r : V → A) (S : Finset V) (h :
    S.Nonempty) : {x // x ∈ S ∧ ∀ z ∈ S, r x ≤ r z} := by
  let B := S.filter (fun x => ∀ z ∈ S, r x ≤ r z)
  have non : B.Nonempty := by
    obtain ⟨x, hx, least⟩ := S.exists_min_image r h; exact ⟨x, mem_filter.mpr ⟨hx, least⟩⟩
  exact ⟨B.min' non, mem_filter.mp (B.min'_mem non)⟩

-- When the remaining vertices have right endpoints at or beyond the current left endpoint, the
-- labels in N are exactly the remaining neighbors of the tip.
/-- **Tail of a greedy path from its tip.** Let `N` be the labels `z ∈ U` with `l z ≤ r a`. If `N`
is empty, `extend l r a U` is `[]`. Otherwise it is `b :: extend l r b (U.erase b)`, where
`b = firstEnding r N` is the label of `N` with least right endpoint, the least label on ties.

Source: Ćustić and Lendl, [§3, p. 3](https://arxiv.org/pdf/1802.08577v1#page=3), path extension. -/
@[expose] public def extend [LinearOrder V] [LinearOrder A] (l r : V → A) (a : V) (U :
    Finset V) : List V :=
  let N := U.filter (fun z => l z ≤ r a)
  if h : N.Nonempty then
    let b := firstEnding r N h
    b.val :: extend l r b.val (U.erase b.val)
  else []
termination_by U.card
decreasing_by exact card_erase_lt_of_mem (mem_filter.mp b.property.1).1

private lemma peel_lt [DecidableEq V] (U : Finset V) {a : V} (m : a ∈ U) (xs : List V) : (U \
    (a :: xs).toFinset).card < U.card := by
  apply card_lt_card; refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩; intro eq
  have bad : a ∈ U \ (a :: xs).toFinset := eq.symm ▸ m; exact (mem_sdiff.mp bad).2 (by simp)

-- Each path continues with the remaining label z with l z ≤ r a of least right endpoint, and
-- restarts when none remains. Ties are decided by the order on labels; the input set allows the
-- same routine on induced subgraphs.
/-- **Greedy path cover of a finite interval family.** If `U` is empty, `greedy l r U` is `[]`.
Otherwise let `a = firstEnding r U` (least right endpoint, least label on ties) and
`p = a :: extend l r a (U.erase a)`; then `greedy l r U` is `p :: greedy l r (U \ p)`.

Source: Ćustić and Lendl, [§3, pp. 3–5](https://arxiv.org/pdf/1802.08577v1#page=3), iteration of the greedy path algorithm. -/
@[expose] public def greedy [LinearOrder V] [LinearOrder A] (l r : V → A) (U : Finset V) : List
    (List V) :=
  if h : U.Nonempty then
    let a := firstEnding r U h
    let p := a.val :: extend l r a.val (U.erase a.val)
    p :: greedy l r (U \ p.toFinset)
  else []
termination_by U.card
decreasing_by exact peel_lt U a.property.1 _

-- Extend the current tip, choosing a remaining neighbor with minimum right endpoint.
-- The window invariant says that every remaining interval ends at or after the tip starts.

private lemma grow [LinearOrder V] [LinearOrder A] {G : SimpleGraph V} {l r : V → A} (model :
    Model G l r) (a : V) (U : Finset V) (fresh : a ∉ U) (window : ∀ z ∈ U, l a ≤
      r z) : ∃ (xs : List V) (t : V), extend l r a U = xs ∧ xs.Nodup ∧ (∀ z ∈ xs, z ∈ U) ∧
        (a :: xs).IsChain G.Adj ∧ Rule l r (a :: xs) ∧ (a :: xs).getLast? = some t ∧
          ∀ z ∈ U, z ∉ xs → r t < l z := by
  classical
  let N := U.filter (fun z => l z ≤ r a); by_cases non : N.Nonempty
  · let b := (firstEnding r N non).val
    have bm := (firstEnding r N non).property.1
    have min := (firstEnding r N non).property.2; obtain ⟨bu, bl⟩ := mem_filter.mp bm
    have miss (z : V) (zu : z ∈ U) (short : r z < r b) : r a < l z :=
      lt_of_not_ge fun hit => short.not_ge (min z (mem_filter.mpr ⟨zu, hit⟩))
    have win (z : V) (m : z ∈ U.erase b) : l b ≤ r z := by
      by_contra! bad
      have sep := miss z (mem_of_mem_erase m) (bad.trans_le (model.1 b))
      exact bad.not_ge (bl.trans ((le_of_lt sep).trans (model.1 z)))
    obtain ⟨ys, t, alg, nd, sub, chain, rule, last, stop⟩ :=
      grow model b (U.erase b) (notMem_erase b U) win
    refine ⟨b :: ys, t, ?_, List.nodup_cons.mpr ⟨fun h => notMem_erase _ _ (sub _ h), nd⟩, ?_,
      List.isChain_cons_cons.mpr ⟨(model.2 a b).mpr ⟨fun e => fresh (e ▸ bu), window b bu, bl⟩,
        chain⟩, ?_, ?_, ?_⟩
    · rw [extend]
      change (if h : N.Nonempty then _ else _) = _
      rw [dite_eq_left non]; exact congrArg (b :: ·) alg
    · intro z h; rcases List.mem_cons.mp h with rfl | j
      · exact bu
      · exact mem_of_mem_erase (sub _ j)
    · exact rule_cons (fun z h => miss z (mem_of_mem_erase (sub _ h))) rule
    · simpa using last
    · intro z m no
      exact stop z (mem_erase.mpr ⟨fun e => no (List.mem_cons.mpr (.inl e)), m⟩) (fun h => no
        (List.mem_cons_of_mem _ h))
  · refine ⟨[], a, ?_, by simp, by simp, by simp, ?_, rfl, ?_⟩
    · rw [extend]; change (if h : N.Nonempty then _ else _) = _; rw [dite_eq_right non]
    · intro u x y v eq; have len := congrArg List.length eq; simp at len; omega
    · intro z m _; exact lt_of_not_ge (fun hit => non ⟨_, mem_filter.mpr ⟨m, hit⟩⟩)
termination_by U.card
decreasing_by exact card_erase_lt_of_mem bu

private lemma construct [Finite V] [LinearOrder V] [LinearOrder A] {G : SimpleGraph V} {l r :
    V → A} (model : Model G l r) (U : Finset V) : ∃ (P : List (List V)) (X : Finset V),
      greedy l r U = P ∧ (∀ p ∈ P, p ≠ [] ∧ p.IsChain G.Adj) ∧ P.flatten.Nodup ∧
        P.flatten.toFinset = U ∧ X ⊆ U ∧ X.card + P.length ≤ cc G (U \ X) := by
  classical
  by_cases non : U.Nonempty
  · let a := (firstEnding r U non).val
    have au := (firstEnding r U non).property.1; have min := (firstEnding r U non).property.2
    obtain ⟨xs, t, pathEq, nd, sub, chain, rule, last, stop⟩ :=
      grow model a (U.erase a) (notMem_erase a U) (fun z m => (model.1 a).trans (min _
        (mem_of_mem_erase m)))
    let p := a :: xs; let F := p.toFinset; let T := U \ F
    have nd' : p.Nodup := List.nodup_cons.mpr ⟨fun m => notMem_erase a U (sub a m), nd⟩
    have inc : F ⊆ U := by
      intro x hx; rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with eq | m
      · exact eq ▸ au
      · exact mem_of_mem_erase (sub x m)
    have low (x : V) (m : x ∈ p) := min x (inc (List.mem_toFinset.mpr m))
    obtain ⟨Y, ysub, ynum, ycap⟩ := islands model p nd' rule a t rfl last low
    have shrink : T.card < U.card := peel_lt U au xs
    obtain ⟨Q, Z, coverEq, ok, dis, covered, zsub, znum⟩ := construct model T
    have separate : Disjoint F T := Finset.disjoint_left.mpr (fun _ m n => (mem_sdiff.mp n).2 m)
    have cutDis : Disjoint Y Z := separate.mono ysub zsub
    have remain : (F \ Y) ∪ (T \ Z) = U \ (Y ∪ Z) := by
      ext v
      have subY : v ∈ Y → v ∈ F := @ysub v
      have subZ : v ∈ Z → v ∈ T := @zsub v
      have subF : v ∈ F → v ∈ U := @inc v
      dsimp [T] at *; simp only [mem_sdiff, mem_union] at *; tauto
    have no (x : V) (m : x ∈ F \ Y) (y : V) (n : y ∈ T \ Z) : ¬G.Adj x y := by
      obtain ⟨uy, out⟩ := mem_sdiff.mp (mem_sdiff.mp n).1
      have ya : y ≠ a := fun eq => out (by simp [F, p, eq])
      have rem := stop y (mem_erase.mpr ⟨ya, uy⟩) (fun h => out (List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ h)))
      exact fun e => ((ycap x m).trans_lt rem).not_ge ((model.2 x y).mp e).2.2
    -- No surviving interval of the completed path meets the remaining family.
    have glued := glue G (F \ Y) (T \ Z) (separate.mono sdiff_subset sdiff_subset) no
    rw [remain] at glued
    refine ⟨p :: Q, Y ∪ Z, ?_, ?_, ?_, ?_, Finset.union_subset (ysub.trans inc)
      (zsub.trans sdiff_subset), ?_⟩
    · rw [greedy, dite_eq_left non]
      change (a :: extend l r a (U.erase a)) :: greedy l r (U \ (a :: extend l r a
        (U.erase a)).toFinset) = _
      rw [pathEq]; exact congrArg (p :: ·) coverEq
    · intro row m; rcases List.mem_cons.mp m with eq | m
      · exact eq ▸ ⟨List.cons_ne_nil a xs, chain⟩
      · exact ok row m
    · apply List.nodup_append'.mpr
      refine ⟨nd', dis, ?_⟩
      intro x xp xq
      exact Finset.disjoint_left.mp separate (List.mem_toFinset.mpr xp)
        (covered ▸ List.mem_toFinset.mpr xq)
    · change (p ++ Q.flatten).toFinset = U
      rw [List.toFinset_append, covered]; change F ∪ (U \ F) = U; exact union_sdiff_of_subset inc
    · rw [Finset.card_union_of_disjoint cutDis, List.length_cons]
      change Y.card + 1 ≤ cc G (F \ Y) at ynum; omega
  · refine ⟨[], ∅, by rw [greedy, dite_eq_right non], by simp, by simp, ?_, by simp, by simp⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp non]
termination_by U.card
decreasing_by exact shrink

-- Greedily extend each path by a remaining neighbor with least right endpoint; long intervals that
-- separate successive pieces form X.
/-- **An interval cover with a separator of matching size.** Let `G` be a graph on a finite vertex
set with closed interval model `(l, r)` (`Model G l r`). There are a path cover `P` of `G` and a
vertex set `X` such that deleting `X` leaves at least `|P| + |X|` components.

Source: Ćustić and Lendl, [§3, pp. 3–5](https://arxiv.org/pdf/1802.08577v1#page=3), greedy path and decomposition into covers and islands; ordinary all-vertices case. -/
public theorem exists_certificate [Finite V] [LinearOrder A] {G : SimpleGraph V} {l r : V → A}
    (model : Model G l r) : ∃ (P : List (List V)) (X : Finset V), Cover G P ∧ P.length + X.card ≤
      surviving G X := by
  classical
  let _ := Fintype.ofFinite V
  let _ := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨P, X, _, ok, nd, full, _, bd⟩ := construct model (Finset.univ : Finset V)
  refine ⟨P, X, ⟨ok, nd, ?_⟩, ?_⟩
  · intro x; apply List.mem_toFinset.mp; rw [full]; exact mem_univ x
  · have eq : (↑(Finset.univ \ X) : Set V) = {x | x ∉ X} := by ext x; simp
    unfold cc at bd; rw [eq] at bd; simpa only [surviving, Nat.add_comm] using bd

-- Keep just the component identifiers of surviving labels. On a path two consecutive
-- survivors have the same identifier. A new run can begin only at its head or after a deletion.

private noncomputable def hit [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (p : List V) :
    Finset (G.induce {v | v ∉ X}).ConnectedComponent := by
  classical
  exact (p.filterMap (fun v => if h : v ∈ X then none else some ((G.induce
    {v | v ∉ X}).connectedComponentMk ⟨v, h⟩))).toFinset

private lemma hit_drop [DecidableEq V] (G : SimpleGraph V) (X : Finset V) {a : V} (mem : a ∈ X)
    (p : List V) : hit G X (a :: p) = hit G X p := by
  classical simp [hit, mem]

open Classical in
private lemma hit_keep [DecidableEq V] (G : SimpleGraph V) (X : Finset V) {a : V} (out : a ∉ X)
    (p : List V) : hit G X (a :: p) = insert ((G.induce {v | v ∉ X}).connectedComponentMk ⟨a,
      out⟩) (hit G X p) := by
  classical simp [hit, out]

private lemma run_bound [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (a : V) (p : List V)
    (chain : (a :: p).IsChain G.Adj) : (hit G X (a :: p)).card ≤
      (a :: p).countP (fun v => decide (v ∈ X)) + (if a ∈ X then 0 else 1) := by
  classical
  induction p generalizing a with
  | nil => by_cases del : a ∈ X <;> simp [hit, del]
  | cons b p ih =>
    have adj := (List.isChain_cons_cons.mp chain).1
    have bd := ih b (List.isChain_cons_cons.mp chain).2
    by_cases da : a ∈ X
    · rw [hit_drop _ _ da]
      by_cases db : b ∈ X <;> simp only [List.countP_cons, da, db, decide_true, decide_false,
        ite_true, ite_false, Bool.false_eq_true] at * <;> omega
    · rw [hit_keep _ _ da]; by_cases db : b ∈ X
      · have le := Finset.card_insert_le (s := hit G X (b :: p)) (a :=
          (G.induce {v | v ∉ X}).connectedComponentMk ⟨a, da⟩)
        simp [da, db] at bd ⊢; omega
      · have eq := ConnectedComponent.sound (show (G.induce {v | v ∉ X}).Adj ⟨a, da⟩ ⟨b, db⟩ from
          adj).reachable
        rw [eq, hit_keep _ _ db, Finset.insert_idem]
        rw [hit_keep _ _ db] at bd; simpa [List.countP_cons, da, db] using bd

private lemma cover_bound [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (P : List
    (List V)) (ok : ∀ p ∈ P, p ≠ [] ∧ p.IsChain G.Adj) : (hit G X P.flatten).card ≤
      P.flatten.countP (fun v => decide (v ∈ X)) + P.length := by
  classical
  induction P with
  | nil => simp [hit]
  | cons p P ih =>
    have pre := ok p (by simp)
    have bd := ih (fun row mem => ok row (List.mem_cons_of_mem _ mem))
    have top : (hit G X p).card ≤ p.countP (fun v => decide (v ∈ X)) + 1 := by
      cases p with
      | nil => exact (pre.1 rfl).elim
      | cons a p => have h := run_bound G X a p pre.2; split at h <;> omega
    have eq : hit G X (p ++ P.flatten) = hit G X p ∪ hit G X P.flatten := by
      simp [hit, List.filterMap_append]
    have le := Finset.card_union_le (hit G X p) (hit G X P.flatten)
    rw [List.flatten_cons, eq, List.countP_append, List.length_cons]; omega

-- Removing a vertex from a simple path adds at most one surviving run. This direction does not
-- require intervals, connectivity, or an optimal cover.
/-- **Every vertex separator bounds any path cover.** For a graph `G` on a finite vertex set, a path
cover `P` of `G` and any vertex set `X`, deleting `X` leaves at most `|P| + |X|` components.

Source: Ćustić and Lendl, [Prop. 1, p. 3](https://arxiv.org/pdf/1802.08577v1#page=3), stated there
for cutsets; the version for every vertex set is derived here. -/
public theorem separator_bound [Finite V] {G : SimpleGraph V} {P : List (List V)} (h :
    Cover G P) (X : Finset V) : surviving G X ≤ P.length + X.card := by
  classical
  let _ := Fintype.ofFinite V
  let H := G.induce {v | v ∉ X}; have full : hit G X P.flatten = Finset.univ := by
    apply eq_univ_of_forall; intro c; induction c using ConnectedComponent.ind with
    | h v =>
      have vout : v.val ∉ X := v.property
      exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨v.val, h.2.2 v.val, by simp [vout]⟩)
  have del : P.flatten.countP (fun v => decide (v ∈ X)) = X.card := by
    let L := P.flatten.filter (fun v => decide (v ∈ X)); have eq : L.toFinset = X := by
      ext x; simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, h.2.2 x, true_and]
    rw [List.countP_eq_length_filter]
    change L.length = X.card; rw [← eq, List.toFinset_card_of_nodup (h.2.1.filter _)]
  have bd := cover_bound G X P h.1
  rw [full, Finset.card_univ, del, ← Nat.card_eq_fintype_card] at bd
  exact bd.trans_eq (Nat.add_comm ..)

-- The subtraction-free equality holds even for the empty graph.
/-- **Optimal path cover and tight separating set.** Let `G` be a graph on a finite vertex set with
closed interval model `(l, r)` (`Model G l r`). There are a path cover `P` and a vertex set `X` such
that deleting `X` leaves exactly `|P| + |X|` components, every path cover has at least `|P|` paths,
and deleting any vertex set `Y` leaves at most `|P| + |Y|` components.

Source: Broersma et al., [Theorem 1(i), p. 4](https://arxiv.org/pdf/1301.5953v1#page=4), Hung–Chang's path-cover characterization; here all vertex sets, including the empty set, are admitted. -/
public theorem min_max [Finite V] [LinearOrder A] {G : SimpleGraph V} {l r : V → A}
    (model : Model G l r) : ∃ (P : List (List V)) (X : Finset V), Cover G P ∧
      surviving G X = P.length + X.card ∧ (∀ Q, Cover G Q → P.length ≤ Q.length) ∧
      ∀ Y : Finset V, (surviving G Y : ℤ) - Y.card ≤ P.length := by
  obtain ⟨P, X, ok, lb⟩ := exists_certificate model
  have eq := (separator_bound ok X).antisymm lb
  refine ⟨P, X, ok, eq, ?_, ?_⟩
  · intro Q hQ; have b := separator_bound hQ X; omega
  · intro Y; have b := separator_bound ok Y; omega

-- The vertex order only breaks ties: it need not be an interval order or an ordering supplied by a
-- recognition algorithm.
/-- **The computed greedy cover is optimal.** Let `G` be a graph on a finite vertex set with a
linear order on its labels and closed interval model `(l, r)` (`Model G l r`), and let
`P = greedy l r univ`. Then `P` is a path cover of `G`, deleting some vertex set `X` leaves exactly
`|P| + |X|` components, and every path cover has at least `|P|` paths.

Source: Ćustić and Lendl, [Theorem 5, p. 5](https://arxiv.org/pdf/1802.08577v1#page=5), all intervals required. -/
public theorem greedy_optimal [Fintype V] [LinearOrder V] [LinearOrder A] {G : SimpleGraph V}
    {l r : V → A} (model : Model G l r) : let P := greedy l r Finset.univ
    Cover G P ∧ (∃ X : Finset V, surviving G X = P.length + X.card) ∧
      ∀ Q, Cover G Q → P.length ≤ Q.length := by
  obtain ⟨P, X, eq, ok, nd, full, _, bd⟩ := construct model (Finset.univ : Finset V)
  dsimp only; rw [eq]
  have cp : Cover G P := ⟨ok, nd, fun x => List.mem_toFinset.mp (full.symm ▸ mem_univ x)⟩
  have seteq : (↑(Finset.univ \ X) : Set V) = {x | x ∉ X} := by ext x; simp
  unfold cc at bd; rw [seteq] at bd
  change X.card + P.length ≤ surviving G X at bd
  refine ⟨cp, ⟨X, by have b := separator_bound cp X; omega⟩, ?_⟩
  intro Q h; have b := separator_bound h X; omega

/-- **Path-cover feasibility from vertex deletions.** Let `G` be a graph on a finite vertex set with
a closed interval model. For every natural number `k`, `G` has a path cover with at most `k` paths
if and only if deleting any vertex set `X` leaves at most `k + |X|` components.

Source: Broersma et al., [Theorem 1(i), p. 4](https://arxiv.org/pdf/1301.5953v1#page=4), stated
there for `k ≥ 1` in terms of the scattering number, which is defined only over cuts with two or
more components; the all-deletions form, including the empty deletion and `k = 0`, is derived
here. -/
public theorem cover_iff [Finite V] [LinearOrder A] {G : SimpleGraph V} {l r : V → A}
    (model : Model G l r) (k : ℕ) : (∃ P, Cover G P ∧ P.length ≤ k) ↔
      ∀ X : Finset V, surviving G X ≤ k + X.card := by
  constructor
  · rintro ⟨P, ok, small⟩ X; exact (separator_bound ok X).trans (Nat.add_le_add_right small _)
  · intro h
    obtain ⟨P, X, ok, eq, _, _⟩ := min_max model; have bound := h X; exact ⟨P, ok, by omega⟩

private lemma single_iff [DecidableEq V] [Nonempty V] {G : SimpleGraph V} :
    (∃ P, Cover G P ∧ P.length ≤ 1) ↔ ∃ a b, ∃ w : G.Walk a b, w.IsHamiltonian := by
  classical
  constructor
  · rintro ⟨P, h, small⟩; cases P with
    | nil => simpa using h.2.2 (Classical.arbitrary V)
    | cons p Q =>
      have eq : Q = [] := List.length_eq_zero_iff.mp
        (by simp only [List.length_cons] at small; omega)
      subst Q; obtain ⟨non, chain⟩ := h.1 p (by simp)
      let w := Walk.ofSupport p non chain
      have supp : w.support = p := Walk.support_ofSupport ..
      refine ⟨_, _, w, Walk.IsPath.isHamiltonian_of_mem (Walk.IsPath.mk' ?_) ?_⟩
      · rw [supp]; simpa using h.2.1
      · intro x; rw [supp]; simpa using h.2.2 x
  · rintro ⟨a, b, w, ham⟩
    refine ⟨[w.support], ⟨?_, by simpa using ham.isPath.support_nodup, ?_⟩, by simp⟩
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp; exact ⟨w.support_ne_nil, w.isChain_adj_support⟩
    · intro x; simpa using ham.mem_support x

/-- **Hamilton paths in interval graphs.** A nonempty finite interval graph admits a walk
visiting every vertex exactly once if and only if removing any `k` vertices leaves at
most `k+1` components. Endpoints of the path are unrestricted.

Source: Broersma et al., [Theorem 1(i), p. 4](https://arxiv.org/pdf/1301.5953v1#page=4), the size-one path-cover case. -/
public theorem hamiltonian_iff [DecidableEq V] [Finite V] [Nonempty V] [LinearOrder A] {G :
    SimpleGraph V}
    {l r : V → A} (model : Model G l r) : (∃ a b, ∃ w : G.Walk a b, w.IsHamiltonian) ↔
      ∀ X : Finset V, surviving G X ≤ 1 + X.card := single_iff.symm.trans (cover_iff model 1)

/-- **Evaluate components after deletion.** Count the connected components on the subtype
of undeleted vertices. Isolated survivors count once; deleting every vertex returns zero.

Source: Broersma et al., [§1.1, p. 3](https://arxiv.org/pdf/1301.5953v1#page=3), the component term evaluated on finite data. -/
@[expose] public def count [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : ℕ := Fintype.card (G.induce {v | v ∉ X}).ConnectedComponent

/-- **Check a matching path cover and vertex deletion.** Check all paths, disjointness,
coverage, and equality in the universal separator bound. Checking this particular pair
requires no search for other covers or separators.

Source: Ćustić and Lendl, [Prop. 1 and Theorem 5, pp. 3–5](https://arxiv.org/pdf/1802.08577v1#page=3), optimality from the matching separator bound. -/
@[expose] public def check [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (List V)) (X : Finset V) : Bool := decide ((∀ p ∈ P, p ≠ [] ∧ p.IsChain G.Adj) ∧
      P.flatten.Nodup ∧ (∀ x, x ∈ P.flatten) ∧ count G X = P.length + X.card)

-- Consequently a passing cover is optimal even when no interval representation is known
-- (`optimal_of_check`).
/-- **Soundness and completeness of a tight-pair check.** For a graph on a finite vertex set,
`check G P X` is true exactly when `P` is a path cover of `G` and deleting `X` leaves exactly
`|P| + |X|` components.

Source: Ćustić and Lendl, [Prop. 1, p. 3](https://arxiv.org/pdf/1802.08577v1#page=3), universal bound used for certification. -/
public theorem check_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (List V)) (X : Finset V) : check G P X = true ↔ Cover G P ∧ surviving G X =
      P.length + X.card := by
  unfold check Cover surviving count; rw [decide_eq_true_eq, Nat.card_eq_fintype_card]; tauto

/-- **All tight deletions for a proposed cover.** Return exactly the vertex sets whose
component excess equals the number of paths and for which the cover check succeeds.
This finite search is a certificate extractor, not the greedy path algorithm.

Source: Ćustić and Lendl, [Theorem 5, p. 5](https://arxiv.org/pdf/1802.08577v1#page=5), a separator certifies the path count. -/
@[expose] public def tightCuts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (List V)) : Finset (Finset V) := Finset.univ.powerset.filter (fun X => check G P X)

/-- **The greedy cover has a verifiable tight deletion.** Searching all vertex sets for a
certificate cannot return an empty collection when the input intervals represent the graph.

Source: Ćustić and Lendl, [Theorem 5, p. 5](https://arxiv.org/pdf/1802.08577v1#page=5), ordinary path-cover and cutset certificate. -/
public theorem tightCuts_nonempty [Fintype V] [LinearOrder V] [LinearOrder A] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l r : V → A} (model : Model G l r) :
    (tightCuts G (greedy l r Finset.univ)).Nonempty := by
  obtain ⟨ok, ⟨X, eq⟩, _⟩ := greedy_optimal model
  exact ⟨X, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (check_iff ..).mpr ⟨ok, eq⟩⟩⟩

-- Existence of a passing pair on interval graphs is `tightCuts_nonempty`.
/-- **Certificate optimality without intervals.** For a graph on a finite vertex set, with no
interval model assumed, if `check G P X` is true then every path cover has at least `|P|` paths and
no vertex set `Y` has a larger component excess (components after deleting `Y`, minus `|Y|`) than
`X`.

Source: Ćustić and Lendl, [Prop. 1, p. 3](https://arxiv.org/pdf/1802.08577v1#page=3); tightness in the component bound. -/
public theorem optimal_of_check [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : List (List V)} {X : Finset V} (pass : check G P X = true) :
    (∀ Q, Cover G Q → P.length ≤ Q.length) ∧
      ∀ Y : Finset V, (surviving G Y : ℤ) - Y.card ≤ (surviving G X : ℤ) - X.card := by
  obtain ⟨ok, eq⟩ := (check_iff ..).mp pass
  constructor
  · intro Q hQ; have b := separator_bound hQ X; omega
  · intro Y; have b := separator_bound ok Y; omega

end SimpleGraph.IntervalPathCover
