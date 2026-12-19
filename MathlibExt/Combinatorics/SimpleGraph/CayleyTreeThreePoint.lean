/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three marked vertices in a uniform Cayley tree

Choose a simple labeled tree uniformly and fix three distinct labels, in order. Their
paths have a unique common branch point, possibly one of the labels. If its three arm
lengths are $a,b,c$ and $L=a+b+c$, each admissible triple at span $L$ has probability
$(n-3)_{L-2}(L+1)/n^L$, where the subscript is a falling factorial. There are
$(L-1)(L+4)/2$ such ordered triples, including those with one zero arm. The scaled span
has limiting survival function $(1+x^2/2)\exp(-x^2/2)$ on the nonnegative half-line.

The sample space is actual graphs satisfying `IsTree`. A code embeds the marked tripod
and attaches a directed forest rooted at its vertices. Cutting the parent of a new root
and using symmetry between roots counts these forests. Surjectivity of the codes follows
by summing their disjoint cardinalities and using the existing `cayley_formula`. This
also covers the case when the tripod already uses every vertex. The metric comparison
uses walks in the constructed tree and two distance functions on the tripod, extended
constantly over each attached component. The limit follows by bounding the logarithm
of the exact falling-factorial product; it is not a convergence theorem for whole trees.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
[§20.1, printed pp. 445–446](https://www.math.cmu.edu/~af1p/Book.pdf#page=455), for the
uniform labeled-tree model. The three-point law, its span tail and the limit are derived here.
-/

noncomputable section
open Finset Function Filter Topology SimpleGraph
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
namespace MathlibExt.Combinatorics.CayleyTreeThreePoint

private abbrev Forest {V : Type*} (s : Finset V) :=
    {f : V → V // (∀ x ∈ s, f x = x) ∧ ∀ x, ∃ k : ℕ, f^[k] x ∈ s}

private noncomputable instance {V} [Fintype V] (s : Finset V) : Fintype (Forest s) := by
  classical exact Fintype.ofFinite _

private def times {V} [DecidableEq V] {s : Finset V} (f : Forest s) (v : V) := Nat.find (f.2.2 v)

private def root {V} [DecidableEq V] {s : Finset V} (f : Forest s) (v : V) := f.val^[times f v] v

private lemma root_mem {V} [DecidableEq V] {s : Finset V} (f : Forest s) (v : V) : root f v ∈ s :=
    Nat.find_spec (f.2.2 v)

private lemma eq_root {V} [DecidableEq V] {s : Finset V} (f : Forest s) {v : V} {k : ℕ}
    (h : f.val^[k] v ∈ s) : f.val^[k] v = root f v := by
  have le := Nat.find_min' (f.2.2 v) h
  change times f v ≤ k at le
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le le
  rw [e, add_comm, iterate_add_apply]
  exact (show IsFixedPt f.val (root f v) from f.2.1 _ (root_mem f v)).iterate j

private lemma root_self {V} [DecidableEq V] {s : Finset V} (f : Forest s) {v : V} (h : v ∈ s) :
    root f v = v := (eq_root f (k := 0) h).symm

private lemma root_step {V} [DecidableEq V] {s : Finset V} (f : Forest s) (v : V) :
    root f (f.val v) = root f v := by
  have h : f.val^[times f (f.val v) + 1] v = root f (f.val v) := by
    rw [iterate_succ_apply]
    rfl
  exact h.symm.trans (eq_root f (h ▸ root_mem f _))

private lemma hit_before {V} [DecidableEq V] {s : Finset V} (f : Forest s) {v : V} (hv : v ∉ s) :
    times f v = times f (f.val v) + 1 := by
  apply le_antisymm
  · apply Nat.find_min'
    rw [iterate_succ_apply]
    exact root_mem f _
  cases h : times f v with
  | zero =>
    have a := root_mem f v
    unfold root at a
    rw [h] at a
    exact (hv a).elim
  | succ j =>
    apply Nat.succ_le_succ
    apply Nat.find_min'
    rw [← iterate_succ_apply f.val j v]
    have m := root_mem f v
    unfold root at m
    simpa only [h] using m

private def move {V} [DecidableEq V] {s : Finset V} (f : Forest s) (i p : V) :=
    Function.update f.val i p

private lemma unchanged {V} [DecidableEq V] {s : Finset V} (f : Forest s) {i v : V} (p : V) (k : ℕ)
    (avoid : ∀ j < k, f.val^[j] v ≠ i) : (move f i p)^[k] v = f.val^[k] v := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih (fun j h ↦ avoid j (by omega))]
    exact Function.update_of_ne (avoid k (by omega)) ..

-- Cutting one parent creates a root. Linking it back is allowed precisely when the
-- chosen parent belongs to a different rooted component.
private def cut {V} [DecidableEq V] {s : Finset V} (f : Forest s) (i : V) :
    Forest (insert i s) := by
  let g := move f i i
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · simp [g, move]
    · by_cases e : x = i
      · simp [e, g, move]
      · exact (Function.update_of_ne e ..).trans (f.2.1 _ h)
  · intro v
    by_cases hit : ∃ j : ℕ, f.val^[j] v = i
    · classical
      let k := Nat.find hit
      have h := Nat.find_spec hit
      refine ⟨k, ?_⟩
      rw [show g^[k] v = f.val^[k] v from unchanged f i k (fun j hj ↦ Nat.find_min hit hj), h]
      exact mem_insert_self _ _
    · push Not at hit
      refine ⟨times f v, ?_⟩
      rw [show g^[times f v] v = root f v from unchanged f i _ (fun j _ ↦ hit j)]
      exact mem_insert_of_mem (root_mem f v)

private lemma cut_good {V} [DecidableEq V] {s : Finset V} (f : Forest s) {i : V} (hi : i ∉ s) :
    root (cut f i) (f.val i) ≠ i := by
  have avoid (j : ℕ) : f.val^[j] (f.val i) ≠ i := by
    intro h
    have cyc : f.val^[j + 1] i = i := h
    have big := (show IsFixedPt (f.val^[j + 1]) i from cyc).iterate (times f i)
    rw [← iterate_mul] at big
    have le : times f i ≤ (j + 1) * times f i := by
      nlinarith
    have m : f.val^[(j + 1) * times f i] i = root f i := by
      obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le le
      rw [e, add_comm, iterate_add_apply]
      exact (show IsFixedPt f.val (root f i) from f.2.1 _ (root_mem f i)).iterate k
    exact hi ((m.symm.trans big) ▸ root_mem f i)
  have r := root_mem f (f.val i)
  let k := times f (f.val i)
  have h : (cut f i).val^[k] (f.val i) = root f (f.val i) := unchanged f i k (fun j _ ↦ avoid j)
  have z := eq_root (cut f i) (v := f.val i) (k := k) (by rw [h]; exact mem_insert_of_mem r)
  rw [h] at z
  exact fun e ↦ hi ((z.trans e) ▸ r)

private def link {V} [DecidableEq V] {s : Finset V} {i : V} (hi : i ∉ s) (f : Forest (insert i s))
    (p : V) (ok : root f p ≠ i) : Forest s := by
  let g := move f i p
  have root_ne (v : V) (ne : root f v ≠ i) : ∃ k : ℕ, g^[k] v ∈ s := by
    have avoid (j : ℕ) : f.val^[j] v ≠ i := by
      intro e
      have z := eq_root f (v := v) (k := j) (by rw [e]; exact mem_insert_self i s)
      exact ne (z.symm.trans e)
    refine ⟨times f v, ?_⟩
    rw [show g^[times f v] v = root f v from unchanged f p _ (fun j _ ↦ avoid j)]
    exact (mem_insert.mp (root_mem f v)).resolve_left ne
  refine ⟨g, fun x hx ↦ (show g x = x by have ne : x ≠ i := fun e ↦ hi (e ▸ hx); rw [show g x =
      f.val x from Function.update_of_ne ne .., f.2.1 _ (mem_insert_of_mem hx)]), fun v ↦ ?_⟩
  by_cases ne : root f v = i
  · have hit : ∃ k : ℕ, f.val^[k] v = i := ⟨_, ne⟩
    classical
    let k := Nat.find hit
    have e : g^[k] v = i := (unchanged f p k (fun j hj ↦ Nat.find_min hit hj)).trans
        (Nat.find_spec hit)
    obtain ⟨j, hj⟩ := root_ne p ok
    refine ⟨j + (1 + k), ?_⟩
    rw [iterate_add_apply, iterate_add_apply, e]
    simpa [g, move] using hj
  · exact root_ne v ne

private def removeEquiv {V} [DecidableEq V] {s : Finset V} {i : V} (hi : i ∉ s) :
    Forest s ≃ {z : Forest (insert i s) × V // root z.1 z.2 ≠ i} where
  toFun f := ⟨(cut f i, f.val i), cut_good f hi⟩
  invFun z := link hi z.1.1 z.1.2 z.2
  left_inv f := by
    apply Subtype.ext
    funext a
    by_cases e : a = i <;> simp [link, cut, move, e]
  right_inv := by
    rintro ⟨⟨f, p⟩, ok⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext a
      by_cases e : a = i
      · subst a
        exact (show (cut (link hi f p ok) i).val i = i by simp [cut, move]).trans (f.2.1 i
            (mem_insert_self i s)).symm
      · simp [link, cut, move, e, Function.update_of_ne]
    · simp [link, move]

private def relForest {V} {s : Finset V} (e : V ≃ V) (pres : ∀ x, e x ∈ s ↔ x ∈ s) (f : Forest s) :
    Forest s := by
  have back (x) : e.symm x ∈ s ↔ x ∈ s := by
    simpa using (pres (e.symm x)).symm
  let g (x) := e (f.val (e.symm x))
  have it (k : ℕ) (x) : g^[k] x = e (f.val^[k] (e.symm x)) := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      simp [g]
  refine ⟨g, fun x hx ↦ by simp [g, f.2.1 _ ((back _).mpr hx)], fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := f.2.2 (e.symm x)
  exact ⟨k, it k x ▸ (pres _).mpr hk⟩

private lemma rel_root {V} [DecidableEq V] {s : Finset V} (e : V ≃ V) (pres : ∀ x, e x ∈ s ↔
    x ∈ s) (f : Forest s) (x : V) : root (relForest e pres f) (e x) = e (root f x) := by
  have it (k : ℕ) : (relForest e pres f).val^[k] (e x) = e (f.val^[k] x) := by
    induction k with
    | zero =>
      rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      simp [relForest]
  have h := it (times f x)
  have mem : (relForest e pres f).val^[times f x] (e x) ∈ s := by
    rw [h]; exact (pres _).mpr (root_mem f x)
  exact (eq_root _ mem).symm.trans h

-- Symmetry of the terminal root lets us count all admissible links at once.
private lemma forests_step {V} [Fintype V] [DecidableEq V] {s : Finset V} {i : V} (hi : i ∉ s) :
    Fintype.card (Forest s) * (s.card + 1) = Fintype.card (Forest (insert i s)) * Fintype.card V *
    s.card := by
  classical
  let t := insert i s
  let X := Forest t × V
  let dest (z : X) := root z.1 z.2
  let fiber (j : V) := (univ.filter fun z : X ↦ dest z = j).card
  have same (j : V) (hj : j ∈ t) : fiber i = fiber j := by
    let e := Equiv.swap i j
    have ei : i ∈ t := mem_insert_self ..
    have pr (x) : e x ∈ t ↔ x ∈ t := by
      by_cases a : x = i <;> by_cases b : x = j <;> simp [e, Equiv.swap_apply_def, a, b, hj, ei]
    let F (z : X) : X := (relForest e pr z.1, e z.2)
    have inv : Involutive F := by
      rintro ⟨f, p⟩
      apply Prod.ext
      · apply Subtype.ext
        funext x
        simp [F, relForest, e]
      · simp [F, e]
    have m (z : X) : dest (F z) = e (dest z) := rel_root e pr ..
    have cmp (z : X) : (dest (F z) = j) ↔ dest z = i := by
      rw [m, ← show e i = j from Equiv.swap_apply_left .., e.injective.eq_iff]
    unfold fiber
    rw [card_filter, card_filter, ← Equiv.sum_comp (inv.toPerm F) (fun z ↦ if dest z =
      j then 1 else 0)]
    apply sum_congr rfl
    intro z _
    change _ = (if dest (F z) = j then 1 else 0)
    by_cases q : dest z = i <;> simp [cmp, q]
  have sum : (∑ j ∈ t, fiber j) = Fintype.card X := by
    unfold fiber
    simpa [dest, root_mem] using (sum_card_fiberwise_eq_card_filter (s := (univ : Finset X)) (t :=
        t) (g := dest))
  have he := Fintype.card_congr (removeEquiv hi)
  have count : Fintype.card (Forest s) + fiber i = Fintype.card X := by
    rw [he, Fintype.card_subtype]
    change (univ.filter (fun z : X ↦ dest z ≠ i)).card + (univ.filter (fun z : X ↦ dest z =
        i)).card = _
    rw [add_comm, card_filter_add_card_filter_not, card_univ]
  rw [sum_congr rfl (g := fun _ ↦ fiber i) (fun j hj ↦ (same j hj).symm), sum_const,
    nsmul_eq_mul] at sum
  have tc : t.card = s.card + 1 := card_insert_of_notMem hi
  rw [tc] at sum
  change Fintype.card (Forest s) * (s.card + 1) = Fintype.card (Forest t) * Fintype.card V * s.card
  rw [← Fintype.card_prod]
  change _ = Fintype.card X * s.card
  nlinarith only [sum, count, congrArg (·*(s.card + 1)) count]

private lemma forest_card {V} [Fintype V] (s : Finset V) :
    Fintype.card (Forest s) * Fintype.card V = s.card *
        (Fintype.card V) ^ (Fintype.card V - s.card) := by
  classical
  generalize e : Fintype.card V - s.card = k
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases full : s = univ
    · subst s
      have u : Unique (Forest (univ : Finset V)) :=
          ⟨⟨⟨id, fun _ _ ↦ rfl, fun v ↦ ⟨0, mem_univ _⟩⟩⟩, fun f ↦ Subtype.ext (funext (fun x ↦
          f.2.1 _ (mem_univ _)))⟩
      simp [← e]
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra! h
      exact full (eq_univ_of_forall h)
    have st := forests_step hi
    have c := card_insert_of_notMem hi
    have le := card_le_univ (insert i s)
    rw [c] at le
    have spec := ih (Fintype.card V - (s.card + 1)) (by omega) (insert i s) (by rw [c])
    rw [c] at spec
    have exp : k = Fintype.card V - (s.card + 1) + 1 := by
      omega
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < s.card + 1)
    rw [exp, pow_succ]
    calc
      _ = (Fintype.card (Forest s) * (s.card + 1)) * Fintype.card V := by
        ring
         _ = _ := by
           rw [st, spec]
           ring

private def pg {V} {s : Finset V} (f : Forest s) := SimpleGraph.fromRel (fun x y ↦ f.val x = y)

private lemma adj_or {V} {s : Finset V} (f : Forest s) {x y} (e : (pg f).Adj x y) :
    f.val x = y ∨ f.val y = x := e.2

private lemma parent_ne {V} {s : Finset V} (f : Forest s) {x} (hx : x ∉ s) : f.val x ≠ x := by
  classical
  have h := hit_before f hx
  intro e
  rw [e] at h
  omega

private lemma walk_up {V} {s : Finset V} (f : Forest s) (x) (k) : ∃ p :
    (pg f).Walk x (f.val^[k] x), p.length ≤ k := by
  classical
  induction k generalizing x with
  | zero =>
    exact ⟨.nil, le_rfl⟩
  | succ k ih =>
    rw [iterate_succ_apply]
    by_cases e : x = f.val x
    · rw [← e]
      obtain ⟨p, h⟩ := ih x
      exact ⟨p, by omega⟩
    · obtain ⟨p, h⟩ := ih (f.val x)
      exact ⟨.cons (show (pg f).Adj x (f.val x) from ⟨e, Or.inl rfl⟩) p, Nat.succ_le_succ h⟩

private lemma connected {V} {r : V} (f : Forest {r}) : (pg f).Connected := by
  classical
  apply (pg f).connected_iff_exists_forall_reachable.mpr
  refine ⟨r, fun x ↦ ?_⟩
  obtain ⟨p, _⟩ := walk_up f x (times f x)
  have q := p.reachable
  change (pg f).Reachable x (root f x) at q
  rw [mem_singleton.mp (root_mem f x)] at q
  exact q.symm

private lemma lipschitz {V} {G : SimpleGraph V} (conn : G.Connected) (u : V → ℕ) (diff : ∀ i j,
    G.Adj i j → u i ≤ u j + 1) (i j : V) : u i ≤ u j + G.dist i j := by
  obtain ⟨w, hw⟩ := conn.exists_walk_length_eq_dist i j
  rw [← hw]
  clear hw
  induction w with
  | nil =>
    simp
  | cons e w ih =>
    have h := diff _ _ e
    simp only [Walk.length_cons]
    omega

private lemma tree_depth {V} [DecidableEq V] {r : V} (f : Forest {r}) (v : V) :
    (pg f).dist v r = times f v := by
  have zero : times f r = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (f.2.2 r)
      (show f.val^[0] r ∈ {r} from mem_singleton_self _))
  have step (x y : V) (e : (pg f).Adj x y) : times f x ≤ times f y + 1 := by
    rcases adj_or f e with h | h
    · by_cases a : x = r
      · simp [a, zero]
      have t := hit_before f (mt mem_singleton.mp a)
      rw [h] at t
      omega
    · by_cases a : y = r
      · have fx := f.2.1 y (mem_singleton.mpr a)
        exact (e.1 (h.symm.trans fx)).elim
      have t := hit_before f (mt mem_singleton.mp a)
      rw [h] at t
      omega
  have lower := lipschitz (connected f) _ step v r
  rw [zero, zero_add] at lower
  apply le_antisymm _ lower
  obtain ⟨p, h⟩ := walk_up f v (times f v)
  have e := mem_singleton.mp (root_mem f v)
  change f.val^[times f v] v = r at e
  have z := ((pg f).dist_le p).trans h
  rw [e] at z
  exact z

private lemma tree_pg {V} [Finite V] {r : V} (f : Forest {r}) : (pg f).IsTree := by
  classical
  let := Fintype.ofFinite V
  have conn := connected f
  rw [isTree_iff_connected_and_card]
  refine ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  let q (v : V) := s(v, f.val v)
  let U := univ.erase r
  have sub : (pg f).edgeFinset ⊆ U.image q := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have a : (pg f).Adj x y := (pg f).mem_edgeFinset.mp he
      rcases adj_or f a with h | h
      · have ne : x ≠ r := fun eq ↦ a.1 ((f.2.1 x (mem_singleton.mpr eq)).symm.trans h)
        exact mem_image.mpr ⟨x, mem_erase.mpr ⟨ne, mem_univ _⟩, by simp [q, h]⟩
      · have ne : y ≠ r := fun eq ↦ a.1 (h.symm.trans (f.2.1 y (mem_singleton.mpr eq)))
        exact mem_image.mpr ⟨y, mem_erase.mpr ⟨ne, mem_univ _⟩, by simp [q, h, Sym2.eq_swap]⟩
  have h := (card_le_card sub).trans card_image_le
  have u := card_erase_add_one (s := univ) (mem_univ r)
  rw [card_univ] at u
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [(pg f).card_edgeSet]
  change (pg f).edgeFinset.card ≤ (univ.erase r).card at h
  omega

private lemma pg_inj {V} {r : V} : Injective (pg (s := {r})) := by
  classical
  intro f h eq
  apply Subtype.ext
  funext v
  by_cases vr : v = r
  · subst v
    rw [f.2.1 _ (mem_singleton_self _), h.2.1 _ (mem_singleton_self _)]
  · have ne := parent_ne f (mt mem_singleton.mp vr)
    have e : (pg h).Adj v (f.val v) := eq ▸ (show (pg f).Adj v (f.val v) from ⟨ne.symm, Or.inl rfl⟩)
    rcases adj_or h e with a | a
    · exact a.symm
    have times_eq (w) : times f w = times h w := by
      rw [← tree_depth, ← tree_depth, eq]
    have a1 := hit_before f (mt mem_singleton.mp vr)
    rw [times_eq, times_eq (f.val v)] at a1
    by_cases b : f.val v = r
    · have hr := h.2.1 _ (mem_singleton.mpr b)
      exact (ne (a.symm.trans hr).symm).elim
    · have a2 := hit_before h (mt mem_singleton.mp b)
      rw [a] at a2
      omega

private abbrev Tree (n : ℕ) := {G : SimpleGraph (Fin n) // G.IsTree}

private noncomputable instance (n : ℕ) : Fintype (Tree n) := Fintype.ofFinite _

private lemma tree_count {n} (hn : 2 ≤ n) : Fintype.card (Tree n) = n ^ (n - 2) := by
  classical
  have e := cayley_formula hn
  rw [numSpanningTrees_eq_card_trees] at e
  rw [← e, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun G ↦ by simp))

private def img {U V} [Fintype U] (e : U ↪ V) := univ.map e

private lemma mem_img {U V} [Fintype U] (e : U ↪ V) (v) : v ∈ img e ↔ ∃ u, e u = v := by
  simp [img]

private lemma im {U V} [Fintype U] (e : U ↪ V) (u) : e u ∈ img e := (mem_img ..).mpr ⟨_, rfl⟩

private def idx {U V} [Fintype U] (e : U ↪ V) (v : V) (hv : v ∈ img e) :=
    ((mem_img e v).mp hv).choose

private lemma val_idx {U V} [Fintype U] (e : U ↪ V) (v : V) (hv : v ∈ img e) : e (idx e v hv) = v :=
    ((mem_img e v).mp hv).choose_spec

private lemma idx_im {U V} [Fintype U] (e : U ↪ V) (u : U) (h : e u ∈ img e) : idx e (e u) h = u :=
    e.injective (val_idx ..)

private abbrev Ext {U V W} (t : U ↪ V) (m : U ↪ W) := {e : V ↪ W // ∀ i, e (t i) = m i}

private def freeEquiv {U V W} [Fintype U] [DecidableEq V] (t : U ↪ V) (m : U ↪ W) :
    Ext t m ≃ ({v : V // v ∉ img t} ↪ {w : W // w ∉ img m}) := by
  let put (f : {v : V // v ∉ img t} ↪ {w : W // w ∉ img m}) (x : V) := if h :
      x ∈ img t then m (idx t x h) else (f ⟨x, h⟩).val
  have outside (E : Ext t m) (v) (h : v ∉ img t) : E.1 v ∉ img m := by
    intro k
    obtain ⟨i, hi⟩ := (mem_img ..).mp k
    exact h ((mem_img ..).mpr ⟨i, E.val.injective ((E.2 i).trans hi)⟩)
  have inj (f) : Injective (put f) := by
    intro x y h
    by_cases a : x ∈ img t <;> by_cases b :
        y ∈ img t <;> simp only [put, a, b, dite_true, dite_false] at h
    · exact (val_idx t x a).symm.trans ((congrArg t (m.injective h)).trans (val_idx t y b))
    · exact ((f ⟨y, b⟩).2 (h ▸ im m _)).elim
    · exact ((f ⟨x, a⟩).2 (h.symm ▸ im m _)).elim
    · exact congrArg Subtype.val (f.injective (Subtype.ext h))
  refine ⟨fun E ↦ ⟨fun v ↦ ⟨E.val v.val, outside E _ v.2⟩, fun x y h ↦
      Subtype.ext (E.val.injective (congrArg Subtype.val h))⟩, fun f ↦ ⟨⟨put f, inj f⟩, fun i ↦
      by simp [put, im, idx_im]⟩, ?_, ?_⟩
  · intro E
    apply Subtype.ext
    ext x
    by_cases a : x ∈ img t
    · change put _ x = _
      simp only [put, a, dite_true]
      rw [← E.2, val_idx]
    · simp [put, a]
      rfl
  · intro f
    ext x
    change put f x.val = _
    simp [put, x.2]

private lemma ext_card {U V W : Type} [Fintype U] [Fintype V] [Fintype W] (t : U ↪ V) (m : U ↪ W) :
    Nat.card (Ext t m) = (Fintype.card W - Fintype.card U).descFactorial
    (Fintype.card V - Fintype.card U) := by
  classical
  rw [Nat.card_congr (freeEquiv t m), Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  have cmp {X} [Fintype X] [DecidableEq X] (e : U ↪ X) :
      Fintype.card {v : X // v ∉ img e} = Fintype.card X - Fintype.card U := by
    let z : {v : X // v ∉ img e} ≃ ((img e)ᶜ : Finset X) :=
        Equiv.subtypeEquivRight (fun v ↦ mem_compl.symm)
    rw [Fintype.card_congr z, Fintype.card_coe, card_compl]
    simp [img]
  rw [cmp, cmp]

private abbrev S (a b c : ℕ) := Fin (a + b + c + 1)

private def ix {L : ℕ} (j : ℕ) : Fin (L + 1) := ⟨min j L, by omega⟩

private lemma ix_val {L j} (h : j ≤ L) : (ix (L := L) j).val = j := min_eq_left h

private abbrev ok (a b c : ℕ) := 0 < a + b ∧ 0 < a + c ∧ 0 < b + c

private def zpos (a b c : ℕ) := if c = 0 then a else a + b + c

private def tips {a b c : ℕ} (v : ok a b c) : Fin 3 ↪ S a b c := by
  let f : Fin 3 → S a b c := ![ix 0, ix (a + b), ix (zpos a b c)]
  refine ⟨f, ?_⟩
  rcases v with ⟨h₁, h₂, h₃⟩
  intro i j e
  have z := congrArg Fin.val e
  fin_cases i <;> fin_cases j <;> by_cases zc : c = 0 <;> simp [f, ix, zpos, zc] at * <;> omega

-- Number the first-to-second spine from zero to a+b. The remaining positions run
-- from the median towards the third label, with the first such position attached at a.
private def prev {a b c : ℕ} (i : S a b c) : S a b c :=
    ix (if i.val = a + b + 1 then a else i.val - 1)

private lemma prev_lt {a b c : ℕ} (i : S a b c) (h : i.val ≠ 0) : (prev i).val < i.val := by
  unfold prev ix
  split_ifs <;> simp only <;> omega

private lemma iter_zero {a b c : ℕ} (i : S a b c) : ∃ k :
    ℕ, (prev (a := a) (b := b) (c := c))^[k] i = ix 0 := by
  induction i using (measure (fun j : S a b c ↦ j.val)).wf.induction with
  | h i ih =>
    by_cases z : i.val = 0
    · exact ⟨0, Fin.ext (by simpa [ix] using z)⟩
    obtain ⟨k, hk⟩ := ih (prev i) (prev_lt i z)
    exact ⟨k + 1, hk⟩

private def graft {V} [DecidableEq V] {a b c} (E : S a b c ↪ V) (F : Forest (img E)) :
    Forest {E (ix 0)} := by
  let g (x : V) := if h : x ∈ img E then E (prev (idx E x h)) else F.val x
  have atE (i : S a b c) : g (E i) = E (prev i) := by
    simp [g, im, idx_im]
  have inside (j : S a b c) : ∃ k : ℕ, g^[k] (E j) ∈ ({E (ix 0)} : Finset V) := by
    have it (k : ℕ) (x : S a b c) : g^[k] (E x) = E (prev^[k] x) := by
      induction k with
      | zero =>
        rfl
      | succ k ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ih, atE]
    obtain ⟨k, hk⟩ := iter_zero j
    exact ⟨k, by rw [it, hk]; exact mem_singleton_self _⟩
  refine ⟨g, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [mem_singleton.mp hx, atE]
    rfl
  · induction x using (measure (times F)).wf.induction with
    | h x ih =>
      by_cases mem : x ∈ img E
      · obtain ⟨j, rfl⟩ := (mem_img ..).mp mem
        exact inside j
      · have lt := hit_before F mem
        obtain ⟨k, hk⟩ := ih (F.val x) (show times F (F.val x) < times F x by omega)
        exact ⟨k + 1, by rw [iterate_succ_apply, show g x = F.val x by simp [g, mem]]; exact hk⟩

private lemma graft_im {V} [DecidableEq V] {a b c} (E : S a b c ↪ V) (F : Forest (img E))
    (i : S a b c) : (graft E F).val (E i) = E (prev i) := by
  simp [graft, im, idx_im]

private lemma graft_off {V} [DecidableEq V] {a b c} (E : S a b c ↪ V) (F : Forest (img E)) {v}
    (h : v ∉ img E) : (graft E F).val v = F.val v := by
  simp [graft, h]

private def growTree {n a b c} (E : S a b c ↪ Fin n) (F : Forest (img E)) : Tree n :=
    ⟨pg (graft E F), tree_pg _⟩

private def arm {a b c k : ℕ} : S a b c := ix (if k = 0 then a else a + b + k)

private lemma spine_step {a b c j : ℕ} (h : j + 1 ≤ a + b) :
    prev (ix (j + 1) : S a b c) = ix j := by
  apply Fin.ext
  unfold prev ix
  simp only
  split_ifs <;> omega

private lemma arm_step {a b c j : ℕ} (h : j + 1 ≤ c) :
    prev (arm (a := a) (b := b) (c := c) (k := j + 1)) = arm (k := j) := by
  by_cases z : j = 0 <;> apply Fin.ext <;> simp (disch := omega) [arm, prev, ix, z]

private lemma spine_back {a b c} (k j) (hj : j ≤ a + b) (hk : k ≤ j) :
    prev^[k] (ix j : S a b c) = ix (j - k) := by
  induction k generalizing j with
  | zero =>
    simp
  | succ k ih =>
    cases j with
    | zero =>
      omega
    | succ j =>
      rw [iterate_succ_apply, spine_step hj, ih j (by omega) (by omega), Nat.add_sub_add_right]

private lemma arm_back {a b c} (k j) (hj : j ≤ c) (hk : k ≤ j) :
    prev^[k] (arm (a := a) (b := b) (c := c) (k := j)) = arm (k := j - k) := by
  induction k generalizing j with
  | zero =>
    simp
  | succ k ih =>
    cases j with
    | zero =>
      omega
    | succ j =>
      rw [iterate_succ_apply, arm_step hj, ih j (by omega) (by omega), Nat.add_sub_add_right]

private lemma tip2 {a b c} (v : ok a b c) : tips v 2 = arm (k := c) := by
  change ix (zpos a b c) = _
  rfl

private lemma val_it {n a b c} (E : S a b c ↪ Fin n) (F : Forest (img E)) (k) (j : S a b c) :
    (graft E F).val^[k] (E j) = E (prev^[k] j) := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, graft_im]

private lemma separated {V} {r q : V} (f : Forest {r}) (g : Forest {q}) (roots : r =
    q) (graphs : pg f = pg g) : f.val = g.val := by
  classical
  subst q
  exact congrArg Subtype.val (pg_inj graphs)

private abbrev Codes {n a b c} (v : ok a b c) (m : Fin 3 ↪ Fin n) :=
    (E : Ext (tips v) m) × Forest (img E.val)

private def draw {n a b c} {v : ok a b c} {m : Fin 3 ↪ Fin n} (z : Codes v m) : Tree n :=
    growTree z.1.val z.2

-- The paths from the second and third labels back towards the first recover every
-- assigned position. Away from these positions the original forest is unchanged.
private lemma draw_inj {n a b c} (v : ok a b c) (m : Fin 3 ↪ Fin n) :
    Injective (draw (v := v) (m := m)) := by
  rintro ⟨⟨E, em⟩, F⟩ ⟨⟨D, dm⟩, H⟩ eq
  have parents := separated (graft E F) (graft D H) ((em 0).trans (dm 0).symm)
      (congrArg Subtype.val eq)
  have paths (k) (j : Fin 3) : E (prev^[k] (tips v j)) = D (prev^[k] (tips v j)) := by
    rw [← val_it E F, ← val_it D H, parents, em, dm]
  have same : E = D := by
    apply Function.Embedding.ext
    intro j
    have lim := j.isLt
    by_cases old : j.val ≤ a + b
    · have e := paths (a + b - j.val) 1
      change E (prev^[_] (ix (a + b))) = D (prev^[_] (ix (a + b))) at e
      rw [spine_back _ _ le_rfl (by omega)] at e
      have u : (ix (L := a + b + c) (a + b - (a + b - j.val))) = j :=
          Fin.ext (by change min _ _ = j.val; omega)
      rwa [u] at e
    · have e := paths (a + b + c - j.val) 2
      rw [tip2, arm_back _ _ le_rfl (by omega)] at e
      have u : (arm (a := a) (b := b) (c := c) (k := c - (a + b + c - j.val))) = j := by
        apply Fin.ext
        unfold arm ix
        simp only
        split_ifs <;> omega
      rwa [u] at e
  subst D
  suffices F = H by subst H; rfl
  apply Subtype.ext
  funext x
  by_cases h : x ∈ img E
  · rw [F.2.1 x h, H.2.1 x h]
  · have z := congrFun parents x
    simpa [graft_off _ _ h] using z

-- Distance from each end of the spine, pulled back through the forest attachment.
private def hA {a b c} (j : S a b c) := if j.val ≤ a + b then j.val else a + (j.val - (a + b))

private def hB {a b c} (j : S a b c) :=
    if j.val ≤ a + b then a + b - j.val else b + (j.val - (a + b))

private lemma oneA {a b c} (j : S a b c) : hA j ≤ hA (prev j) + 1 ∧ hA (prev j) ≤ hA j + 1 := by
  have := j.isLt
  unfold hA prev ix
  simp only
  split_ifs <;> omega

private lemma oneB {a b c} (j : S a b c) : hB j ≤ hB (prev j) + 1 ∧ hB (prev j) ≤ hB j + 1 := by
  have := j.isLt
  unfold hB prev ix
  simp only
  split_ifs <;> omega

private lemma along {n a b c} (E : S a b c ↪ Fin n) (F : Forest (img E)) (h : S a b c →
    ℕ) (step : ∀ j, h j ≤ h (prev j) + 1 ∧ h (prev j) ≤ h j + 1) (i j :
    S a b c) : h i ≤ h j + (growTree E F).val.dist (E i) (E j) := by
  let proj (x : Fin n) := idx E (root F x) (root_mem F x)
  have atE (i) : proj (E i) = i := by
    apply E.injective
    exact (val_idx ..).trans (root_self F (im E i))
  have near (x) : h (proj x) ≤ h (proj ((graft E F).val x)) + 1 ∧ h (proj ((graft E F).val x)) ≤
      h (proj x) + 1 := by
    by_cases hx : x ∈ img E
    · obtain ⟨t, rfl⟩ := (mem_img ..).mp hx
      simpa only [graft_im, atE] using step t
    · rw [graft_off E F hx]
      have eq : proj (F.val x) = proj x := by
        apply E.injective
        exact (val_idx ..).trans ((root_step F x).trans (val_idx ..).symm)
      simp [eq]
  have diff (x y) (e : (pg (graft E F)).Adj x y) : h (proj x) ≤ h (proj y) + 1 := by
    rcases adj_or _ e with eq | eq
    · exact eq ▸ (near x).1
    · exact eq ▸ (near y).2
  have z := lipschitz (tree_pg (graft E F)).connected (fun x ↦ h (proj x)) diff (E i) (E j)
  simpa only [growTree, atE] using z

private lemma dist_up {n a b c} (E : S a b c ↪ Fin n) (F : Forest (img E)) (k) {i j : S a b c}
    (eq : prev^[k] i = j) : (growTree E F).val.dist (E i) (E j) ≤ k := by
  obtain ⟨p, h⟩ := walk_up (graft E F) (E i) k
  have u := (pg (graft E F)).dist_le p |>.trans h
  rw [val_it, eq] at u
  exact u

private lemma metric {n a b c} (v : ok a b c) (m : Fin 3 ↪ Fin n) (z : Codes v m) :
    (draw z).val.dist (m 0) (m 1) = a + b ∧ (draw z).val.dist (m 0) (m 2) = a + c ∧
        (draw z).val.dist (m 1) (m 2) = b + c := by
  obtain ⟨⟨E, em⟩, F⟩ := z
  let G := (growTree E F).val
  let mid := E (ix a)
  have conn : G.Connected := (growTree E F).2.connected
  have p0 : E (ix 0) = m 0 := em 0
  have p1 : E (ix (a + b)) = m 1 := em 1
  have p2 : E (arm (k := c)) = m 2 := by
    rw [← tip2 v]
    exact em 2
  have d0 : G.dist mid (m 0) ≤ a := by
    rw [← p0]
    apply dist_up
    rw [spine_back _ _ (by omega) le_rfl, Nat.sub_self]
  have d1 : G.dist (m 1) mid ≤ b := by
    rw [← p1]
    apply dist_up
    rw [spine_back _ _ le_rfl (by omega), Nat.add_sub_cancel]
  have d2 : G.dist (m 2) mid ≤ c := by
    rw [← p2]
    apply dist_up
    rw [arm_back _ _ le_rfl le_rfl, Nat.sub_self]
    rfl
  have upper0 := conn.dist_triangle (u := m 0) (v := mid) (w := m 1)
  have upper1 := conn.dist_triangle (u := m 0) (v := mid) (w := m 2)
  have upper2 := conn.dist_triangle (u := m 1) (v := mid) (w := m 2)
  rw [G.dist_comm (u := mid) (v := m 0)] at d0
  rw [G.dist_comm (u := m 1) (v := mid)] at d1
  rw [G.dist_comm (u := m 2) (v := mid)] at d2
  rw [G.dist_comm (u := m 1) (v := mid)] at upper2
  have l0 := along E F hA oneA (ix (a + b)) (ix 0)
  have l1 := along E F hA oneA (arm (k := c)) (ix 0)
  have l2 := along E F hB oneB (arm (k := c)) (ix (a + b))
  rw [p1, p0, G.dist_comm] at l0
  rw [p2, p0, G.dist_comm] at l1
  rw [p2, p1, G.dist_comm] at l2
  change G.dist _ _ = _ ∧ G.dist _ _ = _ ∧ G.dist _ _ = _
  change _ ≤ _ + G.dist _ _ at l0 l1 l2
  simp [hA, hB, arm, ix] at l0 l1 l2
  split_ifs at * <;> omega

private lemma code_size {n a b c} (v : ok a b c) (m : Fin 3 ↪ Fin n) (hn : 3 ≤ n) (fit : a + b +
    c < n) :
    (Nat.card (Codes v m) : ℝ) / (Fintype.card (Tree n) : ℝ) = ((n - 3).descFactorial (a + b +
        c - 2) : ℝ) * (a + b + c + 1 : ℕ) / ((n : ℝ) ^ (a + b + c)) := by
  classical
  let L := a + b + c
  have l2 : 2 ≤ L := by
    rcases v with ⟨_, _, _⟩
    unfold L
    omega
  have count (E : Ext (tips v) m) : Fintype.card (Forest (img E.1)) * n = (L + 1) * n ^ (n - (L +
      1)) := by
    simpa [img, L] using forest_card (img E.1)
  let := Fintype.ofFinite (Ext (tips v) m)
  have num : Nat.card (Codes v m) * n = (n - 3).descFactorial (L - 2) * ((L + 1) * n ^ (n - (L +
      1))) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, sum_mul]
    simp_rw [count]
    rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ext_card]
    simp [L]
  have numR : (Nat.card (Codes v m) : ℝ) * n = ((n - 3).descFactorial (L - 2) : ℝ) * (L + 1 : ℕ) *
      (n : ℝ) ^ (n - (L + 1)) := by
    rw [mul_assoc]
    exact_mod_cast num
  rw [tree_count (by omega)]
  change _/↑(n ^ (n - 2)) = _ / (n : ℝ) ^ L
  push_cast
  have N : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  apply (div_eq_div_iff (pow_ne_zero _ N) (pow_ne_zero _ N)).mpr
  have poweq : (n : ℝ) ^ (n - (L + 1)) * (n : ℝ) ^ (L - 1) = (n : ℝ) ^ (n - 2) := by
    rw [← pow_add]
    congr 1
    change L < n at fit
    omega
  rw [show (n : ℝ) ^ L = (n : ℝ) ^ (L - 1) * n by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
    ← poweq]
  push_cast at numR
  have eqL : (L : ℝ) = (a : ℝ) + b + c := by
    simp [L]
  linear_combination (n : ℝ) ^ (L - 1) * numR + (n : ℝ) ^ (L - 1) * (n : ℝ) ^ (n - (L + 1)) *
      ((n - 3).descFactorial (L - 2) : ℝ) * eqL

-- A shape of total length l is indexed by the spine length j+1 and the position of
-- the median on it. If the whole tripod is this spine, both ends are excluded.
private def row (l j : ℕ) := if j + 1 = l then Ico 1 (j + 1) else range (j + 2)

private def shapes (l : ℕ) := (range l).sigma (row l)

private abbrev Idx := (_ : ℕ) × ℕ

private lemma admiss {l} {u : Idx} (h : u ∈ shapes l) :
    ok u.2 (u.1 + 1 - u.2) (l - (u.1 + 1)) ∧ u.2 ≤ u.1 + 1 ∧ u.1 + 1 ≤ l := by
  obtain ⟨j, a⟩ := u
  change (⟨j, a⟩ : Idx) ∈ (range l).sigma (row l) at h
  simp only [mem_sigma, mem_range, row] at h
  change ok a (j + 1 - a) (l - (j + 1)) ∧ a ≤ j + 1 ∧ j + 1 ≤ l
  split_ifs at h <;> simp only [mem_Ico, mem_range] at h <;> unfold ok <;> omega

private lemma pack {a b c} (v : ok a b c) : (⟨a + b - 1, a⟩ : Idx) ∈ shapes (a + b + c) := by
  rcases v with ⟨_, _, _⟩
  simp only [shapes, mem_sigma, mem_range, row]
  split_ifs <;> simp [mem_Ico] <;> omega

private lemma shape_count (l : ℕ) (hl : 2 ≤ l) : 2 * (shapes l).card = (l - 1) * (l + 4) := by
  have sum (j : ℕ) : 2 * (∑ k ∈ range j, (k + 2)) = j * (j + 3) := by
    induction j with
    | zero =>
      simp
    | succ j ih =>
      rw [sum_range_succ, Nat.mul_add, ih]
      ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [shapes, card_sigma, sum_range_succ]
  have last : (row (j + 1) j).card = j := by
    simp [row]
  have early (k) (hk : k ∈ range j) : (row (j + 1) k).card = k + 2 := by
    have := mem_range.mp hk
    unfold row
    rw [ite_eq_right (by omega), card_range]
  rw [last, sum_congr rfl early, Nat.mul_add, sum]
  simp
  ring

private def q (n l : ℕ) : ℝ := ((n - 3).descFactorial (l - 2) : ℝ) / (n : ℝ) ^ (l - 2)

private def mass (n l : ℕ) : ℝ := ((n - 3).descFactorial (l - 2) : ℝ) * (l + 1 : ℕ) / (n : ℝ) ^ l

private def tail (n l : ℕ) : ℝ := q n l * (1 + (l - 2 : ℝ) * (l + 3 : ℝ) / (2 * n))

private lemma qstep {n l} (hl : 2 ≤ l) (hn : l < n) :
    q n (l + 1) = q n l * (1 - (l + 1 : ℝ) / n) := by
  unfold q
  rw [show l + 1 - 2 = l - 2 + 1 by omega, Nat.descFactorial_succ, pow_succ, show n - 3 - (l - 2) =
    n - (l + 1) by omega]
  push_cast [Nat.cast_sub (show l + 1 ≤ n by omega)]
  have N : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  field_simp

private lemma tel {n l} (hl : 2 ≤ l) (hn : l < n) :
    tail n l - tail n (l + 1) = (shapes l).card * mass n l := by
  have s : 2 * ((shapes l).card : ℝ) = ((l : ℝ) - 1) * (l + 4) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ l)]
    exact_mod_cast shape_count l hl
  have m : mass n l = q n l * (l + 1 : ℝ) / (n : ℝ) ^ 2 := by
    unfold mass q
    push_cast
    rw [show (n : ℝ) ^ l = (n : ℝ) ^ (l - 2) * (n : ℝ) ^ 2 by rw [← pow_add, Nat.sub_add_cancel hl]]
    ring
  unfold tail
  rw [qstep hl hn, m]
  push_cast
  have N : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  field_simp
  linear_combination - (q n l * (l + 1)) * s

private lemma tail_end {n} (hn : 3 ≤ n) : tail n n = 0 := by
  have e : (n - 3).descFactorial (n - 2) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  simp [tail, q, e]

private lemma sum_mass {n l} (hn : 3 ≤ n) (hl : 2 ≤ l) (le : l ≤ n) :
    ∑ j ∈ range (n - l), (shapes (l + j)).card * mass n (l + j) = tail n l := by
  generalize e : n - l = k
  induction k generalizing l with
  | zero =>
    have eq : l = n := by
      omega
    subst l
    simp [tail_end hn]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [add_zero]
    have shift (j : ℕ) : l + (j + 1) = l + 1 + j := by
      omega
    rw [sum_congr rfl (fun j _ ↦ congrArg (fun u ↦ ((shapes u).card : ℝ) * mass n u) (shift j)),
      ih (l := l + 1) (by omega) (by omega) (by omega)]
    linarith only [tel hl (by omega : l < n)]

private def A {l} (u : shapes l) := u.val.2

private def B {l} (u : shapes l) := u.val.1 + 1 - u.val.2

private def C {l} (u : shapes l) := l - (u.val.1 + 1)

private lemma valid {l} (u : shapes l) : ok (A u) (B u) (C u) := (admiss u.2).1

private lemma span_shape {l} (u : shapes l) : A u + B u + C u = l := by
  obtain ⟨_, h, j⟩ := admiss u.2
  unfold A B C
  omega

private lemma ab_shape {l} (u : shapes l) : A u + B u = u.val.1 + 1 := by
  have h := (admiss u.2).2.1
  unfold A B
  omega

private abbrev Family {n} (m : Fin 3 ↪ Fin n) :=
    (j : Fin (n - 2)) × (u : shapes (2 + j.val)) × Codes (valid u) m

private def render {n} {m : Fin 3 ↪ Fin n} (z : Family m) : Tree n := draw z.2.2

private lemma render_inj {n} (m : Fin 3 ↪ Fin n) : Injective (render (m := m)) := by
  rintro ⟨j, u, z⟩ ⟨k, v, t⟩ e
  have p := metric (valid u) m z
  have q := metric (valid v) m t
  change draw z = draw t at e
  rw [e] at p
  obtain ⟨p₀, p₁, p₂⟩ := p
  obtain ⟨q₀, q₁, q₂⟩ := q
  have s := span_shape u
  have r := span_shape v
  have jv : j = k := Fin.ext (by omega)
  subst k
  have uv : u = v := by
    apply Subtype.ext
    obtain ⟨x, y⟩ := u
    obtain ⟨x', y'⟩ := v
    apply Sigma.ext
    · have h := ab_shape (⟨x, y⟩ : shapes _)
      have h' := ab_shape (⟨x', y'⟩ : shapes _)
      omega
    · apply heq_of_eq
      change A (⟨x, y⟩ : shapes _) = A (⟨x', y'⟩ : shapes _)
      omega
  subst v
  rw [draw_inj _ _ e]

private lemma per_size {n} (hn : 3 ≤ n) (m : Fin 3 ↪ Fin n) (j : Fin (n - 2)) (u : shapes (2 +
    j.val)) :
    (Nat.card (Codes (valid u) m) : ℝ) = mass n (2 + j.val) * (Fintype.card (Tree n) : ℝ) := by
  have sum := span_shape u
  have e := code_size (valid u) m hn (by have h := j.isLt; omega)
  change _ = mass n (A u + B u + C u) at e
  rw [sum] at e
  have h : (Fintype.card (Tree n) : ℝ) ≠ 0 := by
    rw [tree_count (by omega)]
    positivity
  exact (div_eq_iff h).mp e

-- The telescope accounts for the whole Cayley count, so the injection is onto.
private lemma card_family {n} (hn : 3 ≤ n) (m : Fin 3 ↪ Fin n) :
    Nat.card (Family m) = Fintype.card (Tree n) := by
  classical
  let D := (Fintype.card (Tree n) : ℝ)
  have total := sum_mass hn (l := 2) (by decide) (by omega)
  have endp : tail n 2 = 1 := by
    simp [tail, q, Nat.descFactorial_zero]
  rw [endp] at total
  let := fun {l} (u : shapes l) ↦ Fintype.ofFinite (Ext (tips (valid u)) m)
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  push_cast
  have row (j : Fin (n - 2)) : (Fintype.card ((u : shapes (2 + j.val)) × Codes (valid u) m) : ℝ) =
      (shapes (2 + j.val)).card * (mass n (2 + j.val) * D) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    simp_rw [← Nat.card_eq_fintype_card, per_size hn m]
    simp [D]
  simp_rw [row]
  simp_rw [← mul_assoc]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun j ↦ ((shapes (2 + j)).card : ℝ) * mass n (2 + j)),
    total, one_mul]

private lemma onto {n} (hn : 3 ≤ n) (m : Fin 3 ↪ Fin n) : Surjective (render (m := m)) := by
  classical
  let := Fintype.ofFinite (Family m)
  apply (Fintype.bijective_iff_injective_and_card _).mpr ⟨render_inj m,
      by simpa [← Nat.card_eq_fintype_card] using card_family hn m⟩ |>.surjective

private def Event {n} (m : Fin 3 ↪ Fin n) (a b c : ℕ) (G : Tree n) :=
    G.val.dist (m 0) (m 1) = a + b ∧ G.val.dist (m 0) (m 2) = a + c ∧ G.val.dist (m 1) (m 2) = b + c

private lemma atom_count {n a b c} (hn : 3 ≤ n) (v : ok a b c) (m : Fin 3 ↪ Fin n) :
    Nat.card {G : Tree n // Event m a b c G} = Nat.card (Codes v m) := by
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective (fun z : Codes v m ↦ (⟨draw z, metric v m z⟩ : {G : Tree n //
      Event m a b c G}))
  constructor
  · intro x y e
    exact draw_inj v m (congrArg Subtype.val e)
  · rintro ⟨G, h⟩
    obtain ⟨⟨j, u, z⟩, hz⟩ := onto hn m G
    change draw z = G at hz
    obtain ⟨p, q, r⟩ := metric (valid u) m z
    rw [hz] at p q r
    obtain ⟨d, e, f⟩ := h
    have ea : a = A u := by
      omega
    have eb : b = B u := by
      omega
    have ec : c = C u := by
      omega
    subst a
    subst b
    subst c
    exact ⟨z, Subtype.ext hz⟩

/-- **Three pair distances for an ordered set of marks.** This tests only that the graph
distances are $a+b$, $a+c$ and $b+c$. It does not test that the graph is a tree. On a tree
these are the distances along three arms meeting at a median, possibly at one of the marks.

Source: derived here for the uniform tree of Frieze–Karoński,
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
@[expose] public def hasArms {n} (m : Fin 3 ↪ Fin n) (a b c : ℕ) (G : SimpleGraph (Fin n)) :=
  G.dist (m 0) (m 1) = a + b ∧ G.dist (m 0) (m 2) = a + c ∧ G.dist (m 1) (m 2) = b + c

/-- **Uniform Cayley-tree probability.** Count simple labeled trees satisfying an event
and divide by the number of labeled trees, not the number of unlabelled shapes. On a
nonempty label set this is a probability; on an empty label set there are no trees and
the quotient is zero even for the whole event.

Source: Frieze–Karoński,
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455), for the model. -/
public def probability {n} (P : SimpleGraph (Fin n) → Prop) :=
  (Nat.card {G : SimpleGraph (Fin n) // G.IsTree ∧ P G} : ℝ) /
    Nat.card {G : SimpleGraph (Fin n) // G.IsTree}

private lemma prob_tree {n} (P : SimpleGraph (Fin n) → Prop) :
    probability P = (Nat.card {G : Tree n // P G.val} : ℝ) / Fintype.card (Tree n) := by
  unfold probability
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (p := SimpleGraph.IsTree) (q :=
    P)).symm, Nat.card_eq_fintype_card (α := Tree n)]

/-- **Exact three-point law.** Fix three distinct labels in a uniform tree on $n\ge3$ vertices.
For nonnegative arms $a,b,c$ with positive pair sums and $L=a+b+c<n$, the probability
of that ordered triple is $(n-3)_{L-2}(L+1)/n^L$, with a falling factorial. One arm
may be zero, in which case the median is a marked label.

Source: derived here for Frieze–Karoński's
[§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem three_point {n a b c : ℕ} (m : Fin 3 ↪ Fin n) (hn : 3 ≤ n)
    (hab : 0 < a + b) (hac : 0 < a + c) (hbc : 0 < b + c) (fit : a + b + c < n) :
    probability (hasArms m a b c) =
      ((n - 3).descFactorial (a + b + c - 2) : ℝ) * ((a + b + c + 1 : ℕ) : ℝ) /
        (n : ℝ) ^ (a + b + c) := by
  rw [prob_tree]
  change (Nat.card {G : Tree n // Event m a b c G} : ℝ) / _ = _
  rw [atom_count hn ⟨hab, hac, hbc⟩ m]
  exact code_size _ m hn fit

/-- **Span of the three marked vertices.** Half the sum of the three pair distances
counts each edge of the minimal connecting subtree exactly once in a tree.

Source: derived here for Frieze–Karoński's
[§20.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
@[expose] public def span {n} (m : Fin 3 ↪ Fin n) (G : SimpleGraph (Fin n)) :=
  (G.dist (m 0) (m 1) + G.dist (m 0) (m 2) + G.dist (m 1) (m 2)) / 2

private lemma span_draw {n l} (m : Fin 3 ↪ Fin n) (u : shapes l) (z : Codes (valid u) m) :
    span m (draw z).val = l := by
  obtain ⟨a, b, c⟩ := metric (valid u) m z
  have := span_shape u
  unfold span
  omega

private lemma spectrum {n} (m : Fin 3 ↪ Fin n) (hn : 3 ≤ n) (P : ℕ → Prop) [DecidablePred P] :
    probability (fun G ↦ P (span m G)) = ∑ j ∈ range (n - 2), if P (2 + j) then (shapes (2 +
        j)).card * mass n (2 + j) else 0 := by
  classical
  let D := (Fintype.card (Tree n) : ℝ)
  let e := Equiv.ofBijective (render (m := m)) ⟨render_inj m, onto hn m⟩
  let := fun {l} (u : shapes l) ↦ Fintype.ofFinite (Ext (tips (valid u)) m)
  have per (j : Fin (n - 2)) (u : shapes (2 + j.val)) :
      (∑ z : Codes (valid u) m, if P (span m (draw z).1) then (1 : ℝ) else 0) = (if P (2 +
      j.val) then mass n (2 + j.val) * D else 0) := by
    simp_rw [span_draw]
    rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, per_size hn m]
    split_ifs <;> ring
  have block (j : Fin (n - 2)) : (∑ z : ((u : shapes (2 + j.val)) × Codes (valid u) m),
      if P (span m (draw z.2).1) then (1 : ℝ) else 0) = (if P (2 + j.val) then (shapes (2 +
      j.val)).card * mass n (2 + j.val) else 0) * D := by
    rw [Fintype.sum_sigma]
    simp_rw [per j]
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    split_ifs <;> ring
  rw [prob_tree, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Nat.cast_sum]
  push_cast
  have total : (∑ x : Tree n, if P (span m x.1) then (1 : ℝ) else 0) = (∑ z : Family m,
      if P (span m (render z).1) then 1 else 0) := (Equiv.sum_comp e (fun x ↦
      if P (span m x.1) then (1 : ℝ) else 0)).symm
  apply (div_eq_iff (by rw [tree_count (by omega)]; positivity)).mpr
  rw [total, Fintype.sum_sigma]
  change (∑ j : Fin (n - 2), ∑ z : ((u : shapes (2 + j.val)) × Codes (valid u) m),
      if P (span m (draw z.2).1) then (1 : ℝ) else 0) = _
  simp_rw [block]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun j ↦ if P (2 + j) then ((shapes (2 + j)).card : ℝ) *
    mass n (2 + j) else 0)]

/-- **Exact three-label span tail.** Fix three distinct marks in a uniform tree on $n\ge3$
labels. For $2\le l\le n$ the probability of span at least $l$ is
$(n-3)_{l-2}\bigl(1+(l-2)(l+3)/(2n)\bigr)/n^{l-2}$, with a falling factorial. It is zero
at $l=n$.

Source: derived here for the model of Frieze–Karoński,
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem span_tail {n l} (m : Fin 3 ↪ Fin n) (hn : 3 ≤ n) (hl : 2 ≤ l) (le : l ≤ n) :
    probability (fun G ↦ l ≤ span m G) =
      ((n - 3).descFactorial (l - 2) : ℝ) / (n : ℝ) ^ (l - 2) *
        (1 + (l - 2 : ℝ) * (l + 3 : ℝ) / (2 * n)) := by
  change probability _ = tail n l
  rw [spectrum m hn (fun k ↦ l ≤ k), show n - 2 = (l - 2) + (n - l) by omega, sum_range_add]
  have z : (∑ j ∈ range (l - 2), if l ≤ 2 + j then (shapes (2 + j)).card * mass n (2 + j) else 0) =
      0 := sum_eq_zero (fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega))
  rw [z, zero_add, ← sum_mass hn hl le]
  apply sum_congr rfl
  intro j _
  rw [ite_eq_left (by omega), show 2 + (l - 2 + j) = l + j by omega]

private lemma span_atom {n l} (m : Fin 3 ↪ Fin n) (hn : 3 ≤ n) (hl : 2 ≤ l) (fit : l < n) :
    probability (fun G ↦ span m G = l) = (shapes l).card * mass n l := by
  rw [spectrum m hn (fun k ↦ k = l), sum_eq_single (l - 2)]
  · rw [show 2 + (l - 2) = l by omega, ite_eq_left rfl]
  · intro j _ ne
    rw [ite_eq_right (by omega)]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

/-- **Uniform arms conditional on the span.** At a possible span $2\le l<n$, each ordered triple of
nonnegative arms summing to $l$ with all pair sums positive has conditional probability
$2/((l-1)(l+4))$. This includes triples with one zero arm. No conditional law is asserted
at an impossible span.

Source: derived here for Frieze–Karoński
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem conditional_arms {n a b c l} (m : Fin 3 ↪ Fin n) (hn : 3 ≤ n)
    (hab : 0 < a + b) (hac : 0 < a + c) (hbc : 0 < b + c) (sum : a + b + c = l) (fit : l < n) :
    probability (fun G ↦ hasArms m a b c G ∧ span m G = l) / probability (fun G ↦ span m G = l) =
      2 / ((l - 1 : ℝ) * (l + 4 : ℝ)) := by
  have eq (G : SimpleGraph (Fin n)) : hasArms m a b c G ∧ span m G = l ↔ hasArms m a b c G := by
    refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
    obtain ⟨d, e, f⟩ := h
    unfold span
    omega
  have hl : 2 ≤ l := by
    omega
  rw [funext (fun G ↦ propext (eq G)), three_point m hn hab hac hbc (by omega),
    span_atom m hn hl fit]
  change mass n (a + b + c) / _ = _
  rw [sum]
  have pos : 0 < mass n l := by
    unfold mass
    have p := (Nat.descFactorial_pos (n := n - 3) (k := l - 2)).mpr (by omega)
    positivity
  have card : (shapes l).card ≠ 0 := (card_pos.mpr (show (shapes l).Nonempty from ⟨_,
      sum ▸ pack ⟨hab, hac, hbc⟩⟩)).ne'
  have s := shape_count l hl
  have id : 2 * ((shapes l).card : ℝ) = ((l : ℝ) - 1) * (l + 4) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ l)]
    exact_mod_cast s
  rw [← id]
  field_simp

private lemma between_unique {V} {G : SimpleGraph V} (h : G.IsTree) {x y z w : V} (hz : G.dist x z +
    G.dist z y = G.dist x y) (hw : G.dist x w + G.dist w y = G.dist x y) (same :
    G.dist x z = G.dist x w) : z = w := by
  obtain ⟨p, lp⟩ := h.connected.exists_walk_length_eq_dist x z
  obtain ⟨q, lq⟩ := h.connected.exists_walk_length_eq_dist z y
  obtain ⟨t, lt⟩ := h.connected.exists_walk_length_eq_dist x w
  obtain ⟨u, lu⟩ := h.connected.exists_walk_length_eq_dist w y
  have paths := (h.isAcyclic.subsingleton_path x y).elim (⟨p.append q,
      (p.append q).isPath_of_length_eq_dist (by simp [lp, lq, hz])⟩ : G.Path x y) ⟨t.append u,
      (t.append u).isPath_of_length_eq_dist (by simp [lt, lu, hw])⟩
  have eq := congrArg (fun a : G.Path x y ↦ a.val.getVert p.length) paths
  simpa [Walk.getVert_append, lp, lt, same] using eq

/-- **The marked median exists and is unique.** Every realization of the three-point
law has an actual vertex at the stated arm distances: it is on all three geodesics.
The fixed ordered marks and the realized tree determine the median; all three of its
distances to those marks are specified. A triple of distances alone does not name a label.

Source: derived here for the model in Frieze–Karoński
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem median_unique {n a b c} (m : Fin 3 ↪ Fin n) (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (tree : G.IsTree) (meas : hasArms m a b c G) :
    ∃! u, G.dist u (m 0) = a ∧ G.dist u (m 1) = b ∧ G.dist u (m 2) = c := by
  obtain ⟨⟨j, t, ⟨⟨E, em⟩, F⟩⟩, eq⟩ := onto hn m ⟨G, tree⟩
  have tag := congrArg Subtype.val eq
  change (growTree E F).val = G at tag
  have mt := metric (valid t) m ⟨⟨E, em⟩, F⟩
  change hasArms m (A t) (B t) (C t) (growTree E F).val at mt
  rw [tag] at mt
  obtain ⟨da, db, dc⟩ := meas
  obtain ⟨ha, hb, hc⟩ := mt
  have ua : a = A t := by
    omega
  have ub : b = B t := by
    omega
  have uc : c = C t := by
    omega
  subst a
  subst b
  subst c
  let mid := E (ix (A t))
  have d0 : G.dist mid (m 0) ≤ A t := by
    rw [← tag, ← em 0]
    apply dist_up
    change prev^[_] (ix (A t)) = ix 0
    rw [spine_back _ _ (by omega) le_rfl, Nat.sub_self]
  have d1 : G.dist (m 1) mid ≤ B t := by
    rw [← tag, ← em 1]
    apply dist_up
    change prev^[_] (ix (A t + B t)) = ix (A t)
    rw [spine_back _ _ le_rfl (by omega), Nat.add_sub_cancel]
  have d2 : G.dist (m 2) mid ≤ C t := by
    rw [← tag, ← em 2]
    apply dist_up
    rw [tip2, arm_back _ _ le_rfl le_rfl, Nat.sub_self]
    rfl
  have tri := tree.connected.dist_triangle (u := m 0) (v := mid) (w := m 1)
  have trj := tree.connected.dist_triangle (u := m 0) (v := mid) (w := m 2)
  rw [G.dist_comm (u := m 0) (v := mid), G.dist_comm (u := mid) (v := m 1)] at tri
  rw [G.dist_comm (u := m 0) (v := mid), G.dist_comm (u := mid) (v := m 2)] at trj
  have h0 : G.dist mid (m 0) = A t := by
    omega
  have h1 : G.dist mid (m 1) = B t := by
    rw [G.dist_comm]
    omega
  refine ⟨mid, ⟨h0, h1, by rw [G.dist_comm]; omega⟩, ?_⟩
  rintro w ⟨w0, w1, _⟩
  apply between_unique tree (x := m 0) (y := m 1) <;> simp [G.dist_comm (u := m 0) (v := w),
      G.dist_comm (u := m 0) (v := mid), w0, w1, h0, h1, ha]

private def hazard (n l : ℕ) : ℝ := (l - 2 : ℝ) * (l + 3) / (2 * n)

private def term (n j : ℕ) : ℝ := (j + 3 : ℝ) / n

private lemma sum_terms {n l} (hl : 2 ≤ l) : ∑ j ∈ range (l - 2), term n j = hazard n l := by
  have eq (k : ℕ) : 2 * (∑ j ∈ range k, (j + 3 : ℝ)) = k * (k + 5) := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  unfold term hazard
  rw [← sum_div]
  have s := eq (l - 2)
  rw [Nat.cast_sub hl] at s
  push_cast at s
  have row : (∑ j ∈ range (l - 2), (j + 3 : ℝ)) = ((l : ℝ) - 2) * (l + 3) / 2 := by
    linarith only [s]
  rw [row]
  ring

private lemma prod_terms {n k} (hk : k + 2 ≤ n) : q n (k + 2) = ∏ j ∈ range k, (1 - term n j) := by
  induction k with
  | zero =>
    simp [q]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, qstep (by omega) (by omega), ih (by omega),
      prod_range_succ]
    unfold term
    push_cast
    ring

private lemma log_bounds {n l : ℕ} (hl : 2 ≤ l) (hn : l ≤ n) (small : (l : ℝ) / n ≤ 1 / 2) :
    -(1 + 2 * ((l : ℝ) / n)) * hazard n l ≤ Real.log (q n l) ∧ Real.log (q n l) ≤ -hazard n l := by
  have N : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have bound (j) (hj : j ∈ range (l - 2)) : 0 ≤ term n j ∧ term n j ≤ (l : ℝ) / n := by
    have h := mem_range.mp hj
    unfold term
    refine ⟨by positivity, div_le_div_of_nonneg_right ?_ N.le⟩
    exact_mod_cast (show j + 3 ≤ l by omega)
  have pos (j) (hj : j ∈ range (l - 2)) : 0 < 1 - term n j := by
    linarith [(bound j hj).2]
  have p := prod_terms (n := n) (k := l - 2) (by omega)
  rw [Nat.sub_add_cancel hl] at p
  rw [p, Real.log_prod (fun j hj ↦ (pos j hj).ne'), ← sum_terms hl, Finset.mul_sum,
    ← sum_neg_distrib]
  constructor
  · apply sum_le_sum
    intro j hj
    let u := term n j
    let v := (l : ℝ) / n
    obtain ⟨hu, huv⟩ := bound j hj
    have hpos := pos j hj
    have h := Real.one_sub_inv_le_log_of_pos hpos
    apply le_trans _ h
    change 0 < 1 - u at hpos
    change 0 ≤ u at hu
    change u ≤ v at huv
    change v ≤ 1 / 2 at small
    have aux : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp [hpos.ne']
      ring
    change - (1 + 2 * v) * u ≤ 1 - (1 - u)⁻¹
    rw [show 1 - (1 - u)⁻¹ = -((1 - u)⁻¹ - 1) by ring, aux, neg_mul, neg_le_neg_iff]
    apply (div_le_iff₀ hpos).mpr
    have h2 : 0 ≤ v * (1 - 2 * u) := mul_nonneg (hu.trans huv) (by linarith)
    nlinarith only [mul_nonneg (sub_nonneg.mpr huv) hu, mul_nonneg hu h2]
  · apply sum_le_sum
    intro j hj
    linarith only [Real.log_le_sub_one_of_pos (pos j hj)]

private lemma tail_limit {N K : ℕ → ℕ} {x : ℝ} (large : Tendsto N atTop atTop) (low : ∀ᶠ n in atTop,
    2 ≤ K n) (scaled : Tendsto (fun n ↦ (K n : ℝ) / Real.sqrt (N n)) atTop (𝓝 x)) : Tendsto (fun n ↦
    tail (N n) (K n)) atTop (𝓝 ((1 + x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)))) := by
  have Ntop : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp large
  have rt := Real.tendsto_sqrt_atTop.comp Ntop
  have inv : Tendsto (fun n ↦ (Real.sqrt (N n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp rt
  have small : Tendsto (fun n ↦ (K n : ℝ) / N n) atTop (𝓝 0) := by
    have h := scaled.mul inv
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards with n
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg _),
      div_eq_mul_inv]
  have bad := scaled.sub (inv.const_mul 2)
  have good := scaled.add (inv.const_mul 3)
  norm_num at bad good
  have haz : Tendsto (fun n ↦ hazard (N n) (K n)) atTop (𝓝 (x ^ 2 / 2)) := by
    have h := (bad.mul good).div_const 2
    rw [← sq] at h
    apply h.congr'
    filter_upwards with n
    unfold hazard
    simp only [div_eq_mul_inv]
    rw [show ∀ a b r : ℝ, (a * r - 2 * r) * (b * r + 3 * r) = (a - 2) * (b + 3) * (r *
      r) by intros; ring, ← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have eventual : ∀ᶠ n in atTop, 2 ≤ K n ∧ K n < N n ∧ (K n : ℝ) / N n ≤ 1 / 2 := by
    filter_upwards [large.eventually_gt_atTop 0, low, small.eventually_lt_const
        (by norm_num : (0 : ℝ) < 1 / 2)] with n hN hK hs
    have pos : (0 : ℝ) < N n := by
      exact_mod_cast hN
    refine ⟨hK, ?_, hs.le⟩
    have h := (div_lt_iff₀ pos).mp hs
    exact_mod_cast (show (K n : ℝ) < N n by linarith)
  have logs : Tendsto (fun n ↦ Real.log (q (N n) (K n))) atTop (𝓝 (-(x ^ 2 / 2))) := by
    have lo := (((tendsto_const_nhds (x := (1 : ℝ))).add (small.const_mul 2)).neg).mul haz
    norm_num at lo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo haz.neg _ _ <;>
        filter_upwards [eventual] with n hn
    · nlinarith only [(log_bounds hn.1 hn.2.1.le hn.2.2).1]
    · exact (log_bounds hn.1 hn.2.1.le hn.2.2).2
  have e := ((Real.continuous_exp.tendsto _).comp logs).mul ((tendsto_const_nhds (x :=
      (1 : ℝ))).add haz)
  rw [mul_comm (Real.exp _)] at e
  apply e.congr'
  filter_upwards [eventual] with n hn
  have pos : 0 < q (N n) (K n) := by
    unfold q
    have h := (Nat.descFactorial_pos (n := N n - 3) (k := K n - 2)).mpr (by omega)
    have nz : 0 < N n := by
      omega
    positivity
  change Real.exp (Real.log _) * (1 + hazard _ _) = _
  rw [Real.exp_log pos]
  rfl

/-- **Chi-four limit for the three-label span.** With three arbitrarily chosen distinct
labels on $n+3$ vertices, the probability that the connecting subtree has at least
$x\sqrt{n+3}$ edges tends to $(1+x²/2)\exp(-x²/2)$ for every $x\ge0$. The shift by
three only ensures that the marked labels exist at every index. This is a single
span statistic, not convergence of the entire tree as a metric space.

Source: derived here for the uniform Cayley model in Frieze–Karoński,
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem span_limit (m : (n : ℕ) → Fin 3 ↪ Fin (n + 3)) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ probability (fun G ↦ x * Real.sqrt (n + 3 : ℝ) ≤ span (m n) G))
      atTop (𝓝 ((1 + x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)))) := by
  let N (n : ℕ) := n + 3
  let K (n : ℕ) := max 2 ⌈x * Real.sqrt (N n : ℝ)⌉₊
  have large : Tendsto N atTop atTop :=
      tendsto_atTop.mpr (fun k ↦ (eventually_ge_atTop k).mono (fun n h ↦ by dsimp [N]; omega))
  have rt := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  have inv : Tendsto (fun n ↦ (Real.sqrt (N n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp rt
  have scaled : Tendsto (fun n ↦ (K n : ℝ) / Real.sqrt (N n)) atTop (𝓝 x) := by
    have up := (tendsto_const_nhds (x := x)).add (inv.const_mul 3)
    norm_num at up
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up _ _ <;>
        filter_upwards with n
    · have pos : 0 < Real.sqrt (N n : ℝ) := by
        dsimp [N]
        positivity
      apply (le_div_iff₀ pos).mpr
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    · have pos : 0 < Real.sqrt (N n : ℝ) := by
        dsimp [N]
        positivity
      apply (div_le_iff₀ pos).mpr
      have b := Nat.ceil_lt_add_one (mul_nonneg hx pos.le)
      have h : ((K n : ℕ) : ℝ) ≤ x * Real.sqrt (N n) + 3 := by
        unfold K
        push_cast
        apply max_le <;> nlinarith [mul_nonneg hx pos.le]
      field_simp
      linarith
  have valid := tail_limit large (Eventually.of_forall (fun n ↦ le_max_left 2 _)) scaled
  have small := scaled.mul inv
  norm_num at small
  have le : ∀ᶠ n in atTop, K n ≤ N n := by
    filter_upwards [small.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n h
    change _ / _ * _⁻¹ < 1 at h
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg _),
      ← div_eq_mul_inv] at h
    have pos : (0 : ℝ) < N n := by
      dsimp [N]
      positivity
    have hk : (K n : ℝ) ≤ N n := by
      linarith [(div_lt_iff₀ pos).mp h]
    exact_mod_cast hk
  apply valid.congr'
  filter_upwards [le] with n h
  have eq (G : SimpleGraph (Fin (n + 3))) (tree : G.IsTree) :
      K n ≤ span (m n) G ↔ x * Real.sqrt (n + 3 : ℝ) ≤ span (m n) G := by
    have H := onto (n := n + 3) (by omega) (m n) ⟨G, tree⟩
    obtain ⟨⟨j, u, z⟩, e⟩ := H
    have q := span_draw (m n) u z
    change draw z = ⟨G, tree⟩ at e
    rw [e] at q
    change span (m n) G = 2 + j.val at q
    have b : 2 ≤ span (m n) G := by
      omega
    simp only [K, max_le_iff, b, true_and, Nat.ceil_le]
    simp [N]
  have congrP : probability (fun G ↦ K n ≤ span (m n) G) = probability (fun G ↦ x * Real.sqrt (n +
      3 : ℝ) ≤ span (m n) G) := by
    unfold probability
    congr 2
    apply congrArg Nat.card
    congr 1
    funext G
    apply propext
    exact and_congr_right (fun tr ↦ eq G tr)
  exact (span_tail (m n) (by omega) (le_max_left ..) h).symm.trans congrP

/-- **Support of the metric law.** The three distances determine one admissible
ordered triple of arm lengths. Its sum is strictly less than the vertex count;
no event outside these cases receives mass.

Source: derived here for Frieze–Karoński,
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem arm_support {n} (m : Fin 3 ↪ Fin n) (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (h : G.IsTree) :
    ∃! t : ℕ × ℕ × ℕ, 0 < t.1 + t.2.1 ∧ 0 < t.1 + t.2.2 ∧ 0 < t.2.1 + t.2.2 ∧
      t.1 + t.2.1 + t.2.2 < n ∧ hasArms m t.1 t.2.1 t.2.2 G := by
  obtain ⟨⟨j, u, z⟩, eq⟩ := onto hn m ⟨G, h⟩
  have met := metric (valid u) m z
  change draw z = ⟨G, h⟩ at eq
  rw [eq] at met
  have ⟨h₁, h₂, h₃⟩ := valid u
  have len := span_shape u
  have fit := j.isLt
  change hasArms m (A u) (B u) (C u) G at met
  refine ⟨(A u, B u, C u), ⟨h₁, h₂, h₃, by change A u + B u + C u < n; omega, met⟩, ?_⟩
  rintro ⟨a, b, c⟩ ⟨_, _, _, _, d, e, f⟩
  obtain ⟨p, q, r⟩ := met
  dsimp only at d e f p q r
  apply Prod.ext
  · change a = A u
    omega
  · apply Prod.ext <;> dsimp only <;> omega

/-- **Size of an event in the labeled tree space.** Multiplying the probability by
Cayley's tree count gives the number of actual simple graphs in the event.

Source: the Cayley model of Frieze–Karoński
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455);
the total number of labeled trees is given by `cayley_formula`. -/
public theorem event_count {n : ℕ} (hn : 2 ≤ n) (P : SimpleGraph (Fin n) → Prop) :
    (Nat.card {G : SimpleGraph (Fin n) // G.IsTree ∧ P G} : ℝ) =
      probability P * (n : ℝ) ^ (n - 2) := by
  unfold probability
  change _ = _ / ((Nat.card (Tree n)) : ℝ) * _
  rw [Nat.card_eq_fintype_card (α := Tree n), tree_count hn, Nat.cast_pow,
    div_mul_cancel₀ _ (by positivity)]

/-- **Exact span mass.** For $2\le l<n$, multiply the mass of any one admissible
arm triple by $(l-1)(l+4)/2$. This treats a marked branch point as a genuine case.

Source: derived here for Frieze–Karoński
[§20.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=455). -/
public theorem span_probability {n l : ℕ} (m : Fin 3 ↪ Fin n) (hn : 3 ≤ n)
    (hl : 2 ≤ l) (fit : l < n) :
    probability (fun G ↦ span m G = l) = ((l - 1 : ℝ) * (l + 4) / 2) *
      (((n - 3).descFactorial (l - 2) : ℝ) * (l + 1 : ℝ) / (n : ℝ) ^ l) := by
  have card : 2 * ((shapes l).card : ℝ) = ((l : ℝ) - 1) * (l + 4) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ l)]
    exact_mod_cast shape_count l hl
  rw [span_atom m hn hl fit, ← card]
  unfold mass
  push_cast
  ring

end MathlibExt.Combinatorics.CayleyTreeThreePoint
