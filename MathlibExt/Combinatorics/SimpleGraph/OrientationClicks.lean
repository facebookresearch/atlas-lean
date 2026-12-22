/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Sublattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Source-to-sink flips of acyclic orientations

Each legal click reverses every edge incident with one source. Along an initially directed
edge the counts at its endpoints differ by zero or one. The whole count vector, not just
its sum, determines whether a schedule can be realized.
-/
namespace SimpleGraph.Click
open Finset
variable {V : Type*} {G : SimpleGraph V} {D H K : Digraph V}

/-- **Source of an orientation.** No arc enters this vertex. An isolated vertex is both
a source and a sink and may be clicked without changing the orientation.

Source: Macauley and Mortveit, [*On Enumeration of Conjugacy Classes of Coxeter Elements*, pp. 2–3](https://arxiv.org/pdf/0711.1140v2#page=3), for clicks at positive-degree sources. Isolated no-op clicks are allowed here. -/
@[expose] public def Source (D : Digraph V) (a : V) : Prop := ∀ u, ¬ D.Adj u a

/-- **Reversal at a vertex.** Swap the direction of every incident arc, keeping every
other arc unchanged. This is a legal click only when the vertex is a source.

Source: Propp, [*Lattice structure for orientations of graphs*, EJC 32(4), #P4.26 (2025), §1,
pp. 1,
3–4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=3),
credits Pretzel (1986) for reachability at fixed flow differences and traces the maximal-vertex
move to Mosesian. Reversing every arc turns a sink push-down into a source click. -/
@[expose] public def flip [DecidableEq V] (D : Digraph V) (a : V) : Digraph V where
  Adj x y := if x = a ∨ y = a then D.Adj y x else D.Adj x y

/-- **Legal click word.** Read the word from the head: each named vertex is a source at
that moment. The word records its actual multiplicities, and its endpoint is part of the
relation. The empty word leaves the orientation unchanged.

Source: Propp, [*Lattice structure for orientations of graphs*, EJC 32(4), #P4.26 (2025), §1,
pp. 1,
3–4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=3),
credits Pretzel (1986) for reachability at fixed flow differences and traces the maximal-vertex
move to Mosesian. Reversing every arc turns a sink push-down into a source click. Macauley and
Mortveit, [pp. 2–3](https://arxiv.org/pdf/0711.1140v2#page=3), use positive-degree sources; the
isolated-vertex convention here also allows a no-op. -/
public inductive Trace [DecidableEq V] : Digraph V → List V → Digraph V → Prop
  | nil (D : Digraph V) : Trace D [] D
  | cons {D H : Digraph V} {a : V} {l : List V} :
      Source D a → Trace (flip D a) l H → Trace D (a :: l) H

variable {a : V} {l m : List V}

private lemma orient_flip [DecidableEq V] (h : G.IsOrientation D.Adj) (a : V) :
    G.IsOrientation (flip D a).Adj := by
  constructor
  · intro u v arc; by_cases edge : u = a ∨ v = a
    · exact (h.1 _ _ (by simpa [flip, edge] using arc)).symm
    · exact h.1 _ _ (by simpa [flip, edge] using arc)
  · intro u v adj; have opts := h.2 u v adj
    by_cases edge : u = a ∨ v = a <;>
      simp only [flip, or_comm (a := v = a), edge, ↓reduceIte] <;> tauto
private lemma acyclic_flip [Finite V] [DecidableEq V] (h : D.IsAcyclic) (src : Source D a) :
    (flip D a).IsAcyclic := by
  let _ := Fintype.ofFinite V
  obtain ⟨σ, order⟩ := h.exists_isTopologicalOrder
  let height (v : V) := if v = a then Fintype.card V else (σ v).val
  apply Digraph.isAcyclic_iff_wellFounded.mpr
  apply Subrelation.wf (r := InvImage (· < ·) height) _ (InvImage.wf _ Nat.lt_wfRel.wf)
  intro u v arc; change height u < height v
  by_cases hu : u = a
  · subst u; exact (src _ (by simpa [flip] using arc)).elim
  · by_cases hv : v = a
    · simp [height, hu, hv]
    · have old : D.Adj u v := by simpa [flip, hu, hv] using arc
      simpa [height, hu, hv] using order old

private lemma trace_append [DecidableEq V] (w : Trace D l H) (z : Trace H m K) :
    Trace D (l ++ m) K := by
  induction w with
  | nil => exact z
  | cons h _ ih => exact .cons h (ih z)
private lemma end_props [Finite V] [DecidableEq V] (w : Trace D l H) (h : G.IsOrientation D.Adj)
    (dag : D.IsAcyclic) :
    G.IsOrientation H.Adj ∧ H.IsAcyclic := by
  induction w with
  | nil => exact ⟨h, dag⟩
  | cons src _ ih => exact ih (orient_flip h _) (acyclic_flip dag src)

open scoped Classical in
private noncomputable def bit (D : Digraph V) (u v : V) : ℤ := if D.Adj u v then 1 else 0

open scoped Classical in
/-- **Edge equations for click counts.** On each ordered adjacent pair $u,v$, the final
forward indicator minus the initial one equals $c(v)-c(u)$. Adding a constant to every
vertex does not change these equations.

Source: J. Propp, [*Lattice structure for orientations of graphs*, §2, Propositions 6 and 8, p. 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=10),
for integer differences of heights at fixed circulation; here
positive height counts source clicks. -/
@[expose] public def Fits (G : SimpleGraph V) (D H : Digraph V) (c : V → ℤ) : Prop :=
  ∀ u v, G.Adj u v →
  (if H.Adj u v then (1 : ℤ) else 0) = (if D.Adj u v then 1 else 0) + c v - c u

private lemma fitting {c : V → ℤ} : Fits G D H c ↔
    ∀ u v, G.Adj u v → bit H u v = bit D u v + c v - c u := Iff.rfl
private lemma bit_bd (D : Digraph V) (u v : V) : 0 ≤ bit D u v ∧ bit D u v ≤ 1 := by
  unfold bit; split <;> simp
private lemma equal_of_bits (d : G.IsOrientation D.Adj) (h : G.IsOrientation H.Adj)
    (bits : ∀ u v, G.Adj u v → bit D u v = bit H u v) : D = H := by
  ext u v; by_cases adj : G.Adj u v
  · have eq := bits u v adj; unfold bit at eq; split at eq <;> split at eq <;> simp_all
  · exact iff_of_false (fun e => adj (d.1 u v e)) (fun e => adj (h.1 u v e))
private lemma one_step [DecidableEq V] (d : G.IsOrientation D.Adj) (src : Source D a) :
    Fits G D (flip D a) (fun v => if v = a then 1 else 0) := by
  intro u v adj; have ne := adj.ne; have choices := d.2 u v adj
  rcases choices with ⟨uv, vu⟩ | ⟨vu, uv⟩ <;> by_cases hu : u = a <;> by_cases hv : v = a <;>
    simp_all [flip, Source]
private lemma cons_count [DecidableEq V] (a v : V) (l : List V) :
    ((a :: l).count v : ℤ) = l.count v + (if v = a then 1 else 0) := by
  by_cases eq : v = a <;> simp [eq, Ne.symm]

private lemma trace_fits [DecidableEq V] (w : Trace D l H) (d : G.IsOrientation D.Adj) :
    Fits G D H (fun v => l.count v) := by
  induction w with
  | nil => intro u v _; simp
  | @cons D H a l src _ ih =>
    have first := (fitting.mp (one_step d src)); have tail := fitting.mp (ih (orient_flip d a))
    apply fitting.mpr; intro u v adj; have f := first u v adj; have t := tail u v adj
    rw [cons_count, cons_count]; omega

private lemma step_counts {c : V → ℕ} (d : G.IsOrientation D.Adj)
    (fit : Fits G D H (fun v => (c v : ℤ)))
    {u v : V} (arrow : D.Adj u v) : c v ≤ c u := by
  have eq := fitting.mp fit u v (d.1 u v arrow); have one : bit D u v = 1 := by simp [bit, arrow]
  have bd := bit_bd H u v; omega

private lemma realize [Finite V] [DecidableEq V] (d : G.IsOrientation D.Adj) (dag : D.IsAcyclic)
    (h : G.IsOrientation H.Adj) (c : V → ℕ) (fit : Fits G D H (fun v => c v)) :
    ∃ l, Trace D l H ∧ ∀ v, l.count v = c v := by
  classical
  let _ := Fintype.ofFinite V
  induction htotal : ∑ v, c v using Nat.strong_induction_on generalizing D c with
  | ind total ih =>
    by_cases active : ∃ v, 0 < c v
    · obtain ⟨a, pos, minimal⟩ :=
        (Digraph.isAcyclic_iff_wellFounded.mp dag).has_min {v | 0 < c v} active
      change 0 < c a at pos
      have src : Source D a := fun u e => minimal u (pos.trans_le (step_counts d fit e)) e
      let rem := Function.update c a (c a - 1)
      have decr (v : V) : (rem v : ℤ) + (if v = a then 1 else 0) = c v := by
        by_cases eq : v = a
        · subst v; simp [rem]; omega
        · simp [rem, eq]
      have less : (∑ v, rem v) < total := by
        rw [← htotal, ← add_sum_erase _ c (mem_univ a), ← add_sum_erase _ rem (mem_univ a)]
        have same : ∑ v ∈ univ.erase a, rem v = ∑ v ∈ univ.erase a, c v :=
          sum_congr rfl fun v hv => Function.update_of_ne (ne_of_mem_erase hv) ..
        rw [same]; simp only [rem, Function.update_self]; omega
      have after : Fits G (flip D a) H (fun v => rem v) := by
        apply fitting.mpr; intro u v adj
        have f := fitting.mp (one_step d src) u v adj; have t := fitting.mp fit u v adj
        have eu := decr u; have ev := decr v; omega
      obtain ⟨l, path, counts⟩ := ih _ less (orient_flip d a) (acyclic_flip dag src) rem after rfl
      refine ⟨a :: l, .cons src path, fun v => ?_⟩
      have eq := cons_count a v l; have ev := decr v; rw [counts] at eq; omega
    · push Not at active; have zero (v) : c v = 0 := Nat.eq_zero_of_le_zero (active v)
      have eq : D = H :=
        equal_of_bits d h (fun u v adj => by simpa [zero] using (fitting.mp fit u v adj).symm)
      subst H; exact ⟨[], .nil _, by simp [zero]⟩

/-- **Realizability of prescribed click multiplicities.** From an acyclic orientation
of a finite graph one can click each vertex $c(v)$ times, ending at a specified orientation,
exactly when the nonnegative counts satisfy the edge equations. No connectivity is required.
The target need not be assumed acyclic separately.

Source: Propp, [§2, Propositions 14–16, p. 12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=12), for height changes and admissible moves. This is the source-click count formulation for acyclic orientations. -/
public theorem prescribed_counts [Finite V] [DecidableEq V] (d : G.IsOrientation D.Adj)
    (dag : D.IsAcyclic)
    (h : G.IsOrientation H.Adj) (c : V → ℕ) :
    (∃ l, Trace D l H ∧ ∀ v, l.count v = c v) ↔ Fits G D H (fun v => c v) := by
  refine ⟨?_, realize d dag h c⟩; rintro ⟨l, path, count⟩
  simpa only [count] using trace_fits path d

open scoped Classical in
/-- **Forward-edge count along a graph walk.** Count the steps pointing in the direction
of traversal. On a closed walk of length $k$, the usual signed circulation is twice this
number minus $k$, so equality of the forward counts is equivalent to equality of circulations.

Source: Macauley and Mortveit, [*Posets from admissible Coxeter sequences*, §4, Theorem 4.1, p.
11](https://arxiv.org/pdf/0910.4376v2#page=11), give the cycle invariant for acyclic
orientations and credit Pretzel (1986). See Propp, [§1, p.
3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=3), for
forward minus backward edges. -/
@[expose] public noncomputable def forward (D : Digraph V) {u v : V} : G.Walk u v → ℤ
  | .nil => 0
  | @SimpleGraph.Walk.cons _ _ x y _ _ p => (if D.Adj x y then 1 else 0) + forward D p

private lemma sum_append (D : Digraph V) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    forward D (p.append q) = forward D p + forward D q := by
  induction p with
  | nil => simp [forward]
  | cons _ _ ih => simp only [Walk.cons_append, forward, ih, add_assoc]

private lemma difference {c : V → ℤ} (h : Fits G D H c) {u v : V} (p : G.Walk u v) :
    forward H p - forward D p = c v - c u := by
  induction p with
  | nil => simp [forward]
  | @cons u w v edge tail ih =>
    change bit H u w + forward H tail - (bit D u w + forward D tail) = _
    have := fitting.mp h u w edge; omega

private lemma of_closed (conn : G.Connected) (r : V)
    (all : ∀ p : G.Walk r r, forward H p = forward D p) :
    ∃ c : V → ℤ, Fits G D H c := by
  classical
  let path (v : V) : G.Walk r v := (conn r v).some
  let c (v : V) := forward H (path v) - forward D (path v)
  refine ⟨c, fitting.mpr ?_⟩; intro u v adj; let back := (path v).reverse
  have left := all ((path u).append (.cons adj back)); have right := all ((path v).append back)
  rw [sum_append, sum_append] at left right
  change forward H (path u) + (bit H u v + forward H back) =
    forward D (path u) + (bit D u v + forward D back) at left
  dsimp only [c]; omega

private lemma normalize [Finite V] [Nonempty V] {c : V → ℤ} (h : Fits G D H c) :
    ∃ k : V → ℕ, (∃ a, k a = 0) ∧ Fits G D H (fun v => k v) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨a, _, least'⟩ := exists_min_image univ c univ_nonempty
  have least (v) := least' v (mem_univ v)
  let k (v : V) := (c v - c a).toNat
  have lift (v) : (k v : ℤ) = c v - c a := Int.toNat_of_nonneg (sub_nonneg.mpr (least v))
  refine ⟨k, ⟨a, by simp [k]⟩, fitting.mpr ?_⟩; intro u v edge
  rw [lift, lift]; have := fitting.mp h u v edge; omega

/-- **Closed-walk criterion for click equivalence.** Two orientations of a finite connected
graph, the first acyclic, are joined by legal source-to-sink clicks precisely when their
circulations agree on every closed walk based at one prescribed vertex. Thus the directed
reachability relation on acyclic orientations is symmetric, not merely its symmetric closure.

Source: Macauley and Mortveit, [*Posets from admissible Coxeter sequences*, §4, Theorem 4.1, p.
11](https://arxiv.org/pdf/0910.4376v2#page=11), give the cycle invariant for acyclic
orientations and credit Pretzel (1986). Propp, [*Lattice structure for orientations of graphs*,
EJC 32(4), #P4.26 (2025), §1, pp. 1,
3–4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=3),
credits Pretzel (1986) for reachability at fixed flow differences and traces the maximal-vertex
move to Mosesian. Reversing every arc turns a sink push-down into a source click. Integrating
edge differences gives the based closed-walk version here. -/
public theorem closed_walk_iff [Finite V] [DecidableEq V] (conn : G.Connected) (r : V)
    (d : G.IsOrientation D.Adj) (dag : D.IsAcyclic) (h : G.IsOrientation H.Adj) :
    (∃ l, Trace D l H) ↔ ∀ p : G.Walk r r, forward H p = forward D p := by
  constructor
  · rintro ⟨l, path⟩ p; have := difference (trace_fits path d) p; omega
  · intro all; obtain ⟨c, fit⟩ := of_closed conn r all; have : Nonempty V := ⟨r⟩
    obtain ⟨k, _, fits⟩ := normalize fit
    obtain ⟨l, path, _⟩ := realize d dag h k fits; exact ⟨l, path⟩

private lemma shift (conn : G.Connected) {c k : V → ℤ} (f : Fits G D H c) (g : Fits G D H k)
    (r v : V) : k v = c v + (k r - c r) := by
  obtain ⟨p⟩ := conn r v; have one := difference f p; have two := difference g p; omega

private lemma count_sum [Fintype V] [DecidableEq V] (l : List V) : ∑ v, l.count v = l.length := by
  simpa using (Multiset.sum_count_eq_card (s := Finset.univ) (m := (l : Multiset V))
    (fun v _ => Finset.mem_univ v))

/-- **Exact click counts and length spectrum in one class.** On a finite connected graph there
is a unique nonnegative potential with minimum zero satisfying the endpoint equations. Every
legal word between the two orientations has this count vector plus a common nonnegative integer,
and every such vector occurs. Consequently the exact lengths are the sum of the normalized
counts plus multiples of the number of vertices. This describes directed, source-only schedules.

Source: Propp, [Theorem 1, p. 4, and Propositions 6, 8, 11, 14–17, pp.
10–12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=10),
for normalized heights, their lattice and its elementary moves. Propp, [Example 19, p. 13 and
Propositions 24–25, p.
18](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=18),
obtains the sharp $N(N-1)/2$ path-reversal bound by pushing sinks down. Reverse all arcs to use
source clicks. The exact progression of all lengths follows here from the normalized count
vector and the ability to add a common complete round. -/
public theorem length_spectrum [Fintype V] [DecidableEq V] (conn : G.Connected)
    (d : G.IsOrientation D.Adj) (dag : D.IsAcyclic) (reachable : ∃ l, Trace D l H) :
    ∃ c : V → ℕ, (∃ r, c r = 0) ∧ Fits G D H (fun v => c v) ∧
      (∀ b : V → ℕ, (∃ l, Trace D l H ∧ ∀ v, l.count v = b v) ↔ ∃ k : ℕ, ∀ v, b v = c v + k) ∧
      (∀ n : ℕ, (∃ l, Trace D l H ∧ l.length = n) ↔
        ∃ k : ℕ, n = (∑ v, c v) + Fintype.card V * k) := by
  classical
  obtain ⟨l, path⟩ := reachable; have : Nonempty V := conn.nonempty
  obtain ⟨c, ⟨r, zero⟩, fit⟩ := normalize (trace_fits path d)
  have ori := (end_props path d dag).1
  have all (b : V → ℕ) :
      (∃ l, Trace D l H ∧ ∀ v, l.count v = b v) ↔ ∃ k : ℕ, ∀ v, b v = c v + k := by
    rw [prescribed_counts d dag ori]; constructor
    · intro g; refine ⟨b r, fun v => ?_⟩; have eq := shift conn fit g r v; rw [zero] at eq; omega
    · rintro ⟨k, eq⟩; apply fitting.mpr; intro u v adj
      have t := fitting.mp fit u v adj; rw [eq u, eq v]; omega
  refine ⟨c, ⟨r, zero⟩, fit, all, fun n => ?_⟩; constructor
  · rintro ⟨w, sched, rfl⟩; obtain ⟨k, eq⟩ := (all (fun i => w.count i)).mp ⟨w, sched, fun _ => rfl⟩
    exact ⟨k, by rw [← count_sum]; simp_rw [eq]; simp [sum_add_distrib]⟩
  · rintro ⟨k, rfl⟩; obtain ⟨w, sched, counts⟩ := (all (fun v => c v + k)).mpr ⟨k, fun _ => rfl⟩
    exact ⟨w, sched, by rw [← count_sum]; simp_rw [counts]; simp [sum_add_distrib]⟩

private lemma forward_bounds (D : Digraph V) {u v : V} (p : G.Walk u v) :
    0 ≤ forward D p ∧ forward D p ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp [forward]
  | @cons x y z e p ih =>
    change 0 ≤ bit D x y + forward D p ∧ bit D x y + forward D p ≤ ↑(p.length + 1)
    have := bit_bd D x y; omega

/-- **Root-avoiding click bound.** In a finite connected graph, if the root is never clicked,
the number of clicks
at $v$ is at most the number of backward edges of *every* walk from the root to $v$ in
the initial orientation. In particular the word length is at most the sum of the ordinary
graph distances from the root, independently of the source choices.

Source: Macauley and Mortveit, [*On Enumeration of Conjugacy Classes of Coxeter Elements*,
Proposition 11 and Corollary 2, p. 8](https://arxiv.org/pdf/0711.1140v2#page=8), give one
representative with the prescribed sole source in every class of a connected graph. The stated
distance-sum certificate follows here by integrating click-count differences. -/
public theorem root_avoiding_bound [Fintype V] [DecidableEq V] (conn : G.Connected) (r : V)
    (d : G.IsOrientation D.Adj) (w : Trace D l H) (skip : r ∉ l) :
    (∀ (v : V) (p : G.Walk r v), forward D p + l.count v ≤ (p.length : ℤ)) ∧
    l.length ≤ ∑ v, G.dist r v := by
  have bound (v : V) (p : G.Walk r v) : forward D p + l.count v ≤ (p.length : ℤ) := by
    have eq := difference (trace_fits w d) p; rw [List.count_eq_zero.mpr skip] at eq
    have b := forward_bounds H p; omega
  refine ⟨bound, ?_⟩; rw [← count_sum]; apply sum_le_sum; intro v _
  obtain ⟨p, len⟩ := conn.exists_walk_length_eq_dist r v; have le := bound v p
  have pos := (forward_bounds D p).1; omega

private lemma unique_source_of_terminal [Finite V] (r : V) (acyc : H.IsAcyclic)
    (terminal : ∀ a, Source H a → a = r) : ∀ a, Source H a ↔ a = r := by
  classical
  obtain ⟨x, _, minimal⟩ :=
    (Digraph.isAcyclic_iff_wellFounded.mp acyc).has_min Set.univ
      (show (Set.univ : Set V).Nonempty from ⟨r, trivial⟩)
  have src : Source H x := fun v => minimal v trivial
  exact fun a => ⟨terminal a, fun e => (e.trans (terminal x src).symm) ▸ src⟩

private lemma terminal_exists [Finite V] [DecidableEq V] (conn : G.Connected) (r : V)
    (d : G.IsOrientation D.Adj) (dag : D.IsAcyclic) :
    ∃ H l, Trace D l H ∧ r ∉ l ∧ ∀ a, Source H a ↔ a = r := by
  classical
  let _ := Fintype.ofFinite V
  let n := ∑ v, G.dist r v
  let possible (k : ℕ) := ∃ (H : Digraph V) (l : List V), Trace D l H ∧ r ∉ l ∧ l.length = k
  let lengths := (range (n + 1)).filter possible
  have nz : lengths.Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), D, [], .nil D, by simp, rfl⟩⟩
  obtain ⟨H, l, trace, skip, hl⟩ := (mem_filter.mp (max'_mem lengths nz)).2
  refine ⟨H, l, trace, skip, unique_source_of_terminal r (end_props trace d dag).2 ?_⟩
  intro a src; by_contra off
  have ext := trace_append trace (.cons src (.nil _))
  have free : r ∉ l ++ [a] := by simp [skip, Ne.symm off]
  have b := (root_avoiding_bound conn r d ext free).2
  have mem : (l ++ [a]).length ∈ lengths :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le b), _, _, ext, free, rfl⟩
  have le := le_max' lengths _ mem
  simp only [List.length_append, List.length_cons, List.length_nil] at le; omega

-- Directed reachability from a sole source, witnessed by an actual walk of the host graph.
private lemma forward_path [Finite V] (h : G.IsOrientation H.Adj) (acyc : H.IsAcyclic) (r : V)
    (unique : ∀ a, Source H a → a = r) (v : V) :
    ∃ p : G.Walk r v, forward H p = (p.length : ℤ) := by
  classical
  induction v using (Digraph.isAcyclic_iff_wellFounded.mp acyc).induction with
  | h v ih =>
    by_cases src : Source H v
    · have eq := unique v src; subst v; exact ⟨.nil, rfl⟩
    · obtain ⟨u, e⟩ : ∃ u, H.Adj u v := by simpa [Source] using src
      obtain ⟨p, eq⟩ := ih u e
      refine ⟨p.append (.cons (h.1 u v e) .nil), ?_⟩
      simp [sum_append, forward, e, eq]

private lemma only_one [Finite V] (d : G.IsOrientation D.Adj) (h : G.IsOrientation H.Adj)
    (acyc : D.IsAcyclic) (acyc' : H.IsAcyclic) (r : V)
    (sd : ∀ a, Source D a → a = r) (sh : ∀ a, Source H a → a = r)
    {c : V → ℤ} (fit : Fits G D H c) : D = H := by
  have constant (v : V) : c v = c r := by
    obtain ⟨p, one⟩ := forward_path d acyc r sd v; obtain ⟨q, two⟩ := forward_path h acyc' r sh v
    have a := difference fit p; have b := difference fit q
    have bp := (forward_bounds H p).2; have bq := (forward_bounds D q).2; omega
  apply equal_of_bits d h; intro u v e
  have eq := fitting.mp fit u v e; rw [constant v, constant u] at eq; omega

/-- **Unique sole-source representative of a click class.** In each class of acyclic
orientations of a finite connected graph there is exactly one orientation with a prescribed
vertex $r$ as its sole source. It can be reached without ever clicking $r$. Uniqueness is
among *all* reachable orientations with that sole source, not only endpoints of words
that avoid $r$.

Source: Macauley and Mortveit, [*On Enumeration of Conjugacy Classes of Coxeter Elements*,
Proposition 11 and Corollary 2, p. 8](https://arxiv.org/pdf/0711.1140v2#page=8), give one
representative with the prescribed sole source in every class of a connected graph. See also
Propp, [Proposition 17, pp.
12–13](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=12),
in the reversed convention. -/
public theorem rooted_normal_form [Finite V] [DecidableEq V] (conn : G.Connected) (r : V)
    (d : G.IsOrientation D.Adj) (dag : D.IsAcyclic) :
    ∃ (H : Digraph V) (l : List V), Trace D l H ∧ r ∉ l ∧ (∀ a, Source H a ↔ a = r) ∧
      ∀ (K : Digraph V) (w : List V), Trace D w K → (∀ a, Source K a → a = r) → K = H := by
  obtain ⟨H, l, path, skip, sh⟩ := terminal_exists conn r d dag; refine ⟨H, l, path, skip, sh, ?_⟩
  intro K w sched sk
  have one := end_props path d dag; have two := end_props sched d dag
  refine only_one two.1 one.1 two.2 one.2 r sk (fun a => (sh a).mp)
    (c := fun v => (l.count v : ℤ) - w.count v) ?_
  apply fitting.mpr; intro u v edge; have f := fitting.mp (trace_fits path d) u v edge
  have g := fitting.mp (trace_fits sched d) u v edge; omega

/-- **Exact odometer of rooted normalization.** On a finite connected graph, in every
root-avoiding click word ending
with $r$ as sole source, the number of clicks at $v$ is the least possible number of
backward edges on a walk from $r$ to $v$ in the **initial** orientation. The minimum is
attained along a walk directed forward in the final orientation. Thus changing the legal
choices changes neither the endpoint nor any vertex's final click count.

Source: Macauley and Mortveit, [*On Enumeration of Conjugacy Classes of Coxeter Elements*,
Proposition 11 and Corollary 2, p. 8](https://arxiv.org/pdf/0711.1140v2#page=8), give one
representative with the prescribed sole source in every class of a connected graph. The least
initial backward count and its final-forward witness are deduced here. -/
public theorem rooted_counts [Finite V] [DecidableEq V] (conn : G.Connected) (r : V)
    (d : G.IsOrientation D.Adj) (dag : D.IsAcyclic) (sched : Trace D l H) (skip : r ∉ l)
    (sole : ∀ a, Source H a → a = r) (v : V) :
    IsLeast {k : ℕ | ∃ p : G.Walk r v, forward D p + k = (p.length : ℤ)} (l.count v) ∧
    ∃ p : G.Walk r v, forward H p = (p.length : ℤ) ∧
      forward D p + l.count v = (p.length : ℤ) := by
  let _ := Fintype.ofFinite V
  obtain ⟨h, dag'⟩ := end_props sched d dag
  obtain ⟨p, eq⟩ := forward_path h dag' r sole v
  have f := difference (trace_fits sched d) p; rw [List.count_eq_zero.mpr skip] at f
  refine ⟨⟨⟨p, by omega⟩, ?_⟩, ⟨p, eq, by omega⟩⟩; rintro k ⟨q, hq⟩
  have := (root_avoiding_bound conn r d sched skip).1 v q; omega

/-- **Anchored lattice of relative click heights.** Integer heights vanish at the root.
On each initial arc $u\to v$, the height at $u$ equals the height at $v$ or exceeds it
by one. Pointwise minimum and maximum preserve these conditions, so these heights form
a distributive sublattice, without choosing a topological order.

Source: Propp, [Theorem 1, p. 4 and Propositions 6, 8, 11, pp. 10–11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=10), for the height lattice; here heights are relative to an acyclic base and increase under source clicks. -/
@[expose] public def heights (D : Digraph V) (r : V) : Sublattice (V → ℤ) where
  carrier := {p | p r = 0 ∧ ∀ u v, D.Adj u v → p v ≤ p u ∧ p u ≤ p v + 1}
  supClosed' := by
    rintro p ⟨pr, hp⟩ q ⟨qr, hq⟩; refine ⟨by change max (p r) (q r) = 0; simp [pr, qr], ?_⟩
    intro u v e; obtain ⟨a, b⟩ := hp u v e; obtain ⟨c, d⟩ := hq u v e
    change max (p v) (q v) ≤ max (p u) (q u) ∧ max (p u) (q u) ≤ max (p v) (q v) + 1; omega
  infClosed' := by
    rintro p ⟨pr, hp⟩ q ⟨qr, hq⟩; refine ⟨by change min (p r) (q r) = 0; simp [pr, qr], ?_⟩
    intro u v e; obtain ⟨a, b⟩ := hp u v e; obtain ⟨c, d⟩ := hq u v e
    change min (p v) (q v) ≤ min (p u) (q u) ∧ min (p u) (q u) ≤ min (p v) (q v) + 1; omega

/-- **Orientation specified by an anchored height.** Equal heights retain an initial
arc; a drop of one reverses it. Heights outside the admissible lattice need not produce
an orientation, which is why the data belong to the lattice carrier.

Source: Propp, [§2, Proposition 6, p. 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=10), for recovery of the orientation from the edge differences. -/
@[expose] public def fromHeight (D : Digraph V) {r : V} (p : heights D r) : Digraph V where
  Adj u v := (D.Adj u v ∧ p.val u = p.val v) ∨ (D.Adj v u ∧ p.val v = p.val u + 1)

private lemma encoded (d : G.IsOrientation D.Adj) {r : V} (p : heights D r) :
    G.IsOrientation (fromHeight D p).Adj ∧ Fits G D (fromHeight D p) p.val := by
  have feasible := p.prop.2
  have cases' {u v} (e : D.Adj u v) : p.val u = p.val v ∨ p.val u = p.val v + 1 := by
    have := feasible u v e; omega
  constructor
  · constructor
    · rintro u v (⟨e, _⟩ | ⟨e, _⟩)
      · exact d.1 _ _ e
      · exact (d.1 _ _ e).symm
    · intro u v edge
      rcases d.2 u v edge with ⟨e, notrev⟩ | ⟨e, notrev⟩ <;>
        rcases cases' e with h | h <;>
        simp only [fromHeight, e, notrev, true_and, false_and, or_false, false_or, h] <;> omega
  · intro u v edge
    rcases d.2 u v edge with ⟨e, notrev⟩ | ⟨e, notrev⟩ <;>
      rcases cases' e with h | h <;>
      simp only [fromHeight, e, notrev, true_and, false_and, or_false, false_or, h, ↓reduceIte] <;>
      (try split_ifs) <;> omega

private lemma from_reachable [Finite V] [DecidableEq V] (d : G.IsOrientation D.Adj)
    (dag : D.IsAcyclic) {r : V} (p : heights D r) :
    ∃ l, Trace D l (fromHeight D p) := by
  have : Nonempty V := ⟨r⟩; obtain ⟨ori, f⟩ := encoded d p; obtain ⟨n, _, fit⟩ := normalize f
  obtain ⟨l, tr, _⟩ := realize d dag ori n fit; exact ⟨l, tr⟩

/-- **Height parametrization of a click class.** Normalizing relative heights to zero at
a fixed vertex gives a bijection between admissible integer heights and the entire class
reachable from an acyclic orientation on a finite connected graph. Negative coordinates
are allowed; only their differences matter to the orientation.

Source: Propp, [§2, Propositions 6, 8 and 11, pp. 10–11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=10), specialized to acyclic orientations and relative heights. -/
public noncomputable def heightEquiv [Finite V] [DecidableEq V] (conn : G.Connected) (r : V)
    (d : G.IsOrientation D.Adj) (dag : D.IsAcyclic) :
    ↥(heights D r) ≃ {H : Digraph V // ∃ l, Trace D l H} := by
  let enc (p : heights D r) : {H : Digraph V // ∃ l, Trace D l H} :=
    ⟨fromHeight D p, from_reachable d dag p⟩
  apply Equiv.ofBijective enc; constructor
  · intro p q eq; have same : fromHeight D p = fromHeight D q := congrArg Subtype.val eq
    have f := (encoded d p).2; have g := (encoded d q).2; rw [← same] at g
    apply Subtype.ext; funext v; have val := shift conn f g r v
    have pr := p.prop.1; have qr := q.prop.1; omega
  · rintro ⟨H, l, path⟩; let c (v) : ℤ := (l.count v : ℤ) - l.count r
    have f : Fits G D H c := by
      apply fitting.mpr; intro u v e
      have := fitting.mp (trace_fits path d) u v e; dsimp only [c]; omega
    have hp : c ∈ heights D r := by
      refine ⟨by simp [c], ?_⟩; intro u v e; have eq := fitting.mp f u v (d.1 u v e)
      have one : bit D u v = 1 := by simp [bit, e]
      have b := bit_bd H u v; omega
    let p : heights D r := ⟨c, hp⟩; obtain ⟨ori, fit⟩ := encoded d p
    refine ⟨p, Subtype.ext (equal_of_bits ori (end_props path d dag).1 ?_)⟩
    intro u v e; exact (fitting.mp fit u v e).trans (fitting.mp f u v e).symm

/-- **The lattice order is root-avoiding reachability.** For two admissible relative
heights, the first is coordinatewise at most the second exactly when the second
orientation is reachable from the first without clicking the distinguished root. Such a
word has exactly their coordinate differences as counts.

Source: Propp, [§2, Propositions 14–16, p. 12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=12), for elementary moves and covers, in the source-click convention. -/
public theorem height_le_iff [Finite V] [DecidableEq V] (conn : G.Connected) {r : V}
    (d : G.IsOrientation D.Adj) (dag : D.IsAcyclic) (p q : heights D r) :
    p ≤ q ↔ ∃ l, Trace (fromHeight D p) l (fromHeight D q) ∧ r ∉ l := by
  obtain ⟨op, fp⟩ := encoded d p; obtain ⟨oq, fq⟩ := encoded d q
  let diff (v) := q.val v - p.val v
  have fit : Fits G (fromHeight D p) (fromHeight D q) diff := by
    apply fitting.mpr; intro u v e; dsimp only [diff]
    have := fitting.mp fp u v e; have := fitting.mp fq u v e; omega
  have base : diff r = 0 := by dsimp only [diff]; rw [p.prop.1, q.prop.1]; simp
  constructor
  · intro le; let n (v) := (diff v).toNat
    have cast (v) : (n v : ℤ) = diff v := Int.toNat_of_nonneg (sub_nonneg.mpr (le v))
    have fit' : Fits G (fromHeight D p) (fromHeight D q) (fun v => n v) := by
      simpa only [cast] using fit
    obtain ⟨w, tr⟩ := from_reachable d dag p
    obtain ⟨l, path, c⟩ := realize op (end_props tr d dag).2 oq n fit'
    exact ⟨l, path, List.count_eq_zero.mp (by rw [c]; simp [n, base])⟩
  · rintro ⟨l, path, free⟩ v; have eq := shift conn fit (trace_fits path op) r v
    rw [base, List.count_eq_zero.mpr free] at eq
    dsimp only [diff] at eq; change p.val v ≤ q.val v; omega

/-- **Decidable adjacency after a click.** Test whether the queried arc touches the
clicked vertex and use the old adjacency in the appropriate direction.

Source: Macauley and Mortveit, [pp. 2–3, source-to-sink conversion](https://arxiv.org/pdf/0711.1140v2#page=3). -/
public instance flipDecidable [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (a : V) :
    DecidableRel (flip D a).Adj :=
  fun u v => inferInstanceAs (Decidable (if u = a ∨ v = a then D.Adj v u else D.Adj u v))

/-- **Root-avoiding greedy normalization.** With a linear order for tie-breaking, click
the least available nonroot source until none remains or the fuel runs out. Return the
chronological word and the resulting digraph. The fuel bound below depends only on the
underlying graph, not on which sources tie.

Source: Macauley and Mortveit, [*On Enumeration of Conjugacy Classes of Coxeter Elements*,
Proposition 11 and Corollary 2, p. 8](https://arxiv.org/pdf/0711.1140v2#page=8), give one
representative with the prescribed sole source in every class of a connected graph. The
least-source tie-breaking order is fixed here. -/
@[expose] public def greedy [Fintype V] [LinearOrder V] (r : V) :
    ℕ → (D : Digraph V) → [DecidableRel D.Adj] → List V × Digraph V
  | 0, D, _ => ([], D)
  | k + 1, D, _ =>
    let ready := D.roots.erase r
    if h : ready.Nonempty then
      let a := ready.min' h; let next := greedy r k (flip D a)
      (a :: next.1, next.2)
    else ([], D)

private lemma greedy_steps [Fintype V] [LinearOrder V] (r : V) (k : ℕ)
    (D : Digraph V) [DecidableRel D.Adj] :
    let (l, H) := greedy r k D
    Trace D l H ∧ r ∉ l ∧ ((∃ a, Source H a ∧ a ≠ r) → l.length = k) := by
  induction k generalizing D with
  | zero => exact ⟨.nil _, by simp, fun _ => rfl⟩
  | succ k ih =>
    let ready := D.roots.erase r; by_cases h : ready.Nonempty
    · let a := ready.min' h; have mem := mem_erase.mp (min'_mem ready h)
      obtain ⟨path, skip, exhaust⟩ := ih (flip D a)
      simp only [greedy, show (D.roots.erase r).Nonempty from h, ↓reduceDIte]
      refine ⟨.cons (D.mem_roots.mp mem.2) path, ?_, ?_⟩
      · change r ∉ a :: (greedy r k (flip D a)).1; simp [show r ≠ a from Ne.symm mem.1, skip]
      · intro live; exact congrArg Nat.succ (exhaust live)
    · simp only [greedy, show ¬(D.roots.erase r).Nonempty from h, ↓reduceDIte]
      refine ⟨.nil _, by simp, ?_⟩; rintro ⟨a, src, off⟩
      exact (h ⟨a, mem_erase.mpr ⟨off, D.mem_roots.mpr src⟩⟩).elim

/-- **Correctness and fuel bound of greedy normalization.** For a finite connected graph,
given at least the sum of
root distances in fuel, greedy returns a legal root-avoiding word whose endpoint has
exactly the prescribed source. Its endpoint therefore agrees with the unique normal form.

Source: Macauley and Mortveit, [*On Enumeration of Conjugacy Classes of Coxeter Elements*,
Proposition 11 and Corollary 2, p. 8](https://arxiv.org/pdf/0711.1140v2#page=8), give one
representative with the prescribed sole source in every class of a connected graph. The
distance-sum fuel certificate follows from the root-avoiding bound. -/
public theorem greedy_spec [Fintype V] [LinearOrder V] (conn : G.Connected) (r : V)
    (D : Digraph V) [DecidableRel D.Adj]
    (d : G.IsOrientation D.Adj) (dag : D.IsAcyclic) (k : ℕ) (enough : ∑ v, G.dist r v ≤ k) :
    let (l, H) := greedy r k D
    Trace D l H ∧ r ∉ l ∧ ∀ v, Source H v ↔ v = r := by
  obtain ⟨path, skip, exhaust⟩ := greedy_steps r k D
  refine ⟨path, skip, unique_source_of_terminal r (end_props path d dag).2 ?_⟩
  intro a src; by_contra off
  have sz := exhaust ⟨a, src, off⟩; have ext := trace_append path (.cons src (.nil _))
  have bound := (root_avoiding_bound conn r d ext (by simp [skip, Ne.symm off])).2
  simp only [List.length_append, List.length_cons, List.length_nil] at bound; omega

/-- **Finite path certificate for a click class.** Choose just one host-graph walk from
$r$ to each vertex. Subtract its initial forward count from its final forward count.
Checking the resulting potential on the edges is necessary and sufficient for click
reachability. The walks need not be shortest or constitute a spanning tree.

Source: Propp, [§2, Proposition 6, p. 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p26/pdf#page=10), for consistency of heights defined by integration along paths. -/
public theorem path_certificate [Finite V] [DecidableEq V] (r : V) (paths : ∀ v, G.Walk r v)
    (d : G.IsOrientation D.Adj) (dag : D.IsAcyclic) (h : G.IsOrientation H.Adj) :
    (∃ l, Trace D l H) ↔ Fits G D H (fun v => forward H (paths v) - forward D (paths v)) := by
  classical
  constructor
  · rintro ⟨l, tr⟩; have fit := trace_fits tr d; apply fitting.mpr; intro u v edge
    have eu := difference fit (paths u); have ev := difference fit (paths v)
    have := fitting.mp fit u v edge; omega
  · intro fit; have : Nonempty V := ⟨r⟩; obtain ⟨n, _, ok⟩ := normalize fit
    obtain ⟨w, tr, _⟩ := realize d dag h n ok; exact ⟨w, tr⟩

/-- **Reversibility using source clicks alone.** If a legal word takes one acyclic
orientation to another, a possibly different source-only word returns to the initial
orientation. An individual click is not generally undone by immediately clicking the
same vertex. The graph need not be connected.

Source: Macauley and Mortveit, [pp. 2–3, click equivalence](https://arxiv.org/pdf/0711.1140v2#page=3), for the equivalence generated by source-to-sink moves. -/
public theorem return_word [Finite V] [DecidableEq V] (d : G.IsOrientation D.Adj)
    (dag : D.IsAcyclic)
    (tr : Trace D l H) : ∃ w, Trace H w D ∧ ∀ v, w.count v + l.count v = l.length := by
  classical
  let c (v : V) := l.length - l.count v
  have cancel (v : V) : c v + l.count v = l.length := Nat.sub_add_cancel (List.count_le_length ..)
  have fit : Fits G H D (fun v => c v) := by
    apply fitting.mpr; intro u v adj; have eq := fitting.mp (trace_fits tr d) u v adj
    have a := cancel u; have b := cancel v; omega
  obtain ⟨ori, acyc⟩ := end_props tr d dag; obtain ⟨w, sched, counts⟩ := realize ori acyc d c fit
  exact ⟨w, sched, fun v => by rw [counts, cancel]⟩

end SimpleGraph.Click
