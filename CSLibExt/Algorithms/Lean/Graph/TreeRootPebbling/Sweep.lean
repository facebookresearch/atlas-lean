/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ImpartialPebblingGame
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2

/-!
# Gathering pebbles in leaf order

A move consumes two pebbles and sends one along an original edge. Eliminate each leaf by
sending all its pairs to its parent. The resulting root count is a potential: it cannot
increase even if a legal play sends pebbles *away* from the root. Thus the script attains
a bound on every play, not just plays in the chosen order.
-/

public section

namespace Cslib.Algorithms.Lean.TreeRootPebbling

open Finset SimpleGraph MetaMathlibExt

variable {n : ℕ}

/-- **Replay ordinary graph-pebbling moves.** An ordered pair names its source and
receiver. Reject the script at its first nonedge or source pile smaller than two; otherwise
return the final configuration. Moves in either direction are permitted.

Source: Herman Bergwerf, [§2, Definitions 2.3 and 2.5–2.6](https://arxiv.org/pdf/2303.04590v1#page=12),
with bidirectional edges of weight two. The pile update is `pebblingStep` with parameter one. -/
@[expose] def replay (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n → ℕ) :
    List (Fin n × Fin n) → Option (Fin n → ℕ)
  | [] => some c
  | (u,v)::xs => if G.Adj u v ∧ 2 ≤ c u then replay G (pebblingStep 1 c u v) xs else none

private theorem append_play (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {c d} {a}
    (p : replay G c a = some d) (b) : replay G c (a ++ b) = replay G d b := by
  induction a generalizing c with
  | nil => simp [replay] at p; subst d; rfl
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e; rw [replay] at p; split at p
    next ok => simpa [replay,ok] using ih p
    next => contradiction

/-- **Vertices in a rooted leaf order.** Keep the remaining root and each eliminated
vertex. An entry $(x,y)$ removes $x$ and transfers pairs from $x$ to $y$.

Source: the leaf order is used here for the weight-two model of Bergwerf,
[§2, Definition 2.6](https://arxiv.org/pdf/2303.04590v1#page=12). -/
@[expose] def verts (r : Fin n) : List (Fin n × Fin n) → Finset (Fin n)
  | [] => {r}
  | (x,_)::es => insert x (verts r es)

/-- **Original unordered edges in a leaf order.** Forget the orientation used for
gathering pebbles, so arbitrary competing scripts can use either direction.

Source: Bergwerf, [§2, Definition 2.3](https://arxiv.org/pdf/2303.04590v1#page=11), for
bidirectional edges. The representation by a rooted order is used here. -/
@[expose] def edges : List (Fin n × Fin n) → Finset (Sym2 (Fin n))
  | [] => ∅
  | (x,y)::es => insert s(x, y) (edges es)

/-- **Valid leaf elimination order.** At each step the leaf is absent from the
remaining tree and its parent is present. The last remaining vertex is the designated root.

Source: this tree certificate and its use are proved here for Bergwerf's
[weight-two moves, §2](https://arxiv.org/pdf/2303.04590v1#page=12). -/
@[expose] def Ordered (r : Fin n) : List (Fin n × Fin n) → Prop
  | [] => True
  | (x,y)::es => x ∉ verts r es ∧ y ∈ verts r es ∧ Ordered r es

/-- **Endpoints of an order edge belong to the tree.** In a valid leaf order both vertices
of every represented undirected edge appear among the represented vertices.

Source: proved here for the rooted order used with Bergwerf’s
[bidirectional model, §2](https://arxiv.org/pdf/2303.04590v1#page=11). -/
theorem endpoints_mem {r : Fin n} {es} (ord : Ordered r es) {u v} (m : s(u, v) ∈ edges es) :
    u ∈ verts r es ∧ v ∈ verts r es := by
  induction es with
  | nil => simp [edges] at m
  | cons e es ih =>
    obtain ⟨x,y⟩ := e; rcases mem_insert.mp m with same | old
    · rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [verts,ord.2.1]
    · obtain ⟨a,b⟩ := ih ord.2.2 old; exact ⟨mem_insert_of_mem a,mem_insert_of_mem b⟩

-- Written on the full vertex type, including previously eliminated vertices.
private def batch (c : Fin n → ℕ) (x y : Fin n) (k : ℕ) (v : Fin n) :=
  if v = y then c y + k else if v = x then c x - 2*k else c v

private def settle (c : Fin n → ℕ) (x y : Fin n) := batch c x y (c x / 2)

private theorem repeat_play (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {x y} (adj : G.Adj x y)
    (c : Fin n → ℕ) (k j : ℕ) (enough : 2 * (j + k) ≤ c x) :
    replay G (batch c x y j) (List.replicate k (x,y)) = some (batch c x y (j+k)) := by
  induction k generalizing j with
  | zero => simp [replay]
  | succ k ih =>
    have can : 2 ≤ batch c x y j x := by simp [batch,adj.ne]; omega
    have upd : pebblingStep 1 (batch c x y j) x y = batch c x y (j+1) := by
      funext v; by_cases a : v = y <;> by_cases b : v = x <;>
        simp_all [pebblingStep_apply,batch,adj.ne] <;> omega
    rw [List.replicate_succ,replay,ite_eq_left ⟨adj,can⟩,upd]
    rw [show j + (k+1) = (j+1) + k by omega]; exact ih (j+1) (by omega)

/-- **Gather every available pair from each leaf to its parent.** Return the actual
individual moves in order and the computed piles. This raw function checks neither the
pairs nor their order. For distinct endpoints each transfer leaves zero or one at its
source; a valid leaf-before-parent order prevents later transfers back to that leaf.

Source: Bergwerf, [§4, p. 29](https://arxiv.org/pdf/2303.04590v1#page=29), calls moves toward
the target greedy. The tree-specific maximizing script and its proof are given here. -/
def sweep (es : List (Fin n × Fin n)) (c : Fin n → ℕ) : List (Fin n × Fin n) × (Fin n → ℕ) :=
  match es with
  | [] => ([],c)
  | (x,y)::ts =>
    let (plan,d) := sweep ts (settle c x y)
    (List.replicate (c x / 2) (x,y) ++ plan,d)

private theorem sweep_cons (x y : Fin n) (ts) (c) :
    (sweep ((x,y)::ts) c).2 = (sweep ts (settle c x y)).2 := by simp [sweep]

/-- **The gathering script replays on the input graph.** Each move uses an original
edge and has two pebbles available when executed, provided every pair in the supplied
list is an actual graph edge. This replay identity alone does not require a tree or a
leaf order and does not assert optimality.

Source: proved here for Bergwerf's [pebbling step, Definition 2.6](https://arxiv.org/pdf/2303.04590v1#page=12). -/
theorem sweep_replay (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n))
    (c : Fin n → ℕ) (orig : ∀ e ∈ es, G.Adj e.1 e.2) :
    replay G c (sweep es c).1 = some (sweep es c).2 := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e; have adj : G.Adj x y := orig (x,y) (.head _)
    have rep := repeat_play G adj c (c x / 2) 0 (by omega)
    have zero : batch c x y 0 = c := by funext v; by_cases a : v = y <;> by_cases b : v = x <;>
                                          simp_all [batch]
    rw [zero,Nat.zero_add] at rep
    simpa [sweep,append_play G rep,settle] using ih (settle c x y) (fun e m => orig e (.tail _ m))


private theorem unchanged (r : Fin n) (es) (h : Ordered r es) (c : Fin n → ℕ) {z : Fin n}
    (outside : z ∉ verts r es) : (sweep es c).2 z = c z := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    have rem : z ∉ verts r es := fun hz => outside (mem_insert_of_mem hz)
    have zx : z ≠ x := fun eq => outside (eq ▸ mem_insert_self ..)
    have zy : z ≠ y := fun eq => rem (eq ▸ h.2.1)
    rw [sweep_cons,ih h.2.2 _ rem]; simp [settle,batch,zx,zy]

/-- **The sweep only takes inward edges and leaves at most one pebble off the root.**
Each directed move is an entry of the leaf-to-parent order; every nonroot vertex of the
represented tree holds zero or one pebble at the end.

Source: Bergwerf, [§4, p. 29](https://arxiv.org/pdf/2303.04590v1#page=29), for the greedy
direction. The terminal pile statement for this tree sweep is proved here. -/
theorem sweep_normal (r : Fin n) (es) (h : Ordered r es) (c : Fin n → ℕ) :
    (∀ e ∈ (sweep es c).1, e ∈ es) ∧ ∀ z ∈ verts r es, z ≠ r → (sweep es c).2 z ≤ 1 := by
  induction es generalizing c with
  | nil => simp [sweep,verts]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e; obtain ⟨moves,rest⟩ := ih h.2.2 (settle c x y)
    constructor
    · intro d m; change d ∈ List.replicate (c x / 2) (x,y) ++ (sweep es (settle c x y)).1 at m
      rcases List.mem_append.mp m with rep | old
      · exact List.mem_cons.mpr (.inl (List.mem_replicate.mp rep).2)
      · exact .tail _ (moves d old)
    · intro z m ne; rw [sweep_cons]; rcases mem_insert.mp m with rfl | old
      · have xy : z ≠ y := fun eq => h.1 (eq ▸ h.2.1)
        rw [unchanged r es h.2.2 _ h.1]; simp [settle,batch,xy]; omega
      · exact rest _ old ne

-- The score is monotone only on the remaining vertices; nothing is assumed about deleted piles.
private theorem mono (r : Fin n) (es) (h : Ordered r es) {c d : Fin n → ℕ}
    (le : ∀ v ∈ verts r es, c v ≤ d v) : (sweep es c).2 r ≤ (sweep es d).2 r := by
  induction es generalizing c d with
  | nil => exact le r (mem_singleton_self _)
  | cons e es ih =>
    obtain ⟨x,y⟩ := e; rw [sweep_cons,sweep_cons]; apply ih h.2.2; intro v mv
    have nx : v ≠ x := fun eq => h.1 (eq ▸ mv)
    have a := le x (mem_insert_self ..); have b := le y (mem_insert_of_mem h.2.1)
    have z := le v (mem_insert_of_mem mv); by_cases vy : v = y <;>
      simp [settle,batch,vy,nx] <;> omega

private theorem start_le (r : Fin n) (es) (h : Ordered r es) (c : Fin n → ℕ) :
    c r ≤ (sweep es c).2 r := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e; rw [sweep_cons]; apply (ih h.2.2).trans; apply mono _ _ h.2.2
    intro v mv; have ne : v ≠ x := fun eq => h.1 (eq ▸ mv)
    by_cases vy : v = y <;> simp [settle,batch,vy,ne]

-- The key point: moving a pair toward its parent preserves the projected tail piles.
-- Moving the other way can at most create one new pair at the leaf but costs two at the parent.
private theorem step_le (r : Fin n) (es) (h : Ordered r es) {u v} (edge : s(u, v) ∈ edges es)
    (c : Fin n → ℕ) (cash : 2 ≤ c u) :
    (sweep es (pebblingStep 1 c u v)).2 r ≤ (sweep es c).2 r := by
  induction es generalizing c u v with
  | nil => simp [edges] at edge
  | cons e es ih =>
    obtain ⟨x,y⟩ := e; have xy : x ≠ y := fun eq => h.1 (eq ▸ h.2.1)
    rw [sweep_cons,sweep_cons]; rcases mem_insert.mp edge with same | old
    · apply mono r es h.2.2; intro t m; have tx : t ≠ x := fun eq => h.1 (eq ▸ m)
      rcases Sym2.eq_iff.mp same with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> subst u <;> subst v <;>
        by_cases ty : t = y <;> simp_all [settle,batch,pebblingStep_apply] <;> omega
    · obtain ⟨mu,mv⟩ := endpoints_mem h.2.2 old
      have xu : x ≠ u := fun e => h.1 (e ▸ mu); have xv : x ≠ v := fun e => h.1 (e ▸ mv)
      have enough : 2 ≤ settle c x y u := by
        by_cases e : u = y
        · subst u; simp [settle,batch]; omega
        · simpa [settle,batch,e,xu.symm] using cash
      apply le_trans _ (ih h.2.2 old (settle c x y) enough); apply mono _ _ h.2.2
      intro t m; have tx : t ≠ x := fun e => h.1 (e ▸ m)
      by_cases a : t = y <;> by_cases b : t = v <;> by_cases d : t = u <;>
        simp_all [settle,batch,pebblingStep_apply] <;> omega

/-- **Global root-pile upper bound.** Suppose a valid rooted leaf order contains every
undirected edge of the input graph. No legal script, including one that moves away
from the root, can gather more there than the sweep computes. For the bound alone the
order may contain extra edges; attaining it on the input requires legal sweep edges.

Source: Bergwerf, [§4, p. 29](https://arxiv.org/pdf/2303.04590v1#page=29), discusses greedy
and nongreedy moves. The all-scripts comparison for the given tree is proved here. -/
theorem sweep_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) (es)
    (h : Ordered r es) (cover : ∀ u v, G.Adj u v → s(u, v) ∈ edges es) {c d : Fin n → ℕ} {moves}
    (played : replay G c moves = some d) : d r ≤ (sweep es c).2 r := by
  induction moves generalizing c with
  | nil => have eq : c = d := Option.some.inj played; subst c; exact start_le r es h d
  | cons e ms ih =>
    obtain ⟨u,v⟩ := e; rw [replay] at played; split at played
    next ok => exact (ih played).trans (step_le r es h (cover _ _ ok.1) c ok.2)
    next => contradiction

end Cslib.Algorithms.Lean.TreeRootPebbling
