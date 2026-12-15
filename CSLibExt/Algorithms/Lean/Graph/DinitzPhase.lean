/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.LevelNetwork
import CSLibExt.Algorithms.Lean.Graph.EdmondsKarpDistances

/-!
# The Dinitz phase lemma

For natural-number capacities on `Fin n`, a real flow `f` and a blocking flow `g` of its level
network (`LevelNetwork.IsBlocking`), augmenting `f` by `g` with cancellation of antiparallel flow
(`LevelNetwork.augment`) strictly increases the residual distance from the source to the sink
(`LevelNetwork.residualDistance`, infinite when the sink is unreachable).
`LevelNetwork.residualDistance_lt_augment` states this together with its consequence for a
sequence of phases: the distance grows by at least the number of phases, and at most `n - 1`
phases can occur while the sink stays reachable.

## Implementation notes

* The residual graph of a real flow is main's integer residual graph applied to the floors of
  the net flows, as in `levelNetwork`, so the residual distance is the level function of the
  level network.
* An arc that is residual after the augmentation but not before carries flow of `g` in the
  opposite direction, so it descends one level. Hence residual distances do not decrease along
  any walk of the new residual graph, and a new shortest walk of the old length is a path of the
  level network. That path has an arc which `g` saturates, and that arc is not residual after the
  augmentation, which is impossible.

## References

* [A. Schrijver, *A Course in Combinatorial Optimization* (§4.4, Proposition 3, p. 66, and
  Corollary 4.5a, p. 68)][schrijver2017course]
* E. A. Dinic, *Algorithm for Solution of a Problem of Maximum Flow in Networks with Power
  Estimation*, Soviet Mathematics Doklady 11 (1970) (not read; unverified).
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003) (not read;
  unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LevelNetwork

open Cslib.Algorithms.Lean.Graph.MaxFlowMinCut (realCap)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)
open Cslib.Algorithms.Lean.BreadthFirstSearch Relation

/-- **Residual distance.** Fix natural-number capacities $c$ on $\{0, \ldots, n-1\}$, a source $s$
and a real arc matrix $f$. The residual capacity of $(u,v)$ is $r(u,v) = c(u,v) - f(u,v) + f(v,u)$.
The residual distance $d_f(v) \in \mathbb{N} \cup \{\infty\}$ of a vertex $v$ is the fewest arcs
of a walk from $s$ to $v$ along arcs of positive residual capacity, and $\infty$ when there is no
such walk.

Source: introduced here; [A. Schrijver, *A Course in Combinatorial Optimization* (§4.4,
p. 66)][schrijver2017course] writes $\mu(D_f)$ for the residual distance of the sink. -/
noncomputable def residualDistance {n : ℕ} (capacity : Fin n → Fin n → ℕ) (source : Fin n)
    (flow : Fin n → Fin n → ℝ) (v : Fin n) : ℕ∞ :=
  match (bfs (EdmondsKarp.residualGraph capacity fun u w => ⌊flow u w - flow w u⌋) source).distance
      v with
  | some d => d
  | none => ⊤

/-- **Augmentation with cancellation.** For real arc matrices $f$ and $g$ on
$\{0, \ldots, n-1\}$, the augmentation of $f$ by $g$ with cancellation of antiparallel flow is
$f'(u,v) = \max(0, f(u,v) + g(u,v) - f(v,u) - g(v,u))$: the net flow of $f + g$ from $u$ to $v$
when it is positive, and $0$ otherwise.

Source: introduced here. -/
noncomputable def augment {n : ℕ} (flow blocking : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun u v => max 0 (flow u v + blocking u v - (flow v u + blocking v u))

section Proof

variable {n : ℕ} (capacity : Fin n → Fin n → ℕ) (source : Fin n)

-- The residual graph and the breadth-first-search distances of a real flow.
private noncomputable abbrev res (flow : Fin n → Fin n → ℝ) : DirectedAdjacency (Fin n) :=
  EdmondsKarp.residualGraph capacity fun u w => ⌊flow u w - flow w u⌋

private noncomputable abbrev dist (flow : Fin n → Fin n → ℝ) : Fin n → Option ℕ :=
  (bfs (res capacity flow) source).distance

private theorem residualDistance_eq (flow : Fin n → Fin n → ℝ) (v : Fin n) :
    residualDistance capacity source flow v =
      match dist capacity source flow v with
      | some d => (d : ℕ∞)
      | none => ⊤ := rfl

-- A residual arc is an arc of positive residual capacity.
private theorem edge_iff (flow : Fin n → Fin n → ℝ) (u v : Fin n) :
    (res capacity flow).Edge u v ↔ flow u v - flow v u < capacity u v := by
  rw [EdmondsKarp.residualGraph_edge_iff, Int.floor_lt]
  push_cast
  rfl

-- The augmentation adds the net flows.
private theorem net_augment (flow blocking : Fin n → Fin n → ℝ) (u v : Fin n) :
    augment flow blocking u v - augment flow blocking v u =
      (flow u v - flow v u) + (blocking u v - blocking v u) := by
  simp only [augment]
  rcases le_total 0 (flow u v + blocking u v - (flow v u + blocking v u)) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

-- The arcs of the level network.
private theorem mem_level_iff (flow : Fin n → Fin n → ℝ) (u v : Fin n) :
    v ∈ (levelNetwork capacity source flow).1.adjacency u ↔
      (res capacity flow).Edge u v ∧ ∃ i, (dist capacity source flow) u = some i ∧
        (dist capacity source flow) v = some (i + 1) := by
  unfold levelNetwork
  dsimp only [dist, res]
  rw [List.mem_filter]
  generalize (bfs (EdmondsKarp.residualGraph capacity fun u w => ⌊flow u w - flow w u⌋)
    source).distance u = du
  generalize (bfs (EdmondsKarp.residualGraph capacity fun u w => ⌊flow u w - flow w u⌋)
    source).distance v = dv
  rcases du with _ | i <;> rcases dv with _ | j
  · simp
  · simp
  · simp
  · simp only [beq_iff_eq, Option.some.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, i, rfl, by omega⟩
    · rintro ⟨h1, i', h2, h3⟩
      exact ⟨h1, by omega⟩

-- The capacity of the level network on an arc.
private theorem level_cap (flow : Fin n → Fin n → ℝ) (u v : Fin n) :
    (levelNetwork capacity source flow).2 u v =
      if v ∈ (levelNetwork capacity source flow).1.adjacency u then
        realCap capacity u v - flow u v + flow v u else 0 := rfl

variable {capacity source} {sink : Fin n} {flow blocking : Fin n → Fin n → ℝ}

-- A blocking flow is nonnegative, and positive only on arcs of the level network.
private theorem blocking_nonneg (h : IsBlocking capacity source sink flow blocking) (u v : Fin n) :
    0 ≤ blocking u v :=
  h.2.1.1 u v

private theorem mem_level_of_pos (h : IsBlocking capacity source sink flow blocking) {u v : Fin n}
    (hpos : 0 < blocking u v) : v ∈ (levelNetwork capacity source flow).1.adjacency u := by
  by_contra hv
  have hle := h.2.1.2.1 u v
  rw [level_cap, ite_eq_right hv] at hle
  linarith

-- A new residual arc reverses an arc of the level network.
private theorem edge_or_mem_level (h : IsBlocking capacity source sink flow blocking)
    {u v : Fin n} (huv : (res capacity (augment flow blocking)).Edge u v) :
    (res capacity flow).Edge u v ∨ u ∈ (levelNetwork capacity source flow).1.adjacency v := by
  rcases em ((res capacity flow).Edge u v) with hold | hold
  · exact Or.inl hold
  · right
    rw [edge_iff, not_lt] at hold
    rw [edge_iff, net_augment] at huv
    have h0 := blocking_nonneg h u v
    exact mem_level_of_pos h (by linarith)

-- Along a new residual arc, the old distance grows by at most one.
private theorem step_le (h : IsBlocking capacity source sink flow blocking) {u v : Fin n}
    (huv : (res capacity (augment flow blocking)).Edge u v) {i : ℕ}
    (hu : (dist capacity source flow) u = some i) :
    ∃ j, (dist capacity source flow) v = some j ∧ j ≤ i + 1 := by
  rcases edge_or_mem_level h huv with hold | hlev
  · have hw : DirectedAdjacency.Walk (res capacity flow) (i + 1) source v :=
      .tail _ _ _ _ ((distance_eq_some_iff_shortest _ _ _ _).mp hu).1 hold
    obtain ⟨j, hj⟩ := (distance_present_iff_reachable _ _ _).mpr
      (DirectedAdjacency.reachable_iff_exists_walk.mpr ⟨_, hw⟩)
    exact ⟨j, hj, ((distance_eq_some_iff_shortest _ _ _ _).mp hj).2 _ hw⟩
  · obtain ⟨-, j, hv, hu'⟩ := (mem_level_iff capacity source flow v u).mp hlev
    rw [hu] at hu'
    exact ⟨j, hv, by simp only [Option.some.injEq] at hu'; omega⟩

-- Old distances are at most the lengths of new residual walks from the source.
private theorem walk_le (h : IsBlocking capacity source sink flow blocking) {k : ℕ} {v : Fin n}
    (hw : DirectedAdjacency.Walk (res capacity (augment flow blocking)) k source v) :
    ∃ j, (dist capacity source flow) v = some j ∧ j ≤ k := by
  induction hw with
  | refl => exact ⟨0, source_distance _ _, le_refl 0⟩
  | tail t' t'' m _ hstep ih =>
    obtain ⟨i, hi, him⟩ := ih
    obtain ⟨j, hj, hji⟩ := step_le h hstep hi
    exact ⟨j, hj, by omega⟩

-- A new residual walk of the old distance is a path of the level network.
private theorem tight_path (h : IsBlocking capacity source sink flow blocking) :
    ∀ (k : ℕ) (v : Fin n),
      DirectedAdjacency.Walk (res capacity (augment flow blocking)) k source v →
      (dist capacity source flow) v = some k → ∃ p : List (Fin n),
        p.IsChainFromTo (levelNetwork capacity source flow).1.Edge source v ∧
        p.IsChainFromTo (res capacity (augment flow blocking)).Edge source v ∧ p.Nodup ∧
        ∀ x ∈ p, ∃ i, (dist capacity source flow) x = some i ∧ i ≤ k := by
  intro k
  induction k with
  | zero =>
    intro v hw hv
    rw [DirectedAdjacency.walk_zero_iff] at hw
    subst hw
    exact ⟨[source], List.isChainFromTo_singleton, List.isChainFromTo_singleton,
      List.nodup_singleton _, by simp [source_distance]⟩
  | succ k ih =>
    intro v hw hv
    obtain ⟨u, hwu, huv⟩ := hw.succ
    obtain ⟨i, hi, hik⟩ := walk_le h hwu
    obtain ⟨j, hj, hji⟩ := step_le h huv hi
    rw [hv] at hj
    have hik' : i = k := by simp only [Option.some.injEq] at hj; omega
    subst hik'
    obtain ⟨p, hpl, hpr, hnd, hpd⟩ := ih u hwu hi
    have hlev : v ∈ (levelNetwork capacity source flow).1.adjacency u := by
      rcases edge_or_mem_level h huv with hold | hrev
      · exact (mem_level_iff capacity source flow u v).mpr ⟨hold, i, hi, hv⟩
      · obtain ⟨-, j', hv', hu'⟩ := (mem_level_iff capacity source flow v u).mp hrev
        rw [hv] at hv'
        rw [hi] at hu'
        simp only [Option.some.injEq] at hv' hu'
        omega
    refine ⟨p ++ [v], hpl.snoc hlev, hpr.snoc huv, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rintro rfl
      obtain ⟨i', hi', hle⟩ := hpd x hx
      rw [hv] at hi'
      simp only [Option.some.injEq] at hi'
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨i', hi', hle⟩ := hpd x hx
        exact ⟨i', hi', by omega⟩
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨i + 1, hv, le_refl _⟩

-- A blocking flow requires distinct terminals.
private theorem ne_of_isBlocking (h : IsBlocking capacity source sink flow blocking) :
    source ≠ sink := by
  rintro rfl
  obtain ⟨e, he, -⟩ := h.2.2 [source] ⟨List.isChainFromTo_singleton, List.nodup_singleton _⟩
  simp [EdmondsKarp.pathEdges] at he

-- Breadth-first-search distances on `n` vertices are below `n`.
private theorem distance_lt (flow : Fin n → Fin n → ℝ) {v : Fin n} {d : ℕ}
    (hd : (dist capacity source flow) v = some d) : d < n := by
  obtain ⟨m, hm, hlt⟩ := ReflTransGen.relatesInSteps_lt_encard
    ((distance_present_iff_reachable _ _ _).mp ⟨d, hd⟩)
  have hdm : d ≤ m := ((distance_eq_some_iff_shortest _ _ _ _).mp hd).2 m hm
  have hcard : {x | ReflTransGen (res capacity flow).Edge source x}.encard ≤ n := by
    calc _ ≤ (Set.univ : Set (Fin n)).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = n := by simp
  have : (m : ℕ∞) < n := lt_of_lt_of_le hlt hcard
  exact lt_of_le_of_lt hdm (by exact_mod_cast this)

-- The phase lemma for one phase.
private theorem lt_augment (h : IsBlocking capacity source sink flow blocking)
    (ht : residualDistance capacity source flow sink ≠ ⊤) :
    residualDistance capacity source flow sink <
      residualDistance capacity source (augment flow blocking) sink := by
  rw [residualDistance_eq] at ht ⊢
  rw [residualDistance_eq]
  rcases hD : (dist capacity source flow) sink with _ | d
  · simp [hD] at ht
  rcases hD' : (dist capacity source (augment flow blocking)) sink with _ | d'
  · simp
  simp only [Nat.cast_lt]
  have hw' := ((distance_eq_some_iff_shortest _ _ _ _).mp hD').1
  obtain ⟨j, hj, hjd⟩ := walk_le h hw'
  rw [hD] at hj
  simp only [Option.some.injEq] at hj
  subst hj
  rcases lt_or_eq_of_le hjd with hlt | heq
  · exact hlt
  subst heq
  exfalso
  obtain ⟨p, hpl, hpr, hnd, -⟩ := tight_path h d sink hw' hD
  obtain ⟨⟨a, b⟩, hab, hsat⟩ := h.2.2 p ⟨hpl, hnd⟩
  obtain ⟨-, -, -, hlev, -, -⟩ := EdmondsKarp.exists_split_of_mem_pathEdges hpl hab
  obtain ⟨-, -, -, hnew, -, -⟩ := EdmondsKarp.exists_split_of_mem_pathEdges hpr hab
  have hlev' : b ∈ (levelNetwork capacity source flow).1.adjacency a := hlev
  obtain ⟨-, i, ha, hb⟩ := (mem_level_iff capacity source flow a b).mp hlev'
  have hrev : a ∉ (levelNetwork capacity source flow).1.adjacency b := by
    intro hba
    obtain ⟨-, i', hb', ha'⟩ := (mem_level_iff capacity source flow b a).mp hba
    rw [hb] at hb'
    rw [ha] at ha'
    simp only [Option.some.injEq] at hb' ha'
    omega
  have hgba : blocking b a = 0 := by
    have hle := h.2.1.2.1 b a
    rw [level_cap, ite_eq_right hrev] at hle
    exact le_antisymm hle (blocking_nonneg h b a)
  rw [level_cap, ite_eq_left hlev'] at hsat
  rw [edge_iff, net_augment, hgba, hsat] at hnew
  simp only [realCap] at hnew
  linarith

end Proof

/-- **Dinitz phase lemma.** Let $c$ be natural-number capacities on the vertex set
$V = \{0, \ldots, n-1\}$, with source $s$ and sink $t$. For a real arc matrix $f$ write
$r_f(u,v) = c(u,v) - f(u,v) + f(v,u)$ for the residual capacities, $N_f$ for the residual network
of the arcs with $r_f(u,v) > 0$, and $d_f(v) \in \mathbb{N} \cup \{\infty\}$ for the fewest arcs
of a walk from $s$ to $v$ in $N_f$ ($\infty$ if there is none). The level network $L_f$ keeps the
arcs $(u,v)$ of $N_f$ with $d_f(u)$ finite and $d_f(v) = d_f(u) + 1$, with capacity $r_f(u,v)$,
and a blocking flow of $L_f$ is a real flow $g$ for which $f$ is a feasible $s$–$t$ flow for $c$,
$g$ is a feasible $s$–$t$ flow for the capacities of $L_f$, and every $s$–$t$ path of $L_f$ has an
arc $(u,v)$ with $g(u,v)$ equal to its capacity. Augmenting $f$ by $g$ with cancellation of
antiparallel flow gives $f'(u,v) = \max(0, f(u,v) + g(u,v) - f(v,u) - g(v,u))$.

1. If $d_f(t)$ is finite and $g$ is a blocking flow of $L_f$, then $d_{f'}(t) > d_f(t)$, where
   $d_{f'}(t)$ may be $\infty$.
2. Consequently, let $f_0, f_1, \ldots$ and $g_0, g_1, \ldots$ be real arc matrices and $T$ a
   natural number such that for every $k < T$, $d_{f_k}(t)$ is finite, $g_k$ is a blocking flow of
   $L_{f_k}$ and $f_{k+1}$ is the augmentation of $f_k$ by $g_k$ with cancellation. Then
   $d_{f_T}(t) \ge d_{f_0}(t) + T$, and $T \le |V| - 1$.

Source: [A. Schrijver, *A Course in Combinatorial Optimization* (§4.4, Proposition 3, p. 66, and
Corollary 4.5a, p. 68)][schrijver2017course], stated there for one phase from the zero flow, with
a blocking flow (one that no larger flow dominates) on the arcs of the shortest $s$–$t$ paths, and
with $\mu(D_f) < |V|$ in the proof of Theorem 4.4; the count of phases is derived here. E. A.
Dinic, *Algorithm for Solution of a Problem of Maximum Flow in Networks with Power Estimation*,
Soviet Mathematics Doklady 11 (1970), and A. Schrijver, *Combinatorial Optimization: Polyhedra and
Efficiency*, Springer (2003) (not read; unverified). -/
theorem residualDistance_lt_augment {n : ℕ} (capacity : Fin n → Fin n → ℕ)
    (source sink : Fin n) :
    (∀ flow blocking : Fin n → Fin n → ℝ, IsBlocking capacity source sink flow blocking →
      residualDistance capacity source flow sink ≠ ⊤ →
      residualDistance capacity source flow sink <
        residualDistance capacity source (augment flow blocking) sink) ∧
    (∀ (T : ℕ) (flows blockings : ℕ → Fin n → Fin n → ℝ),
      (∀ k < T, IsBlocking capacity source sink (flows k) (blockings k) ∧
        residualDistance capacity source (flows k) sink ≠ ⊤ ∧
        flows (k + 1) = augment (flows k) (blockings k)) →
      residualDistance capacity source (flows 0) sink + T ≤
          residualDistance capacity source (flows T) sink ∧ T ≤ n - 1) := by
  refine ⟨fun flow blocking h ht => lt_augment h ht, fun T flows blockings hphase => ?_⟩
  have hgrow : ∀ T' ≤ T, residualDistance capacity source (flows 0) sink + T' ≤
      residualDistance capacity source (flows T') sink := by
    intro T'
    induction T' with
    | zero => intro _; simp
    | succ T' ih =>
      intro hT'
      obtain ⟨hb, hfin, hnext⟩ := hphase T' (by omega)
      have hlt := lt_augment hb hfin
      rw [← hnext] at hlt
      calc residualDistance capacity source (flows 0) sink + ((T' + 1 : ℕ) : ℕ∞)
          = (residualDistance capacity source (flows 0) sink + T') + 1 := by
            push_cast
            ring
        _ ≤ residualDistance capacity source (flows T') sink + 1 := by
            gcongr
            exact ih (by omega)
        _ ≤ residualDistance capacity source (flows (T' + 1)) sink := Order.add_one_le_of_lt hlt
  refine ⟨hgrow T le_rfl, ?_⟩
  rcases T with _ | T'
  · omega
  obtain ⟨hb0, hfin0, -⟩ := hphase 0 (by omega)
  obtain ⟨-, hfinT, -⟩ := hphase T' (by omega)
  have hg := hgrow T' (by omega)
  have hst := ne_of_isBlocking hb0
  rw [residualDistance_eq] at hfin0 hfinT hg
  rw [residualDistance_eq] at hg
  rcases hD0 : dist capacity source (flows 0) sink with _ | d0
  · simp [hD0] at hfin0
  rcases hDT : dist capacity source (flows T') sink with _ | dT
  · simp [hDT] at hfinT
  rw [hD0, hDT] at hg
  dsimp only at hg
  have hd0 : d0 ≠ 0 := by
    rintro rfl
    have hw := ((distance_eq_some_iff_shortest _ _ _ _).mp hD0).1
    exact hst (DirectedAdjacency.walk_zero_iff.mp hw)
  have hdT := distance_lt (flows T') hDT
  have hg' : d0 + T' ≤ dT := by exact_mod_cast hg
  omega

end Cslib.Algorithms.Lean.LevelNetwork
