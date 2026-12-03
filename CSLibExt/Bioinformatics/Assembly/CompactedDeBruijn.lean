/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

/-!
# Unitigs and the compacted de Bruijn graph

PLACEHOLDER
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.CompactedDeBruijn

open Cslib.Bioinformatics.Assembly.DeBruijn

variable {α : Type*} [DecidableEq α]

/-- **Node-centric de Bruijn graph of a set of `k`-mers.** For a finite set `K` of words,
`deBruijnAdj K u v` says that `u → v` is an edge: `u` and `v` lie in `K`, and the de Bruijn edge
`kmerEdge u` of `u` ends where the de Bruijn edge `kmerEdge v` of `v` starts, that is
`u.tail = v.dropLast`. For `k`-mers this says that the length-`(k-1)` suffix of `u` equals the
length-`(k-1)` prefix of `v`. The graph has vertex set `K` and these edges (self-loops included). -/
def deBruijnAdj (K : Finset (List α)) (u v : List α) : Prop :=
  u ∈ K ∧ v ∈ K ∧ (kmerEdge u).2 = (kmerEdge v).1

instance (K : Finset (List α)) : DecidableRel (deBruijnAdj K) := fun u v => by
  unfold deBruijnAdj
  infer_instance

-- The out-degree of `u` in the de Bruijn graph of `K`.
def outDeg (K : Finset (List α)) (u : List α) : ℕ := (K.filter (deBruijnAdj K u)).card

-- The in-degree of `v` in the de Bruijn graph of `K`.
def inDeg (K : Finset (List α)) (v : List α) : ℕ := (K.filter (fun u => deBruijnAdj K u v)).card

-- A forced step `u → v`: an edge whose source has out-degree `1` and whose target has
-- in-degree `1` (the source's "compactable" pair).
def Forced (K : Finset (List α)) (u v : List α) : Prop :=
  deBruijnAdj K u v ∧ outDeg K u = 1 ∧ inDeg K v = 1

instance (K : Finset (List α)) : DecidableRel (Forced K) := fun u v => by
  unfold Forced
  infer_instance

/-- **Non-branching path in the de Bruijn graph of a set of `k`-mers.** A list `p = [v₁, …, vₗ]`
(`ℓ ≥ 1`) of pairwise distinct elements of `K` such that every step `vᵢ → vᵢ₊₁` (`1 ≤ i < ℓ`) is an
edge of `deBruijnAdj K` with `vᵢ` of out-degree `1` and `vᵢ₊₁` of in-degree `1`. -/
def IsNonBranching (K : Finset (List α)) (p : List (List α)) : Prop :=
  p ≠ [] ∧ (∀ v ∈ p, v ∈ K) ∧ p.Nodup ∧ p.IsChain (Forced K)

instance (K : Finset (List α)) : DecidablePred (IsNonBranching K) := fun p => by
  unfold IsNonBranching
  infer_instance

/-- **Unitig of the de Bruijn graph of a set of `k`-mers.** A maximal non-branching path: `p` is
non-branching (`IsNonBranching K p`), and no `u ∈ K` extends it at either end, that is neither
`u :: p` nor `p ++ [u]` is non-branching. -/
def IsUnitig (K : Finset (List α)) (p : List (List α)) : Prop :=
  IsNonBranching K p ∧ ∀ u ∈ K, ¬IsNonBranching K (u :: p) ∧ ¬IsNonBranching K (p ++ [u])

instance (K : Finset (List α)) : DecidablePred (IsUnitig K) := fun p => by
  unfold IsUnitig
  infer_instance

-- A path is circular when its last element steps forcedly to its first.
def IsCircular (K : Finset (List α)) (p : List (List α)) : Prop :=
  ∃ u ∈ p.head?, ∃ v ∈ p.getLast?, Forced K v u

instance (K : Finset (List α)) : DecidablePred (IsCircular K) := fun p => by
  unfold IsCircular
  infer_instance

-- The duplicate-free lists of elements of `K`.
def nodupLists (K : Finset (List α)) : Finset (List (List α)) :=
  (K.powerset.val.bind fun S => Multiset.lists S.val).toFinset

-- The unitigs of `K`, as a finite set.
def unitigs (K : Finset (List α)) : Finset (List (List α)) :=
  (nodupLists K).filter (IsUnitig K)

/-- **Vertices of the compacted de Bruijn graph.** The unitigs of the de Bruijn graph of `K`
(`IsUnitig K`), where a circular unitig (one whose last `k`-mer steps forcedly, with out-degree
and in-degree `1`, to its first) is taken once: as its rotation that starts at its least `k`-mer
in the lexicographic order of words. Each vertex is labelled by its string `spell p`. -/
def compactedVertices [LinearOrder α] (K : Finset (List α)) : Finset (List (List α)) :=
  (unitigs K).filter fun p => IsCircular K p → ∀ u ∈ p.head?, ∀ v ∈ p, u ≤ v

/-- **Edges of the compacted de Bruijn graph.** For vertices `P` and `Q` of the compacted de Bruijn
graph of `K` (`compactedVertices K`), `P → Q` is an edge when the last `k`-mer `u` of `P` and the
first `k`-mer `v` of `Q` are joined by an edge `u → v` of the de Bruijn graph of `K`: a
`(k-1)`-overlap between the end of `P` and the start of `Q`. -/
def compactedAdj [LinearOrder α] (K : Finset (List α)) (P Q : List (List α)) : Prop :=
  P ∈ compactedVertices K ∧ Q ∈ compactedVertices K ∧
    ∃ u ∈ P.getLast?, ∃ v ∈ Q.head?, deBruijnAdj K u v

-- A walk of the de Bruijn graph of `K`: a nonempty list of elements of `K`, consecutive ones
-- joined by edges.
def IsWalk (K : Finset (List α)) (W : List (List α)) : Prop :=
  W ≠ [] ∧ (∀ w ∈ W, w ∈ K) ∧ W.IsChain (deBruijnAdj K)

-- A walk `Ps` of the compacted graph read at `k`-mer resolution, from offset `a` in its first
-- vertex to offset `b` before the end of its last vertex: the concatenated `k`-mers of the
-- vertices, with `a` of them dropped at the front and `b` at the back.
def reading (Ps : List (List (List α))) (a b : ℕ) : List (List α) :=
  (Ps.flatten.drop a).take (Ps.flatten.length - a - b)

-- `(Ps, a, b)` is a walk of the compacted graph with valid offsets.
def IsOffsetWalk [LinearOrder α] (K : Finset (List α)) (Ps : List (List (List α))) (a b : ℕ) :
    Prop :=
  Ps ≠ [] ∧ (∀ P ∈ Ps, P ∈ compactedVertices K) ∧ Ps.IsChain (compactedAdj K) ∧
    (∀ P ∈ Ps.head?, a < P.length) ∧ (∀ P ∈ Ps.getLast?, b < P.length) ∧
    (Ps.length = 1 → ∀ P ∈ Ps.head?, a + b < P.length)

section Graph

variable {K : Finset (List α)}

private theorem forced_adj {u v : List α} (h : Forced K u v) : deBruijnAdj K u v := h.1

/-- An edge out of the source of a forced step is that step. -/
theorem eq_of_forced_of_adj {u v w : List α} (h : Forced K u v) (h' : deBruijnAdj K u w) :
    w = v := by
  have hv : v ∈ K.filter (deBruijnAdj K u) := Finset.mem_filter.2 ⟨h.1.2.1, h.1⟩
  have hw : w ∈ K.filter (deBruijnAdj K u) := Finset.mem_filter.2 ⟨h'.2.1, h'⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h.2.1
  rw [hx, Finset.mem_singleton] at hv hw
  rw [hv, hw]

/-- An edge into the target of a forced step is that step. -/
theorem eq_of_forced_of_adj' {u v w : List α} (h : Forced K u v) (h' : deBruijnAdj K w v) :
    w = u := by
  have hu : u ∈ K.filter (fun x => deBruijnAdj K x v) := Finset.mem_filter.2 ⟨h.1.1, h.1⟩
  have hw : w ∈ K.filter (fun x => deBruijnAdj K x v) := Finset.mem_filter.2 ⟨h'.1, h'⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h.2.2
  rw [hx, Finset.mem_singleton] at hu hw
  rw [hu, hw]

theorem mem_nodupLists {p : List (List α)} : p ∈ nodupLists K ↔ p.Nodup ∧ ∀ v ∈ p, v ∈ K := by
  simp only [nodupLists, Multiset.mem_toFinset, Multiset.mem_bind, Multiset.mem_lists_iff,
    Finset.mem_val, Finset.mem_powerset]
  constructor
  · rintro ⟨S, hS, hSp⟩
    have hp : (p : Multiset (List α)) = S.val := by rw [hSp]; rfl
    refine ⟨?_, fun v hv => hS ?_⟩
    · rw [← Multiset.coe_nodup, hp]
      exact S.nodup
    · rw [← Finset.mem_val, ← hp]
      exact hv
  · rintro ⟨hnd, hK⟩
    refine ⟨p.toFinset, fun v hv => hK v (List.mem_toFinset.1 hv), ?_⟩
    rw [List.toFinset_val, List.dedup_eq_self.2 hnd]
    rfl

theorem mem_unitigs {p : List (List α)} : p ∈ unitigs K ↔ IsUnitig K p := by
  simp only [unitigs, Finset.mem_filter, mem_nodupLists, and_iff_right_iff_imp]
  intro h
  exact ⟨h.1.2.2.1, h.1.2.1⟩

theorem IsNonBranching.ne_nil {p : List (List α)} (h : IsNonBranching K p) : p ≠ [] := h.1

theorem IsNonBranching.mem {p : List (List α)} (h : IsNonBranching K p) {v : List α}
    (hv : v ∈ p) : v ∈ K := h.2.1 v hv

theorem IsNonBranching.nodup {p : List (List α)} (h : IsNonBranching K p) : p.Nodup := h.2.2.1

theorem IsNonBranching.forced {p : List (List α)} (h : IsNonBranching K p) (i : ℕ)
    (hi : i + 1 < p.length) : Forced K p[i] p[i + 1] :=
  h.2.2.2.getElem i hi

/-- Two non-branching paths that agree at one position agree from there on. -/
theorem IsNonBranching.getElem_add {p q : List (List α)} (hp : IsNonBranching K p)
    (hq : IsNonBranching K q) {i j : ℕ} (hi : i < p.length) (hj : j < q.length)
    (h : p[i] = q[j]) (t : ℕ) (hit : i + t < p.length) (hjt : j + t < q.length) :
    p[i + t] = q[j + t] := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := hp.forced (i + t) (by omega)
    have h2 := hq.forced (j + t) (by omega)
    have e := ih (by omega) (by omega)
    have h3 : deBruijnAdj K p[i + t] q[j + t + 1] := by
      rw [e]
      exact forced_adj h2
    exact (eq_of_forced_of_adj h1 h3).symm

/-- Two non-branching paths that agree at one position agree up to there. -/
theorem IsNonBranching.getElem_sub {p q : List (List α)} (hp : IsNonBranching K p)
    (hq : IsNonBranching K q) {i j : ℕ} (hi : i < p.length) (hj : j < q.length)
    (h : p[i] = q[j]) (t : ℕ) (hit : t ≤ i) (hjt : t ≤ j) :
    p[i - t] = q[j - t] := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := hp.forced (i - (t + 1)) (by omega)
    have h2 := hq.forced (j - (t + 1)) (by omega)
    have e := ih (by omega) (by omega)
    have ei : i - (t + 1) + 1 = i - t := by omega
    have ej : j - (t + 1) + 1 = j - t := by omega
    simp only [ei, ej] at h1 h2
    have h3 : deBruijnAdj K q[j - (t + 1)] p[i - t] := by
      rw [e]
      exact forced_adj h2
    exact (eq_of_forced_of_adj' h1 h3).symm

theorem IsNonBranching.take {p : List (List α)} (hp : IsNonBranching K p) {n : ℕ} (hn : 0 < n) :
    IsNonBranching K (p.take n) := by
  refine ⟨?_, fun v hv => hp.mem (List.mem_of_mem_take hv), hp.nodup.sublist (List.take_sublist _ _),
    hp.2.2.2.take n⟩
  intro h
  rw [List.take_eq_nil_iff] at h
  rcases h with h | h
  · omega
  · exact hp.ne_nil h

theorem IsUnitig.nonBranching {p : List (List α)} (h : IsUnitig K p) : IsNonBranching K p := h.1

/-- Two unitigs with the same first `k`-mer are equal. -/
theorem IsUnitig.eq_of_head {p q : List (List α)} (hp : IsUnitig K p) (hq : IsUnitig K q)
    (hp0 : 0 < p.length) (hq0 : 0 < q.length) (h : p[0] = q[0]) : p = q := by
  have key : ∀ {p q : List (List α)}, IsUnitig K p → IsUnitig K q → ∀ (hp0 : 0 < p.length)
      (hq0 : 0 < q.length), p[0] = q[0] → p.length ≤ q.length → p = q := by
    intro p q hp hq hp0 hq0 h hle
    have agree : ∀ t (ht : t < p.length), p[t] = q[t] := fun t ht => by
      simpa using hp.1.getElem_add hq.1 hp0 hq0 h t (by omega) (by omega)
    have hpq : p = q.take p.length := by
      apply List.ext_getElem
      · simp only [List.length_take]; omega
      · intro t h1 h2
        rw [List.getElem_take]
        exact agree t h1
    rcases Nat.lt_or_ge p.length q.length with hlt | hge
    · exfalso
      have hext : p ++ [q[p.length]] = q.take (p.length + 1) := by
        rw [← List.take_concat_get' q p.length hlt, ← hpq]
      refine (hp.2 q[p.length] (hq.1.mem (List.getElem_mem _))).2 ?_
      rw [hext]
      exact hq.1.take (by omega)
    · apply List.ext_getElem (by omega)
      intro t h1 h2
      exact agree t h1
  rcases le_total p.length q.length with hle | hle
  · exact key hp hq hp0 hq0 h hle
  · exact (key hq hp hq0 hp0 h.symm hle).symm

/-- If a unitig `p` meets a unitig `q` at an earlier position of `p` than of `q`, then `p` is
circular. -/
theorem IsUnitig.isCircular_of_lt {p q : List (List α)} (hp : IsUnitig K p) (hq : IsUnitig K q)
    {i j : ℕ} (hi : i < p.length) (hj : j < q.length) (h : p[i] = q[j]) (hij : i < j) :
    IsCircular K p := by
  have hp0 : 0 < p.length := by omega
  have e0 : p[0] = q[j - i] := by
    simpa using hp.1.getElem_sub hq.1 hi hj h i le_rfl hij.le
  set d := q[j - i - 1] with hd
  have hfd : Forced K d p[0] := by
    have := hq.1.forced (j - i - 1) (by omega)
    have e : j - i - 1 + 1 = j - i := by omega
    simp only [e] at this
    rw [e0]
    exact this
  have hdK : d ∈ K := hfd.1.1
  by_cases hdp : d ∈ p
  · obtain ⟨r, hr, hrd⟩ := List.getElem_of_mem hdp
    rcases Nat.lt_or_ge (r + 1) p.length with hlt | hge
    · exfalso
      have h1 := hp.1.forced r hlt
      have h3 : deBruijnAdj K p[r] p[0] := by rw [hrd]; exact hfd.1
      have h4 := eq_of_forced_of_adj h1 h3
      have := (List.Nodup.getElem_inj_iff hp.1.nodup).1 h4
      omega
    · have hr' : r = p.length - 1 := by omega
      refine ⟨p[0], ?_, d, ?_, hfd⟩
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp0]; rfl
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), ← hrd]
        simp only [hr']
        exact rfl
  · exfalso
    refine (hp.2 d hdK).1 ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hdK
      · exact hp.1.mem hv
    · exact List.nodup_cons.2 ⟨hdp, hp.1.nodup⟩
    · obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hp.1.ne_nil
      have hx0 : p[0] = x := by simp [hx]
      rw [hx, List.isChain_cons_cons]
      refine ⟨hx0 ▸ hfd, ?_⟩
      have := hp.1.2.2.2
      rwa [hx] at this

theorem isCircular_iff {p : List (List α)} (hp : 0 < p.length) :
    IsCircular K p ↔ Forced K p[p.length - 1] p[0] := by
  have h1 : p.head? = some p[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp]
  have h2 : p.getLast? = some p[p.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp only [IsCircular, h1, h2, Option.mem_def, Option.some.injEq, exists_eq_left']

/-- Along a circular non-branching path every step is forced, the last one included. -/
theorem IsNonBranching.forced_mod {p : List (List α)} (hp : IsNonBranching K p)
    (hc : IsCircular K p) (i : ℕ) (hi : i < p.length) :
    Forced K p[i] (p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))) := by
  rcases Nat.lt_or_ge (i + 1) p.length with h | h
  · have e : (i + 1) % p.length = i + 1 := Nat.mod_eq_of_lt h
    simp only [e]
    exact hp.forced i h
  · obtain rfl : i = p.length - 1 := by omega
    have e : (p.length - 1 + 1) % p.length = 0 := by
      rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self]
    simp only [e]
    exact (isCircular_iff (by omega)).1 hc

/-- The forced step into position `i` of a circular non-branching path. -/
theorem IsNonBranching.forced_pred {p : List (List α)} (hp : IsNonBranching K p)
    (hc : IsCircular K p) (i : ℕ) (hi : i < p.length) :
    Forced K (p[(i + p.length - 1) % p.length]'(Nat.mod_lt _ (by omega))) p[i] := by
  have h := hp.forced_mod hc ((i + p.length - 1) % p.length) (Nat.mod_lt _ (by omega))
  have e : ((i + p.length - 1) % p.length + 1) % p.length = i := by
    rw [Nat.mod_add_mod, show i + p.length - 1 + 1 = i + p.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  simp only [e] at h
  exact h

/-- Every rotation of a circular non-branching path is a circular non-branching path. -/
theorem IsNonBranching.rotate {p : List (List α)} (hp : IsNonBranching K p) (hc : IsCircular K p)
    (n : ℕ) : IsNonBranching K (p.rotate n) ∧ IsCircular K (p.rotate n) := by
  have hL : 0 < p.length := List.length_pos_iff.2 hp.ne_nil
  have step : ∀ t (ht : t + 1 < p.length + 1), t < p.length →
      Forced K ((p.rotate n)[t]'(by rw [List.length_rotate]; omega))
        ((p.rotate n)[(t + 1) % p.length]'(by rw [List.length_rotate]; exact Nat.mod_lt _ hL)) := by
    intro t _ htl
    rw [List.getElem_rotate, List.getElem_rotate]
    have h := hp.forced_mod hc ((t + n) % p.length) (Nat.mod_lt _ hL)
    have e : ((t + n) % p.length + 1) % p.length = ((t + 1) % p.length + n) % p.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show t + n + 1 = t + 1 + n by omega]
    simp only [e] at h
    exact h
  refine ⟨⟨?_, fun v hv => hp.mem (List.mem_rotate.1 hv), List.nodup_rotate.2 hp.nodup, ?_⟩, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [List.length_rotate, List.length_nil] at this
    omega
  · rw [List.isChain_iff_getElem]
    intro t ht
    rw [List.length_rotate] at ht
    have h := step t (by omega) (by omega)
    have e : (t + 1) % p.length = t + 1 := Nat.mod_eq_of_lt ht
    simp only [e] at h
    exact h
  · rw [isCircular_iff (by rw [List.length_rotate]; exact hL)]
    have h := step (p.length - 1) (by omega) (by omega)
    have e : (p.length - 1 + 1) % p.length = 0 := by
      rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self]
    simp only [e] at h
    simpa only [List.length_rotate] using h

private theorem forced_of_cons {u : List α} {p : List (List α)} (h : IsNonBranching K (u :: p))
    (hp : 0 < p.length) : Forced K u p[0] ∧ u ∉ p := by
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.1 hp)
  have hc := h.2.2.2
  subst hx
  rw [List.isChain_cons_cons] at hc
  exact ⟨hc.1, (List.nodup_cons.1 h.nodup).1⟩

private theorem forced_of_append {u : List α} {p : List (List α)}
    (h : IsNonBranching K (p ++ [u])) (hp : 0 < p.length) :
    Forced K p[p.length - 1] u ∧ u ∉ p := by
  have hf := h.forced (p.length - 1) (by simp; omega)
  rw [List.getElem_append_left (by omega)] at hf
  simp only [show p.length - 1 + 1 = p.length by omega, List.getElem_append_right le_rfl,
    Nat.sub_self, List.getElem_singleton] at hf
  refine ⟨hf, fun hu => ?_⟩
  have := h.nodup
  rw [List.nodup_append] at this
  exact this.2.2 u hu u (List.mem_singleton_self u) rfl

/-- Every rotation of a circular unitig is a unitig. -/
theorem IsUnitig.rotate {p : List (List α)} (hp : IsUnitig K p) (hc : IsCircular K p) (n : ℕ) :
    IsUnitig K (p.rotate n) := by
  have hL : 0 < p.length := List.length_pos_iff.2 hp.1.ne_nil
  obtain ⟨hr, -⟩ := hp.1.rotate hc n
  have hrL : 0 < (p.rotate n).length := by rw [List.length_rotate]; exact hL
  refine ⟨hr, fun u _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨hf, hu⟩ := forced_of_cons h hrL
    rw [List.getElem_rotate] at hf
    have hpred := hp.1.forced_pred hc ((0 + n) % p.length) (Nat.mod_lt _ hL)
    have := eq_of_forced_of_adj' hpred hf.1
    exact hu (List.mem_rotate.2 (this ▸ List.getElem_mem _))
  · obtain ⟨hf, hu⟩ := forced_of_append h hrL
    rw [List.getElem_rotate] at hf
    have hsucc := hp.1.forced_mod hc ((((p.rotate n).length - 1) + n) % p.length)
      (Nat.mod_lt _ hL)
    have := eq_of_forced_of_adj hsucc hf.1
    exact hu (List.mem_rotate.2 (this ▸ List.getElem_mem _))

/-- A unitig that meets a circular unitig `p` is a rotation of `p`. -/
theorem IsUnitig.eq_rotate {p q : List (List α)} (hp : IsUnitig K p) (hc : IsCircular K p)
    (hq : IsUnitig K q) {v : List α} (hvp : v ∈ p) (hvq : v ∈ q) : ∃ n, q = p.rotate n := by
  have hL : 0 < p.length := List.length_pos_iff.2 hp.1.ne_nil
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hvp
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hvq
  have fwd : ∀ t (ht : j + t < q.length), q[j + t] ∈ p := by
    intro t
    induction t with
    | zero => intro _; simpa [hjv] using hvp
    | succ t ih =>
      intro ht
      obtain ⟨r, hr, hrq⟩ := List.getElem_of_mem (ih (by omega))
      have h1 := hp.1.forced_mod hc r hr
      have h2 := hq.1.forced (j + t) (by omega)
      have h3 : deBruijnAdj K p[r] q[j + t + 1] := by rw [hrq]; exact h2.1
      simp only [← Nat.add_assoc]
      rw [eq_of_forced_of_adj h1 h3]
      exact List.getElem_mem _
  have bwd : ∀ t (ht : t ≤ j), q[j - t] ∈ p := by
    intro t
    induction t with
    | zero => intro _; simpa [hjv] using hvp
    | succ t ih =>
      intro ht
      obtain ⟨r, hr, hrq⟩ := List.getElem_of_mem (ih (by omega))
      have h1 := hp.1.forced_pred hc r hr
      have h2 := hq.1.forced (j - (t + 1)) (by omega)
      simp only [show j - (t + 1) + 1 = j - t by omega] at h2
      have h3 : deBruijnAdj K q[j - (t + 1)] p[r] := by rw [hrq]; exact h2.1
      rw [eq_of_forced_of_adj' h1 h3]
      exact List.getElem_mem _
  have hsub : q ⊆ p := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hw
    rcases le_total j s with h | h
    · simpa [show j + (s - j) = s by omega] using fwd (s - j) (by omega)
    · simpa [show j - (j - s) = s by omega] using bwd (j - s) (by omega)
  have hlen : q.length ≤ p.length := List.Nodup.length_le_of_subset hq.1.nodup hsub
  refine ⟨i + p.length - j, ?_⟩
  have hr := hp.rotate hc (i + p.length - j)
  have hrj : j < (p.rotate (i + p.length - j)).length := by rw [List.length_rotate]; omega
  have e : (p.rotate (i + p.length - j))[j] = q[j] := by
    rw [List.getElem_rotate, hjv, ← hiv]
    congr 1
    rw [show j + (i + p.length - j) = i + p.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  have e0 := hr.1.getElem_sub hq.1 hrj hj e j le_rfl le_rfl
  simp only [Nat.sub_self] at e0
  exact (hr.eq_of_head hq (by omega) (by omega) e0).symm

/-- Every element of `K` lies on a unitig. -/
theorem exists_unitig_mem {v : List α} (hv : v ∈ K) : ∃ p, IsUnitig K p ∧ v ∈ p := by
  set S := (nodupLists K).filter fun p => IsNonBranching K p ∧ v ∈ p
  have hvS : [v] ∈ S := by
    refine Finset.mem_filter.2 ⟨mem_nodupLists.2 ⟨List.nodup_singleton v, by simpa using hv⟩,
      ⟨List.cons_ne_nil _ _, by simpa using hv, List.nodup_singleton v, List.isChain_singleton v⟩,
      List.mem_singleton_self v⟩
  obtain ⟨p, hpS, hmax⟩ := Finset.exists_max_image S List.length ⟨_, hvS⟩
  obtain ⟨-, hpnb, hvp⟩ := Finset.mem_filter.1 hpS
  have inS : ∀ q, IsNonBranching K q → v ∈ q → q ∈ S := fun q hq hvq =>
    Finset.mem_filter.2 ⟨mem_nodupLists.2 ⟨hq.nodup, fun w hw => hq.mem hw⟩, hq, hvq⟩
  refine ⟨p, ⟨hpnb, fun u _ => ⟨fun h => ?_, fun h => ?_⟩⟩, hvp⟩
  · have := hmax _ (inS _ h (List.mem_cons_of_mem u hvp))
    simp only [List.length_cons] at this
    omega
  · have := hmax _ (inS _ h (List.mem_append_left _ hvp))
    simp only [List.length_append, List.length_singleton] at this
    omega

theorem IsUnitig.degrees_of_isCircular {p : List (List α)} (hp : IsUnitig K p)
    (hc : IsCircular K p) {v : List α} (hv : v ∈ p) : outDeg K v = 1 ∧ inDeg K v = 1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact ⟨(hp.1.forced_mod hc i hi).2.1, (hp.1.forced_pred hc i hi).2.2⟩

/-- A cycle of `k`-mers of in- and out-degree `1` is a circular unitig. -/
theorem isUnitig_of_cycle {c : List (List α)} (hne : c ≠ []) (hnd : c.Nodup)
    (hdeg : ∀ v ∈ c, v ∈ K ∧ outDeg K v = 1 ∧ inDeg K v = 1)
    (hch : (c ++ c.take 1).IsChain (deBruijnAdj K)) : IsUnitig K c ∧ IsCircular K c := by
  have hL : 0 < c.length := List.length_pos_iff.2 hne
  have hstep : ∀ i (hi : i + 1 < c.length), Forced K c[i] c[i + 1] := by
    intro i hi
    have h := hch.getElem i (by simp; omega)
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at h
    exact ⟨h, (hdeg _ (List.getElem_mem _)).2.1, (hdeg _ (List.getElem_mem _)).2.2⟩
  have hclose : Forced K c[c.length - 1] c[0] := by
    have h := hch.getElem (c.length - 1) (by simp; omega)
    rw [List.getElem_append_left (by omega)] at h
    simp only [show c.length - 1 + 1 = c.length by omega, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_take] at h
    exact ⟨h, (hdeg _ (List.getElem_mem _)).2.1, (hdeg _ (List.getElem_mem _)).2.2⟩
  have hnb : IsNonBranching K c :=
    ⟨hne, fun v hv => (hdeg v hv).1, hnd, List.isChain_iff_getElem.2 hstep⟩
  refine ⟨⟨hnb, fun u _ => ⟨fun h => ?_, fun h => ?_⟩⟩, (isCircular_iff hL).2 hclose⟩
  · obtain ⟨hf, hu⟩ := forced_of_cons h hL
    exact hu (eq_of_forced_of_adj' hclose hf.1 ▸ List.getElem_mem _)
  · obtain ⟨hf, hu⟩ := forced_of_append h hL
    exact hu (eq_of_forced_of_adj hclose hf.1 ▸ List.getElem_mem _)

end Graph

end Cslib.Bioinformatics.Assembly.CompactedDeBruijn
