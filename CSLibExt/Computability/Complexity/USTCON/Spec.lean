/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Undirected s-t connectivity: the problem and its dart graph

The first step of O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008), Article
17, Section 3 (also STOC 2005): turn an instance of undirected `s`-`t` connectivity into a regular
graph given by a rotation map, with a loop at every vertex, whose connected components reflect
those of the instance.

An instance is a tuple `(n, E, s, t)` of a vertex count `n`, a list `E` of pairs of natural
numbers (the edges; pairs with an end `≥ n` are ignored) and two vertices `s`, `t`.

* `ustconSpec`: the instance has `s < n`, `t < n` and a simple path from `s` to `t`, stated exactly
  as the proposition inside the decision problem of undirected `s`-`t` connectivity;
  `ustconSpec_iff_reflTransGen` restates it with `Relation.ReflTransGen`.
* The dart graph `dartGraph n E a b`: its vertices are the darts `0, …, 2|E| - 1`, dart `2j + c`
  being the end `c` of edge `j`; its labels are pairs `L × L`. At a *valid* dart (both ends of its
  edge are `< n`), the label `(a, a)` leads to the other dart of the same edge, `(a, b)` to the next
  valid dart of the same value in index order and `(b, a)` to the previous one (each a loop when
  there is none), and every other label is a loop; at an invalid dart every label is a loop.
  It is a rotation map (`dartGraph`), and for `a ≠ b` the label `(b, b)` is a loop at every dart
  (`dartGraph_rot_loop`).
* `ustconSpec_iff_exists_dart`: for `a ≠ b`, the instance is a yes-instance iff `s < n`, `t < n`
  and either `s = t` or some valid dart of value `s` reaches some valid dart of value `t`;
  `ustconSpec_iff_firstDart` may take the first valid dart of value `s` as the start.

Reachability is the existence of a list of labels whose walk (`walkEnd`) joins the two vertices.
The next and previous darts of a value join all valid darts of that value in one path; Reingold
uses a cycle instead, which gives the same components.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON

open MathlibExt.Combinatorics

/-! ### The problem -/

/-- **Undirected s-t connectivity, after decoding.** For an instance `i = (n, E, s, t)` with
$n, s, t \in \mathbb{N}$ and a list $E$ of pairs of natural numbers, `ustconSpec i` holds when
$s < n$, $t < n$ and there is a list `path` of pairwise distinct natural numbers $v_0, \dots, v_k$,
all less than $n$, with `path.getD 0 0 = s`, `path.getD (path.length - 1) 0 = t` and, for every
$j$ with $j + 1 <$ `path.length`, $(v_j, v_{j+1}) \in E$ or $(v_{j+1}, v_j) \in E$. This is the
proposition decided by the decision problem of undirected `s`-`t` connectivity on a decoded
instance. -/
def ustconSpec (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : Prop :=
  i.2.2.1 < i.1 ∧ i.2.2.2 < i.1 ∧
    ∃ path : List ℕ, path.Nodup ∧
      path.getD 0 0 = i.2.2.1 ∧
      path.getD (path.length - 1) 0 = i.2.2.2 ∧
      (∀ v ∈ path, v < i.1) ∧
      ∀ j, j + 1 < path.length →
        ((path.getD j 0, path.getD (j + 1) 0) ∈ i.2.1 ∨
          (path.getD (j + 1) 0, path.getD j 0) ∈ i.2.1)

/-- **Adjacency in an instance.** For $n \in \mathbb{N}$ and a list $E$ of pairs, vertices $u$ and
$v$ are adjacent when $u < n$, $v < n$ and $(u, v) \in E$ or $(v, u) \in E$. -/
def InstAdj (n : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  u < n ∧ v < n ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

/-- **Adjacency in an instance is symmetric.** -/
theorem InstAdj.symm {n : ℕ} {E : List (ℕ × ℕ)} {u v : ℕ} (h : InstAdj n E u v) :
    InstAdj n E v u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- A list whose consecutive entries are listed edges, all below `n`, joins its first entry to its
last one. -/
private theorem reflTransGen_of_chain (n : ℕ) (E : List (ℕ × ℕ)) :
    ∀ p : List ℕ, (∀ v ∈ p, v < n) →
      (∀ j, j + 1 < p.length →
        ((p.getD j 0, p.getD (j + 1) 0) ∈ E ∨ (p.getD (j + 1) 0, p.getD j 0) ∈ E)) →
      Relation.ReflTransGen (InstAdj n E) (p.getD 0 0) (p.getD (p.length - 1) 0)
  | [], _, _ => Relation.ReflTransGen.refl
  | [_], _, _ => Relation.ReflTransGen.refl
  | x :: y :: r, hlt, hadj => by
    have ih := reflTransGen_of_chain n E (y :: r) (fun v hv => hlt v (List.mem_cons_of_mem _ hv))
      (fun j hj => by
        have := hadj (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
        simpa using this)
    have h0 : (x, y) ∈ E ∨ (y, x) ∈ E := by simpa using hadj 0 (by simp)
    refine Relation.ReflTransGen.head (b := y) ⟨hlt x (by simp), hlt y (by simp), h0⟩ ?_
    simpa using ih

/-- Reachability in an instance gives a simple path, obtained by shortening a walk of
`SimpleGraph.fromRel`. -/
private theorem exists_path_of_reflTransGen {n : ℕ} {E : List (ℕ × ℕ)} {s t : ℕ} (ht : t < n)
    (h : Relation.ReflTransGen (InstAdj n E) s t) :
    ∃ path : List ℕ, path.Nodup ∧ path.getD 0 0 = s ∧ path.getD (path.length - 1) 0 = t ∧
      (∀ v ∈ path, v < n) ∧ ∀ j, j + 1 < path.length →
        ((path.getD j 0, path.getD (j + 1) 0) ∈ E ∨
          (path.getD (j + 1) 0, path.getD j 0) ∈ E) := by
  classical
  let G : SimpleGraph ℕ := SimpleGraph.fromRel fun u v => u < n ∧ v < n ∧ (u, v) ∈ E
  have hG : ∀ u v, G.Adj u v → u < n ∧ v < n ∧ ((u, v) ∈ E ∨ (v, u) ∈ E) := by
    intro u v huv
    rcases (SimpleGraph.fromRel_adj _ u v).1 huv with ⟨-, ⟨hu, hv, he⟩ | ⟨hv, hu, he⟩⟩
    · exact ⟨hu, hv, Or.inl he⟩
    · exact ⟨hu, hv, Or.inr he⟩
  have hreach : G.Reachable s t := by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    clear ht
    induction h with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      by_cases heq : u = v
      · exact heq ▸ ih
      · refine ih.tail ((SimpleGraph.fromRel_adj _ u v).2 ⟨heq, ?_⟩)
        rcases huv with ⟨hu, hv, he | he⟩
        · exact Or.inl ⟨hu, hv, he⟩
        · exact Or.inr ⟨hv, hu, he⟩
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  have hlen : p.1.support.length = p.1.length + 1 := p.1.length_support
  have hget : ∀ j, j ≤ p.1.length → p.1.support.getD j 0 = p.1.getVert j := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega), SimpleGraph.Walk.support_getElem_eq_getVert]
  refine ⟨p.1.support, p.2.support_nodup, ?_, ?_, ?_, ?_⟩
  · rw [hget 0 (Nat.zero_le _), SimpleGraph.Walk.getVert_zero]
  · rw [hlen, Nat.add_sub_cancel, hget _ le_rfl, SimpleGraph.Walk.getVert_length]
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    rw [SimpleGraph.Walk.support_getElem_eq_getVert]
    rcases Nat.lt_or_ge j p.1.length with hj' | hj'
    · exact (hG _ _ (p.1.adj_getVert_succ hj')).1
    · rw [SimpleGraph.Walk.getVert_of_length_le _ hj']
      exact ht
  · intro j hj
    rw [hget j (by omega), hget (j + 1) (by omega)]
    exact (hG _ _ (p.1.adj_getVert_succ (by omega))).2.2

/-- **The problem as reachability.** `ustconSpec (n, E, s, t)` holds iff $s < n$, $t < n$ and $t$
is reachable from $s$ along `InstAdj n E`. -/
theorem ustconSpec_iff_reflTransGen {n : ℕ} {E : List (ℕ × ℕ)} {s t : ℕ} :
    ustconSpec (n, E, s, t) ↔ s < n ∧ t < n ∧ Relation.ReflTransGen (InstAdj n E) s t := by
  unfold ustconSpec
  constructor
  · rintro ⟨hs, ht, path, -, h0, hl, hlt, hadj⟩
    refine ⟨hs, ht, ?_⟩
    have := reflTransGen_of_chain n E path hlt hadj
    rwa [h0, hl] at this
  · rintro ⟨hs, ht, h⟩
    exact ⟨hs, ht, exists_path_of_reflTransGen ht h⟩

/-! ### Bounded searches -/

/-- **Upward search.** For `p : ℕ → Bool` and $a, c \in \mathbb{N}$, `findUp p a c` tests
$a, a + 1, \dots, a + c - 1$ in this order and returns the first $j$ with `p j`, or `none`. -/
def findUp (p : ℕ → Bool) (a : ℕ) : ℕ → Option ℕ
  | 0 => none
  | c + 1 => if p a then some a else findUp p (a + 1) c

/-- **Downward search.** For `p : ℕ → Bool` and $b \in \mathbb{N}$, `findDown p b` tests
$b - 1, b - 2, \dots, 0$ in this order and returns the first $j$ with `p j`, or `none`. -/
def findDown (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | b + 1 => if p b then some b else findDown p b

/-- **The upward search finds the least hit.** `findUp p a c = some j` iff $a \le j < a + c$,
`p j` holds and `p i` fails for all $a \le i < j$. -/
theorem findUp_eq_some_iff {p : ℕ → Bool} {a c j : ℕ} :
    findUp p a c = some j ↔
      a ≤ j ∧ j < a + c ∧ p j = true ∧ ∀ i, a ≤ i → i < j → p i = false := by
  induction c generalizing a with
  | zero =>
    simp only [findUp, reduceCtorEq, false_iff, not_and]
    intro h1 h2
    omega
  | succ c ih =>
    simp only [findUp]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, hpa, fun i h1 h2 => by omega⟩
      · rintro ⟨h1, -, -, h4⟩
        by_contra hne
        have := h4 a le_rfl (by omega)
        simp [hpa] at this
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, by omega, h3, fun i hi1 hi2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
        · simpa using hpa
        · exact h4 i hi1 hi2
      · rintro ⟨h1, h2, h3, h4⟩
        have hne : j ≠ a := by
          rintro rfl
          exact hpa h3
        exact ⟨by omega, by omega, h3, fun i hi1 hi2 => h4 i (by omega) hi2⟩

/-- **The upward search succeeds on a hit.** If `p i` holds for some $a \le i < a + c$, then
`findUp p a c` returns some $j \le i$. -/
theorem exists_findUp_eq_some {p : ℕ → Bool} {a c i : ℕ} (hi : p i = true) (h1 : a ≤ i)
    (h2 : i < a + c) : ∃ j, findUp p a c = some j ∧ j ≤ i := by
  induction c generalizing a with
  | zero => omega
  | succ c ih =>
    simp only [findUp]
    by_cases hpa : p a = true
    · exact ⟨a, by simp only [hpa, ↓reduceIte], h1⟩
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
      have hne : i ≠ a := by
        rintro rfl
        exact hpa hi
      exact ih (by omega) (by omega)

/-- **The downward search finds the greatest hit.** `findDown p b = some j` iff $j < b$, `p j`
holds and `p i` fails for all $j < i < b$. -/
theorem findDown_eq_some_iff {p : ℕ → Bool} {b j : ℕ} :
    findDown p b = some j ↔ j < b ∧ p j = true ∧ ∀ i, j < i → i < b → p i = false := by
  induction b with
  | zero =>
    simp only [findDown, reduceCtorEq, false_iff, not_and]
    intro h
    omega
  | succ b ih =>
    simp only [findDown]
    by_cases hb : p b = true
    · simp only [hb, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega, hb, fun i h1 h2 => by omega⟩
      · rintro ⟨h1, -, h3⟩
        by_contra hne
        have := h3 b (by omega) (by omega)
        simp [hb] at this
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, h2, fun i hi1 hi2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi2 with hi2 | rfl
        · exact h3 i hi1 hi2
        · simpa using hb
      · rintro ⟨h1, h2, h3⟩
        have hne : j ≠ b := by
          rintro rfl
          exact hb h2
        exact ⟨by omega, h2, fun i hi1 hi2 => h3 i hi1 (by omega)⟩

/-- **The downward search succeeds on a hit.** If `p i` holds for some $i < b$, then
`findDown p b` returns some $j \ge i$. -/
theorem exists_findDown_eq_some {p : ℕ → Bool} {b i : ℕ} (hi : p i = true) (h : i < b) :
    ∃ j, findDown p b = some j ∧ i ≤ j := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [findDown]
    by_cases hb : p b = true
    · exact ⟨b, by simp only [hb, ↓reduceIte], by omega⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hne : i ≠ b := by
        rintro rfl
        exact hb hi
      exact ih (by omega)

/-! ### Walks in a rotation map -/

section Walk

variable {V L : Type*}

/-- **End of a walk.** For a rotation map `G`, a vertex `u` and a list of labels `ls`, the end of
the walk that starts at `u` and follows the labels of `ls` from left to right, each step going from
`v` along label `l` to `(G.rot (v, l)).1`. -/
def walkEnd (G : RotationMap V L) (u : V) (ls : List L) : V :=
  ls.foldl (fun v l => (G.rot (v, l)).1) u

/-- **Reachability in a rotation map.** `v` is reachable from `u` when some list of labels leads
from `u` to `v`. -/
def Reachable (G : RotationMap V L) (u v : V) : Prop :=
  ∃ ls : List L, walkEnd G u ls = v

variable {G : RotationMap V L}

@[simp]
theorem walkEnd_nil (u : V) : walkEnd G u [] = u := rfl

@[simp]
theorem walkEnd_cons (u : V) (l : L) (ls : List L) :
    walkEnd G u (l :: ls) = walkEnd G (G.rot (u, l)).1 ls := rfl

theorem walkEnd_append (u : V) (ls ls' : List L) :
    walkEnd G u (ls ++ ls') = walkEnd G (walkEnd G u ls) ls' :=
  List.foldl_append

/-- **Reachability is reflexive.** -/
theorem Reachable.refl (u : V) : Reachable G u u := ⟨[], rfl⟩

/-- **One step is reachable.** -/
theorem reachable_rot (u : V) (l : L) : Reachable G u (G.rot (u, l)).1 := ⟨[l], rfl⟩

/-- **Reachability is transitive.** -/
theorem Reachable.trans {u v w : V} (h₁ : Reachable G u v) (h₂ : Reachable G v w) :
    Reachable G u w := by
  obtain ⟨ls, rfl⟩ := h₁
  obtain ⟨ls', rfl⟩ := h₂
  exact ⟨ls ++ ls', walkEnd_append _ _ _⟩

/-- **Reachability is symmetric.** A walk is reversed by following back, at each vertex, the label
that the rotation map returned. -/
theorem Reachable.symm {u v : V} (h : Reachable G u v) : Reachable G v u := by
  obtain ⟨ls, rfl⟩ := h
  induction ls generalizing u with
  | nil => exact ⟨[], rfl⟩
  | cons l ls ih =>
    obtain ⟨ls', h'⟩ := ih (u := (G.rot (u, l)).1)
    refine ⟨ls' ++ [(G.rot (u, l)).2], ?_⟩
    rw [walkEnd_cons, walkEnd_append, h']
    change (G.rot ((G.rot (u, l)).1, (G.rot (u, l)).2)).1 = u
    rw [Prod.mk.eta, G.rot_rot]

end Walk

/-! ### The dart graph -/

variable (n : ℕ) (E : List (ℕ × ℕ))

/-- **Edge of a dart.** Dart $k$ lies on edge number $\lfloor k / 2 \rfloor$ of $E$; past the end of
$E$ the edge is $(0, 0)$. -/
def dartEdge (k : ℕ) : ℕ × ℕ := E.getD (k / 2) (0, 0)

/-- **Value of a dart.** The vertex of the instance at dart $k$: the first entry of its edge when
$k$ is even and the second when $k$ is odd. -/
def dartValue (k : ℕ) : ℕ := if k % 2 = 0 then (dartEdge E k).1 else (dartEdge E k).2

/-- **Valid dart.** Dart $k$ is valid when $k < 2|E|$ and both entries of its edge are less than
$n$. -/
def dartValid (k : ℕ) : Bool :=
  decide (k < 2 * E.length) && decide ((dartEdge E k).1 < n) && decide ((dartEdge E k).2 < n)

/-- **Partner dart.** The other dart of the same edge: $k + 1$ for even $k$ and $k - 1$ for odd
$k$. -/
def dartPartner (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k - 1

/-- **Darts of the same class.** `sameClass n E k j` holds when dart $j$ is valid and has the same
value as dart $k$. -/
def sameClass (k j : ℕ) : Bool := dartValid n E j && dartValue E j == dartValue E k

/-- **Next dart of the same value.** The least valid dart $j$ with $k < j < 2|E|$ and the value of
$k$, if any. -/
def nextDart (k : ℕ) : Option ℕ := findUp (sameClass n E k) (k + 1) (2 * E.length - (k + 1))

/-- **Previous dart of the same value.** The greatest valid dart $j < k$ with the value of $k$, if
any. -/
def prevDart (k : ℕ) : Option ℕ := findDown (sameClass n E k) k

/-- **First dart of a value.** The least valid dart $k < 2|E|$ of value $s$, if any. -/
def firstDart (s : ℕ) : Option ℕ :=
  findUp (fun k => dartValid n E k && dartValue E k == s) 0 (2 * E.length)

variable {L : Type*} [DecidableEq L]

/-- **One step in the dart graph.** For labels $a, b$, a dart $k$ and a label $l \in L \times L$:
if $k$ is valid, $l = (a, a)$ gives the partner dart (label kept), $l = (a, b)$ gives the next dart
of the same value with label $(b, a)$, $l = (b, a)$ gives the previous one with label $(a, b)$
(the cases tested in this order); when that dart does not exist, and for every other label or
an invalid $k$, the result is $(k, l)$. -/
def dartStep (a b : L) (k : ℕ) (l : L × L) : ℕ × (L × L) :=
  if dartValid n E k then
    if l = (a, a) then (dartPartner k, l)
    else if l = (a, b) then
      match nextDart n E k with
      | some j => (j, (b, a))
      | none => (k, l)
    else if l = (b, a) then
      match prevDart n E k with
      | some j => (j, (a, b))
      | none => (k, l)
    else (k, l)
  else (k, l)

variable {n E}

theorem dartValid_eq_true {k : ℕ} :
    dartValid n E k = true ↔
      k < 2 * E.length ∧ (dartEdge E k).1 < n ∧ (dartEdge E k).2 < n := by
  simp [dartValid, and_assoc]

theorem sameClass_eq_true {k j : ℕ} :
    sameClass n E k j = true ↔ dartValid n E j = true ∧ dartValue E j = dartValue E k := by
  simp [sameClass]

private theorem dartPartner_spec {k : ℕ} (hk : dartValid n E k = true) :
    dartValid n E (dartPartner k) = true ∧ dartPartner (dartPartner k) = k ∧
      dartEdge E (dartPartner k) = dartEdge E k := by
  rw [dartValid_eq_true] at hk
  have hdiv : dartPartner k / 2 = k / 2 := by
    unfold dartPartner
    split_ifs <;> omega
  have hedge : dartEdge E (dartPartner k) = dartEdge E k := by
    unfold dartEdge
    rw [hdiv]
  refine ⟨?_, ?_, hedge⟩
  · rw [dartValid_eq_true, hedge]
    refine ⟨?_, hk.2⟩
    unfold dartPartner
    split_ifs <;> omega
  · unfold dartPartner
    split_ifs <;> omega

private theorem next_spec {k j : ℕ} (hk : dartValid n E k = true) (h : nextDart n E k = some j) :
    prevDart n E j = some k ∧ dartValid n E j = true ∧ dartValue E j = dartValue E k := by
  rw [nextDart, findUp_eq_some_iff] at h
  obtain ⟨h1, -, h3, h4⟩ := h
  rw [sameClass_eq_true] at h3
  have hcl : sameClass n E j = sameClass n E k := by
    funext i
    simp [sameClass, h3.2]
  refine ⟨?_, h3⟩
  rw [prevDart, hcl, findDown_eq_some_iff]
  exact ⟨by omega, sameClass_eq_true.2 ⟨hk, rfl⟩, fun i hi1 hi2 => h4 i hi1 hi2⟩

private theorem prev_spec {k j : ℕ} (hk : dartValid n E k = true) (h : prevDart n E k = some j) :
    nextDart n E j = some k ∧ dartValid n E j = true ∧ dartValue E j = dartValue E k := by
  rw [prevDart, findDown_eq_some_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [sameClass_eq_true] at h2
  have hcl : sameClass n E j = sameClass n E k := by
    funext i
    simp [sameClass, h2.2]
  have hk2 := (dartValid_eq_true.1 hk).1
  refine ⟨?_, h2⟩
  rw [nextDart, hcl, findUp_eq_some_iff]
  exact ⟨by omega, by omega, sameClass_eq_true.2 ⟨hk, rfl⟩, fun i hi1 hi2 => h3 i (by omega) hi2⟩

/-- **The dart graph stays among the darts.** -/
theorem dartStep_fst_lt (a b : L) {k : ℕ} (hk : k < 2 * E.length) (l : L × L) :
    (dartStep n E a b k l).1 < 2 * E.length := by
  unfold dartStep
  split_ifs with hv h1 h2 h3
  · exact (dartValid_eq_true.1 (dartPartner_spec hv).1).1
  · rcases hn : nextDart n E k with _ | j
    · exact hk
    · exact (dartValid_eq_true.1 (next_spec hv hn).2.1).1
  · rcases hp : prevDart n E k with _ | j
    · exact hk
    · exact (dartValid_eq_true.1 (prev_spec hv hp).2.1).1
  · exact hk
  · exact hk

/-- **The dart step is an involution.** -/
theorem dartStep_dartStep (a b : L) (k : ℕ) (l : L × L) :
    dartStep n E a b (dartStep n E a b k l).1 (dartStep n E a b k l).2 = (k, l) := by
  by_cases hv : dartValid n E k = true
  · by_cases h1 : l = (a, a)
    · subst h1
      obtain ⟨hpv, hpp, -⟩ := dartPartner_spec hv
      simp [dartStep, hv, hpv, hpp]
    · by_cases h2 : l = (a, b)
      · subst h2
        have hab : a ≠ b := fun h => h1 (by rw [h])
        rcases hn : nextDart n E k with _ | j
        · simp [dartStep, hv, hab.symm, hn]
        · obtain ⟨hp, hjv, -⟩ := next_spec hv hn
          simp [dartStep, hv, hab, hab.symm, hn, hjv, hp]
      · by_cases h3 : l = (b, a)
        · subst h3
          have hba : b ≠ a := fun h => h1 (by rw [h])
          rcases hp : prevDart n E k with _ | j
          · simp [dartStep, hv, hba, hba.symm, hp]
          · obtain ⟨hn, hjv, -⟩ := prev_spec hv hp
            simp [dartStep, hv, hba, hba.symm, hp, hn, hjv]
        · simp [dartStep, hv, h1, h2, h3]
  · simp [dartStep, hv]

variable (n E) in
/-- **The dart graph of an instance.** For an instance with edge list $E$ and vertex bound $n$ and
two labels $a, b \in L$, the rotation map on the darts `Fin (2 * E.length)` with labels $L \times L$
given by `dartStep n E a b`: at a valid dart, label $(a, a)$ follows the edge to the partner dart,
labels $(a, b)$ and $(b, a)$ move to the next and the previous valid dart of the same value,
returning the label $(b, a)$, respectively $(a, b)$ (a loop when there is none), and every other
label is a loop; at an invalid dart every label is a loop. -/
def dartGraph (a b : L) : RotationMap (Fin (2 * E.length)) (L × L) where
  rot p := (⟨(dartStep n E a b p.1 p.2).1, dartStep_fst_lt a b p.1.2 p.2⟩,
    (dartStep n E a b p.1 p.2).2)
  rot_rot p := by
    obtain ⟨⟨k, hk⟩, l⟩ := p
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (dartStep_dartStep (n := n) (E := E) a b k l)
    exact Prod.ext (Fin.ext h1) h2

@[simp]
theorem dartGraph_rot_fst_val (a b : L) (p : Fin (2 * E.length) × (L × L)) :
    ((dartGraph n E a b).rot p).1.1 = (dartStep n E a b p.1 p.2).1 := rfl

/-- **The dart graph has a loop at every vertex.** For $a \ne b$, the label $(b, b)$ is a loop at
every dart. -/
theorem dartGraph_rot_loop {a b : L} (hab : a ≠ b) (v : Fin (2 * E.length)) :
    (dartGraph n E a b).rot (v, (b, b)) = (v, (b, b)) := by
  have : dartStep n E a b v.1 (b, b) = (v.1, (b, b)) := by
    simp [dartStep, hab.symm]
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
  exact Prod.ext (Fin.ext h1) h2

private theorem dartEdge_mem {k : ℕ} (hk : k < 2 * E.length) : dartEdge E k ∈ E := by
  unfold dartEdge
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- A step from a valid dart reaches a valid dart, and the values are joined in the instance. -/
private theorem dartStep_spec (a b : L) {k : ℕ} (hk : dartValid n E k = true) (l : L × L) :
    dartValid n E (dartStep n E a b k l).1 = true ∧
      Relation.ReflTransGen (InstAdj n E) (dartValue E k) (dartValue E (dartStep n E a b k l).1) := by
  have hk' := dartValid_eq_true.1 hk
  unfold dartStep
  simp only [hk, ↓reduceIte]
  split_ifs with h1 h2 h3
  · obtain ⟨hpv, -, hpe⟩ := dartPartner_spec hk
    refine ⟨hpv, Relation.ReflTransGen.single ?_⟩
    have hmem := dartEdge_mem hk'.1
    unfold dartValue
    rw [hpe]
    unfold dartPartner
    by_cases hpar : k % 2 = 0
    · have h' : ¬(k + 1) % 2 = 0 := by omega
      simp only [hpar, h', ↓reduceIte]
      exact ⟨hk'.2.1, hk'.2.2, Or.inl hmem⟩
    · have h' : (k - 1) % 2 = 0 := by omega
      simp only [hpar, h', ↓reduceIte]
      exact ⟨hk'.2.2, hk'.2.1, Or.inr hmem⟩
  · rcases hn : nextDart n E k with _ | j
    · exact ⟨hk, .refl⟩
    · obtain ⟨-, hjv, hjval⟩ := next_spec hk hn
      exact ⟨hjv, by rw [hjval]⟩
  · rcases hp : prevDart n E k with _ | j
    · exact ⟨hk, .refl⟩
    · obtain ⟨-, hjv, hjval⟩ := prev_spec hk hp
      exact ⟨hjv, by rw [hjval]⟩
  · exact ⟨hk, .refl⟩

/-- Walks from a valid dart stay among valid darts, and their values stay in one component of the
instance. -/
private theorem walkEnd_spec (a b : L) (ls : List (L × L)) :
    ∀ x : Fin (2 * E.length), dartValid n E x = true →
      dartValid n E (walkEnd (dartGraph n E a b) x ls).1 = true ∧
        Relation.ReflTransGen (InstAdj n E) (dartValue E x)
          (dartValue E (walkEnd (dartGraph n E a b) x ls).1) := by
  induction ls with
  | nil => exact fun x hx => ⟨hx, .refl⟩
  | cons l ls ih =>
    intro x hx
    have h1 := dartStep_spec a b hx l
    obtain ⟨h2, h3⟩ := ih ((dartGraph n E a b).rot (x, l)).1 h1.1
    exact ⟨h2, h1.2.trans h3⟩

/-- Every edge of the instance joins two valid darts by the label `(a, a)`. -/
private theorem exists_dart_of_instAdj (a b : L) {u v : ℕ} (h : InstAdj n E u v) :
    ∃ x y : Fin (2 * E.length), dartValid n E x = true ∧ dartValid n E y = true ∧
      dartValue E x = u ∧ dartValue E y = v ∧ Reachable (dartGraph n E a b) x y := by
  have key : ∀ {u v : ℕ}, u < n → v < n → (u, v) ∈ E →
      ∃ x y : Fin (2 * E.length), dartValid n E x = true ∧ dartValid n E y = true ∧
        dartValue E x = u ∧ dartValue E y = v ∧ Reachable (dartGraph n E a b) x y := by
    intro u v hu hv he
    obtain ⟨j, hj, hjE⟩ := List.getElem_of_mem he
    have e0 : dartEdge E (2 * j) = (u, v) := by
      rw [dartEdge, show 2 * j / 2 = j by omega, List.getD_eq_getElem _ _ hj, hjE]
    have e1 : dartEdge E (2 * j + 1) = (u, v) := by
      rw [dartEdge, show (2 * j + 1) / 2 = j by omega, List.getD_eq_getElem _ _ hj, hjE]
    have hx : dartValid n E (2 * j) = true := by
      rw [dartValid_eq_true, e0]
      exact ⟨by omega, hu, hv⟩
    have hy : dartValid n E (2 * j + 1) = true := by
      rw [dartValid_eq_true, e1]
      exact ⟨by omega, hu, hv⟩
    refine ⟨⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩, hx, hy, ?_, ?_, [(a, a)], ?_⟩
    · simp [dartValue, e0]
    · have h' : ¬(2 * j + 1) % 2 = 0 := by omega
      simp only [dartValue, e1, h', ↓reduceIte]
    · apply Fin.ext
      simp [walkEnd, dartStep, hx, dartPartner]
  rcases h with ⟨hu, hv, he | he⟩
  · exact key hu hv he
  · obtain ⟨x, y, hx, hy, hxv, hyv, hr⟩ := key hv hu he
    exact ⟨y, x, hy, hx, hyv, hxv, hr.symm⟩

/-- A valid dart reaches every later valid dart of its value, by stepping back along the
previous darts. -/
private theorem reachable_of_le {a b : L} (hab : a ≠ b) {x : Fin (2 * E.length)}
    (hx : dartValid n E x = true) :
    ∀ (k : ℕ) (hk : k < 2 * E.length), dartValid n E k = true →
      dartValue E k = dartValue E x → x.1 ≤ k → Reachable (dartGraph n E a b) x ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hkv hkval hxk
    rcases Nat.eq_or_lt_of_le hxk with hxk | hxk
    · have : x = ⟨k, hk⟩ := Fin.ext hxk
      rw [this]
      exact Reachable.refl _
    · obtain ⟨j, hj, hxj⟩ := exists_findDown_eq_some (p := sameClass n E k)
        (sameClass_eq_true.2 ⟨hx, hkval.symm⟩) hxk
      have hj' : prevDart n E k = some j := hj
      obtain ⟨-, hjv, hjval⟩ := prev_spec hkv hj'
      have hjk : j < k := (findDown_eq_some_iff.1 hj).1
      have hstep : Reachable (dartGraph n E a b) ⟨k, hk⟩ ⟨j, by omega⟩ := by
        refine ⟨[(b, a)], Fin.ext ?_⟩
        simp [walkEnd, dartStep, hkv, hab, hab.symm, hj']
      exact (ih j hjk (by omega) hjv (hjval.trans hkval) hxj).trans hstep.symm

/-- Valid darts of equal value are joined in the dart graph. -/
private theorem reachable_of_dartValue_eq {a b : L} (hab : a ≠ b) {x y : Fin (2 * E.length)}
    (hx : dartValid n E x = true) (hy : dartValid n E y = true)
    (hxy : dartValue E x = dartValue E y) : Reachable (dartGraph n E a b) x y := by
  rcases le_total x.1 y.1 with hle | hle
  · exact reachable_of_le hab hx y.1 y.2 hy hxy.symm hle
  · exact (reachable_of_le hab hy x.1 x.2 hx hxy hle).symm

/-- Reachability in the instance gives reachability between darts. -/
private theorem dart_of_reflTransGen {a b : L} (hab : a ≠ b) {s t : ℕ}
    (h : Relation.ReflTransGen (InstAdj n E) s t) :
    s = t ∨ ∃ x y : Fin (2 * E.length), dartValid n E x = true ∧ dartValid n E y = true ∧
      dartValue E x = s ∧ dartValue E y = t ∧ Reachable (dartGraph n E a b) x y := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail u v _ huv ih =>
    obtain ⟨x', y', hx', hy', hvx, hvy, hr⟩ := exists_dart_of_instAdj a b huv
    right
    rcases ih with rfl | ⟨x, y, hx, hy, hvx0, hvy0, hr0⟩
    · exact ⟨x', y', hx', hy', hvx, hvy, hr⟩
    · exact ⟨x, y', hx, hy', hvx0, hvy,
        hr0.trans ((reachable_of_dartValue_eq hab hy hx' (hvy0.trans hvx.symm)).trans hr)⟩

/-- **The problem through the dart graph.** For labels $a \ne b$, `ustconSpec (n, E, s, t)` holds
iff $s < n$, $t < n$ and either $s = t$ or some valid dart of value $s$ reaches some valid dart of
value $t$ in `dartGraph n E a b`. -/
theorem ustconSpec_iff_exists_dart {a b : L} (hab : a ≠ b) {s t : ℕ} :
    ustconSpec (n, E, s, t) ↔ s < n ∧ t < n ∧
      (s = t ∨ ∃ x y : Fin (2 * E.length), dartValid n E x = true ∧ dartValid n E y = true ∧
        dartValue E x = s ∧ dartValue E y = t ∧ Reachable (dartGraph n E a b) x y) := by
  rw [ustconSpec_iff_reflTransGen]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨dart_of_reflTransGen hab, ?_⟩
  rintro (rfl | ⟨x, y, hx, -, rfl, rfl, ls, rfl⟩)
  · exact .refl
  · exact (walkEnd_spec a b ls x hx).2

/-- **The first dart of `s` may start the search.** For labels $a \ne b$,
`ustconSpec (n, E, s, t)` holds iff $s < n$, $t < n$ and either $s = t$ or the first valid dart
of value $s$ (`firstDart n E s`) exists and reaches some valid dart of value $t$ in
`dartGraph n E a b`. -/
theorem ustconSpec_iff_firstDart {a b : L} (hab : a ≠ b) {s t : ℕ} :
    ustconSpec (n, E, s, t) ↔ s < n ∧ t < n ∧
      (s = t ∨ ∃ x : Fin (2 * E.length), firstDart n E s = some x.1 ∧
        ∃ y : Fin (2 * E.length), dartValid n E y = true ∧ dartValue E y = t ∧
          Reachable (dartGraph n E a b) x y) := by
  rw [ustconSpec_iff_exists_dart hab]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr_right ?_
  constructor
  · rintro ⟨x, y, hx, hy, hxs, hyt, hr⟩
    obtain ⟨c, hc, -⟩ := exists_findUp_eq_some
      (p := fun k => dartValid n E k && dartValue E k == s) (a := 0) (c := 2 * E.length)
      (i := x.1)
      (by simp [hx, hxs]) (Nat.zero_le _) (by omega)
    obtain ⟨-, hc2, hc3, -⟩ := findUp_eq_some_iff.1 hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc3
    refine ⟨⟨c, by omega⟩, hc, y, hy, hyt, ?_⟩
    exact (reachable_of_dartValue_eq hab hc3.1 hx (hc3.2.trans hxs.symm)).trans hr
  · rintro ⟨x, hx, y, hy, hyt, hr⟩
    obtain ⟨-, -, hx3, -⟩ := findUp_eq_some_iff.1 hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx3
    exact ⟨x, y, hx3.1, hy, hx3.2, hyt, hr⟩

end Cslib.Complexity.USTCON
