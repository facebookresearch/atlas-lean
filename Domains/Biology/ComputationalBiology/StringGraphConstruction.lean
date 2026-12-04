/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.StringOverlap
public import CSLibExt.Bioinformatics.Assembly.SuffixPrefixMatch
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Lex
import CSLibExt.Bioinformatics.Indexing.SuffixArraySearch

/-!
# External-memory construction of the string graph

Bonizzoni, Della Vedova, Pirola, Previtali and Rizzi build the string graph of a set of reads in
two external-memory stages: first the overlap graph, from the Burrows–Wheeler transform, the
generalized suffix array and the LCP array of the reads, then the string graph, by removing the
reducible arcs. Reads are lists over a type `α` (for DNA, the alphabet `{A, C, G, T}`) and a read
set is `R : Set (List α)`, usually substring-free (`SubstringFree`).

An arc `(r, t, ℓ)` of the overlap graph is a suffix–prefix match `IsSPM R r t ℓ` of
`CSLibExt.Bioinformatics.Assembly.SuffixPrefixMatch`: reads `r, t ∈ R` whose length-`ℓ` suffix and
prefix agree, with `1 ≤ ℓ < min |r| |t|` (for a substring-free set, every nonempty overlap except
a read's overlap with itself along the whole read, `isSPM_iff_overlapMatch`). Its label is the
left extension `leftExtension (r, t, ℓ) = r.rdrop ℓ`. A path (`IsPath`) is a nonempty list of
consecutive arcs, its assembly (`assembly`) is its label word followed by its last read, an arc is
reducible (`IsReducible`) when another path between the same reads has the same assembly, and the
string graph keeps the other arcs (`IsStringArc`).

The reduction stage, Algorithm 5 of the source, is modeled at one read `z`: the input is the list
`E` of the arcs entering `z`, ordered by nondecreasing left-extension length (the lists
`Arc(p, z)` for `p = 1, 2, …`). Each pass (`reducePass`) scans `E` with one processed flag per
arc and a chunk of at most `M` kept arcs: an arc that a kept arc reduces is marked processed, and
an arc that no kept arc reduces joins the chunk while it has room. Passes repeat while some arc is
unprocessed (`reduceLoop`, `reduceArcs`), and each reads the `|E|` arcs and flags and writes the
`|E|` flags (`reduceRecords`). A kept arc `c` reduces an arc `e` when the string interval of the
reversed label of `c` contains that of `e` and the label of `c` is shorter (`intervalTest`), with
string intervals (`qInterval`) taken in any list `Lr` containing every suffix of every reversed
read, such as the suffixes of the reversed reads in lexicographic order.

## Main results

* `isReducible_iff`: for a substring-free read set, an arc `(r, t, ℓ)` is reducible exactly when
  another arc `(s, t, ℓ')` enters `t` with `lx_{s,t}^rev` a proper prefix of `lx_{r,t}^rev`
  (Lemma 26); `isReducible_iff_isTransitiveSPM`: equivalently, when it is a transitive
  suffix–prefix match.
* `exists_isStringArc_of_isReducible`: a reducible arc is reduced in that way by an arc of the
  string graph (Lemma 27).
* `setOf_assembly_isStringArc_eq`: the string graph has the same path assemblies as the overlap
  graph, for any read set; `IsPath.labels_append_eq`: the assembly of a path from `x` is also
  `x` followed by the right extensions of its arcs (Lemma 4).
* `prefix_ne_iff_qInterval_subset`: when the `S₂`-interval is nonempty, `S₁` is a proper prefix
  of `S₂` exactly when the `S₁`-interval contains it and `|S₁| < |S₂|` (Proposition 2);
  `mem_qInterval_of_le_of_le`: string intervals of a sorted list are intervals.
* `mem_reduceArcs_intervalTest_iff`: for a substring-free read set, Algorithm 5 keeps exactly the
  arcs of the string graph entering `z`, in `⌈d_z / M⌉` passes for the indegree `d_z` of `z` in
  the string graph; and `sum_reduceRecords_le`: over all reads it reads or writes at most
  `3 |E(G_O)| ⌈d / M⌉` records when every indegree in the string graph is at most `d`
  (Theorem 31). `reduceArcs_eq` is the underlying statement for any transitive test that
  increases a weight.

## Implementation notes

* Two reads with several overlaps give one arc per overlap length, as the seeds of the source's
  first stage do. A path is any nonempty sequence of consecutive arcs; reads may repeat.
* The first stage, computing the overlap graph from the three index files while reading
  `(3 + 6l) n` records (Corollary 25), and its comparison with BCRext are not stated. Its count
  refers to the lists scanned by the source's Algorithms 1, 2 and 3, and a statement needs a
  machine model with sequential files and a bounded main memory: without a memory bound, reading
  the three files once would already suffice.

## References

* P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, *An External-Memory
  Algorithm for String Graph Construction*, arXiv:1405.7520v2 (2015), Section 2 (Definition 2,
  Lemma 4, Proposition 2), Section 3 (Corollary 25) and Section 4 (Lemmas 26 and 27,
  Algorithm 5, Theorem 31).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.StringGraphConstruction

open Cslib.Bioinformatics.Assembly.SuffixPrefixMatch
open Cslib.Bioinformatics.Assembly.StringOverlap (OverlapMatch)

variable {α : Type*}

/-- **Substring-free read set.** A set `R` of reads is substring-free when no read is a substring
(`<:+:`, `List.IsInfix`) of a different read: a read that occurs in a read of `R` is that read.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Lemma 26 (its
hypothesis). -/
def SubstringFree (R : Set (List α)) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, r <:+: s → r = s

/-- **Arc of an overlap graph.** An arc is a triple `(r, t, ℓ)`: it goes from the read `r` to the
read `t`, whose overlap is the common string of length `ℓ`, the length-`ℓ` suffix of `r` and prefix
of `t`. Two reads with several overlaps give one arc per overlap length, one for each seed `S` of
the construction.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2, Definition 2, and
Section 3, Definition 4 (seeds). -/
abbrev Arc (α : Type*) : Type _ := List α × List α × ℕ

/-- **Left extension of an arc.** The left extension `lx` of the arc `(r, t, ℓ)` is `r` without its
last `ℓ` letters, so that `r = lx ++ ov` for the overlap `ov`; it labels the arc.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (left extension
`lx_{i,j}`) and Definition 2. -/
def leftExtension (a : Arc α) : List α := a.1.rdrop a.2.2

/-- **Right extension of an arc.** The right extension `rx` of the arc `(r, t, ℓ)` is `t` without
its first `ℓ` letters, so that `t = ov ++ rx`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (right extension
`rx_{i,j}`). -/
def rightExtension (a : Arc α) : List α := a.2.1.drop a.2.2

/-- **Path in a graph of reads.** `IsPath A x y p` says that `p` is a nonempty list of arcs
`(r, t, ℓ)`, each with `A r t ℓ`, the first leaving `x`, the last entering `y`, and each entering
the read that the next one leaves. Reads may repeat along a path.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (paths
`r_{i_1}, …, r_{i_k}` of the overlap graph). -/
inductive IsPath (A : List α → List α → ℕ → Prop) : List α → List α → List (Arc α) → Prop
  | single {r t : List α} {ℓ : ℕ} : A r t ℓ → IsPath A r t [(r, t, ℓ)]
  | cons {r s t : List α} {ℓ : ℕ} {p : List (Arc α)} :
      A r s ℓ → IsPath A s t p → IsPath A r t ((r, s, ℓ) :: p)

/-- **Label word of a path.** The concatenation `lx_{i_1,i_2} ⋯ lx_{i_{k-1},i_k}` of the left
extensions of the arcs of a path.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (assembly of a path).
-/
def labels (p : List (Arc α)) : List α := (p.map leftExtension).flatten

/-- **Assembly of a path.** The assembly of a path ending at the read `t` is
`lx_{i_1,i_2} ⋯ lx_{i_{k-1},i_k} t`: its label word followed by the last read.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (assembly of a path).
-/
def assembly (p : List (Arc α)) (t : List α) : List α := labels p ++ t

/-- **Reducible arc.** An arc `(r, t, ℓ)` of the overlap graph of `R` (`IsSPM R r t ℓ`) is reducible
when another path of the overlap graph from `r` to `t` has the same assembly `lx ++ t`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (reducible arcs, after
Myers). -/
def IsReducible (R : Set (List α)) (r t : List α) (ℓ : ℕ) : Prop :=
  IsSPM R r t ℓ ∧ ∃ p, IsPath (IsSPM R) r t p ∧ p ≠ [(r, t, ℓ)] ∧
    assembly p t = assembly [(r, t, ℓ)] t

/-- **Arc of the string graph.** The string graph of `R` keeps the arcs of the overlap graph that
are not reducible.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (string graph, after
Myers). -/
def IsStringArc (R : Set (List α)) (r t : List α) (ℓ : ℕ) : Prop :=
  IsSPM R r t ℓ ∧ ¬IsReducible R r t ℓ

variable {R : Set (List α)} {r s t x y : List α} {ℓ ℓ' ℓ'' : ℕ} {p q : List (Arc α)}
  {A B : List α → List α → ℕ → Prop}

/-- **Overlap-graph arcs of a substring-free read set.** For a substring-free set `R` and reads
`r t ∈ R`, `(r, t, ℓ)` is an arc (`IsSPM R r t ℓ`) exactly when the length-`ℓ` suffix of `r` is a
nonempty prefix of `t` (`OverlapMatch r t ℓ`, `0 < ℓ`), except for the overlap of a read with itself
along the whole read.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (overlaps and
Definition 2) and Section 3, Definition 4 (seeds are proper substrings). -/
theorem isSPM_iff_overlapMatch [DecidableEq α] (hR : SubstringFree R) (hr : r ∈ R)
    (ht : t ∈ R) :
    IsSPM R r t ℓ ↔ 0 < ℓ ∧ OverlapMatch r t ℓ ∧ ¬(r = t ∧ ℓ = r.length) := by
  constructor
  · rintro ⟨-, -, h1, hlt, heq⟩
    refine ⟨h1, ⟨(hlt.trans_le (min_le_left _ _)).le, (hlt.trans_le (min_le_right _ _)).le,
      by simpa [List.rtake] using heq⟩, ?_⟩
    rintro ⟨-, rfl⟩
    exact absurd (hlt.trans_le (min_le_left _ _)) (lt_irrefl _)
  · rintro ⟨h0, ⟨hlr, hlt, heq⟩, hne⟩
    have hrt : r.rtake ℓ = t.take ℓ := by simpa [List.rtake] using heq
    have h1 : ℓ < r.length := by
      refine lt_of_le_of_ne hlr fun he => hne ⟨hR r hr t ht ?_, he⟩
      have hr' : r = t.take ℓ := by rw [← hrt, he, List.rtake, Nat.sub_self, List.drop_zero]
      rw [hr']
      exact (List.take_prefix ℓ t).isInfix
    have h2 : ℓ < t.length := by
      refine lt_of_le_of_ne hlt fun he => ?_
      have htr : t = r.rtake ℓ := by rw [hrt, he, List.take_length]
      have := hR t ht r hr (htr ▸ (List.drop_suffix _ r).isInfix)
      subst this
      omega
    exact ⟨hr, ht, h0, lt_min h1 h2, hrt⟩

private theorem rdrop_ne_nil_of_isSPM (h : IsSPM R r t ℓ) : r.rdrop ℓ ≠ [] := by
  have := IsSPM.lt_length_left h
  intro he
  have := congrArg List.length he
  simp [length_rdrop] at this
  omega

private theorem rdrop_append_eq_of_isSPM (h : IsSPM R r t ℓ) : r.rdrop ℓ ++ t = r ++ t.drop ℓ := by
  conv_rhs => rw [← IsSPM.rdrop_append_take h]
  rw [List.append_assoc, List.take_append_drop]

private theorem IsPath.mono (hAB : ∀ r t ℓ, A r t ℓ → B r t ℓ) (h : IsPath A x y p) :
    IsPath B x y p := by
  induction h with
  | single h => exact .single (hAB _ _ _ h)
  | cons h _ ih => exact .cons (hAB _ _ _ h) ih

private theorem IsPath.append (h₁ : IsPath A x s p) (h₂ : IsPath A s y q) :
    IsPath A x y (p ++ q) := by
  induction h₁ with
  | single h => exact .cons h h₂
  | cons h _ ih => exact .cons h (ih h₂)

private theorem IsPath.ne_nil (h : IsPath A x y p) : p ≠ [] := by
  cases h <;> simp

private theorem labels_append (p q : List (Arc α)) : labels (p ++ q) = labels p ++ labels q := by
  simp [labels]

private theorem labels_cons (a : Arc α) (p : List (Arc α)) :
    labels (a :: p) = leftExtension a ++ labels p := by
  simp [labels]

private theorem labels_singleton (a : Arc α) : labels [a] = leftExtension a := by
  simp [labels]

private theorem assembly_singleton (r t : List α) (ℓ : ℕ) :
    assembly [(r, t, ℓ)] t = r.rdrop ℓ ++ t := by
  simp [assembly, labels, leftExtension]

/-- **Assembly through right extensions.** For a path of the overlap graph from `x` to `y`, the
assembly `lx_{i_1,i_2} ⋯ lx_{i_{k-1},i_k} y` equals `x rx_{i_1,i_2} ⋯ rx_{i_{k-1},i_k}`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2, Lemma 4. -/
theorem IsPath.labels_append_eq (h : IsPath (IsSPM R) x y p) :
    labels p ++ y = x ++ (p.map rightExtension).flatten := by
  induction h with
  | single h => simpa [labels, leftExtension, rightExtension] using rdrop_append_eq_of_isSPM h
  | @cons r s t ℓ p h _ ih =>
    rw [labels_cons, List.append_assoc, ih, List.map_cons, List.flatten_cons, ← List.append_assoc,
      ← List.append_assoc, leftExtension, rdrop_append_eq_of_isSPM h]
    rfl

private theorem IsPath.labels_ne_nil (h : IsPath (IsSPM R) x y p) : labels p ≠ [] := by
  cases h with
  | single h => simpa [labels, leftExtension] using rdrop_ne_nil_of_isSPM h
  | cons h _ =>
    rw [labels_cons]
    exact List.append_ne_nil_of_left_ne_nil (rdrop_ne_nil_of_isSPM h) _

private theorem length_leftExtension_le {a : Arc α} (ha : a ∈ p) :
    (leftExtension a).length ≤ (labels p).length := by
  induction p with
  | nil => simp at ha
  | cons b p ih =>
    rw [labels_cons, List.length_append]
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := ih ha; omega

private theorem IsPath.length_leftExtension_lt (h : IsPath (IsSPM R) x y p) (hp : 2 ≤ p.length)
    {a : Arc α} (ha : a ∈ p) : (leftExtension a).length < (labels p).length := by
  cases h with
  | single h => simp at hp
  | @cons r s t ℓ p h hp' =>
    have h1 := hp'.labels_ne_nil
    have h2 := rdrop_ne_nil_of_isSPM h
    rw [labels_cons, List.length_append]
    rcases List.mem_cons.1 ha with rfl | ha
    · have := List.length_pos_iff.2 h1; omega
    · have := length_leftExtension_le ha
      have := List.length_pos_iff.2 h2
      simp only [leftExtension] at *
      omega

-- Two arcs from `r` to `t` with the same label are the same arc.
private theorem two_le_length_of_isReducible (h : IsPath (IsSPM R) r t p) (hne : p ≠ [(r, t, ℓ)])
    (hℓ : ℓ < r.length) (hlab : labels p = r.rdrop ℓ) : 2 ≤ p.length := by
  cases h with
  | @single _ _ ℓ' h =>
    exfalso
    apply hne
    have h1 : (r.rdrop ℓ').length = (r.rdrop ℓ).length := by
      simpa [labels, leftExtension] using congrArg List.length hlab
    simp only [length_rdrop] at h1
    have h2 := IsSPM.lt_length_left h
    rw [show ℓ' = ℓ by omega]
  | cons h hp =>
    have := List.length_pos_iff.2 hp.ne_nil
    simp only [List.length_cons]
    omega

private theorem IsPath.forall_mem (h : IsPath A x y p) : ∀ a ∈ p, A a.1 a.2.1 a.2.2 := by
  induction h with
  | single h => simpa using h
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h
    · exact ih a ha

-- The last arc of a path.
private theorem IsPath.exists_eq_append (h : IsPath A x y p) :
    ∃ q s ℓ, p = q ++ [(s, y, ℓ)] ∧ A s y ℓ ∧ (q = [] ∧ s = x ∨ IsPath A x s q) := by
  induction h with
  | @single r t ℓ h => exact ⟨[], r, ℓ, rfl, h, .inl ⟨rfl, rfl⟩⟩
  | @cons r s t ℓ p h hp ih =>
    obtain ⟨q, s', ℓ', rfl, h', hq⟩ := ih
    refine ⟨(r, s, ℓ) :: q, s', ℓ', rfl, h', .inr ?_⟩
    rcases hq with ⟨rfl, rfl⟩ | hq
    · exact .single h
    · exact .cons h hq

private theorem labels_eq_of_isReducible (h : IsReducible R r t ℓ) :
    ∃ p, IsPath (IsSPM R) r t p ∧ p ≠ [(r, t, ℓ)] ∧ labels p = r.rdrop ℓ := by
  obtain ⟨-, p, hp, hne, hasm⟩ := h
  refine ⟨p, hp, hne, ?_⟩
  rwa [assembly_singleton, assembly, List.append_left_inj] at hasm

/-- **Every overlap arc is spelled by the string graph.** Every arc `(r, t, ℓ)` of the overlap graph
has a path of the string graph from `r` to `t` whose label word is `lx`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (removing the
reducible arcs keeps the assemblies). -/
theorem exists_isPath_isStringArc_of_isSPM (h : IsSPM R r t ℓ) :
    ∃ q, IsPath (IsStringArc R) r t q ∧ labels q = r.rdrop ℓ := by
  suffices H : ∀ n, ∀ r t ℓ, IsSPM R r t ℓ → (r.rdrop ℓ).length ≤ n →
      ∃ q, IsPath (IsStringArc R) r t q ∧ labels q = r.rdrop ℓ from H _ r t ℓ h le_rfl
  intro n
  induction n with
  | zero =>
    intro r t ℓ h hn
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) (rdrop_ne_nil_of_isSPM h)
  | succ n ih =>
    intro r t ℓ h hn
    by_cases hred : IsReducible R r t ℓ
    · obtain ⟨p, hp, hne, hlab⟩ := labels_eq_of_isReducible hred
      have h2 := two_le_length_of_isReducible hp hne (IsSPM.lt_length_left h) hlab
      -- Every arc of `p` has a shorter label, so the induction hypothesis applies to it.
      have hsh : ∀ a ∈ p, (leftExtension a).length ≤ n := fun a ha => by
        have := hp.length_leftExtension_lt h2 ha
        rw [hlab] at this
        omega
      suffices H : ∀ x y p, IsPath (IsSPM R) x y p → (∀ a ∈ p, (leftExtension a).length ≤ n) →
          ∃ q, IsPath (IsStringArc R) x y q ∧ labels q = labels p by
        obtain ⟨q, hq, hql⟩ := H r t p hp hsh
        exact ⟨q, hq, hql.trans hlab⟩
      intro x y p hp hsh
      induction hp with
      | @single r t ℓ h =>
        obtain ⟨q, hq, hql⟩ := ih r t ℓ h (by simpa [leftExtension] using hsh (r, t, ℓ) (by simp))
        exact ⟨q, hq, by simpa [labels, leftExtension] using hql⟩
      | @cons r s t ℓ p h _ ihp =>
        obtain ⟨q₁, hq₁, hql₁⟩ := ih r s ℓ h
          (by simpa [leftExtension] using hsh (r, s, ℓ) (by simp))
        obtain ⟨q₂, hq₂, hql₂⟩ := ihp fun a ha => hsh a (by simp [ha])
        exact ⟨q₁ ++ q₂, hq₁.append hq₂, by rw [labels_append, hql₁, hql₂, labels_cons]; rfl⟩
    · exact ⟨[(r, t, ℓ)], .single ⟨h, hred⟩, by simp [labels, leftExtension]⟩

/-- **Every overlap path is spelled by the string graph.** Every path of the overlap graph from `x`
to `y` has a path of the string graph from `x` to `y` with the same label word, hence the same
assembly.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (removing the
reducible arcs keeps the assemblies). -/
theorem exists_isPath_isStringArc (h : IsPath (IsSPM R) x y p) :
    ∃ q, IsPath (IsStringArc R) x y q ∧ labels q = labels p := by
  induction h with
  | @single r t ℓ h =>
    obtain ⟨q, hq, hql⟩ := exists_isPath_isStringArc_of_isSPM h
    exact ⟨q, hq, by simpa [labels, leftExtension] using hql⟩
  | @cons r s t ℓ p h _ ih =>
    obtain ⟨q₁, hq₁, hql₁⟩ := exists_isPath_isStringArc_of_isSPM h
    obtain ⟨q₂, hq₂, hql₂⟩ := ih
    exact ⟨q₁ ++ q₂, hq₁.append hq₂, by rw [labels_append, hql₁, hql₂, labels_cons]; rfl⟩

/-- **The string graph keeps every assembly.** The string graph and the overlap graph have the same
set of path assemblies.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (removing the
reducible arcs keeps the set of distinct assemblies). -/
theorem setOf_assembly_isStringArc_eq :
    {w | ∃ x y p, IsPath (IsStringArc R) x y p ∧ w = assembly p y} =
      {w | ∃ x y p, IsPath (IsSPM R) x y p ∧ w = assembly p y} := by
  ext w
  constructor
  · rintro ⟨x, y, p, hp, rfl⟩
    exact ⟨x, y, p, hp.mono fun _ _ _ h => h.1, rfl⟩
  · rintro ⟨x, y, p, hp, rfl⟩
    obtain ⟨q, hq, hql⟩ := exists_isPath_isStringArc hp
    exact ⟨x, y, q, hq, by rw [assembly, assembly, hql]⟩

private theorem rdrop_append_rdrop_of_isSPM (h₁ : IsSPM R r s ℓ) (h₂ : IsSPM R s t ℓ')
    (h : ℓ + ℓ' = s.length + ℓ'') : r.rdrop ℓ ++ s.rdrop ℓ' = r.rdrop ℓ'' := by
  have hr := IsSPM.lt_length_left h₁
  have hs := IsSPM.lt_length_right h₁
  have hs' := IsSPM.lt_length_left h₂
  have e₁ : s.rdrop ℓ' = (r.rtake ℓ).take (ℓ - ℓ'') := by
    rw [IsSPM.rtake_eq h₁, List.take_take, List.rdrop]
    congr 1
    omega
  have e₂ : r.rdrop ℓ'' = r.take (r.length - ℓ) ++ (r.rtake ℓ).take (ℓ - ℓ'') := by
    rw [List.rtake, ← List.take_add, List.rdrop]
    congr 1
    omega
  rw [e₁, e₂, List.rdrop]

/-- **Transitive suffix–prefix matches are reducible.** An arc `(r, t, ℓ)` with arcs `(r, s, ℓ₁)`
and `(s, t, ℓ₂)`, `ℓ₁ + ℓ₂ = |s| + ℓ` (a transitive suffix–prefix match) is reducible: the path
through `s` has the same assembly.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (reducible arcs) and
Section 4, Lemma 26 (the path `r_i, r_h, r_j`). -/
theorem isReducible_of_isTransitiveSPM (h : IsTransitiveSPM R r t ℓ) : IsReducible R r t ℓ := by
  obtain ⟨h0, s, ℓ₁, ℓ₂, h₁, h₂, he⟩ := h
  refine ⟨h0, [(r, s, ℓ₁), (s, t, ℓ₂)], .cons h₁ (.single h₂), by simp, ?_⟩
  rw [assembly_singleton, assembly, labels, ← rdrop_append_rdrop_of_isSPM h₁ h₂ he]
  simp [leftExtension]

private theorem rdrop_suffix_of_isReducible (h : IsReducible R r t ℓ) :
    ∃ s ℓ', IsSPM R s t ℓ' ∧ s.rdrop ℓ' <:+ r.rdrop ℓ ∧ s.rdrop ℓ' ≠ r.rdrop ℓ := by
  obtain ⟨p, hp, hne, hlab⟩ := labels_eq_of_isReducible h
  have h2 := two_le_length_of_isReducible hp hne (IsSPM.lt_length_left h.1) hlab
  obtain ⟨q, s, ℓ', rfl, hs, hq⟩ := hp.exists_eq_append
  rcases hq with ⟨rfl, -⟩ | hq
  · simp at h2
  rw [labels_append, labels_singleton] at hlab
  change labels q ++ s.rdrop ℓ' = r.rdrop ℓ at hlab
  refine ⟨s, ℓ', hs, hlab ▸ List.suffix_append _ _, fun he => ?_⟩
  rw [he] at hlab
  have h3 := congrArg List.length hlab
  rw [List.length_append] at h3
  exact hq.labels_ne_nil (List.eq_nil_of_length_eq_zero (by omega))

private theorem isTransitiveSPM_of_rdrop_suffix_ne (hR : SubstringFree R) (h : IsSPM R r t ℓ)
    (h' : IsSPM R s t ℓ') (hsuf : s.rdrop ℓ' <:+ r.rdrop ℓ) (hne : s.rdrop ℓ' ≠ r.rdrop ℓ) :
    IsTransitiveSPM R r t ℓ := by
  rcases lt_or_ge ℓ ℓ' with hlt | hle
  · exact isTransitiveSPM_of_rdrop_suffix
      (fun a ha b hb hab => hR a ha b hb hab.isInfix) h h' hlt hsuf
  · -- With `ℓ' ≤ ℓ`, the read `s` would sit strictly inside `r`.
    exfalso
    obtain ⟨u, hu⟩ := hsuf
    have hu0 : u ≠ [] := by rintro rfl; exact hne (by simpa using hu)
    have htk : t.take ℓ = t.take ℓ' ++ (t.drop ℓ').take (ℓ - ℓ') := by
      rw [← List.take_add]
      congr 1
      omega
    have hr : u ++ s ++ (t.drop ℓ').take (ℓ - ℓ') = r := by
      conv_rhs => rw [← IsSPM.rdrop_append_take h, ← hu, htk]
      conv_lhs => rw [← IsSPM.rdrop_append_take h']
      simp only [List.append_assoc]
    have hsr := hR s (IsSPM.left_mem h') r (IsSPM.left_mem h) ⟨u, _, hr⟩
    have hl := congrArg List.length hr
    rw [hsr] at hl
    simp only [List.length_append] at hl
    have := List.length_pos_iff.2 hu0
    omega

/-- **Reducible arcs are the transitive matches.** For a substring-free set of reads, an arc is
reducible exactly when it is a transitive suffix–prefix match, so a reducible arc is always reduced
by a path of two arcs.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Lemma 26 and its
proof. -/
theorem isReducible_iff_isTransitiveSPM (hR : SubstringFree R) :
    IsReducible R r t ℓ ↔ IsTransitiveSPM R r t ℓ := by
  refine ⟨fun h => ?_, isReducible_of_isTransitiveSPM⟩
  obtain ⟨s, ℓ', hs, hsuf, hne⟩ := rdrop_suffix_of_isReducible h
  exact isTransitiveSPM_of_rdrop_suffix_ne hR h.1 hs hsuf hne

/-- **Characterization of reducible arcs.** For a substring-free set `R` of reads, an arc
`(r, t, ℓ)` of the overlap graph is reducible exactly when another arc `(s, t, ℓ')` enters `t` with
`lx_{s,t}^rev` a proper prefix of `lx_{r,t}^rev`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Lemma 26. -/
theorem isReducible_iff (hR : SubstringFree R) (h : IsSPM R r t ℓ) :
    IsReducible R r t ℓ ↔ ∃ s ℓ', IsSPM R s t ℓ' ∧
      (s.rdrop ℓ').reverse <+: (r.rdrop ℓ).reverse ∧
      (s.rdrop ℓ').reverse ≠ (r.rdrop ℓ).reverse := by
  simp only [List.reverse_prefix, ne_eq, List.reverse_inj]
  exact ⟨rdrop_suffix_of_isReducible, fun ⟨s, ℓ', h', hsuf, hne⟩ =>
    isReducible_of_isTransitiveSPM (isTransitiveSPM_of_rdrop_suffix_ne hR h h' hsuf hne)⟩

private theorem length_lt_of_suffix_of_ne {u v : List α} (h : u <:+ v) (hne : u ≠ v) :
    u.length < v.length :=
  lt_of_le_of_ne h.length_le fun he => hne (h.eq_of_length he)

/-- **A reducible arc is reduced by a string-graph arc.** Every reducible arc `(r, t, ℓ)` has an arc
`(s, t, ℓ')` of the string graph entering `t` with `lx_{s,t}^rev` a proper prefix of `lx_{r,t}^rev`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Lemma 27. -/
theorem exists_isStringArc_of_isReducible (h : IsReducible R r t ℓ) :
    ∃ s ℓ', IsStringArc R s t ℓ' ∧ (s.rdrop ℓ').reverse <+: (r.rdrop ℓ).reverse ∧
      (s.rdrop ℓ').reverse ≠ (r.rdrop ℓ).reverse := by
  simp only [List.reverse_prefix, ne_eq, List.reverse_inj]
  suffices H : ∀ n r ℓ, IsReducible R r t ℓ → (r.rdrop ℓ).length ≤ n →
      ∃ s ℓ', IsStringArc R s t ℓ' ∧ s.rdrop ℓ' <:+ r.rdrop ℓ ∧ ¬s.rdrop ℓ' = r.rdrop ℓ from
    H _ r ℓ h le_rfl
  intro n
  induction n with
  | zero =>
    intro r ℓ h hn
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) (rdrop_ne_nil_of_isSPM h.1)
  | succ n ih =>
    intro r ℓ h hn
    obtain ⟨s, ℓ', hs, hsuf, hne⟩ := rdrop_suffix_of_isReducible h
    by_cases hred : IsReducible R s t ℓ'
    · have hlt := length_lt_of_suffix_of_ne hsuf hne
      obtain ⟨s₂, ℓ₂, h₂, hsuf₂, hne₂⟩ := ih s ℓ' hred (by omega)
      have hlt₂ := length_lt_of_suffix_of_ne hsuf₂ hne₂
      exact ⟨s₂, ℓ₂, h₂, hsuf₂.trans hsuf, fun he => by rw [he] at hlt₂; omega⟩
    · exact ⟨s, ℓ', ⟨hs, hred⟩, hsuf, hne⟩

/-- **String interval in a list of strings.** For a list `L` of strings, such as the suffixes of the
reads in lexicographic order, `qInterval L Q` is the set of indices `i` such that `Q` is a prefix of
`L[i]` (the `Q`-interval `q(Q)`; `mem_qInterval_of_le_of_le` shows that it is an interval when `L`
is sorted).

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (`Q`-interval). -/
def qInterval [DecidableEq α] (L : List (List α)) (Q : List α) : Finset (Fin L.length) :=
  Finset.univ.filter fun i => Q <+: L[i]

private theorem mem_qInterval [DecidableEq α] {L : List (List α)} {Q : List α} {i : Fin L.length} :
    i ∈ qInterval L Q ↔ Q <+: L[i] := by
  simp [qInterval]

/-- **Nested string intervals.** If the `S₂`-interval is nonempty, then `S₁` is a proper prefix of
`S₂` exactly when the `S₁`-interval contains the `S₂`-interval and `|S₁| < |S₂|`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2, Proposition 2. -/
theorem prefix_ne_iff_qInterval_subset [DecidableEq α] {L : List (List α)} {S₁ S₂ : List α}
    (hne : (qInterval L S₂).Nonempty) :
    (S₁ <+: S₂ ∧ S₁ ≠ S₂) ↔ qInterval L S₂ ⊆ qInterval L S₁ ∧ S₁.length < S₂.length := by
  constructor
  · rintro ⟨hp, hne'⟩
    refine ⟨fun i hi => ?_, lt_of_le_of_ne hp.length_le fun he => hne' (hp.eq_of_length he)⟩
    rw [mem_qInterval] at hi ⊢
    exact hp.trans hi
  · rintro ⟨hsub, hlt⟩
    obtain ⟨i, hi⟩ := hne
    have h1 := hsub hi
    rw [mem_qInterval] at hi h1
    exact ⟨List.prefix_of_prefix_length_le h1 hi hlt.le, fun he => by
      rw [he] at hlt; exact lt_irrefl _ hlt⟩

/-- **String intervals are intervals.** In a lexicographically sorted list of strings, the indices
of the strings with prefix `Q` form an interval: with `i ≤ j ≤ k`, if `i` and `k` are in `q(Q)` then
so is `j`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (all suffixes whose
prefix is `Q` appear consecutively). -/
theorem mem_qInterval_of_le_of_le [LinearOrder α] {L : List (List α)}
    (hL : L.Pairwise fun a b : List α => a ≤ b) {Q : List α} {i j k : Fin L.length}
    (hij : i ≤ j) (hjk : j ≤ k)
    (hi : i ∈ qInterval L Q) (hk : k ∈ qInterval L Q) : j ∈ qInterval L Q := by
  rw [mem_qInterval] at hi hk ⊢
  have hle : ∀ {a b : Fin L.length}, a ≤ b → L[a] ≤ L[b] := fun {a b} hab => by
    rcases hab.lt_or_eq with h | h
    · exact List.pairwise_iff_getElem.1 hL _ _ a.2 b.2 h
    · rw [h]
  exact Cslib.Bioinformatics.Indexing.SuffixArraySearch.prefix_of_le_of_le (hle hij) (hle hjk) hi hk

section Reduction

variable {β : Type*}

/-- **One pass of the reduction.** `reducePass M red S C` scans the arc records `S` in order, each
with its processed flag, starting from the chunk `C` of kept arcs. An unprocessed arc `e` that some
kept arc `c` reduces (`red c e`) is marked processed; otherwise, if the chunk holds fewer than `M`
arcs, `e` joins it and is marked processed; otherwise `e` stays unprocessed. It returns the new
flags and the final chunk.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Algorithm 5 (the body
of the while loop). -/
def reducePass (M : ℕ) (red : β → β → Bool) :
    List (β × Bool) → List β → List (β × Bool) × List β
  | [], C => ([], C)
  | (e, true) :: S, C =>
    let r := reducePass M red S C
    ((e, true) :: r.1, r.2)
  | (e, false) :: S, C =>
    if C.any (fun c => red c e) then
      let r := reducePass M red S C
      ((e, true) :: r.1, r.2)
    else if C.length < M then
      let r := reducePass M red S (C ++ [e])
      ((e, true) :: r.1, r.2)
    else
      let r := reducePass M red S C
      ((e, false) :: r.1, r.2)

/-- **Passes of the reduction.** `reduceLoop M red n S` runs passes of `reducePass` from an empty
chunk while some arc is unprocessed, at most `n` times, and returns the kept arcs (the chunks in
order) and the number of passes.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Algorithm 5 (the
while loop). -/
def reduceLoop (M : ℕ) (red : β → β → Bool) : ℕ → List (β × Bool) → List β × ℕ
  | 0, _ => ([], 0)
  | n + 1, S =>
    if S.all (·.2) then ([], 0)
    else
      let r := reducePass M red S []
      let t := reduceLoop M red n r.1
      (r.2 ++ t.1, t.2 + 1)

/-- **Reduction of the arcs entering a read.** `reduceArcs M red E` runs the reduction on the list
`E` of the arcs entering one read, all unprocessed at first, with at most `|E|` passes (enough under
the hypotheses of `reduceArcs_eq`), and returns the kept arcs and the number of passes.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Algorithm 5 (one
iteration of the outer loop). -/
def reduceArcs (M : ℕ) (red : β → β → Bool) (E : List β) : List β × ℕ :=
  reduceLoop M red E.length (E.map fun e => (e, false))

/-- **Records of the reduction at one read.** Each pass of the reduction at a read with incoming arc
list `E` reads the `|E|` arc records and the `|E|` processed flags and writes the `|E|` flags, so
the reduction at that read reads or writes `3 |E|` records per pass.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, proof of Theorem 31.
-/
def reduceRecords (M : ℕ) (red : β → β → Bool) (E : List β) : ℕ :=
  3 * E.length * (reduceArcs M red E).2

private def pending (S : List (β × Bool)) : List β := (S.filter fun x => !x.2).map Prod.fst

private def irr (red : β → β → Bool) (E : List β) (e : β) : Bool := E.all fun b => !red b e

private def markFlag [DecidableEq β] (red : β → β → Bool) (C : List β) (x : β × Bool) :
    β × Bool :=
  (x.1, x.2 || decide (x.1 ∈ C) || C.any fun c => red c x.1)

private theorem irr_eq_true {red : β → β → Bool} {E : List β} {e : β} :
    irr red E e = true ↔ ∀ b ∈ E, red b e = false := by
  simp [irr]

private theorem pending_cons_true (e : β) (S : List (β × Bool)) :
    pending ((e, true) :: S) = pending S := by
  simp [pending]

private theorem pending_cons_false (e : β) (S : List (β × Bool)) :
    pending ((e, false) :: S) = e :: pending S := by
  simp [pending]

private theorem pending_map_markFlag [DecidableEq β] (red : β → β → Bool) (C : List β) :
    ∀ S : List (β × Bool), pending (S.map (markFlag red C)) =
      (pending S).filter fun x => !(decide (x ∈ C) || C.any fun c => red c x)
  | [] => rfl
  | (e, b) :: S => by
    have ih := pending_map_markFlag red C S
    cases b with
    | true =>
      have h' : markFlag red C (e, true) = (e, true) := by simp [markFlag]
      rw [List.map_cons, h', pending_cons_true, pending_cons_true, ih]
    | false =>
      by_cases h : (decide (e ∈ C) || C.any fun c => red c e) = true
      · have h' : markFlag red C (e, false) = (e, true) := by
          simp only [markFlag, Bool.false_or, h]
        rw [List.map_cons, h', pending_cons_true, pending_cons_false, List.filter_cons, h]
        simpa using ih
      · have h'' : (decide (e ∈ C) || C.any fun c => red c e) = false := by simpa using h
        have h' : markFlag red C (e, false) = (e, false) := by
          simp only [markFlag, Bool.false_or, h'']
        rw [List.map_cons, h', pending_cons_false, pending_cons_false, List.filter_cons, h'',
          ih]
        rfl

private theorem filter_not_mem_take [DecidableEq β] :
    ∀ (l : List β) (M : ℕ), l.Nodup → (l.filter fun x => !decide (x ∈ l.take M)) = l.drop M
  | [], _, _ => by simp
  | a :: l, 0, _ => by simp
  | a :: l, M + 1, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := filter_not_mem_take l M hnd.2
    rw [List.take_succ_cons, List.drop_succ_cons, List.filter_cons]
    simp only [List.mem_cons, true_or, decide_true, Bool.not_true, Bool.false_eq_true,
      ite_false]
    rw [← ih]
    refine List.filter_congr fun x hx => ?_
    have : x ≠ a := fun h => hnd.1 (h ▸ hx)
    simp [this]

private theorem reducePass_eq [DecidableEq β] {M : ℕ} {red : β → β → Bool} {E : List β} :
    ∀ (S : List (β × Bool)) (C : List β),
    (C ++ S.map Prod.fst).Nodup → (∀ c ∈ C, c ∈ E) → (∀ x ∈ S, x.1 ∈ E) →
    (∀ c ∈ C, irr red E c = true) → C.length ≤ M →
    (∀ S₁ e S₂, S = S₁ ++ (e, false) :: S₂ → (∃ b ∈ E, red b e = true) →
      (∃ c ∈ C, red c e = true) ∨ M ≤ C.length ∨
        ∃ c, (c, false) ∈ S₁ ∧ irr red E c = true ∧ red c e = true) →
    reducePass M red S C =
      (S.map (markFlag red (C ++ ((pending S).filter (irr red E)).take (M - C.length))),
        C ++ ((pending S).filter (irr red E)).take (M - C.length))
  | [], C, _, _, _, _, _, _ => by simp [reducePass, pending]
  | (e, true) :: S, C, hnd, hCE, hSE, hC, hCM, hinv => by
    have ih := reducePass_eq (M := M) (red := red) (E := E) S C
      (List.Nodup.sublist (by simp) hnd) hCE (fun x hx => hSE x (by simp [hx])) hC hCM
      (fun S₁ e' S₂ hS hred => by
        rcases hinv ((e, true) :: S₁) e' S₂ (by simp [hS]) hred with h | h | ⟨c, hc, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · refine .inr (.inr ⟨c, ?_, h⟩)
          simpa using hc)
    simp only [reducePass, ih, pending_cons_true, List.map_cons, markFlag, Bool.true_or]
  | (e, false) :: S, C, hnd, hCE, hSE, hC, hCM, hinv => by
    have hSE' : ∀ x ∈ S, x.1 ∈ E := fun x hx => hSE x (by simp [hx])
    have heE : e ∈ E := hSE (e, false) (by simp)
    have heC : e ∉ C := by
      intro h
      have := (List.nodup_append.1 hnd).2.2 e h e (by simp)
      exact this rfl
    by_cases hany : C.any (fun c => red c e) = true
    · obtain ⟨c, hcC, hce⟩ := List.any_eq_true.1 hany
      have hirr : irr red E e = false := by
        simpa [irr] using ⟨c, hCE c hcC, hce⟩
      have ih := reducePass_eq (M := M) (red := red) (E := E) S C
        (List.Nodup.sublist (by simp) hnd) hCE hSE' hC hCM
        (fun S₁ e' S₂ hS hred => by
          rcases hinv ((e, false) :: S₁) e' S₂ (by simp [hS]) hred with h | h | ⟨c', hc', h⟩
          · exact .inl h
          · exact .inr (.inl h)
          · rcases List.mem_cons.1 hc' with he | hc'
            · simp only [Prod.mk.injEq, and_true] at he
              subst he
              simp [hirr] at h
            · exact .inr (.inr ⟨c', hc', h⟩))
      simp only [reducePass, hany, ite_true, ih, pending_cons_false, List.filter_cons, hirr,
        Bool.false_eq_true, ite_false, List.map_cons]
      congr 2
      have hC' : (C ++ ((pending S).filter (irr red E)).take (M - C.length)).any
          (fun c' => red c' e) = true := List.any_eq_true.2 ⟨c, List.mem_append_left _ hcC, hce⟩
      simp only [markFlag, Bool.false_or, hC', Bool.or_true]
    · have hany' : C.any (fun c => red c e) = false := by simpa using hany
      by_cases hlen : C.length < M
      · -- `e` joins the chunk; it is irreducible by the invariant.
        have hirr : irr red E e = true := by
          by_contra hne
          have hne' : ∃ b ∈ E, red b e = true := by simpa [irr] using hne
          rcases hinv [] e S rfl hne' with ⟨c, hc, h⟩ | h | ⟨c, hc, -⟩
          · exact hany (List.any_eq_true.2 ⟨c, hc, h⟩)
          · omega
          · simp at hc
        have ih := reducePass_eq (M := M) (red := red) (E := E) S (C ++ [e])
          (by simpa using hnd) (by
            intro c hc
            rcases List.mem_append.1 hc with hc | hc
            · exact hCE c hc
            · rw [List.mem_singleton] at hc; subst hc; exact heE) hSE'
          (by
            intro c hc
            rcases List.mem_append.1 hc with hc | hc
            · exact hC c hc
            · rw [List.mem_singleton] at hc; subst hc; exact hirr)
          (by simp; omega)
          (fun S₁ e' S₂ hS hred => by
            rcases hinv ((e, false) :: S₁) e' S₂ (by simp [hS]) hred with
              ⟨c, hc, h⟩ | h | ⟨c, hc, h⟩
            · exact .inl ⟨c, by simp [hc], h⟩
            · exact .inr (.inl (by simp; omega))
            · rcases List.mem_cons.1 hc with he | hc
              · simp only [Prod.mk.injEq, and_true] at he
                subst he
                exact .inl ⟨c, by simp, h.2⟩
              · exact .inr (.inr ⟨c, hc, h⟩))
        have hk : M - C.length = M - (C ++ [e]).length + 1 := by simp; omega
        simp only [reducePass, hany', Bool.false_eq_true, ite_false, hlen, ite_true, ih,
          pending_cons_false, List.filter_cons, hirr, List.map_cons]
        rw [hk, List.take_succ_cons]
        simp [markFlag]
      · have hlen' : M ≤ C.length := by omega
        have ih := reducePass_eq (M := M) (red := red) (E := E) S C
          (List.Nodup.sublist (by simp) hnd) hCE hSE' hC hCM
          (fun S₁ e' S₂ hS hred => .inr (.inl hlen'))
        have hk : M - C.length = 0 := by omega
        simp only [reducePass, hany', Bool.false_eq_true, ite_false, hlen, ih,
          pending_cons_false, List.map_cons, hk, List.take_zero, List.append_nil]
        simp [markFlag, heC, hany']

private theorem exists_irr_red {red : β → β → Bool} {E : List β} (f : β → ℕ)
    (hlt : ∀ a b, red a b = true → f a < f b)
    (htrans : ∀ a b c, red a b = true → red b c = true → red a c = true) (e : β)
    (he : ∃ b ∈ E, red b e = true) : ∃ c ∈ E, irr red E c = true ∧ red c e = true := by
  suffices H : ∀ n e, f e ≤ n → (∃ b ∈ E, red b e = true) →
      ∃ c ∈ E, irr red E c = true ∧ red c e = true from H _ e le_rfl he
  intro n
  induction n with
  | zero =>
    rintro e hn ⟨b, -, hb⟩
    have := hlt b e hb
    omega
  | succ n ih =>
    rintro e hn ⟨b, hbE, hb⟩
    by_cases hirr : irr red E b = true
    · exact ⟨b, hbE, hirr, hb⟩
    · have hb' : ∃ b' ∈ E, red b' b = true := by simpa [irr] using hirr
      obtain ⟨c, hcE, hc, hcb⟩ := ih b (by have := hlt b e hb; omega) hb'
      exact ⟨c, hcE, hc, htrans c b e hcb hb⟩

private theorem chunks_div {k M : ℕ} (hM : 0 < M) (hk : 0 < k) :
    (k - M + M - 1) / M + 1 = (k + M - 1) / M := by
  rcases le_or_gt M k with h | h
  · rw [show k - M + M - 1 = k - 1 by omega, show k + M - 1 = k - 1 + M by omega,
      Nat.add_div_right _ hM]
  · rw [show k - M + M - 1 = M - 1 by omega, Nat.div_eq_of_lt (by omega : M - 1 < M)]
    symm
    exact Nat.div_eq_of_lt_le (by omega) (by omega)

private theorem div_le_self' {k M : ℕ} (hM : 0 < M) : (k + M - 1) / M ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.div_eq_of_lt (by omega : M - 1 < M)]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    apply Nat.div_le_of_le_mul
    have h1 : j ≤ M * j := Nat.le_mul_of_pos_left j hM
    rw [Nat.mul_succ]
    omega

private theorem reduceLoop_eq {M : ℕ} (hM : 0 < M) {red : β → β → Bool}
    {E : List β} (hnd : E.Nodup) :
    ∀ (n : ℕ) (S : List (β × Bool)), S.map Prod.fst = E →
    (∀ S₁ e S₂, S = S₁ ++ (e, false) :: S₂ → (∃ b ∈ E, red b e = true) →
      ∃ c, (c, false) ∈ S₁ ∧ irr red E c = true ∧ red c e = true) →
    (((pending S).filter (irr red E)).length + M - 1) / M ≤ n →
    reduceLoop M red n S = ((pending S).filter (irr red E),
      (((pending S).filter (irr red E)).length + M - 1) / M) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS hinv hn
    have h0 : ((pending S).filter (irr red E)).length = 0 := by
      rw [Nat.le_zero, Nat.div_eq_zero_iff] at hn
      omega
    rw [List.length_eq_zero_iff] at h0
    simp [reduceLoop, h0, Nat.div_eq_of_lt (by omega : M - 1 < M)]
  | succ n ih =>
    intro S hS hinv hn
    by_cases hall : S.all (·.2) = true
    · have hp : pending S = [] := by
        simp only [pending, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true']
        intro x hx
        simpa using List.all_eq_true.1 hall x hx
      simp [reduceLoop, hall, hp, Nat.div_eq_of_lt (by omega : M - 1 < M)]
    set I := (pending S).filter (irr red E) with hI
    have hSE : ∀ x ∈ S, x.1 ∈ E := fun x hx => hS ▸ List.mem_map_of_mem hx
    have hpE : ∀ x ∈ pending S, x ∈ E := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hSE y (List.mem_filter.1 hy).1
    have hInd : I.Nodup := by
      refine List.Nodup.sublist (List.filter_sublist) ?_
      refine List.Nodup.sublist ?_ (hS ▸ hnd)
      exact (List.filter_sublist).map _
    have hpass := reducePass_eq (M := M) (red := red) (E := E) S []
      (by simpa [hS] using hnd) (by simp) hSE (by simp) (by simp)
      (fun S₁ e S₂ hS' hred => .inr (.inr (hinv S₁ e S₂ hS' hred)))
    simp only [List.nil_append, List.length_nil, Nat.sub_zero] at hpass
    rw [← hI] at hpass
    set C' := I.take M with hC'
    have hC'E : ∀ c ∈ C', c ∈ E := fun c hc =>
      hpE c (List.mem_filter.1 (List.mem_of_mem_take hc)).1
    -- Some arc is still unprocessed, so some irreducible arc is still unprocessed.
    have hIne : I ≠ [] := by
      obtain ⟨x, hx, hx2⟩ : ∃ x ∈ S, x.2 = false := by simpa using hall
      have hx' : (x.1, false) ∈ S := by rw [← hx2]; exact hx
      obtain ⟨S₁, S₂, hsplit⟩ := List.append_of_mem hx'
      by_cases hirr : irr red E x.1 = true
      · intro h
        have : x.1 ∈ I := List.mem_filter.2 ⟨List.mem_map.2 ⟨(x.1, false),
          List.mem_filter.2 ⟨hx', rfl⟩, rfl⟩, hirr⟩
        simp [h] at this
      · have hred : ∃ b ∈ E, red b x.1 = true := by simpa [irr] using hirr
        obtain ⟨c, hc, hcirr, -⟩ := hinv S₁ x.1 S₂ hsplit hred
        intro h
        have : c ∈ I := List.mem_filter.2 ⟨List.mem_map.2 ⟨(c, false),
          List.mem_filter.2 ⟨hsplit ▸ List.mem_append_left _ hc, rfl⟩, rfl⟩, hcirr⟩
        simp [h] at this
    have hk : 0 < I.length := List.length_pos_iff.2 hIne
    set S' := S.map (markFlag red C') with hS'def
    have hS' : S'.map Prod.fst = E := by
      rw [hS'def, List.map_map, ← hS]
      rfl
    have hI' : (pending S').filter (irr red E) = I.drop M := by
      rw [hS'def, pending_map_markFlag, List.filter_filter, hI, ← filter_not_mem_take _ M hInd,
        List.filter_filter]
      refine List.filter_congr fun x hx => ?_
      by_cases hirr : irr red E x = true
      · have hany : (C'.any fun c => red c x) = false := by
          rw [List.any_eq_false]
          intro c hc
          rw [irr_eq_true] at hirr
          simp [hirr c (hC'E c hc)]
        rw [hirr, hany, Bool.or_false, Bool.true_and, Bool.and_true, hC']
      · simp [hirr]
    have hinv' : ∀ S₁ e S₂, S' = S₁ ++ (e, false) :: S₂ → (∃ b ∈ E, red b e = true) →
        ∃ c, (c, false) ∈ S₁ ∧ irr red E c = true ∧ red c e = true := by
      intro S₁' e S₂' hsplit hred
      rw [hS'def, List.map_eq_append_iff] at hsplit
      obtain ⟨A, B, rfl, hA, hB⟩ := hsplit
      obtain ⟨x₀, B', rfl, hx₀, -⟩ := List.map_eq_cons_iff.1 hB
      obtain ⟨x, b⟩ := x₀
      simp only [markFlag, Prod.mk.injEq, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx₀
      obtain ⟨rfl, ⟨rfl, hxC⟩, hxany⟩ := hx₀
      obtain ⟨c, hc, hcirr, hce⟩ := hinv A x B' rfl hred
      refine ⟨c, ?_, hcirr, hce⟩
      have hcC : c ∉ C' := fun h => by
        rw [List.any_eq_false] at hxany
        exact absurd hce (by simp [hxany c h])
      have hcany : (C'.any fun c' => red c' c) = false := by
        rw [List.any_eq_false]
        intro c' hc'
        rw [irr_eq_true] at hcirr
        simp [hcirr c' (hC'E c' hc')]
      rw [← hA]
      have : markFlag red C' (c, false) = (c, false) := by simp [markFlag, hcC, hcany]
      rw [← this]
      exact List.mem_map_of_mem hc
    have hn' : (((pending S').filter (irr red E)).length + M - 1) / M ≤ n := by
      rw [hI', List.length_drop]
      have := chunks_div hM hk
      omega
    have ihS := ih S' hS' hinv' hn'
    rw [hI'] at ihS
    have hall' : S.all (·.2) = false := by simpa using hall
    simp only [reduceLoop, hall', Bool.false_eq_true, ite_false, hpass, ihS, hC',
      List.take_append_drop, List.length_drop]
    rw [chunks_div hM hk]

/-- **Output and passes of the reduction.** Let `0 < M`, let `red` be a transitive relation that
strictly increases a weight `f`, and let `E` be a duplicate-free list of arcs ordered by
nondecreasing weight. Then the reduction keeps exactly the arcs of `E` that no arc of `E` reduces,
in the order of `E`, and makes `⌈k / M⌉` passes, where `k` is their number.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Lemmas 28–30 and
proof of Theorem 31. -/
theorem reduceArcs_eq {M : ℕ} (hM : 0 < M) {red : β → β → Bool} {E : List β}
    (f : β → ℕ) (hlt : ∀ a b, red a b = true → f a < f b)
    (htrans : ∀ a b c, red a b = true → red b c = true → red a c = true)
    (hnd : E.Nodup) (hsort : E.Pairwise fun a b => f a ≤ f b) :
    reduceArcs M red E = (E.filter fun e => E.all fun b => !red b e,
      ((E.filter fun e => E.all fun b => !red b e).length + M - 1) / M) := by
  classical
  have hp : pending (E.map fun e => (e, false)) = E := by
    rw [pending, List.filter_map]
    simp [Function.comp_def, List.map_map]
  have := reduceLoop_eq hM hnd E.length (E.map fun e => (e, false))
    (by simp [List.map_map, Function.comp_def])
    (by
      intro S₁ e S₂ hsplit hred
      obtain ⟨c, hcE, hcirr, hce⟩ := exists_irr_red f hlt htrans e hred
      refine ⟨c, ?_, hcirr, hce⟩
      have hE : E = S₁.map Prod.fst ++ e :: S₂.map Prod.fst := by
        have := congrArg (List.map Prod.fst) hsplit
        simpa [List.map_map, Function.comp_def] using this
      have hflag : ∀ y ∈ S₁, y.2 = false := fun y hy => by
        have : y ∈ E.map fun e => (e, false) := hsplit ▸ List.mem_append_left _ hy
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 this
        rfl
      rw [hE] at hcE hsort
      rcases List.mem_append.1 hcE with hc | hc
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
        have := hflag y hy
        rw [← this]
        exact hy
      · exfalso
        have hfe := List.pairwise_cons.1 (List.pairwise_append.1 hsort).2.1
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd (hlt _ _ hce) (lt_irrefl _)
        · exact absurd (hlt _ _ hce) (not_lt.2 (hfe.1 c hc)))
    (by
      rw [hp]
      exact div_le_self' hM |>.trans (List.length_filter_le _ _))
  rw [hp] at this
  exact this

end Reduction

/-- **Interval test of the reduction.** `intervalTest Lr c e` holds when the interval
`q^r(lx_c^rev)` of the reversed label of `c` contains that of `e` and `|lx_c| < |lx_e|`, with
intervals taken in the list `Lr` (the suffixes of the reversed reads): the test by which a kept arc
`c` reduces an arc `e` entering the same read.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Algorithm 5,
line 10 (`|P| < |Q|` and `q^r(P^r)` contains `q^r(Q^r)`). -/
def intervalTest [DecidableEq α] (Lr : List (List α)) (c e : Arc α) : Bool :=
  decide (qInterval Lr (leftExtension e).reverse ⊆ qInterval Lr (leftExtension c).reverse ∧
    (leftExtension c).length < (leftExtension e).length)

private theorem reverse_leftExtension (a : Arc α) :
    (leftExtension a).reverse = a.1.reverse.drop a.2.2 := by
  rw [leftExtension, List.rdrop_eq_reverse_drop_reverse, List.reverse_reverse]

/-- **The interval test is a proper-prefix test.** If the reversed label of `e` occurs in `Lr`, then
the interval test holds for `c` and `e` exactly when `lx_c^rev` is a proper prefix of `lx_e^rev`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2, Proposition 2, as
used in Section 4. -/
theorem intervalTest_eq_true_iff [DecidableEq α] {Lr : List (List α)} {c e : Arc α}
    (he : e.1.reverse.drop e.2.2 ∈ Lr) :
    intervalTest Lr c e = true ↔ (leftExtension c).reverse <+: (leftExtension e).reverse ∧
      (leftExtension c).reverse ≠ (leftExtension e).reverse := by
  have hne : (qInterval Lr (leftExtension e).reverse).Nonempty := by
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 he
    refine ⟨⟨i, hi⟩, mem_qInterval.2 ?_⟩
    rw [reverse_leftExtension, ← hie]
    exact List.prefix_refl _
  rw [prefix_ne_iff_qInterval_subset hne, intervalTest, decide_eq_true_eq, List.length_reverse,
    List.length_reverse]

/-- **Algorithm 5 outputs the string graph.** Let `R` be substring-free, `0 < M`, `Lr` a list
containing every suffix of every reversed read, and `E` a duplicate-free list of the arcs of the
overlap graph entering the read `z`, ordered by nondecreasing length of the left extension (the
lists `Arc(p, z)` for `p = 1, 2, …`). Then the reduction with the interval test keeps exactly the
arcs of the string graph entering `z`, each once, and makes `⌈d_z / M⌉` passes, where `d_z` is the
indegree of `z` in the string graph.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Theorem 31. -/
theorem mem_reduceArcs_intervalTest_iff [DecidableEq α] (hR : SubstringFree R) {M : ℕ}
    (hM : 0 < M) {Lr : List (List α)} (hLr : ∀ x ∈ R, ∀ k, x.reverse.drop k ∈ Lr) {z : List α}
    {E : List (Arc α)} (hE : ∀ a, a ∈ E ↔ a.2.1 = z ∧ IsSPM R a.1 z a.2.2) (hnd : E.Nodup)
    (hsort : E.Pairwise fun a b => (leftExtension a).length ≤ (leftExtension b).length) :
    (∀ a, a ∈ (reduceArcs M (intervalTest Lr) E).1 ↔ a.2.1 = z ∧ IsStringArc R a.1 z a.2.2) ∧
      (reduceArcs M (intervalTest Lr) E).1.Nodup ∧
      (reduceArcs M (intervalTest Lr) E).2 =
        ((reduceArcs M (intervalTest Lr) E).1.length + M - 1) / M := by
  have hlt : ∀ a b, intervalTest Lr a b = true →
      (leftExtension a).length < (leftExtension b).length := by
    intro a b h
    simp only [intervalTest, decide_eq_true_eq] at h
    exact h.2
  have htrans : ∀ a b c, intervalTest Lr a b = true → intervalTest Lr b c = true →
      intervalTest Lr a c = true := by
    intro a b c hab hbc
    simp only [intervalTest, decide_eq_true_eq] at *
    exact ⟨hbc.1.trans hab.1, hab.2.trans hbc.2⟩
  rw [reduceArcs_eq hM (fun a => (leftExtension a).length) hlt htrans hnd hsort]
  refine ⟨fun a => ?_, hnd.filter _, rfl⟩
  obtain ⟨x, z', ℓ⟩ := a
  rw [List.mem_filter, hE, List.all_eq_true]
  -- For an arc `(x, z, ℓ)`, some input arc passes the interval test against it exactly when it
  -- is reducible.
  have key : z' = z → IsSPM R x z ℓ →
      ((∃ b ∈ E, intervalTest Lr b (x, z', ℓ) = true) ↔ IsReducible R x z ℓ) := by
    rintro rfl ha
    have hx : (x, z', ℓ).1.reverse.drop (x, z', ℓ).2.2 ∈ Lr := hLr x (IsSPM.left_mem ha) ℓ
    rw [isReducible_iff hR ha]
    constructor
    · rintro ⟨⟨s, z'', ℓ'⟩, hb, htest⟩
      obtain ⟨rfl, hs⟩ := (hE _).1 hb
      exact ⟨s, ℓ', hs, (intervalTest_eq_true_iff hx).1 htest⟩
    · rintro ⟨s, ℓ', hs, hpre⟩
      exact ⟨(s, z', ℓ'), (hE _).2 ⟨rfl, hs⟩, (intervalTest_eq_true_iff hx).2 hpre⟩
  constructor
  · rintro ⟨⟨hz, ha⟩, hall⟩
    refine ⟨hz, ha, fun hred => ?_⟩
    obtain ⟨b, hb, htest⟩ := (key hz ha).2 hred
    simpa [htest] using hall b hb
  · rintro ⟨hz, ha, hirr⟩
    refine ⟨⟨hz, ha⟩, fun b hb => ?_⟩
    cases h : intervalTest Lr b (x, z', ℓ)
    · rfl
    · exact absurd ((key hz ha).1 ⟨b, hb, h⟩) hirr

/-- **Record bound at one read.** Under the hypotheses of `mem_reduceArcs_intervalTest_iff`, if the
indegree of `z` in the string graph is at most `d`, the reduction at `z` reads or writes at most
`3 |E| ⌈d / M⌉` records.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, proof of Theorem 31.
-/
theorem reduceRecords_intervalTest_le [DecidableEq α] (hR : SubstringFree R) {M : ℕ}
    (hM : 0 < M) {Lr : List (List α)} (hLr : ∀ x ∈ R, ∀ k, x.reverse.drop k ∈ Lr) {z : List α}
    {E : List (Arc α)} (hE : ∀ a, a ∈ E ↔ a.2.1 = z ∧ IsSPM R a.1 z a.2.2) (hnd : E.Nodup)
    (hsort : E.Pairwise fun a b => (leftExtension a).length ≤ (leftExtension b).length) {d : ℕ}
    (hd : ∀ D : List (Arc α), D.Nodup → (∀ a ∈ D, a.2.1 = z ∧ IsStringArc R a.1 z a.2.2) →
      D.length ≤ d) :
    reduceRecords M (intervalTest Lr) E ≤ 3 * E.length * ((d + M - 1) / M) := by
  obtain ⟨hmem, hnd', hpass⟩ := mem_reduceArcs_intervalTest_iff hR hM hLr hE hnd hsort
  have hlen := hd _ hnd' fun a ha => (hmem a).1 ha
  rw [reduceRecords, hpass]
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))

/-- **I/O bound of the reduction.** Let `R` be substring-free, `0 < M` and `Lr` a list containing
every suffix of every reversed read. If, for every read `z` of `reads`, `E z` is a duplicate-free
list of the arcs of the overlap graph entering `z` ordered by nondecreasing left-extension length,
and every read of `reads` has indegree at most `d` in the string graph, then reducing all of them
reads or writes at most `3 (∑_z |E z|) ⌈d / M⌉` records: the bound `3 |E(G_O)| ⌈d / M⌉` of the
source, with `|E(G_O)|` counted as `∑_z |E z|`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory
Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Theorem 31. -/
theorem sum_reduceRecords_le [DecidableEq α] (hR : SubstringFree R) {M : ℕ} (hM : 0 < M)
    {Lr : List (List α)} (hLr : ∀ x ∈ R, ∀ k, x.reverse.drop k ∈ Lr) (reads : List (List α))
    (E : List α → List (Arc α)) (hE : ∀ z ∈ reads, ∀ a, a ∈ E z ↔ a.2.1 = z ∧ IsSPM R a.1 z a.2.2)
    (hnd : ∀ z ∈ reads, (E z).Nodup)
    (hsort : ∀ z ∈ reads,
      (E z).Pairwise fun a b => (leftExtension a).length ≤ (leftExtension b).length) {d : ℕ}
    (hd : ∀ z ∈ reads, ∀ D : List (Arc α), D.Nodup →
      (∀ a ∈ D, a.2.1 = z ∧ IsStringArc R a.1 z a.2.2) → D.length ≤ d) :
    (reads.map fun z => reduceRecords M (intervalTest Lr) (E z)).sum ≤
      3 * (reads.map fun z => (E z).length).sum * ((d + M - 1) / M) := by
  induction reads with
  | nil => simp
  | cons z reads ih =>
    simp only [List.forall_mem_cons] at hE hnd hsort hd
    have h1 := reduceRecords_intervalTest_le hR hM hLr hE.1 hnd.1 hsort.1 hd.1
    have h2 := ih hE.2 hnd.2 hsort.2 hd.2
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add h1 h2

end Domains.Biology.ComputationalBiology.StringGraphConstruction
