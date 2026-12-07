/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card

/-!
# Temporal paths in dynamic graphs

A dynamic directed graph is a family of edge relations indexed by the round.
A temporal path takes exactly one edge per round, so waiting at a vertex requires a self-loop.
If every vertex has a self-loop in every round and the same root reaches every vertex in the reflexive-transitive closure of every sufficiently
late block relation, it reaches every vertex by an actual temporal path of uniformly bounded length.

The mathematical source is Bernadette Charron-Bost and Louis Penet de Monterno's
*Self-stabilizing clock synchronization in dynamic networks* (arXiv:2207.06243v1),
Section 2 and the finite-radius argument used for Theorem 19.
The Lean declarations are adapted from the upstream formalization in
`FormalizedPapers/ComputerScience/CharronBostPenetDeMonterno2022/ClockSynchronization/SelfAdaptivePeriod.lean`.
-/

public section

namespace Cslib.Distributed

/-- A temporal path of length `n` from `i` to `j` takes one edge in each of the
`n` consecutive rounds starting at `s`. -/
@[expose] def TemporalPath {V : Type*} (G : ℕ → V → V → Prop) (s : ℕ) : ℕ → V → V → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ k, TemporalPath G s n i k ∧ G (s + n) k j

namespace TemporalPath

/-- A path of length zero exists exactly when its endpoints coincide. -/
theorem zero_iff {V : Type*} {G : ℕ → V → V → Prop} {s : ℕ} {i j : V} :
    TemporalPath G s 0 i j ↔ i = j :=
  Iff.rfl

/-- A path of successor length consists of a path to an intermediate vertex followed by an
edge in the last round. -/
theorem succ_iff {V : Type*} {G : ℕ → V → V → Prop} {s n : ℕ} {i j : V} :
    TemporalPath G s (n + 1) i j ↔ ∃ k, TemporalPath G s n i k ∧ G (s + n) k j :=
  Iff.rfl

/-- A path of length one exists exactly when the edge is present in the start round. -/
theorem one_iff {V : Type*} {G : ℕ → V → V → Prop} {s : ℕ} {i j : V} :
    TemporalPath G s 1 i j ↔ G s i j := by
  rw [succ_iff, Nat.add_zero]
  constructor
  · rintro ⟨k, hk, he⟩
    exact (zero_iff.mp hk).symm ▸ he
  · exact fun he => ⟨i, zero_iff.mpr rfl, he⟩

/-- Self-loops give a path of any length that stays at the same vertex. -/
theorem self {V : Type*} {G : ℕ → V → V → Prop} (hloop : ∀ t i, G t i i)
    (s n : ℕ) (i : V) : TemporalPath G s n i i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨i, ih, hloop _ _⟩

/-- Concatenate two paths whose intermediate vertex and boundary round agree. -/
theorem append {V : Type*} {G : ℕ → V → V → Prop} {s n m : ℕ} {i j k : V}
    (h : TemporalPath G s n i j) (h' : TemporalPath G (s + n) m j k) :
    TemporalPath G s (n + m) i k := by
  induction m generalizing k with
  | zero =>
      change j = k at h'
      subst k
      simpa using h
  | succ m ih =>
      obtain ⟨l, hl, he⟩ := h'
      exact ⟨l, ih hl, by simpa [Nat.add_assoc] using he⟩

/-- Starting at round `s` in the graph shifted by `a` is equivalent to starting at `a + s`
in the original graph. -/
theorem shift {V : Type*} (G : ℕ → V → V → Prop) (a s n : ℕ) (i j : V) :
    TemporalPath (fun t => G (a + t)) s n i j ↔ TemporalPath G (a + s) n i j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      simp only [TemporalPath, ih, Nat.add_assoc]

/-- If `r` is a root of every `Δ`-round block relation starting from round `s`, and every vertex has a self-loop in every round, then from
any `t ≥ s` it can reach every vertex in exactly `Fintype.card V * Δ` rounds. -/
theorem uniform_radius {V : Type*} [Fintype V] {G : ℕ → V → V → Prop}
    (hloop : ∀ t i, G t i i) {s Δ : ℕ} {r : V}
    (hroot : ∀ u, s ≤ u → ∀ j, Relation.ReflTransGen (TemporalPath G u Δ) r j)
    {t : ℕ} (ht : s ≤ t) (j : V) :
    TemporalPath G t (Fintype.card V * Δ) r j := by
  classical
  let A : ℕ → Finset V := fun n => Finset.univ.filter
    (fun k => TemporalPath G t (n * Δ) r k)
  have memA (n : ℕ) (k : V) : k ∈ A n ↔ TemporalPath G t (n * Δ) r k := by
    simp [A]
  have mono (n : ℕ) : A n ⊆ A (n + 1) := by
    intro k hk
    apply (memA (n + 1) k).2
    simpa [Nat.succ_mul] using
      append ((memA n k).1 hk) (self hloop (t + n * Δ) Δ k)
  have growth (n : ℕ) (hne : A n ≠ Finset.univ) : (A n).card < (A (n + 1)).card := by
    apply Finset.card_lt_card
    refine ⟨mono n, ?_⟩
    intro hback
    apply hne
    apply Finset.eq_univ_of_forall
    intro k
    have reach := hroot (t + n * Δ) (ht.trans (Nat.le_add_right t (n * Δ))) k
    induction reach with
    | refl => exact (memA n r).2 (self hloop _ _ _)
    | tail _ hab ha =>
        apply hback
        apply (memA (n + 1) _).2
        simpa [Nat.succ_mul] using append ((memA n _).1 ha) hab
  have count (n : ℕ) : A n = Finset.univ ∨ n + 1 ≤ (A n).card := by
    induction n with
    | zero =>
        right
        exact Finset.card_pos.mpr ⟨r, (memA 0 r).2 (self hloop _ _ _)⟩
    | succ n ih =>
        by_cases hn : A n = Finset.univ
        · left
          exact Finset.eq_univ_of_forall fun k => mono n (by simp [hn])
        · right
          have hc := ih.resolve_left hn
          have hg := growth n hn
          omega
  have full : A (Fintype.card V) = Finset.univ := by
    rcases count (Fintype.card V) with h | h
    · exact h
    · have hc := Finset.card_le_univ (A (Fintype.card V))
      omega
  exact (memA _ _).1 (by simp [full])

/-- If all late block relations have the same root set `Z`, and every vertex has a self-loop in every round, the uniform radius
holds from every root in `Z`. This is the root-set form of the finite-radius result. -/
theorem uniform_radius_of_root_set {V : Type*} [Fintype V] {G : ℕ → V → V → Prop}
    (hloop : ∀ t i, G t i i) {s Δ : ℕ} {Z : Finset V}
    (hZ : ∀ t, s ≤ t → ∀ i, i ∈ Z ↔
      ∀ j, Relation.ReflTransGen (TemporalPath G t Δ) i j)
    {t : ℕ} (ht : s ≤ t) {r : V} (hr : r ∈ Z) (j : V) :
    TemporalPath G t (Fintype.card V * Δ) r j :=
  uniform_radius hloop (fun u hu => (hZ u hu r).mp hr) ht j

end TemporalPath

end Cslib.Distributed
