/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundyValues
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Order.Atoms.Finite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Parity in the avoidance game for group generation

The players share one set of chosen elements. Either may insert a new element, provided the
result still generates a proper subgroup. Play is normal: a player with no legal move loses.
Only nongenerating sets are positions, including when constructing the game at a later start.
-/

@[expose] public section

namespace MathlibExt.GameTheory.GroupGenerationAvoidance

open MetaMathlibExt MetaMathlibExt.SpragueGrundy Finset

variable {G : Type} [Group G]

/-- **Avoidance positions.** A position on $G$ records the chosen elements as a finite subset
$S$. Its generated subgroup, the smallest subgroup containing $S$, must differ from $G$.

Source: Dana C. Ernst and Nándor Sieben, [*Impartial achievement and avoidance games for generating finite groups*](https://arxiv.org/html/1407.0784v2),
arXiv:1407.0784v2, 1 October 2017, §§1–3, the normal-play convention for DNG. -/
abbrev Position (G : Type) [Group G] := {s : Finset G // Subgroup.closure (s : Set G) ≠ ⊤}

variable [Fintype G] [DecidableEq G]

/-- **Legal extensions.** From a nongenerating selection $S$, an option adds exactly one
previously unused element. Its type excludes every selection that would generate $G$.

Source: Dana C. Ernst and Nándor Sieben, [*Impartial achievement and avoidance games for generating finite groups*](https://arxiv.org/html/1407.0784v2),
arXiv:1407.0784v2, 1 October 2017, §§1–3, avoidance-game moves. -/
noncomputable def moves (s : Position G) : Finset (Position G) := by
  classical
  exact univ.filter fun t => ∃ a ∉ s.val, t.val = insert a s.val

/-- **One legal move.** For nongenerating selections $S,T$ in a finite group, $T$ is an option
of $S$ exactly when adjoining a fresh element to $S$ gives $T$.

Source: Dana C. Ernst and Nándor Sieben, [*Impartial achievement and avoidance games for generating finite groups*](https://arxiv.org/html/1407.0784v2),
arXiv:1407.0784v2, 1 October 2017, §§1–3, normal-play move convention. -/
theorem mem_moves {s t : Position G} : t ∈ moves s ↔ ∃ a ∉ s.val, t.val = insert a s.val := by
  classical simp [moves]

private lemma size_step {s t : Position G} (h : t ∈ moves s) : t.val.card = s.val.card + 1 := by
  obtain ⟨a, ha, he⟩ := mem_moves.mp h
  rw [he, card_insert_of_notMem ha]

/-- **Normal-play avoidance game at a selection.** Starting from the nongenerating set $S$,
players make legal extensions until none is available. The rank is the number of remaining
elements, $|G|-|S|$; natural subtraction here means $\max(0,|G|-|S|)$.

Source: Dana C. Ernst and Nándor Sieben, [*Impartial achievement and avoidance games for generating finite groups*](https://arxiv.org/html/1407.0784v2),
arXiv:1407.0784v2, 1 October 2017, §§1–3, DNG as a finite impartial game. -/
noncomputable def game (s : Position G) : ImpartialGame where
  Pos := Position G
  eqDec := inferInstance
  moves := moves
  rank t := Fintype.card G - t.val.card
  rank_lt p q h := by have := size_step h; have := q.val.card_le_univ; omega
  start := s

omit [Fintype G] [DecidableEq G] in
private lemma containing_maximal [Finite G] (s : Position G) :
    ∃ M : Subgroup G, IsCoatom M ∧ (s.val : Set G) ⊆ M := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective (SetLike.coe : Subgroup G → Set G)
    SetLike.coe_injective
  obtain ⟨M, hM, hle⟩ :=
    (eq_top_or_exists_le_coatom (Subgroup.closure (s.val : Set G))).resolve_left s.property
  exact ⟨M, hM, (Subgroup.closure_le M).mp hle⟩

/-- **Terminal selections are maximal subgroups.** In the finite group $G$, a nongenerating
set $S$ has no legal extension exactly when it already contains all the elements of some
maximal proper subgroup (and no others).

Source: Dana C. Ernst and Nándor Sieben, [*Impartial achievement and avoidance games for generating finite groups*](https://arxiv.org/html/1407.0784v2),
arXiv:1407.0784v2, 1 October 2017, §3, Proposition 3.4, terminal-position assertion. -/
theorem moves_eq_empty_iff (s : Position G) : moves s = ∅ ↔
    ∃ M : Subgroup G, IsCoatom M ∧ (s.val : Set G) = M := by
  classical
  constructor
  · intro he
    obtain ⟨M, hM, hsub⟩ := containing_maximal s
    refine ⟨M, hM, Set.Subset.antisymm hsub fun a ha => ?_⟩
    by_contra hnot
    have hle : Subgroup.closure (↑(insert a s.val) : Set G) ≤ M := by
      rw [Subgroup.closure_le, coe_insert]
      exact Set.insert_subset ha hsub
    let t : Position G := ⟨insert a s.val, fun e => hM.ne_top (top_le_iff.mp (e ▸ hle))⟩
    exact notMem_empty t (he ▸ (mem_moves (s := s) (t := t)).mpr ⟨a, hnot, rfl⟩)
  · rintro ⟨M, hM, he⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨a, ha, he'⟩ := mem_moves.mp ht
    have hle : M ≤ Subgroup.closure (t.val : Set G) := by
      change (M : Set G) ⊆ _
      rw [← he, he']
      exact fun z hz => Subgroup.subset_closure (mem_insert_of_mem hz)
    have hne : M ≠ Subgroup.closure (t.val : Set G) := by
      intro e
      have hm : a ∈ M := e ▸ Subgroup.subset_closure (he' ▸ mem_insert_self a s.val)
      apply ha
      change a ∈ (s.val : Set G)
      rwa [he]
    exact t.property (hM.2 _ (lt_of_le_of_ne hle hne))

omit [Fintype G] [DecidableEq G] in
private lemma terminal_size {s : Position G} {M : Subgroup G} (he : (s.val : Set G) = M) :
    s.val.card = Nat.card M := by
  classical
  calc
    _ = (s.val : Set G).ncard := (Set.ncard_coe_finset _).symm
    _ = (M : Set G).ncard := congrArg Set.ncard he
    _ = Nat.card M := rfl

/-- **Uniform terminal parity determines every nimber.** Suppose that for a finite group $G$
all maximal proper subgroups have orders congruent to $r$ modulo two. From any nongenerating
selection $S$, the avoidance game is equivalent to a Nim heap of size zero when $|S|$ has
that parity, and size one otherwise. Equivalence means equal normal-play outcomes after
addition of any impartial game. This covers both even and odd maximal-subgroup orders.

Source: Dana C. Ernst and Nándor Sieben, [*Impartial achievement and avoidance games for generating finite groups*](https://arxiv.org/html/1407.0784v2),
arXiv:1407.0784v2, 1 October 2017, §3, Propositions 3.4 and 3.22; the uniform-parity
criterion for arbitrary legal starts is proved here. -/
theorem equiv_heap_of_uniform_parity (r : ℕ)
    (hM : ∀ M : Subgroup G, IsCoatom M → Nat.card M % 2 = r % 2) (s : Position G) :
    SpragueGrundy.Equiv (game s) (nimHeap (if s.val.card % 2 = r % 2 then 0 else 1)) := by
  let v (t : Position G) : ℕ := if t.val.card % 2 = r % 2 then 0 else 1
  have flip (t : Position G) (ht : t ∈ moves s) : v t ≠ v s := by
    simp only [v, size_step ht]; split <;> split <;> omega
  have reach (m : ℕ) (hm : m < v s) : ∃ t ∈ moves s, v t = m := by
    have hpar : s.val.card % 2 ≠ r % 2 := by intro h; simp [v, h] at hm
    have hn : (moves s).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro he
      obtain ⟨M, hc, h⟩ := (moves_eq_empty_iff s).mp he
      exact hpar ((congrArg (· % 2) (terminal_size h)).trans (hM M hc))
    obtain ⟨t, ht⟩ := hn
    have hvs : v s = 1 := ite_eq_right hpar
    rw [hvs] at hm
    have hne : v t ≠ 1 := hvs ▸ flip t ht
    refine ⟨t, ht, ?_⟩
    have hle : v t ≤ 1 := by dsimp [v]; split <;> decide
    omega
  obtain ⟨n, hn⟩ := sprague_grundy (game s)
  obtain ⟨avoid, hit⟩ := spragueGrundyValue_eq_mex_options (game s) n hn
  suffices hv : v s = n by simpa only [← hv] using hn
  rcases lt_trichotomy (v s) n with h | h | h
  · obtain ⟨t, ht, he⟩ := hit _ h
    have ih := equiv_heap_of_uniform_parity r hM t
    have htval := (equiv_nimHeap_iff_eq_of_equiv_nimHeap ih (v s)).mp he
    exact (flip t ht htval.symm).elim
  · exact h
  · obtain ⟨t, ht, he⟩ := reach n h
    have ih := equiv_heap_of_uniform_parity r hM t
    exact (avoid t ht (he ▸ ih)).elim
termination_by Fintype.card G - s.val.card
decreasing_by all_goals exact (game s).rank_lt s t ht

/-- **One-heap value for odd-order avoidance.** With no elements selected in a nontrivial finite
group of odd cardinality, avoidance is equivalent to a single Nim counter. Both games use
normal play; selecting a generating set is not a legal move in avoidance.

Source: Dana C. Ernst and Nándor Sieben, [*Impartial achievement and avoidance games for generating finite groups*](https://arxiv.org/html/1407.0784v2),
arXiv:1407.0784v2, 1 October 2017, §3, Proposition 3.22, the nimber conclusion (not the
simplified structure diagram). -/
theorem empty_equiv_one_of_odd_order [Nontrivial G] (hodd : Odd (Nat.card G)) :
    SpragueGrundy.Equiv (game (G := G) ⟨∅, by simp⟩) (nimHeap 1) := by
  have hM (M : Subgroup G) (_ : IsCoatom M) : Nat.card M % 2 = 1 % 2 :=
    Nat.odd_iff.mp (hodd.of_dvd_nat M.card_subgroup_dvd_card)
  simpa using equiv_heap_of_uniform_parity 1 hM (⟨∅, by simp⟩ : Position G)

end MathlibExt.GameTheory.GroupGenerationAvoidance
