/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SpragueGrundy
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic

/-!
# Losing completions in Antonim

Heaps are labelled and keep their labels when empty. The prefix is a finite list in label
order; the distinguished last coordinate is stored separately. Zero is an ordinary size,
so two empty heaps cannot coexist. A terminal board need not consist of empty heaps.

Source: Zachary Silbernick and Robert Campbell, [*A Winning Strategy for the Game of Antonim*](https://arxiv.org/abs/1506.01042v1),
arXiv preprint v1, 1 June 2015, §2 (legal states), §4, Theorem 1, and §7, Theorem 3.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Antonim

open Finset MetaMathlibExt.SpragueGrundy

/-- **One-heap reductions.** For a finite list of natural sizes, keep all labels fixed except
one and replace that size by any strictly smaller natural number. This set includes collisions;
`lowerPrefixes` removes them. A reduction may skip over other occupied sizes.

Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
1 June 2015, §§1.1–2, pp. 1–2 (move and distinctness conventions). -/
def reductions : List ℕ → Finset (List ℕ)
  | [] => ∅
  | a :: p => (range a).image (fun b => b :: p) ∪ (reductions p).image (List.cons a)

/-- **Lower legal prefixes.** For a prefix of distinct natural heap sizes, enumerate every
prefix obtained by reducing one size and keeping all sizes distinct. A new size of zero is
permitted exactly when it does not coincide with another entry.

Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
1 June 2015, §6, p. 5 (the preceding positions used in the exclusion set). -/
def lowerPrefixes (p : List ℕ) : Finset (List ℕ) := (reductions p).filter List.Nodup

private theorem reduces_sum {p q : List ℕ} (hq : q ∈ reductions p) : q.sum < p.sum := by
  induction p generalizing q with
  | nil => simp [reductions] at hq
  | cons a p ih =>
    simp only [reductions, mem_union, mem_image, mem_range] at hq
    rcases hq with ⟨b, hb, rfl⟩ | ⟨s, hs, rfl⟩
    · simpa using hb
    · simpa using ih hs

/-- **Antonim boards with a last coordinate.** A board is a finite prefix $p$ and one additional
heap $z$, all with sizes in the natural numbers. No two entries of $p$ coincide and $z$ differs
from every entry of $p$. The prefix can be empty; size zero is not removed from the board.

Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
1 June 2015, §2, p. 2 (ordered states with distinct coordinates). -/
abbrev Board := {b : List ℕ × ℕ // b.1.Nodup ∧ b.2 ∉ b.1}

/-- **Followers of an Antonim board.** From a legal board $(p,z)$ either reduce one prefix heap
without changing $z$, or reduce $z$ without changing the prefix. Only distinct-size boards
survive, so a second zero cannot be introduced. Passing an occupied size is allowed.

Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
1 June 2015, §§1.1–2, pp. 1–2. -/
def moves (b : Board) : Finset Board :=
  (((lowerPrefixes b.val.1).image (fun q => (q, b.val.2))) ∪
    ((range b.val.2).image (fun w => (b.val.1, w)))).subtype _

private theorem move_iff {b c : Board} : c ∈ moves b ↔
    (c.val.1 ∈ lowerPrefixes b.val.1 ∧ b.val.2 = c.val.2) ∨
      (b.val.1 = c.val.1 ∧ c.val.2 < b.val.2) := by
  rcases b with ⟨⟨p,z⟩, hb⟩; rcases c with ⟨⟨q,w⟩, hc⟩
  simp [moves, and_comm, eq_comm]

/-- **Strict descent in Antonim.** For any legal board, a move reduces the sum of all heap sizes,
including the distinguished last coordinate.

Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
1 June 2015, §§1.1–2, pp. 1–2. The rank inequality is proved here. -/
theorem rank_lt {b c : Board} (hc : c ∈ moves b) :
    c.val.1.sum + c.val.2 < b.val.1.sum + b.val.2 := by
  rcases move_iff.mp hc with ⟨hq, he⟩ | ⟨he, hz⟩
  · rw [he]; exact Nat.add_lt_add_right (reduces_sum (mem_filter.mp hq).1) _
  · rw [he]; omega

/-- **Normal-play Antonim.** Start from any finite legal board with a distinguished last heap.
Each player on turn chooses one of its distinct sizes and lowers it to an unoccupied size.
The player unable to move loses, regardless of how many chips are still present.

Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
1 June 2015, §§1.1–3, pp. 1–2. -/
def game (b : Board) : ImpartialGame where
  Pos := Board
  eqDec := inferInstance
  moves := moves
  rank := fun c => c.val.1.sum + c.val.2
  rank_lt := fun _ _ h => rank_lt h
  start := b

/-- **Minimum excluded size.** For a finite set of natural heap sizes, `mex` returns the least
natural outside the set, starting at zero.

Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
1 June 2015, §7, Theorem 3, p. 5 (least omitted nonnegative integer). -/
def mex (s : Finset ℕ) : ℕ := ((range (s.sup id + 2)) \ s).min' (by
  refine ⟨s.sup id + 1, mem_sdiff.mpr ⟨mem_range.mpr (by omega), fun h => ?_⟩⟩
  exact Nat.not_succ_le_self _ (le_sup (f := id) h))

private theorem mex_mem (s : Finset ℕ) : mex s ∈ (range (s.sup id + 2)) \ s := by
  unfold mex
  apply min'_mem

private theorem mex_notMem (s : Finset ℕ) : mex s ∉ s := (mem_sdiff.mp (mex_mem s)).2

private theorem mem_of_lt_mex {s : Finset ℕ} {k : ℕ} (hk : k < mex s) : k ∈ s := by
  by_contra hn
  have hbound := mem_range.mp (mem_sdiff.mp (mex_mem s)).1
  exact hk.not_ge (min'_le _ k (mem_sdiff.mpr ⟨mem_range.mpr (hk.trans hbound), hn⟩))

/-- **Recursive last-heap size.** At a prefix of distinct natural sizes, exclude each occupied
size and the recursively obtained size at every prefix reachable by one legal decrease. Take
the least remaining natural number. This recurrence works also when the prefix contains zero.

Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
1 June 2015, §7, Theorem 3, pp. 5–6, for positive prefixes. The extension to distinct
nonnegative prefixes, including the empty prefix, is proved here. -/
def completion (p : List ℕ) : ℕ :=
  table (p.sum + 1) p
where
  /-- **Bounded completion recurrence.** For a finite prefix of distinct natural sizes, zero
  rounds assign zero. At each further round take the least natural outside the occupied sizes
  and the previous round's values at all legal one-heap reductions. More rounds than the sum
  of the prefix sizes give the losing last coordinate under normal play.

  Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
  1 June 2015, §7, Theorem 3, pp. 5–6. The depth bound is proved here. -/
  table : ℕ → List ℕ → ℕ
    | 0, _ => 0
    | n + 1, q => mex (q.toFinset ∪ (lowerPrefixes q).image (table n))

-- After more rounds than the sum of the prefix, the truncated recurrence has stabilized.
private abbrev round := completion.table

private theorem stable {n k : ℕ} {p : List ℕ} (hn : p.sum < n) (hk : p.sum < k) :
    round n p = round k p := by
  induction n generalizing k p with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change mex (_ ∪ (lowerPrefixes p).image (round n)) =
        mex (_ ∪ (lowerPrefixes p).image (round k))
      apply congrArg mex
      apply congrArg (p.toFinset ∪ ·)
      apply image_congr
      intro q hq
      have hh := reduces_sum (mem_filter.mp hq).1
      exact ih (by omega) (by omega)

private theorem recurrence (p : List ℕ) :
    completion p = mex (p.toFinset ∪ (lowerPrefixes p).image completion) := by
  change mex (_ ∪ (lowerPrefixes p).image (round p.sum)) = _
  apply congrArg mex
  apply congrArg (p.toFinset ∪ ·)
  apply image_congr
  intro q hq
  exact stable (reduces_sum (mem_filter.mp hq).1) (Nat.lt_succ_self q.sum)

private theorem fresh (p : List ℕ) : completion p ∉ p := by
  intro h
  exact mex_notMem _ (show mex (p.toFinset ∪ (lowerPrefixes p).image completion) ∈ _ from
    recurrence p ▸ mem_union_left _ (List.mem_toFinset.mpr h))

private theorem avoids {b c : Board} (h : c ∈ moves b) (hb : b.val.2 = completion b.val.1) :
    c.val.2 ≠ completion c.val.1 := by
  rcases move_iff.mp h with ⟨hq, hz⟩ | ⟨hp, hz⟩
  · intro hc
    have he := hz.symm.trans hb
    have hin := mem_union_right b.val.1.toFinset (mem_image_of_mem completion hq)
    rw [← hc, he, recurrence b.val.1] at hin
    exact mex_notMem _ hin
  · rw [← hp, ← hb]; exact hz.ne

private theorem reply {b : Board} (hb : b.val.2 ≠ completion b.val.1) :
    ∃ c ∈ moves b, c.val.2 = completion c.val.1 := by
  rcases lt_or_gt_of_ne hb with h | h
  · rw [recurrence b.val.1] at h
    rcases mem_union.mp (mem_of_lt_mex h) with ho | hf
    · exact (b.property.2 (List.mem_toFinset.mp ho)).elim
    · obtain ⟨q, hq, hval⟩ := mem_image.mp hf
      let c : Board := ⟨(q, completion q), (mem_filter.mp hq).2, fresh q⟩
      exact ⟨c, move_iff.mpr (Or.inl ⟨hq, hval.symm⟩), rfl⟩
  · let c : Board := ⟨(b.val.1, completion b.val.1), b.property.1, fresh _⟩
    exact ⟨c, move_iff.mpr (Or.inr ⟨rfl, h⟩), rfl⟩

private theorem status (b : Board) : IsP (game b) b ↔ b.val.2 = completion b.val.1 := by
  induction b using (measure fun b : Board => b.val.1.sum + b.val.2).wf.induction with
  | h b ih =>
    refine (isP_iff (game b) b).trans ?_
    constructor
    · intro hn; by_contra hne
      obtain ⟨c, hc, he⟩ := reply hne
      exact hn c hc ((ih c (rank_lt hc)).2 he)
    · intro he c hc hcP
      exact avoids hc he ((ih c (rank_lt hc)).1 hcP)

/-- **Losing last-coordinate completion.** For a finite prefix $p$ of natural heap sizes and a
natural $z$, this predicate says that appending $z$ is legal and that the player to move loses
under optimal normal play. Illegal tuples, including repeated zero, do not satisfy it.

Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
1 June 2015, §2 and §4, Theorem 1, p. 2. -/
def LosingCompletion (p : List ℕ) (z : ℕ) : Prop :=
  ∃ h : p.Nodup ∧ z ∉ p, IsP (game ⟨(p,z), h⟩) ⟨(p,z), h⟩

/-- **Mex characterization and uniqueness in Antonim.** Fix any finite list $p$ of distinct
nonnegative heap sizes. Append a last heap $z$. A move lowers exactly one heap and must leave
every size distinct, including zero. The player unable to move loses. Exactly one $z$ gives a
legal losing board. It is the least natural number outside the union of the sizes already in $p$
and the losing completions of all legal one-heap reductions of $p$. A size may jump over another.

Source: Silbernick and Campbell, [arXiv:1506.01042v1](https://arxiv.org/abs/1506.01042v1),
1 June 2015, §4, Theorem 1, pp. 2–3 (existence for distinct nonnegative sizes); §7, Theorem 3,
pp. 5–6 (mex for positive prefix sizes). Uniqueness and the recurrence allowing zero in the
prefix under the same distinctness rule are proved here. -/
theorem losing_completion_mex (p : List ℕ) (hp : p.Nodup) :
    (∃! z, LosingCompletion p z) ∧
    completion p = mex (p.toFinset ∪ (lowerPrefixes p).image completion) ∧
    ∀ z, LosingCompletion p z ↔ z = completion p := by
  have hh (z : ℕ) : LosingCompletion p z ↔ z = completion p := by
    constructor
    · rintro ⟨h, hl⟩; exact (status ⟨(p,z), h⟩).1 hl
    · rintro rfl
      exact ⟨⟨hp, fresh p⟩, (status ⟨(p, completion p), hp, fresh p⟩).2 rfl⟩
  exact ⟨⟨_, (hh _).2 rfl, fun z hz => (hh z).1 hz⟩, recurrence p, hh⟩

end MathlibExt.GameTheory.Antonim
