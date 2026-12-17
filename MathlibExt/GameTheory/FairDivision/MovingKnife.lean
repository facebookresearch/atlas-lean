/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.SelfridgeConwayCuts

/-! # A safe individual strategy for moving-knife cake division -/

@[expose] public section

open Finset Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb

namespace MathlibExt.GameTheory.FairDivision.MovingKnife

variable {ι : Type*} [DecidableEq ι]

/-- **Earliest-stop runs on the unit cake.**
Fix a player type with decidable equality. A call rule gives a real stopping point for each
player, given the past winners and right endpoints (latest first), the finite remaining player
set and the current left endpoint. A run starts with those data and records its awards as a
chronological list of triples (winner, left endpoint, right endpoint). With one player left,
that player takes the interval up to $1$. With at least two players, each call must be between
the current left endpoint and $1$. Any player attaining the earliest call can take that prefix;
play resumes at that cut without its winner. There is no run from an empty player set.
The record specifies endpoints and recipients, not anyone's valuation.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author-hosted draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §11.1, p. 194. The book describes successive left-to-right sweeps:
the first caller receives the prefix. The history-indexed rules,
finite lists of awards and nondeterministic resolution of ties are defined here. -/
inductive Run (call : List (ι × ℝ) → Finset ι → ℝ → ι → ℝ) :
    List (ι × ℝ) → Finset ι → ℝ → List (ι × ℝ × ℝ) → Prop where
  | last (h : List (ι × ℝ)) (i : ι) (x : ℝ) : Run call h {i} x [(i, x, 1)]
  | award {h : List (ι × ℝ)} {s : Finset ι} {x : ℝ} {i : ι} {tail : List (ι × ℝ × ℝ)}
      (two : 1 < s.card) (hi : i ∈ s)
      (legal : ∀ j ∈ s, call h s x j ∈ Icc x 1)
      (first : ∀ j ∈ s, call h s x i ≤ call h s x j)
      (later : Run call ((i, call h s x i) :: h) (s.erase i) (call h s x i) tail) :
      Run call h s x ((i, x, call h s x i) :: tail)

/-- **Recipients of a moving-knife run.**
Let a finite set $S$ of players with decidable equality start a run at a cut $x$, with an
arbitrary earlier history and real stopping rule. In each contested round the calls lie from
$x$ to $1$, the earliest caller takes the prefix (ties can go to any earliest caller), and
that player leaves. The last player takes the remainder. The list of recipients of the new
awards has no repetitions and contains exactly the members of $S$.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author-hosted draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §11.1, p. 194. The protocol removes each recipient before continuing.
The list membership and nonrepetition assertions for all histories and tie choices are
proved here, not stated separately in the book. -/
theorem Run.recipients {call : List (ι × ℝ) → Finset ι → ℝ → ι → ℝ} {h s x out}
    (run : Run call h s x out) :
    (out.map Prod.fst).Nodup ∧ (∀ j, j ∈ out.map Prod.fst ↔ j ∈ s) := by
  induction run with
  | last => simp
  | @award h s x i tail _ hi _ _ _ ih =>
    obtain ⟨nd, mem⟩ := ih
    constructor
    · simpa [mem, List.nodup_cons] using nd
    · intro j
      simp only [List.map_cons, List.mem_cons, mem, mem_erase]
      by_cases e : j = i <;> simp_all

private theorem exists_run (call : List (ι × ℝ) → Finset ι → ℝ → ι → ℝ)
    (legal : ∀ h s x, x ∈ Icc (0 : ℝ) 1 → ∀ j ∈ s, call h s x j ∈ Icc x 1)
    (h : List (ι × ℝ)) (s : Finset ι) (ne : s.Nonempty) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ out, Run call h s x out := by
  obtain ⟨i, hi, first⟩ := s.exists_min_image (call h s x) ne
  by_cases two : 1 < s.card
  · have small := card_erase_of_mem hi
    have ne' : (s.erase i).Nonempty := card_pos.mp (by omega)
    have cut := legal h s x hx i hi
    obtain ⟨out, run⟩ := exists_run call legal ((i, call h s x i) :: h) (s.erase i) ne'
      (call h s x i) ⟨hx.1.trans cut.1, cut.2⟩
    exact ⟨_, .award two hi (legal h s x hx) first run⟩
  · have hc := card_pos.mpr ne
    obtain ⟨j, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    exact ⟨_, .last h j x⟩
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

/-- **One player's safe moving-knife call.**
Let a distinguished player $i$ have an atomless probability valuation $V$ supported on the
unit interval, and let the player type have decidable equality. A rule for the other players
may depend on the previous winners and cuts, the active set $S$, the left endpoint $x$, and
the caller. For $x\in[0,1]$ and $k=|S|>0$, the safe rule tells $i$ to call at the first
$y\in[x,1]$ for which $V((x,y])=V((x,1])/k$. Every other call is left unchanged. Only
rounds with at least two active players use calls. As a total function the cut query defaults
to $x$ outside its admissible range; real division at zero returns zero.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author-hosted draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §11.1, Definition 11.1.3, p. 194. For continuous cumulative valuations
of total mass one, the book prescribes the earliest proportional cut of the remaining cake.
The total cut function and its combination with arbitrary history-dependent calls are defined
here; the book needs no rule for inadmissible inputs. -/
noncomputable def withSafeCall (V : RWValuation) (i : ι)
    (others : List (ι × ℝ) → Finset ι → ℝ → ι → ℝ)
    (h : List (ι × ℝ)) (s : Finset ι) (x : ℝ) (j : ι) : ℝ :=
  if j = i then V.cutFrom x (V.eval x 1 / s.card) else others h s x j

omit [DecidableEq ι] in
private theorem cut_spec (V : RWValuation) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {s : Finset ι}
    (ne : s.Nonempty) :
    let share := V.eval x 1 / s.card
    V.cutFrom x share ∈ Icc x 1 ∧ V.eval x (V.cutFrom x share) = share := by
  have k : 1 ≤ (s.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have val := V.eval_nonneg x 1
  exact (V.isLeast_cutFrom hx ⟨div_nonneg val (by positivity), div_le_self val k⟩).1

private theorem share_in_run (V : RWValuation) (i : ι)
    (others : List (ι × ℝ) → Finset ι → ℝ → ι → ℝ) {h s x out}
    (run : Run (withSafeCall V i others) h s x out) (hi : i ∈ s) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ l r, (i, l, r) ∈ out ∧ V.eval x 1 / s.card ≤ V.eval l r := by
  induction run with
  | last h j x =>
    obtain rfl := mem_singleton.mp hi
    exact ⟨x, 1, by simp, by simp⟩
  | @award h s x j tail two hj legal first later ih =>
    let y := withSafeCall V i others h s x j
    have hy : y ∈ Icc x 1 := legal j hj
    have spec := (cut_spec V hx (show s.Nonempty from ⟨i, hi⟩)).2
    by_cases e : j = i
    · subst j
      exact ⟨x, y, List.mem_cons_self .., by simpa [y, withSafeCall] using spec.symm.le⟩
    · have before := first i hi
      change y ≤ _ at before
      simp only [withSafeCall, ite_true] at before
      have removed := (V.eval_mono_right (x := x) before).trans spec.le
      obtain ⟨l, r, mem, hr⟩ := ih (mem_erase.mpr ⟨Ne.symm e, hi⟩) ⟨hx.1.trans hy.1, hy.2⟩
      refine ⟨l, r, List.mem_cons_of_mem _ mem, le_trans ?_ hr⟩
      have k : (1 : ℝ) < s.card := by exact_mod_cast two
      rw [card_erase_of_mem hj, Nat.cast_sub (by omega : 1 ≤ s.card), Nat.cast_one]
      apply (le_div_iff₀ (by linarith)).2
      have sum := V.eval_add_eval hy.1 hy.2
      change _ ≤ V.eval y 1
      calc
        _ = V.eval x 1 - V.eval x 1 / s.card := by field_simp
        _ ≤ _ := by linarith

/-- **The safe moving-knife strategy guarantees a proportional share.**
Take a finite player type with decidable equality and $n$ players, one of whom is $i$.
Player $i$ has a probability measure on the unit cake with no point masses. Start with all
players and the entire interval. In each round with $k>1$ players, $i$, if still present,
calls at the earliest cut worth $1/k$ of the remaining cake to $i$. All other active players
may call anywhere on that remaining interval, using the record of earlier awards. A player
with an earliest call receives the interval up to that call and exits; the final player takes
the remainder. A complete run exists, and in every run, including any resolution of ties,
$i$ receives an interval worth at least $1/n$ by $i$'s own valuation. Shared endpoints have
value zero, including the left endpoint of the original cake.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author-hosted draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §11.1, Definition 11.1.3 and Lemma 11.1.4, p. 194. The lemma gives the
one-player $1/n$ guarantee for probability valuations with continuous cumulative functions.
Existence of a recorded run and the explicit quantifiers over adaptive calls and all choices
among tied players are refinements proved here. -/
theorem safe_share [Fintype ι] (V : RWValuation) (i : ι)
    (others : List (ι × ℝ) → Finset ι → ℝ → ι → ℝ)
    (legal : ∀ h s x, x ∈ Icc (0 : ℝ) 1 → ∀ j ∈ s, j ≠ i → others h s x j ∈ Icc x 1) :
    (∃ out, Run (withSafeCall V i others) [] univ 0 out) ∧
      ∀ out, Run (withSafeCall V i others) [] univ 0 out →
        ∃ l r, (i, l, r) ∈ out ∧ 1 / (Fintype.card ι : ℝ) ≤ V.eval l r := by
  have hx : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · apply exists_run _ _ [] univ ⟨i, mem_univ i⟩ 0 hx
    intro h s x hx j hj
    by_cases e : j = i
    · simpa [withSafeCall, e] using (cut_spec V hx (show s.Nonempty from ⟨j, hj⟩)).1
    · simpa [withSafeCall, e] using legal h s x hx j hj e
  · intro out run
    simpa [V.eval_zero_one] using share_in_run V i others run (mem_univ i) hx

end MathlibExt.GameTheory.FairDivision.MovingKnife
