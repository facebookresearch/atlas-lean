/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.SelfridgeConwayEnvy
public import MathlibExt.GameTheory.FairDivision.SelfridgeConwayTrim
import Mathlib.MeasureTheory.Measure.Real

/-!
# The Selfridge–Conway protocol

The Selfridge–Conway protocol for three agents with Robertson–Webb valuations
`V : Fin 3 → RWValuation` on the cake `[0, 1]`. Agent `0` is the cutter, agent `1` the trimmer
and agent `2` the first chooser.

**Stage 1.**
1. The cutter trisects `[0, 1]` with the cut queries `cut(0, 1/3)` and `cut(x₁, 1/3)`
   (`cutterPieces`): pieces `[0, x₁]`, `(x₁, x₂]`, `(x₂, 1]`, each worth `1/3` to it.
2. The trimmer names a piece `k` it values most and compares it with the runner-up value `β`.
   If piece `k` is strictly better (`Trims`), it trims piece `k` with the cut query `cut(l, β)`
   from the piece's left end `l`, setting aside the trimmings `(z, r]`; on a tie it does not
   trim (`stagePiece`, `scraps`).
3. The chooser takes a piece it values most; the trimmer then takes a piece it values most among
   the two left, and must take the trimmed piece if it trimmed and the trimmed piece is still
   there; the cutter gets the last piece.

**Stage 2.** Of the trimmer and the chooser, the one holding the trimmed piece is the recipient
(`recipient`) and the other is the scrap cutter (`scrapCutter`). The scrap cutter trisects the
trimmings `(z, r]` with two cut queries (`scrapPieces`); the recipient takes a scrap piece it
values most, the cutter takes one it values most of the two left, and the scrap cutter gets the
last. On a tie the trimmings `(r, r]` are empty and stage 2 hands out three empty pieces.

A run (`Run`) records the trimmer's named piece and the agents' picks in both stages. The cut
points are not choices: they are the Robertson–Webb cut responses, at most five of them
(`Run.cutPoints`, `Run.card_cutPoints_le`). `Run.IsLegal` states the selection rules, ties
allowed everywhere: any largest piece may be named, and any piece of largest value may be picked.

## Main results

* `Run.IsLegal.isCakePartition_allocation`: every legal run allocates measurable, pairwise
  disjoint pieces whose union is exactly `[0, 1]`.
* `Run.IsLegal.isEnvyFree_allocation` and `Run.IsLegal.isProportional_allocation`: every legal
  run is envy-free and proportional.
* `exists_isLegal`: every profile has a legal run, namely `canonicalRun`, which breaks ties
  towards the smallest index; `selfridgeConway` is its allocation.
* `Run.allocation_eq_union_cells`: each agent's share is the union of two cells whose ends are
  `0`, `1` or one of the run's cut points.

The proof separates selection from payoffs: the selection rules give the hypotheses of the
protocol-free `isEnvyFree_twoStage`. The cutter may envy the recipient's scrap piece alone; it
does not envy the recipient's whole share, because the trimmed piece together with all of the
trimmings is the cutter's untrimmed third (`Run.IsLegal.cutter_bound`). This is why the
recipient, not the cutter, must hold the trimmed piece: the rule that the trimmer takes the
trimmed piece when it is available is used exactly there.

## References

* A. D. Procaccia, *Cake Cutting Algorithms*, in F. Brandt, V. Conitzer, U. Endriss, J. Lang
  and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University
  Press, 2016, Chapter 13, §13.3.3, pp. 315–316 (the Selfridge–Conway protocol and its
  envy-freeness argument).
* S. J. Brams and A. D. Taylor, *An envy-free cake division protocol*, American Mathematical
  Monthly 102 (1995), 9–18.
-/

@[expose] public section

set_option autoImplicit false

open Function MeasureTheory Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb

namespace MathlibExt.GameTheory.FairDivision.SelfridgeConway

variable (V : Fin 3 → RWValuation)

/-! ### The protocol's pieces -/

/-- Stage 1, step 1: the cutter's trisection of `[0, 1]`. -/
noncomputable def cutterPieces : ThreePieces :=
  trisection (V 0) true 0 1

/-- The trimmer's values of the cutter's three pieces. -/
noncomputable def trimmerValues : Fin 3 → ℝ :=
  pieceValues (V 1) (cutterPieces V)

/-- The trimmer trims the named piece `k` exactly when it is strictly better than the runner-up. -/
def Trims (k : Fin 3) : Prop :=
  runnerUp (trimmerValues V) k < trimmerValues V k

/-- The trimmer's cut point in the named piece `k`. -/
noncomputable def trimCut (k : Fin 3) : ℝ :=
  trimPoint (V 1) (cutterPieces V) k

/-- The three stage-1 pieces after the trimmer handles the named piece `k`. -/
noncomputable def stagePiece (k : Fin 3) : Fin 3 → Set ℝ :=
  trimmedPiece (cutterPieces V) k (trimCut V k)

/-- The trimmings of the named piece `k`. -/
noncomputable def scraps (k : Fin 3) : Set ℝ :=
  trimmings (cutterPieces V) k (trimCut V k)

/-- The recipient of the trimmed piece `k`, given the chooser's pick `c`: the chooser if it took
piece `k`, and the trimmer otherwise. -/
def recipient (k c : Fin 3) : Fin 3 :=
  if c = k then 2 else 1

/-- The agent among the trimmer and the chooser that is not the recipient. -/
def scrapCutter (k c : Fin 3) : Fin 3 :=
  if c = k then 1 else 2

/-- Stage 2: the scrap cutter's trisection of the trimmings `(z, r]` of piece `k`. -/
noncomputable def scrapPieces (k c : Fin 3) : ThreePieces :=
  trisection (V (scrapCutter k c)) false (trimCut V k) ((cutterPieces V).right k)

/-! ### Runs and legality -/

/-- A run of the protocol: the piece `top` the trimmer names as largest, the stage-1 piece
`pick i` of each agent `i`, and the stage-2 piece `scrapPick i` of each agent `i`. -/
structure Run where
  /-- The piece the trimmer names as one it values most. -/
  top : Fin 3
  /-- The stage-1 piece of each agent. -/
  pick : Fin 3 → Fin 3
  /-- The stage-2 (scrap) piece of each agent. -/
  scrapPick : Fin 3 → Fin 3

namespace Run

variable (ρ : Run)

/-- The stage-1 pieces of the run. -/
noncomputable def firstPiece : Fin 3 → Set ℝ :=
  stagePiece V ρ.top

/-- The recipient of the trimmed piece in the run. -/
def recipient : Fin 3 :=
  SelfridgeConway.recipient ρ.top (ρ.pick 2)

/-- The scrap cutter of the run. -/
def scrapCutter : Fin 3 :=
  SelfridgeConway.scrapCutter ρ.top (ρ.pick 2)

/-- The stage-2 pieces of the run. -/
noncomputable def scrapPiece : Fin 3 → Set ℝ :=
  (scrapPieces V ρ.top (ρ.pick 2)).piece

/-- Agent `i`'s share: its stage-1 piece together with its stage-2 piece. -/
noncomputable def allocation (i : Fin 3) : Set ℝ :=
  ρ.firstPiece V (ρ.pick i) ∪ ρ.scrapPiece V (ρ.scrapPick i)

/-- The cut points of the run: the cutter's two cuts, the trim point, and the scrap cutter's
two cuts. -/
noncomputable def cutPoints : Finset ℝ :=
  {(cutterPieces V).x₁, (cutterPieces V).x₂, trimCut V ρ.top,
    (scrapPieces V ρ.top (ρ.pick 2)).x₁, (scrapPieces V ρ.top (ρ.pick 2)).x₂}

/-- **Legal runs.** The selection rules of the Selfridge–Conway protocol, in the order the
agents act. Ties are allowed: the trimmer may name any piece it values most, and every pick
may be any piece of largest value among those still available. Stage-1 picks are a bijection,
so the cutter gets the piece left by the chooser and the trimmer; likewise the scrap cutter gets
the scrap piece left by the recipient and the cutter. -/
structure IsLegal : Prop where
  /-- The trimmer names a piece it values most. -/
  top_isLargest : IsLargest (trimmerValues V) ρ.top
  /-- Distinct agents get distinct stage-1 pieces. -/
  pick_injective : Injective ρ.pick
  /-- The chooser takes a stage-1 piece it values most. -/
  chooser_best : ∀ m,
    (V 2).measure.real (ρ.firstPiece V m) ≤ (V 2).measure.real (ρ.firstPiece V (ρ.pick 2))
  /-- The trimmer takes a stage-1 piece it values most among those the chooser left. -/
  trimmer_best : ∀ m, m ≠ ρ.pick 2 →
    (V 1).measure.real (ρ.firstPiece V m) ≤ (V 1).measure.real (ρ.firstPiece V (ρ.pick 1))
  /-- If the trimmer trimmed and the chooser left the trimmed piece, the trimmer takes it. -/
  trimmer_takes_trimmed : Trims V ρ.top → ρ.pick 2 ≠ ρ.top → ρ.pick 1 = ρ.top
  /-- Distinct agents get distinct stage-2 pieces. -/
  scrapPick_injective : Injective ρ.scrapPick
  /-- The recipient takes a scrap piece it values most. -/
  recipient_best : ∀ n,
    (V ρ.recipient).measure.real (ρ.scrapPiece V n) ≤
      (V ρ.recipient).measure.real (ρ.scrapPiece V (ρ.scrapPick ρ.recipient))
  /-- The cutter takes a scrap piece it values most among those the recipient left. -/
  cutter_best : ∀ n, n ≠ ρ.scrapPick ρ.recipient →
    (V 0).measure.real (ρ.scrapPiece V n) ≤ (V 0).measure.real (ρ.scrapPiece V (ρ.scrapPick 0))

end Run

/-! ### Facts about the pieces -/

theorem cutterPieces_isOrdered : (cutterPieces V).IsOrdered :=
  trisection_isOrdered (V 0) true le_rfl zero_le_one le_rfl

theorem cutterPieces_whole : (cutterPieces V).whole = Icc (0 : ℝ) 1 :=
  rfl

/-- Each of the cutter's pieces is worth `1/3` to the cutter. -/
theorem measureReal_cutterPieces (m : Fin 3) :
    (V 0).measure.real ((cutterPieces V).piece m) = 1 / 3 :=
  measureReal_trisection_cake (V 0) m

variable {V}

theorem trimCut_mem {k : Fin 3} (hk : IsLargest (trimmerValues V) k) :
    (cutterPieces V).left k ≤ trimCut V k ∧ trimCut V k ≤ (cutterPieces V).right k :=
  trimPoint_mem (V 1) (cutterPieces_isOrdered V) le_rfl le_rfl hk

theorem trimCut_nonneg {k : Fin 3} (hk : IsLargest (trimmerValues V) k) : 0 ≤ trimCut V k :=
  (ThreePieces.x₀_le_left (cutterPieces_isOrdered V) k).trans (trimCut_mem hk).1

theorem scrapPieces_isOrdered {k : Fin 3} (hk : IsLargest (trimmerValues V) k) (c : Fin 3) :
    (scrapPieces V k c).IsOrdered :=
  trisection_isOrdered _ false (trimCut_nonneg hk) (trimCut_mem hk).2
    (ThreePieces.right_le_x₃ (cutterPieces_isOrdered V) k)

theorem scrapPieces_whole (k c : Fin 3) : (scrapPieces V k c).whole = scraps V k :=
  rfl

/-- Every scrap piece lies in the trimmings. -/
theorem scrapPieces_subset_scraps {k : Fin 3} (hk : IsLargest (trimmerValues V) k) (c n : Fin 3) :
    (scrapPieces V k c).piece n ⊆ scraps V k :=
  ThreePieces.piece_subset_whole (scrapPieces_isOrdered hk c) n

/-- The scrap cutter values every scrap piece at one third of the trimmings. -/
theorem measureReal_scrapPieces {k : Fin 3} (hk : IsLargest (trimmerValues V) k) (c n : Fin 3) :
    (V (scrapCutter k c)).measure.real ((scrapPieces V k c).piece n) =
      (V (scrapCutter k c)).eval (trimCut V k) ((cutterPieces V).right k) / 3 :=
  measureReal_trisection_piece _ false (trimCut_nonneg hk) (trimCut_mem hk).2
    (ThreePieces.right_le_x₃ (cutterPieces_isOrdered V) k) n

/-- Off the named piece, or on a tie, a stage-1 piece is the cutter's untrimmed piece. -/
theorem stagePiece_eq_piece {k m : Fin 3} (h : m ≠ k ∨ ¬ Trims V k) :
    stagePiece V k m = (cutterPieces V).piece m := by
  rcases h with h | h
  · exact trimmedPiece_of_ne _ _ h
  · unfold stagePiece trimCut
    rw [trimmedPiece_eq_piece_of_not_lt (V 1) (cutterPieces V) k h]

theorem stagePiece_subset_piece {k : Fin 3} (hk : IsLargest (trimmerValues V) k) (m : Fin 3) :
    stagePiece V k m ⊆ (cutterPieces V).piece m :=
  trimmedPiece_subset_piece (trimCut_mem hk).2 m

/-- On a tie there are no trimmings. -/
theorem scraps_eq_empty {k : Fin 3} (h : ¬ Trims V k) : scraps V k = ∅ :=
  trimmings_eq_empty_of_not_lt (V 1) (cutterPieces V) k h

/-- **The stage-1 pieces and the scrap pieces partition the cake.** -/
theorem isCakePartition_stage {k : Fin 3} (hk : IsLargest (trimmerValues V) k) (c : Fin 3) :
    IsCakePartition (Sum.elim (stagePiece V k) (scrapPieces V k c).piece) := by
  have hD := cutterPieces_isOrdered V
  obtain ⟨hz, hz'⟩ := trimCut_mem hk
  have hS := scrapPieces_isOrdered hk c
  refine ⟨?_, ?_, ?_⟩
  · rintro (m | n)
    · exact measurableSet_trimmedPiece _ _ _ m
    · exact ThreePieces.measurableSet_piece _ n
  · have hPS : ∀ m n, Disjoint (stagePiece V k m) ((scrapPieces V k c).piece n) := fun m n =>
      (disjoint_trimmedPiece_trimmings hD.2.1 hz m).mono_right (scrapPieces_subset_scraps hk c n)
    rintro (a | a) (b | b) hab
    · exact pairwise_disjoint_trimmedPiece hD.2.1 hz' fun h => hab (congrArg Sum.inl h)
    · exact hPS a b
    · exact (hPS b a).symm
    · exact ThreePieces.pairwise_disjoint_piece hS.2.1 fun h => hab (congrArg Sum.inr h)
  · rw [iUnion_sumElim, ThreePieces.iUnion_piece hS, scrapPieces_whole]
    exact iUnion_trimmedPiece_union_trimmings hD hz hz'

theorem recipient_ne_zero (k c : Fin 3) : recipient k c ≠ 0 := by
  unfold recipient
  split_ifs <;> decide

theorem scrapCutter_ne_zero (k c : Fin 3) : scrapCutter k c ≠ 0 := by
  unfold scrapCutter
  split_ifs <;> decide

theorem recipient_ne_scrapCutter (k c : Fin 3) : recipient k c ≠ scrapCutter k c := by
  unfold recipient scrapCutter
  split_ifs <;> decide

/-! ### From selection rules to payoff inequalities -/

namespace Run.IsLegal

variable {ρ : Run} (h : ρ.IsLegal V)
include h

/-- If the trimmer trimmed, the trimmed piece goes to the recipient. -/
theorem pick_recipient (hT : Trims V ρ.top) : ρ.pick ρ.recipient = ρ.top := by
  unfold Run.recipient SelfridgeConway.recipient
  split_ifs with hc
  · exact hc
  · exact h.trimmer_takes_trimmed hT hc

/-- The cutter's stage-1 piece is one of its untrimmed thirds. -/
theorem firstPiece_pick_zero : ρ.firstPiece V (ρ.pick 0) = (cutterPieces V).piece (ρ.pick 0) := by
  apply stagePiece_eq_piece
  by_cases hT : Trims V ρ.top
  · left
    rw [← h.pick_recipient hT]
    exact fun e => recipient_ne_zero _ _ (h.pick_injective e).symm
  · exact Or.inr hT

theorem measureReal_firstPiece_pick_zero :
    (V 0).measure.real (ρ.firstPiece V (ρ.pick 0)) = 1 / 3 := by
  rw [h.firstPiece_pick_zero]
  exact measureReal_cutterPieces V _

/-- Stage 1 is envy-free for the cutter. -/
theorem first_cutter (m : Fin 3) :
    (V 0).measure.real (ρ.firstPiece V m) ≤ (V 0).measure.real (ρ.firstPiece V (ρ.pick 0)) := by
  have := (V 0).probability
  rw [h.measureReal_firstPiece_pick_zero, ← measureReal_cutterPieces V m]
  exact measureReal_mono (stagePiece_subset_piece h.top_isLargest m)

/-- Stage 1 is envy-free for the trimmer: it holds a piece worth the runner-up value, and no
piece is worth more. -/
theorem first_trimmer (m : Fin 3) :
    (V 1).measure.real (ρ.firstPiece V m) ≤ (V 1).measure.real (ρ.firstPiece V (ρ.pick 1)) := by
  have hD := cutterPieces_isOrdered V
  have hk := h.top_isLargest
  obtain ⟨m', hm', hv⟩ :=
    exists_ne_measureReal_trimmedPiece_eq (V 1) hD le_rfl le_rfl hk (ρ.pick 2)
  have h1 := h.trimmer_best m' hm'
  have h2 := measureReal_trimmedPiece_le_runnerUp (V 1) hD le_rfl le_rfl hk m
  change (V 1).measure.real (stagePiece V ρ.top m') = _ at hv
  change (V 1).measure.real (stagePiece V ρ.top m) ≤ _ at h2
  unfold Run.firstPiece at h1 ⊢
  linarith

/-- **Stage 1 is envy-free.** -/
theorem first_envyFree (i m : Fin 3) :
    (V i).measure.real (ρ.firstPiece V m) ≤ (V i).measure.real (ρ.firstPiece V (ρ.pick i)) := by
  fin_cases i
  · exact h.first_cutter m
  · exact h.first_trimmer m
  · exact h.chooser_best m

/-- **The cutter's bound on the recipient.** The cutter values the recipient's stage-1 piece and
scrap piece together at most as much as its own stage-1 piece. When the trimmer trims, the
recipient holds the trimmed piece, and the trimmed piece with all of the trimmings is an
untrimmed third; on a tie the scrap pieces are empty. -/
theorem cutter_bound :
    (V 0).measure.real (ρ.firstPiece V (ρ.pick ρ.recipient)) +
        (V 0).measure.real (ρ.scrapPiece V (ρ.scrapPick ρ.recipient)) ≤
      (V 0).measure.real (ρ.firstPiece V (ρ.pick 0)) := by
  have := (V 0).probability
  have hk := h.top_isLargest
  have hsub := scrapPieces_subset_scraps hk (ρ.pick 2) (ρ.scrapPick ρ.recipient)
  by_cases hT : Trims V ρ.top
  · obtain ⟨hz, hz'⟩ := trimCut_mem hk
    have hadd := measureReal_trimmedPiece_add_trimmings (V 0) hz hz'
    have hmono : (V 0).measure.real (ρ.scrapPiece V (ρ.scrapPick ρ.recipient)) ≤
        (V 0).measure.real (scraps V ρ.top) := measureReal_mono hsub
    rw [h.pick_recipient hT, h.measureReal_firstPiece_pick_zero]
    rw [measureReal_cutterPieces V] at hadd
    change (V 0).measure.real (stagePiece V ρ.top ρ.top) + (V 0).measure.real (scraps V ρ.top) =
      1 / 3 at hadd
    unfold Run.firstPiece
    linarith
  · rw [scraps_eq_empty hT, subset_empty_iff] at hsub
    change (V 0).measure.real (ρ.firstPiece V _) + (V 0).measure.real
      ((scrapPieces V ρ.top (ρ.pick 2)).piece (ρ.scrapPick ρ.recipient)) ≤ _
    rw [hsub, measureReal_empty, add_zero]
    exact h.first_cutter _

/-! ### Correctness -/

/-- **Every legal run partitions the cake.** The three shares are measurable, pairwise
disjoint, and their union is exactly `[0, 1]`. -/
theorem isCakePartition_allocation : IsCakePartition (ρ.allocation V) :=
  isCakePartition_twoStage (isCakePartition_stage h.top_isLargest (ρ.pick 2))
    h.pick_injective.bijective_of_finite h.scrapPick_injective.bijective_of_finite

/-- **Every legal run is envy-free.** -/
theorem isEnvyFree_allocation : IsEnvyFree V (ρ.allocation V) := by
  have hk := h.top_isLargest
  refine isEnvyFree_twoStage V (isCakePartition_stage hk (ρ.pick 2)) ρ.pick ρ.scrapPick
    (r := ρ.recipient) (j := ρ.scrapCutter) (recipient_ne_zero _ _) (scrapCutter_ne_zero _ _)
    (recipient_ne_scrapCutter _ _) h.first_envyFree h.recipient_best ?_ ?_ h.cutter_bound
  · intro n
    unfold Run.scrapCutter
    rw [measureReal_scrapPieces hk, measureReal_scrapPieces hk]
  · refine h.cutter_best _ fun e => recipient_ne_scrapCutter ρ.top (ρ.pick 2) ?_
    exact (h.scrapPick_injective e).symm

/-- **Every legal run is proportional.** -/
theorem isProportional_allocation : IsProportional V (ρ.allocation V) :=
  isProportional_of_isEnvyFree V h.isCakePartition_allocation h.isEnvyFree_allocation

end Run.IsLegal

/-! ### Cut points -/

/-- A run records at most five distinct cut coordinates in `ρ.cutPoints V`. -/
theorem Run.card_cutPoints_le (ρ : Run) : (ρ.cutPoints V).card ≤ 5 := by
  unfold Run.cutPoints
  refine (Finset.card_insert_le _ _).trans ?_
  refine (Nat.succ_le_succ (Finset.card_insert_le _ _)).trans ?_
  refine (Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_insert_le _ _))).trans ?_
  refine (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Finset.card_insert_le _ _)))).trans ?_
  simp

/-- **Each share is two cells between cut points.** Agent `i`'s share is the union of two cells
whose four ends are `0`, `1` or cut points of the run. -/
theorem Run.allocation_eq_union_cells (ρ : Run) (i : Fin 3) :
    ∃ (c₁ c₂ : Bool) (l₁ r₁ l₂ r₂ : ℝ),
      ρ.allocation V i = cell c₁ l₁ r₁ ∪ cell c₂ l₂ r₂ ∧
      ∀ t ∈ ({l₁, r₁, l₂, r₂} : Set ℝ), t ∈ insert 0 (insert 1 (ρ.cutPoints V : Set ℝ)) := by
  set D := cutterPieces V
  set S := scrapPieces V ρ.top (ρ.pick 2)
  set E : Set ℝ := insert 0 (insert 1 (ρ.cutPoints V : Set ℝ))
  have hx₀ : D.x₀ ∈ E := mem_insert _ _
  have hx₃ : D.x₃ ∈ E := mem_insert_of_mem _ (mem_insert _ _)
  have hcut : ∀ t ∈ ρ.cutPoints V, t ∈ E := fun t ht => mem_insert_of_mem _ (mem_insert_of_mem _ ht)
  have hx₁ : D.x₁ ∈ E := hcut _ (by simp [Run.cutPoints, D])
  have hx₂ : D.x₂ ∈ E := hcut _ (by simp [Run.cutPoints, D])
  have hz : trimCut V ρ.top ∈ E := hcut _ (by simp [Run.cutPoints])
  have hs₁ : S.x₁ ∈ E := hcut _ (by simp [Run.cutPoints, S])
  have hs₂ : S.x₂ ∈ E := hcut _ (by simp [Run.cutPoints, S])
  have hleft : ∀ m, D.left m ∈ E := by
    intro m
    fin_cases m
    exacts [hx₀, hx₁, hx₂]
  have hright : ∀ m, D.right m ∈ E := by
    intro m
    fin_cases m
    exacts [hx₁, hx₂, hx₃]
  have hS₀ : S.x₀ ∈ E := hz
  have hS₃ : S.x₃ ∈ E := hright ρ.top
  have hSleft : ∀ n, S.left n ∈ E := by
    intro n
    fin_cases n
    exacts [hS₀, hs₁, hs₂]
  have hSright : ∀ n, S.right n ∈ E := by
    intro n
    fin_cases n
    exacts [hs₁, hs₂, hS₃]
  have hfirst : ∃ (c : Bool) (l r : ℝ), ρ.firstPiece V (ρ.pick i) = cell c l r ∧ l ∈ E ∧ r ∈ E := by
    by_cases hm : ρ.pick i = ρ.top
    · refine ⟨D.closed ρ.top, D.left ρ.top, trimCut V ρ.top, ?_, hleft _, hz⟩
      unfold Run.firstPiece stagePiece
      rw [hm, trimmedPiece_self]
    · refine ⟨D.closed (ρ.pick i), D.left (ρ.pick i), D.right (ρ.pick i), ?_, hleft _, hright _⟩
      exact trimmedPiece_of_ne _ _ hm
  obtain ⟨c₁, l₁, r₁, h₁, hl₁, hr₁⟩ := hfirst
  refine ⟨c₁, S.closed (ρ.scrapPick i), l₁, r₁, S.left (ρ.scrapPick i), S.right (ρ.scrapPick i),
    ?_, ?_⟩
  · unfold Run.allocation
    rw [h₁]
    rfl
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [hl₁, hr₁, hSleft _, hSright _]

/-! ### Existence of a legal run -/

/-- An index of a largest value, the smallest such index. -/
noncomputable def argmax3 (u : Fin 3 → ℝ) : Fin 3 :=
  if u 1 ≤ u 0 ∧ u 2 ≤ u 0 then 0 else if u 2 ≤ u 1 then 1 else 2

theorem isLargest_argmax3 (u : Fin 3 → ℝ) : IsLargest u (argmax3 u) := by
  intro m
  unfold argmax3
  split_ifs with h0 h1
  · fin_cases m
    · exact le_rfl
    · exact h0.1
    · exact h0.2
  · have h01 : u 0 ≤ u 1 := by
      by_contra hc
      exact h0 ⟨(lt_of_not_ge hc).le, h1.trans (lt_of_not_ge hc).le⟩
    fin_cases m
    · exact h01
    · exact le_rfl
    · exact h1
  · have h12 : u 1 ≤ u 2 := (lt_of_not_ge h1).le
    have h02 : u 0 ≤ u 2 := by
      by_contra hc
      exact h0 ⟨h12.trans (lt_of_not_ge hc).le, (lt_of_not_ge hc).le⟩
    fin_cases m
    · exact h02
    · exact h12
    · exact le_rfl

/-- The smaller of the two indices other than `x`. -/
def otherLo (x : Fin 3) : Fin 3 :=
  if x = 0 then 1 else 0

/-- The larger of the two indices other than `x`. -/
def otherHi (x : Fin 3) : Fin 3 :=
  if x = 2 then 1 else 2

theorem otherLo_ne (x : Fin 3) : otherLo x ≠ x := by
  revert x
  decide

theorem otherHi_ne (x : Fin 3) : otherHi x ≠ x := by
  revert x
  decide

theorem otherLo_lt_otherHi (x : Fin 3) : otherLo x < otherHi x := by
  revert x
  decide

theorem eq_otherLo_or_eq_otherHi {x m : Fin 3} (hm : m ≠ x) : m = otherLo x ∨ m = otherHi x := by
  revert x m
  decide

/-- An index other than `x` of largest value among the indices other than `x`, the smaller one
on a tie. -/
noncomputable def bestOther (u : Fin 3 → ℝ) (x : Fin 3) : Fin 3 :=
  if u (otherHi x) ≤ u (otherLo x) then otherLo x else otherHi x

theorem bestOther_ne (u : Fin 3 → ℝ) (x : Fin 3) : bestOther u x ≠ x := by
  unfold bestOther
  split_ifs
  · exact otherLo_ne x
  · exact otherHi_ne x

theorem le_bestOther (u : Fin 3 → ℝ) {x m : Fin 3} (hm : m ≠ x) : u m ≤ u (bestOther u x) := by
  unfold bestOther
  split_ifs with h
  · rcases eq_otherLo_or_eq_otherHi hm with rfl | rfl
    · exact le_rfl
    · exact h
  · rcases eq_otherLo_or_eq_otherHi hm with rfl | rfl
    · exact (lt_of_not_ge h).le
    · exact le_rfl

/-- The element of `Fin 3` other than `x` and `y`, for `x ≠ y`. -/
def third (x y : Fin 3) : Fin 3 :=
  -(x + y)

theorem injective_third_left {x y : Fin 3} (h : x ≠ y) : Injective ![third x y, x, y] := by
  revert x y
  decide

theorem injective_third_middle {x y : Fin 3} (h : x ≠ y) : Injective ![x, third x y, y] := by
  revert x y
  decide

theorem injective_third_right {x y : Fin 3} (h : x ≠ y) : Injective ![x, y, third x y] := by
  revert x y
  decide

variable (V)

/-- The canonical trimmer's named piece: the first piece it values most. -/
noncomputable def canonicalTop : Fin 3 :=
  argmax3 (trimmerValues V)

/-- The canonical chooser's pick: the first stage-1 piece it values most. -/
noncomputable def canonicalChooserPick : Fin 3 :=
  argmax3 fun m => (V 2).measure.real (stagePiece V (canonicalTop V) m)

open Classical in
/-- The canonical trimmer's pick: the trimmed piece if it trimmed and the piece is still there,
and otherwise the first remaining piece it values most. -/
noncomputable def canonicalTrimmerPick : Fin 3 :=
  if Trims V (canonicalTop V) ∧ canonicalChooserPick V ≠ canonicalTop V then canonicalTop V
  else bestOther (fun m => (V 1).measure.real (stagePiece V (canonicalTop V) m))
    (canonicalChooserPick V)

/-- The canonical scrap pieces. -/
noncomputable def canonicalScrapPiece : Fin 3 → Set ℝ :=
  (scrapPieces V (canonicalTop V) (canonicalChooserPick V)).piece

/-- The canonical recipient's scrap pick: the first scrap piece it values most. -/
noncomputable def canonicalRecipientScrapPick : Fin 3 :=
  argmax3 fun n =>
    (V (recipient (canonicalTop V) (canonicalChooserPick V))).measure.real (canonicalScrapPiece V n)

/-- The canonical cutter's scrap pick: the first remaining scrap piece it values most. -/
noncomputable def canonicalCutterScrapPick : Fin 3 :=
  bestOther (fun n => (V 0).measure.real (canonicalScrapPiece V n)) (canonicalRecipientScrapPick V)

/-- The **canonical run**, which breaks every tie towards the smallest index. -/
noncomputable def canonicalRun : Run where
  top := canonicalTop V
  pick := ![third (canonicalTrimmerPick V) (canonicalChooserPick V), canonicalTrimmerPick V,
    canonicalChooserPick V]
  scrapPick :=
    if canonicalChooserPick V = canonicalTop V then
      ![canonicalCutterScrapPick V,
        third (canonicalCutterScrapPick V) (canonicalRecipientScrapPick V),
        canonicalRecipientScrapPick V]
    else
      ![canonicalCutterScrapPick V, canonicalRecipientScrapPick V,
        third (canonicalCutterScrapPick V) (canonicalRecipientScrapPick V)]

theorem canonicalTrimmerPick_ne : canonicalTrimmerPick V ≠ canonicalChooserPick V := by
  unfold canonicalTrimmerPick
  split_ifs with hc
  · exact hc.2.symm
  · exact bestOther_ne _ _

theorem canonicalRun_scrapPick_recipient :
    (canonicalRun V).scrapPick (canonicalRun V).recipient = canonicalRecipientScrapPick V := by
  change (canonicalRun V).scrapPick (recipient (canonicalTop V) (canonicalChooserPick V)) = _
  unfold canonicalRun recipient
  split_ifs <;> rfl

theorem canonicalRun_scrapPick_zero :
    (canonicalRun V).scrapPick 0 = canonicalCutterScrapPick V := by
  unfold canonicalRun
  split_ifs <;> rfl

/-- **The canonical run is legal.** -/
theorem canonicalRun_isLegal : (canonicalRun V).IsLegal V where
  top_isLargest := isLargest_argmax3 _
  pick_injective := injective_third_left (canonicalTrimmerPick_ne V)
  chooser_best := isLargest_argmax3 _
  trimmer_best := by
    intro m hm
    change (V 1).measure.real (stagePiece V (canonicalTop V) m) ≤
      (V 1).measure.real (stagePiece V (canonicalTop V) (canonicalTrimmerPick V))
    change m ≠ canonicalChooserPick V at hm
    unfold canonicalTrimmerPick
    split_ifs with hc
    · have hk := isLargest_argmax3 (trimmerValues V)
      have hD := cutterPieces_isOrdered V
      have h1 := measureReal_trimmedPiece_le_runnerUp (V 1) hD le_rfl le_rfl hk m
      have h2 := measureReal_trimmedPiece_self (V 1) hD le_rfl le_rfl hk
      change (V 1).measure.real (stagePiece V (canonicalTop V) m) ≤ _ at h1
      change (V 1).measure.real (stagePiece V (canonicalTop V) (canonicalTop V)) = _ at h2
      linarith
    · exact le_bestOther (fun m => (V 1).measure.real (stagePiece V (canonicalTop V) m)) hm
  trimmer_takes_trimmed := by
    intro hT hc
    change canonicalTrimmerPick V = canonicalTop V
    unfold canonicalTrimmerPick
    exact ite_eq_left ⟨hT, hc⟩
  scrapPick_injective := by
    have hne : canonicalCutterScrapPick V ≠ canonicalRecipientScrapPick V := bestOther_ne _ _
    unfold canonicalRun
    split_ifs
    · exact injective_third_middle hne
    · exact injective_third_right hne
  recipient_best := by
    rw [canonicalRun_scrapPick_recipient]
    exact isLargest_argmax3 _
  cutter_best := by
    rw [canonicalRun_scrapPick_recipient, canonicalRun_scrapPick_zero]
    intro n hn
    exact le_bestOther (fun n => (V 0).measure.real (canonicalScrapPiece V n)) hn

/-- **Every profile has a legal run.** -/
theorem exists_isLegal : ∃ ρ : Run, ρ.IsLegal V :=
  ⟨canonicalRun V, canonicalRun_isLegal V⟩

/-- The **Selfridge–Conway allocation** of the canonical run. -/
noncomputable def selfridgeConway : Fin 3 → Set ℝ :=
  (canonicalRun V).allocation V

/-- The Selfridge–Conway allocation partitions the cake. -/
theorem isCakePartition_selfridgeConway : IsCakePartition (selfridgeConway V) :=
  (canonicalRun_isLegal V).isCakePartition_allocation

/-- **Selfridge–Conway is envy-free** for every profile of three Robertson–Webb valuations. -/
theorem isEnvyFree_selfridgeConway : IsEnvyFree V (selfridgeConway V) :=
  (canonicalRun_isLegal V).isEnvyFree_allocation

/-- **Selfridge–Conway is proportional** for every profile of three Robertson–Webb
valuations. -/
theorem isProportional_selfridgeConway : IsProportional V (selfridgeConway V) :=
  (canonicalRun_isLegal V).isProportional_allocation

end MathlibExt.GameTheory.FairDivision.SelfridgeConway
