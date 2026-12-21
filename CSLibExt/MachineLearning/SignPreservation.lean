/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

-- The finite-matrix saddle point, reindexed below to arbitrary finite strategy types.
import MathlibExt.GameTheory.ZeroSumMinimax
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Set.Finite.List
import Mathlib.Data.List.TakeDrop

@[expose] public section

set_option autoImplicit false

namespace SignPreservation

open scoped BigOperators

/-- A placement and the signs removed immediately before it; `true` denotes plus. -/
structure Round (n : ℕ) where
  /-- **The selected cell.** The pointer chooses this cell before the labeler responds.

Source: Dagan et al., [§2.2, step 2](https://arxiv.org/pdf/2406.13668#page=5). -/
  cell : Fin n
  /-- **The cells cleared this round.** In a legal round these are selected by the labeler
  from the eligible previously occupied cells.

Source: Dagan et al., [§2.2, step 3](https://arxiv.org/pdf/2406.13668#page=5). -/
  removed : Finset (Fin n)
  /-- **The new sign.** The labeler places a plus (`true`) or a minus (`false`).

Source: Dagan et al., [§2.2, step 4](https://arxiv.org/pdf/2406.13668#page=5). -/
  sign : Bool
  deriving DecidableEq, Fintype

/-- The board after removing the chosen subset and placing the new sign. -/
def step {n : ℕ} (b : Fin n → Option Bool) (r : Round n) : Fin n → Option Bool :=
  fun i => if i = r.cell then some r.sign else if i ∈ r.removed then none else b i

/-- The board after a history `h`: start from the board with every cell empty and apply the
rounds of `h` in order, each emptying its removed cells and then placing its sign. -/
def board {n : ℕ} (h : List (Round n)) : Fin n → Option Bool :=
  h.foldl step (fun _ => none)

/-- Minus signs strictly to the left and plus signs strictly to the right. -/
def eligible {n : ℕ} (h : List (Round n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    (i < j ∧ board h i = some false) ∨ (j < i ∧ board h i = some true)

/-- Full observed histories, bounded by the round limit. -/
abbrev History (n s : ℕ) := {h : List (Round n) // h.length ≤ s}

noncomputable instance (n s : ℕ) : Fintype (History n s) :=
  (List.finite_length_le (Round n) s).fintype

/-- `none` stops; otherwise select an empty cell. In the original game it must be unused. -/
def PointerStrategy (n s : ℕ) (original : Bool) :=
  {p : History n s → Option (Fin n) //
    ∀ (h : History n s) (j : Fin n), p h = some j →
      board h.val j = none ∧ (original = true → ∀ r ∈ h.val, j ≠ r.cell)}

/-- The labeler observes the history and the selected cell, then chooses which eligible signs
to remove (minus signs strictly to the left of the selected cell and plus signs strictly to
its right, on the board after the history) and the sign to place. In the original game it
removes every eligible sign. -/
def LabelerStrategy (n s : ℕ) (original : Bool) :=
  {l : History n s → Fin n → Finset (Fin n) × Bool //
    ∀ (h : History n s) (j : Fin n),
      (l h j).1 ⊆ eligible h.val j ∧
        (original = true → (l h j).1 = eligible h.val j)}

noncomputable instance (n s : ℕ) (original : Bool) :
    Fintype (PointerStrategy n s original) := by
  unfold PointerStrategy
  exact Fintype.ofFinite _

noncomputable instance (n s : ℕ) (original : Bool) :
    Fintype (LabelerStrategy n s original) := by
  unfold LabelerStrategy
  exact Fintype.ofFinite _

-- Appending a round to a history with budget left uses one round of the remaining budget.
theorem append_length_add_le {n s k : ℕ} (h : List (Round n)) (r : Round n)
    (hk : h.length + (k + 1) ≤ s) : (h ++ [r]).length + k ≤ s := by
  rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k]
  exact hk

-- Appending a round to a history with budget left keeps it within the round limit.
theorem append_length_le {n s k : ℕ} (h : List (Round n)) (r : Round n)
    (hk : h.length + (k + 1) ≤ s) : (h ++ [r]).length ≤ s :=
  Nat.le_trans (Nat.le_add_right _ k) (append_length_add_le h r hk)

/-- Play sequentially until the pointer stops or the remaining round budget is exhausted. -/
def play {n s : ℕ} {original : Bool}
    (p : PointerStrategy n s original) (l : LabelerStrategy n s original) :
    (k : ℕ) → (h : History n s) → h.val.length + k ≤ s → History n s
  | 0, h, _ => h
  | k + 1, h, hk =>
    match p.val h with
    | none => h
    | some j =>
      let r : Round n := ⟨j, (l.val h j).1, (l.val h j).2⟩
      let h' : History n s := ⟨h.val ++ [r], append_length_le h.val r hk⟩
      play p l k h' (append_length_add_le h.val r hk)

/-- The terminal history from the empty board with budget `s`, including zero budgets. -/
def outcome {n s : ℕ} {original : Bool}
    (p : PointerStrategy n s original) (l : LabelerStrategy n s original) : History n s :=
  play p l s ⟨[], Nat.zero_le s⟩ (Nat.le_of_eq (Nat.zero_add s))

/-- Terminal payoff is the number of occupied cells. -/
def payoff {n s : ℕ} {original : Bool}
    (p : PointerStrategy n s original) (l : LabelerStrategy n s original) : ℕ :=
  (Finset.univ.filter fun i => (board (outcome p l).val i).isSome).card

/-- Expected terminal payoff for independent random choices of complete legal strategies. -/
noncomputable def expected {n s : ℕ} {original : Bool}
    (p : Convexity.StdSimplex ℝ (PointerStrategy n s original))
    (l : Convexity.StdSimplex ℝ (LabelerStrategy n s original)) : ℝ :=
  ∑ a, ∑ b, p.weights a * l.weights b * (payoff a b : ℝ)

/-- The pointer's maximin expected payoff in SPR, with reuse and optional removal. -/
noncomputable def opt (n s : ℕ) : ℝ :=
  ⨆ p : Convexity.StdSimplex ℝ (PointerStrategy n s false),
    ⨅ l : Convexity.StdSimplex ℝ (LabelerStrategy n s false), expected p l

/-- Preservation of an individual placement means that no later move removes it. -/
def Preserved {n : ℕ} (h : List (Round n)) (i : Fin h.length) : Prop :=
  ∀ r ∈ h.drop (i.val + 1), (h.get i).cell ∉ r.removed


private def onSide {n : ℕ} (r a : Round n) : Prop :=
  if r.sign then r.cell < a.cell else a.cell < r.cell

-- Track an individual placement, not just the final contents of a cell. They coincide here
-- because an original-game pointer cannot point to the same cell twice.
private def Tracks {n : ℕ} (h : List (Round n)) : Prop :=
  ∀ pre r post, h = pre ++ r :: post →
    (board h r.cell = some r.sign ↔ ∀ a ∈ post, r.cell ∉ a.removed) ∧
    ((∀ a ∈ post, r.cell ∉ a.removed) ↔ ∀ a ∈ post, onSide r a)

private theorem board_snoc {n : ℕ} (h : List (Round n)) (r : Round n) :
    board (h ++ [r]) = step (board h) r := by simp [board, List.foldl_append]

private theorem tracks_snoc {n : ℕ} {h : List (Round n)} (ih : Tracks h) (a : Round n)
    (fresh : ∀ r ∈ h, a.cell ≠ r.cell) (erase : a.removed = eligible h a.cell) :
    Tracks (h ++ [a]) := by
  intro pre r post hp
  induction post using List.reverseRecOn with
  | nil =>
    have ha : a = r := by simpa using congrArg List.getLast? hp
    subst r
    simp [board_snoc, step]
  | append_singleton post last _ =>
    have eq : h ++ [a] = (pre ++ r :: post) ++ [last] := by simpa using hp
    have h' : h = pre ++ r :: post := List.append_inj_left' eq rfl
    have hl : a = last := by
      simpa only [List.cons.injEq, and_true] using List.append_inj_right' eq rfl
    subst last
    have hr : r ∈ h := by simp [h']
    have hne := fresh r hr
    obtain ⟨alive, side⟩ := ih pre r post h'
    have next : board (h ++ [a]) r.cell = some r.sign ↔
        (board h r.cell = some r.sign ∧ r.cell ∉ a.removed) := by
      by_cases hm : r.cell ∈ a.removed <;> simp [board_snoc, step, hne.symm, hm]
    have eligible_iff (hs : board h r.cell = some r.sign) : r.cell ∉ a.removed ↔ onSide r a := by
      rw [erase]; cases hv : r.sign <;> simp [eligible, hs, hv, onSide] <;> omega
    simp only [List.forall_mem_append, List.forall_mem_singleton]
    refine ⟨next.trans (and_congr_left fun _ => alive), ?_⟩
    constructor
    · rintro ⟨old, no⟩
      exact ⟨side.mp old, (eligible_iff (alive.mpr old)).mp no⟩
    · rintro ⟨old, good⟩
      exact ⟨side.mpr old, (eligible_iff (alive.mpr (side.mpr old))).mpr good⟩

private theorem original_invariant {n s : ℕ} (p : PointerStrategy n s true)
    (l : LabelerStrategy n s true) (k : ℕ) (h : History n s) (hk : h.val.length + k ≤ s)
    (hist : Tracks h.val ∧ (h.val.map Round.cell).Nodup) :
    Tracks (play p l k h hk).val ∧ ((play p l k h hk).val.map Round.cell).Nodup := by
  induction k generalizing h with
  | zero => exact hist
  | succ k ih =>
    unfold play
    split
    · exact hist
    · rename_i j hj
      have fresh := (p.property h j hj).2 rfl
      apply ih
      constructor
      · exact tracks_snoc hist.1 _ fresh ((l.property h j).2 rfl)
      · simpa [List.nodup_append, hist.2, List.disjoint_singleton, List.mem_map] using
          (show ∀ a ∈ h.val, a.cell ≠ j from fun a ha => (fresh a ha).symm)

private theorem outcome_facts {n s : ℕ} (p : PointerStrategy n s true)
    (l : LabelerStrategy n s true) : Tracks (outcome p l).val ∧
      ((outcome p l).val.map Round.cell).Nodup :=
  original_invariant p l s _ _ (by simp [Tracks])

/-- **The final board records which original-game placements survive.** For any original-game
outcome, the sign at a placement's cell is still there at the end exactly when no later move
removed that placement. No such conclusion is asserted for a cell reused by a later move.

Source: Qiao and Valiant, [*Stronger Calibration Lower Bounds via Sidestepping*, §2, p. 8](https://arxiv.org/pdf/2012.03454#page=8),
for the original game's preservation rule. Its equivalence with the final board in this
sequential-removal encoding is proved here. -/
theorem original_board_preserved {n s : ℕ} (p : PointerStrategy n s true)
    (l : LabelerStrategy n s true) (i : Fin (outcome p l).val.length) :
    let h := (outcome p l).val
    board h (h.get i).cell = some (h.get i).sign ↔ Preserved h i := by
  let h := (outcome p l).val
  have good : Tracks h := (outcome_facts p l).1
  exact (good (h.take i) (h.get i) (h.drop (i + 1))
    (by rw [List.cons_get_drop_succ, List.take_append_drop])).1

private theorem original_rule {n s : ℕ} (p : PointerStrategy n s true)
    (l : LabelerStrategy n s true) (i : Fin (outcome p l).val.length) :
    let h := (outcome p l).val
    Preserved h i ↔ ∀ k : Fin h.length, i < k → onSide (h.get i) (h.get k) := by
  let h := (outcome p l).val
  have good : Tracks h := (outcome_facts p l).1
  have hh := (good (h.take i) (h.get i) (h.drop (i + 1))
    (by rw [List.cons_get_drop_succ, List.take_append_drop])).2
  refine hh.trans ⟨?_, ?_⟩
  · intro hs k hi
    apply hs
    refine List.mem_drop_iff_getElem.mpr ⟨k.val - (i.val + 1), by dsimp [h]; omega, ?_⟩
    simp only [List.get_eq_getElem]; congr 1; omega
  · intro hs a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp ha
    dsimp [h] at hj
    exact hs ⟨i.val + 1 + j, by omega⟩ (by change i.val < i.val + 1 + j; omega)

-- The occupied sign is always the sign of some placement, even when reuse is allowed.
private theorem occupied_from_history {n : ℕ} (h : List (Round n)) (j : Fin n) (v : Bool)
    (hv : board h j = some v) : ∃ r ∈ h, r.cell = j ∧ r.sign = v := by
  induction h using List.reverseRecOn with
  | nil => simp [board] at hv
  | append_singleton h r ih =>
    rw [board_snoc, step] at hv
    by_cases he : j = r.cell
    · exact ⟨r, by simp, he.symm, by simpa [he] using hv⟩
    · by_cases removed : j ∈ r.removed
      · simp [he, removed] at hv
      obtain ⟨a, ha, eq, sign⟩ := ih (by simpa [he, removed] using hv)
      exact ⟨a, List.mem_append_left _ ha, eq, sign⟩

/-- **The original game's payoff counts signed suffix records.** Count each placement whose
later cells are all strictly larger for a plus, or all strictly smaller for a minus. This
count is exactly the number of occupied cells when the game ends, including early stopping.

Source: Qiao and Valiant, [*Stronger Calibration Lower Bounds via Sidestepping*, §2, p. 8](https://arxiv.org/pdf/2012.03454#page=8),
for the individual preservation criterion and the objective of counting preserved signs. -/
theorem original_payoff_eq_record_count {n s : ℕ} (p : PointerStrategy n s true)
    (l : LabelerStrategy n s true) :
    let h := (outcome p l).val
    payoff p l = (Finset.univ.filter fun i : Fin h.length => ∀ k : Fin h.length, i < k →
      if (h.get i).sign = true then (h.get i).cell < (h.get k).cell
      else (h.get k).cell < (h.get i).cell).card := by
  classical
  let h := (outcome p l).val
  let keep := Finset.univ.filter fun i : Fin h.length => Preserved h i
  have inj : Function.Injective (fun i : Fin h.length => (h.get i).cell) := by
    intro i j eq
    have hn := (outcome_facts p l).2
    have e := hn.get_inj_iff (i := i.cast (List.length_map ..).symm)
      (j := j.cast (List.length_map ..).symm)
    have := e.mp (by simpa [h] using eq)
    exact Fin.ext (congrArg (fun k : Fin (h.map Round.cell).length => k.val) this)
  have image : (Finset.univ.filter fun j => (board h j).isSome) =
      keep.image (fun i => (h.get i).cell) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, keep]
    constructor
    · intro occupied
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp occupied
      obtain ⟨r, hr, e, rv⟩ := occupied_from_history h j v hv
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
      refine ⟨i, (original_board_preserved p l i).mp ?_, hi ▸ e⟩
      change board h (h.get i).cell = some (h.get i).sign
      rwa [hi, e, rv]
    · rintro ⟨i, good, rfl⟩
      rw [(original_board_preserved p l i).mpr good]; rfl
  change (Finset.univ.filter fun j => (board h j).isSome).card = _
  rw [image, Finset.card_image_of_injective _ inj]
  apply congrArg Finset.card
  ext i
  simpa only [keep, h, Finset.mem_filter, Finset.mem_univ, true_and, onSide] using
    original_rule p l i

open Matrix Convexity

private theorem loss_map_equiv {I J I' J' : Type*} [Fintype I] [Fintype J]
    [Fintype I'] [Fintype J'] (e : I ≃ I') (f : J ≃ J') (M : Matrix I' J' ℝ)
    (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) :
    (p.map e).weights ⬝ᵥ (M *ᵥ (q.map f).weights) =
      p.weights ⬝ᵥ ((fun i j => M (e i) (f j) : Matrix I J ℝ) *ᵥ q.weights) := by
  let A : Matrix I J ℝ := fun i j => M (e i) (f j)
  change (p.map e).weights ⬝ᵥ (M *ᵥ (q.map f).weights) = p.weights ⬝ᵥ (A *ᵥ q.weights)
  rw [dot_mulVec_eq_sum_sum _ M, dot_mulVec_eq_sum_sum _ A]
  symm
  refine Fintype.sum_equiv f _ _ fun j => Fintype.sum_equiv e _ _ fun i => ?_
  simp only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective e.injective,
    Finsupp.mapDomain_apply_of_injective f.injective, A]

-- The public `Fin`-indexed saddle point, reindexed, with signs reversed for losses.
private theorem exists_loss_saddle {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (M : Matrix I J ℝ) :
    ∃ (p : StdSimplex ℝ I) (q : StdSimplex ℝ J),
      (∀ y : StdSimplex ℝ J, p.weights ⬝ᵥ (M *ᵥ y.weights) ≤ p.weights ⬝ᵥ (M *ᵥ q.weights)) ∧
      ∀ x : StdSimplex ℝ I, p.weights ⬝ᵥ (M *ᵥ q.weights) ≤ x.weights ⬝ᵥ (M *ᵥ q.weights) := by
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let A : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card J)) ℝ :=
    fun i j => M (e.symm i) (f.symm j)
  obtain ⟨p, q, hp, hq⟩ := matrixGame_exists_isSaddlePointOn
    Fintype.card_pos Fintype.card_pos (-A)
  have heval (x : StdSimplex ℝ (Fin (Fintype.card I)))
      (y : StdSimplex ℝ (Fin (Fintype.card J))) :
      (x.map e.symm).weights ⬝ᵥ (M *ᵥ (y.map f.symm).weights) =
        x.weights ⬝ᵥ (A *ᵥ y.weights) :=
    loss_map_equiv e.symm f.symm M x y
  refine ⟨p.map e.symm, q.map f.symm, fun y => ?_, fun x => ?_⟩
  · have hy : (y.map f).map f.symm = y := by
      rw [StdSimplex.map_map, show (fun j => f.symm (f j)) = id from funext f.symm_apply_apply,
        StdSimplex.map_id]
    have h := hq (y.map f)
    simpa only [neg_mulVec, dotProduct_neg, neg_le_neg_iff, ← heval, hy] using h
  · have hx : (x.map e).map e.symm = x := by
      rw [StdSimplex.map_map, show (fun i => e.symm (e i)) = id from funext e.symm_apply_apply,
        StdSimplex.map_id]
    have h := hp (x.map e)
    simpa only [neg_mulVec, dotProduct_neg, neg_le_neg_iff, ← heval, hx] using h

private theorem mixed_saddle (n s : ℕ) :
    ∃ (p : StdSimplex ℝ (PointerStrategy n s false))
      (l : StdSimplex ℝ (LabelerStrategy n s false)), expected p l = opt n s ∧
      (∀ p', expected p' l ≤ opt n s) ∧ ∀ l', opt n s ≤ expected p l' := by
  classical
  let : Nonempty (PointerStrategy n s false) := ⟨⟨fun _ => none, by simp⟩⟩
  let : Nonempty (LabelerStrategy n s false) := ⟨⟨fun _ _ => (∅, false), by simp⟩⟩
  -- Rows minimize losses in the existing saddle-point API; here rows are labelers.
  let M : Matrix (LabelerStrategy n s false) (PointerStrategy n s false) ℝ :=
    fun b a => payoff a b
  have eval (p : StdSimplex ℝ (PointerStrategy n s false))
      (l : StdSimplex ℝ (LabelerStrategy n s false)) :
      l.weights ⬝ᵥ (M *ᵥ p.weights) = expected p l := by
    rw [dot_mulVec_eq_sum_sum]; unfold expected
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    dsimp [M]; ring
  obtain ⟨l, p, hmax, hmin⟩ := exists_loss_saddle M
  simp_rw [eval] at hmax hmin
  let : Nonempty (StdSimplex ℝ (PointerStrategy n s false)) := ⟨p⟩
  let : Nonempty (StdSimplex ℝ (LabelerStrategy n s false)) := ⟨l⟩
  have below (p' : StdSimplex ℝ (PointerStrategy n s false)) :
      BddBelow (Set.range (expected p' : StdSimplex ℝ (LabelerStrategy n s false) → ℝ)) := by
    refine ⟨0, Set.forall_mem_range.mpr fun l' => ?_⟩
    apply Finset.sum_nonneg; intro a _; apply Finset.sum_nonneg; intro b _
    exact mul_nonneg (mul_nonneg (p'.weights_nonneg a) (l'.weights_nonneg b)) (Nat.cast_nonneg _)
  have upper (p') : (⨅ l' : StdSimplex ℝ (LabelerStrategy n s false), expected p' l') ≤
      expected p l :=
    (ciInf_le (below p') l).trans (hmax p')
  have val : opt n s = expected p l := le_antisymm (ciSup_le upper)
    ((le_ciInf hmin).trans (le_ciSup ⟨_, Set.forall_mem_range.mpr upper⟩ p))
  rw [val]; exact ⟨p, l, rfl, hmax, hmin⟩

/-- **The sign-preservation game with reuse.** On `n` ordered cells, the pointer may stop or
select an empty cell for at most `s` rounds. Knowing that cell, the labeler may remove any subset
of the eligible signs and then places either sign. Both players may randomize: `opt n s` is
attained by strategies maximizing and minimizing the expected number of terminal signs.
Mixed strategies are distributions over full contingent plans, including the observed removals.
Cells `0, …, n - 1` represent the ordered cells `1, …, n`.

With both original-game restrictions (no cell selected twice, and every eligible sign removed),
a plus placement survives exactly when every later placement is strictly to its right; a minus
placement survives exactly when every later placement is strictly to its left.

Upper bounds on `opt n n` give forecasters with small ℓ₁ calibration error, and lower bounds
on `opt n (n^α)` give minimax calibration lower bounds. These qualitative applications motivate
the definition; no quantitative calibration theorem is asserted here.

Sources: M. Qiao and G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping*,
STOC 2021, arXiv:2012.03454; Y. Dagan, C. Daskalakis, M. Fishelson, N. Golowich,
R. Kleinberg and P. Okoroafor, *Breaking the T^{2/3} Barrier for Sequential Calibration*,
STOC 2025, arXiv:2406.13668. -/
theorem signPreservation (n s : ℕ) :
    (∃ (p : Convexity.StdSimplex ℝ (PointerStrategy n s false))
        (l : Convexity.StdSimplex ℝ (LabelerStrategy n s false)),
      expected p l = opt n s ∧
      (∀ p' : Convexity.StdSimplex ℝ (PointerStrategy n s false),
        expected p' l ≤ opt n s) ∧
      ∀ l' : Convexity.StdSimplex ℝ (LabelerStrategy n s false),
        opt n s ≤ expected p l') ∧
    (∀ (p : PointerStrategy n s true) (l : LabelerStrategy n s true),
      let h := (outcome p l).val
      ∀ i : Fin h.length, Preserved h i ↔
        ∀ k : Fin h.length, i < k →
          if (h.get i).sign = true then (h.get i).cell < (h.get k).cell
          else (h.get k).cell < (h.get i).cell) := by
  exact ⟨mixed_saddle n s, fun p l i => original_rule p l i⟩

end SignPreservation
