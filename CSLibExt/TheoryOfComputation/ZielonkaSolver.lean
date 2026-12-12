/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.Encoded
public import CSLibExt.Computability.Games.Parity
public import CSLibExt.Computability.Games.ZielonkaSolver
import CSLibExt.Computability.Games.ParityDeterminacy

/-!
# Correctness of Zielonka's recursive solver

`Cslib.ZielonkaSolverWanted.zielonka_solver_wanted` proves containment, partition,
strict recursive decrease, both recurrence branches, and equality with positional
winning regions for serial encoded games on their full arena.

The proof uses a serial game on the same positions whose moves outside the live
arena are self-loops. The private helpers relate its attractor stages to the
encoded iteration, extend and restrict winning strategies, and prove correctness
by strong induction on the live arena.

## Main results

* `Cslib.ZielonkaSolverWanted.zielonka_solver_wanted`.

## References

* W. Zielonka, "Infinite games on finitely coloured graphs with applications to
  automata on infinite trees", *Theoretical Computer Science* 200 (1998), 135-183
  (the recursive solver and its correctness).
-/

@[expose] public section

namespace Cslib.ZielonkaSolverWanted

open Cslib.Games

private def player (p : Bool) : Player := if p then .odd else .even

private theorem cpreIn_mem {n : ℕ} (G : EncodedParityGame n) (p : Bool)
    (U X : Finset (Fin n)) (v : Fin n) :
    v ∈ G.cpreIn p U X ↔ v ∈ U ∧
      ((G.owner v = p ∧ ∃ w ∈ U, G.move v w = true ∧ w ∈ X) ∨
        (G.owner v ≠ p ∧ ∀ w ∈ U, G.move v w = true → w ∈ X)) := by
  simp only [EncodedParityGame.cpreIn, Finset.mem_filter]
  by_cases h : G.owner v = p
  · simp [h, List.any_eq_true, Bool.and_eq_true, and_assoc]
  · simp only [h, ne_eq, ite_false, false_and, false_or, not_false_eq_true, true_and,
      List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq,
      and_congr_right_iff]
    intro _
    constructor
    · intro hall w hw hm
      rcases hall w with (hnU | hnmove) | hX
      · exact False.elim (hnU hw)
      · simp [hm] at hnmove
      · exact hX
    · intro hall w
      by_cases hw : w ∈ U
      · by_cases hm : G.move v w = true
        · exact Or.inr (hall w hw hm)
        · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hm))
      · exact Or.inl (Or.inl hw)

private def liveGame {n : ℕ} (G : EncodedParityGame n) (U : Finset (Fin n))
    (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true) : ParityGame (Fin n) where
  owner v := player (G.owner v)
  Move v w := if v ∈ U then G.move v w = true ∧ w ∈ U else w = v
  priority := G.priority
  serial v := by
    by_cases hv : v ∈ U
    · obtain ⟨w, hw, hmove⟩ := hU v hv
      exact ⟨w, by simp [hv, hmove, hw]⟩
    · exact ⟨v, by simp [hv]⟩

private theorem stage_eq {n : ℕ} (G : EncodedParityGame n) (p : Bool)
    (T U : Finset (Fin n)) (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true) (k : ℕ) :
    (liveGame G U hU).attractorStage (player p) (↑(T ∩ U)) k =
      ↑((fun X => (T ∩ U) ∪ G.cpreIn p U X)^[k] ∅) := by
  induction k with
  | zero => simp [ParityGame.attractorStage]
  | succ k ih =>
    rw [ParityGame.attractorStage_succ, Function.iterate_succ_apply', ih]
    ext v
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    apply or_congr Iff.rfl
    rw [cpreIn_mem]
    simp only [ParityGame.cpre, liveGame, Set.mem_ofPred_eq]
    by_cases hv : v ∈ U
    · simp only [hv, ite_true, true_and]
      have hp : player (G.owner v) = player p ↔ G.owner v = p := by
        cases p <;> cases G.owner v <;> simp [player]
      simp only [hp, not_congr hp]
      constructor
      · rintro (⟨ho, w, ⟨hm, hw⟩, hX⟩ | ⟨ho, hall⟩)
        · exact Or.inl ⟨ho, w, hw, hm, hX⟩
        · exact Or.inr ⟨ho, fun w hw hm => hall w ⟨hm, hw⟩⟩
      · rintro (⟨ho, w, hw, hm, hX⟩ | ⟨ho, hall⟩)
        · exact Or.inl ⟨ho, w, ⟨hm, hw⟩, hX⟩
        · exact Or.inr ⟨ho, fun w ⟨hm, hw⟩ => hall w hw hm⟩
    · simp only [hv, ite_false, false_and, iff_false]
      have hstage : ∀ j, (fun X => (T ∩ U) ∪ G.cpreIn p U X)^[j] ∅ ⊆ U := by
        intro j
        cases j with
        | zero => exact Finset.empty_subset _
        | succ j =>
          rw [Function.iterate_succ_apply']
          exact Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _)
      rintro (⟨_, w, rfl, hw⟩ | ⟨_, hall⟩)
      · exact hv (hstage k hw)
      · exact hv (hstage k (hall v rfl))

private theorem attractor_eq {n : ℕ} (G : EncodedParityGame n) (p : Bool)
    (T U : Finset (Fin n)) (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true) :
    (liveGame G U hU).attractor (player p) (↑(T ∩ U)) = ↑(G.attractorIn p T U) := by
  rw [ParityGame.attractor_eq_attractorStage_card, Nat.card_fin, stage_eq]
  rfl

private theorem liveMove {n : ℕ} (G : EncodedParityGame n) (U : Finset (Fin n))
    (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true) {v w : Fin n} (hv : v ∈ U) :
    (liveGame G U hU).Move v w ↔ G.move v w = true ∧ w ∈ U := by
  simp [liveGame, hv]

private theorem complement_serial {n : ℕ} (G : EncodedParityGame n) (p : Bool)
    (T U : Finset (Fin n)) (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true) :
    ∀ v ∈ U \ G.attractorIn p T U, ∃ w ∈ U \ G.attractorIn p T U, G.move v w = true := by
  intro v hv
  obtain ⟨hvU, hvA⟩ := Finset.mem_sdiff.mp hv
  have htrap := ParityGame.isTrap_compl_attractor (liveGame G U hU) (player p) (↑(T ∩ U))
  rw [attractor_eq] at htrap
  have ht := htrap v hvA
  by_cases hown : (liveGame G U hU).owner v = player p
  · obtain ⟨w, hwU, hmove⟩ := hU v hvU
    exact ⟨w, Finset.mem_sdiff.mpr
      ⟨hwU, ht.1 hown w ((liveMove G U hU hvU).mpr ⟨hmove, hwU⟩)⟩, hmove⟩
  · obtain ⟨w, hw, hwA⟩ := ht.2 hown
    obtain ⟨hmove, hwU⟩ := (liveMove G U hU hvU).mp hw
    exact ⟨w, Finset.mem_sdiff.mpr ⟨hwU, hwA⟩, hmove⟩

private theorem attractor_winning {Pos : Type*} [Finite Pos] (G : ParityGame Pos)
    (p : Player) (T : Set Pos) (hT : T ⊆ G.WinningRegion p) :
    G.attractor p T ⊆ G.WinningRegion p := by
  have hdisj := Set.disjoint_left.mp (G.disjoint_winningRegion p)
  have havoid := (G.isTrap_winningRegion p.opponent).disjoint_attractor
    (T := T) (Set.disjoint_left.mpr (fun _ hv ht => hdisj (hT ht) hv))
  simp only [Player.opponent_opponent] at havoid
  intro v hv
  obtain ⟨σ, τ, h⟩ := G.exists_forall_winsFrom_or_winsFrom p
  rcases h v with hs | ht
  · exact ⟨σ, hs⟩
  · exact False.elim (Set.disjoint_left.mp havoid ⟨τ, ht⟩ hv)

private noncomputable def extendStrategy {n : ℕ} (G : EncodedParityGame n)
    (p : Player) (U V : Finset (Fin n)) (hVU : V ⊆ U)
    (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true)
    (hV : ∀ v ∈ V, ∃ w ∈ V, G.move v w = true)
    (σ : (liveGame G V hV).PositionalStrategy p)
    (τ : (liveGame G U hU).PositionalStrategy p) :
    (liveGame G U hU).PositionalStrategy p where
  next v := if v ∈ V then σ.next v else τ.next v
  legal v ho := by
    by_cases hv : v ∈ V
    · simp only [hv, ite_true]
      have hs := (liveMove G V hV hv).mp (σ.legal v ho)
      exact (liveMove G U hU (hVU hv)).mpr ⟨hs.1, hVU hs.2⟩
    · simpa [hv] using τ.legal v ho

private theorem extendStrategy_win {n : ℕ} (G : EncodedParityGame n)
    (p : Player) (U V : Finset (Fin n)) (hVU : V ⊆ U)
    (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true)
    (hV : ∀ v ∈ V, ∃ w ∈ V, G.move v w = true)
    (hclosed : ∀ v ∈ V, (liveGame G U hU).owner v ≠ p →
      ∀ w, (liveGame G U hU).Move v w → w ∈ V)
    (σ : (liveGame G V hV).PositionalStrategy p)
    (τ : (liveGame G U hU).PositionalStrategy p) {v : Fin n} (hv : v ∈ V)
    (hσ : ParityGame.WinsFrom σ v) :
    ParityGame.WinsFrom (extendStrategy G p U V hVU hU hV σ τ) v := by
  intro π hπ h0 hconf
  have hstay : ∀ i, π i ∈ V := by
    intro i
    induction i with
    | zero => exact h0 ▸ hv
    | succ i ih =>
      by_cases ho : (liveGame G U hU).owner (π i) = p
      · have heq : π (i + 1) = σ.next (π i) := by
          simpa [extendStrategy, ih] using hconf i ho
        rw [heq]
        exact ((liveMove G V hV ih).mp (σ.legal _ ho)).2
      · exact hclosed _ ih ho _ (hπ i)
  exact hσ π (fun i => (liveMove G V hV (hstay i)).mpr
    ⟨((liveMove G U hU (hVU (hstay i))).mp (hπ i)).1, hstay (i + 1)⟩)
    h0 (fun i ho => by simpa [extendStrategy, hstay i] using hconf i ho)

private theorem restrict_winning {n : ℕ} (G : EncodedParityGame n)
    (p : Player) (U B : Finset (Fin n))
    (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true)
    (hC : ∀ v ∈ U \ B, ∃ w ∈ U \ B, G.move v w = true)
    (hB : ∀ v ∈ B, v ∈ (liveGame G U hU).WinningRegion p.opponent)
    {v : Fin n} (hv : v ∈ U \ B)
    (hwin : v ∈ (liveGame G U hU).WinningRegion p) :
    v ∈ (liveGame G (U \ B) hC).WinningRegion p := by
  classical
  let K := liveGame G U hU
  let L := liveGame G (U \ B) hC
  obtain ⟨σ, hσ⟩ := K.uniform_positional_determinacy.2.1 p
  have hdisj := Set.disjoint_left.mp (K.disjoint_winningRegion p)
  let τ : L.PositionalStrategy p :=
    { next := fun t => if t ∈ U \ B ∧ t ∈ K.WinningRegion p then σ.next t
        else (L.serial t).choose
      legal := by
        intro t ho
        split_ifs with ht
        · have htU := (Finset.mem_sdiff.mp ht.1).1
          have hs := hσ t ht.2
          have hnwin := ParityGame.next_mem_winningRegion hs ho
          have hnB : σ.next t ∉ B := fun hn => hdisj hnwin (hB _ hn)
          have hmove := (liveMove G U hU htU).mp (σ.legal t ho)
          exact (liveMove G (U \ B) hC ht.1).mpr
            ⟨hmove.1, Finset.mem_sdiff.mpr ⟨hmove.2, hnB⟩⟩
        · exact (L.serial t).choose_spec }
  refine ⟨τ, ?_⟩
  intro π hπ h0 hconf
  have hstay : ∀ i, π i ∈ U \ B := by
    intro i
    induction i with
    | zero => exact h0 ▸ hv
    | succ i ih => exact ((liveMove G (U \ B) hC ih).mp (hπ i)).2
  have hplay : K.IsPlay π := fun i =>
    (liveMove G U hU (Finset.mem_sdiff.mp (hstay i)).1).mpr
      ⟨((liveMove G (U \ B) hC (hstay i)).mp (hπ i)).1,
        (Finset.mem_sdiff.mp (hstay (i + 1))).1⟩
  have hwinσ : ∀ i, ParityGame.WinsFrom σ (π i) := by
    intro i
    induction i with
    | zero => exact h0 ▸ hσ v hwin
    | succ i ih =>
      exact ih.of_move σ (hplay i) (fun ho => by
        simpa [τ, hstay i, show π i ∈ K.WinningRegion p from ⟨σ, ih⟩] using hconf i ho)
  exact hσ v hwin π hplay h0 (fun i ho => by
    simpa [τ, hstay i, show π i ∈ K.WinningRegion p from ⟨σ, hwinσ i⟩] using hconf i ho)

private theorem empty_opponent_win {n : ℕ} (G : EncodedParityGame n)
    (U : Finset (Fin n)) (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true)
    (p : Bool)
    (hp : p = decide (G.maxPriorityIn U % 2 = 1))
    (hC : ∀ v ∈ U \ G.attractorIn p (G.maxPositionsIn U) U,
      ∃ w ∈ U \ G.attractorIn p (G.maxPositionsIn U) U, G.move v w = true)
    (hwin : ∀ v ∈ U \ G.attractorIn p (G.maxPositionsIn U) U,
      v ∈ (liveGame G (U \ G.attractorIn p (G.maxPositionsIn U) U) hC).WinningRegion (player p)) :
    ∀ v ∈ U, v ∈ (liveGame G U hU).WinningRegion (player p) := by
  classical
  let K := liveGame G U hU
  let A := G.attractorIn p (G.maxPositionsIn U) U
  let C := U \ A
  let L := liveGame G C hC
  let T : Set (Fin n) := ↑(G.maxPositionsIn U ∩ U)
  have hA : K.attractor (player p) T = ↑A := attractor_eq G p _ U hU
  obtain ⟨σ, hσ⟩ := L.uniform_positional_determinacy.2.1 (player p)
  let τ := extendStrategy G (player p) U C Finset.sdiff_subset hU hC σ
    (K.attractorStrategy (player p) T)
  intro v hv
  refine ⟨τ, ?_⟩
  intro π hπ h0 hconf
  have hstay : ∀ i, π i ∈ U := by
    intro i
    induction i with
    | zero => exact h0 ▸ hv
    | succ i ih => exact ((liveMove G U hU ih).mp (hπ i)).2
  have hconfA : ∀ i, π i ∈ K.attractor (player p) T → π i ∉ T →
      K.owner (π i) = player p → π (i + 1) = (K.attractorStrategy (player p) T).next (π i) := by
    intro i hi _ ho
    have hnotC : π i ∉ C := fun hc =>
      (Finset.mem_sdiff.mp hc).2 (by simpa only [hA, Finset.mem_coe] using hi)
    simpa [τ, extendStrategy, hnotC] using hconf i ho
  by_cases hfreq : ∃ᶠ i in Filter.atTop, π i ∈ K.attractor (player p) T
  · have hfreqd : ∃ᶠ i in Filter.atTop, G.priority (π i) = G.maxPriorityIn U := by
      apply Filter.frequently_atTop.mpr
      intro a
      obtain ⟨b, hb, hbA⟩ := Filter.frequently_atTop.mp hfreq a
      obtain ⟨k, _, hk⟩ := ParityGame.attractorStrategy_reaches_of_mem_attractor_of_conformsOn
        (hπ.drop b) (fun i => by
          simpa [ωSequence.get_drop, Nat.add_assoc] using hconfA (b + i)) (by simpa using hbA)
      refine ⟨b + k, by omega, ?_⟩
      simpa only [ωSequence.get_drop] using (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2
    have hmax : ωSequence.IsMaxInfOcc (π.map G.priority) (G.maxPriorityIn U) :=
      ⟨hfreqd, fun m hm => by
        obtain ⟨i, hi⟩ := hm.exists
        have hle := Finset.le_sup (f := G.priority) (hstay i)
        exact hi ▸ hle⟩
    subst p
    change (player (decide (G.maxPriorityIn U % 2 = 1))).Wins (π.map G.priority)
    by_cases hd : G.maxPriorityIn U % 2 = 1
    · simp only [hd, decide_true, player, ite_true, Player.Wins]
      exact ⟨_, Nat.odd_iff.mpr hd, hmax⟩
    · simp only [hd, decide_false, player, Bool.false_eq_true, ite_false, Player.Wins]
      exact ⟨_, Nat.even_iff.mpr (by omega), hmax⟩
  · obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp (Filter.not_frequently.mp hfreq)
    have hmem : ∀ i, π.drop j i ∈ C := by
      intro i
      rw [ωSequence.get_drop]
      refine Finset.mem_sdiff.mpr ⟨hstay (j + i), ?_⟩
      intro hi
      exact hj (j + i) (by omega) (by simpa only [hA, Finset.mem_coe] using hi)
    apply (K.wonBy_drop_iff (player p) π j).mp
    exact hσ _ (hwin _ (hmem 0)) (π.drop j)
      (fun i => (liveMove G C hC (hmem i)).mpr
        ⟨((liveMove G U hU (Finset.mem_sdiff.mp (hmem i)).1).mp (hπ.drop j i)).1, hmem (i + 1)⟩)
      rfl (fun i ho => by
        have hi : π (j + i) ∈ C := by simpa only [ωSequence.get_drop] using hmem i
        simpa [τ, extendStrategy, hi] using hconf.drop j i ho)

private def region {n : ℕ} (p : Bool) (W : Finset (Fin n) × Finset (Fin n)) :
    Finset (Fin n) := if p then W.2 else W.1

private theorem player_not (p : Bool) : player (!p) = (player p).opponent := by
  cases p <;> rfl

private theorem opposite_region {n : ℕ} (p : Bool) (W : Finset (Fin n) × Finset (Fin n)) :
    region (!p) W = if p then W.1 else W.2 := by
  cases p <;> rfl

private theorem correct_of_sound {n : ℕ} (G : EncodedParityGame n)
    (U : Finset (Fin n)) (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true)
    (hsound : ∀ b v, v ∈ region b (zielonkaSolve G U) →
      v ∈ (liveGame G U hU).WinningRegion (player b)) :
    ∀ b v, v ∈ U → (v ∈ region b (zielonkaSolve G U) ↔
      v ∈ (liveGame G U hU).WinningRegion (player b)) := by
  intro b v hv
  refine ⟨hsound b v, fun hw => ?_⟩
  have hparts := (zielonkaSolve_partition G U).1
  have hmem : v ∈ (zielonkaSolve G U).1 ∨ v ∈ (zielonkaSolve G U).2 :=
    Finset.mem_union.mp (hparts.symm ▸ hv)
  by_cases hb : v ∈ region b (zielonkaSolve G U)
  · exact hb
  have hother : v ∈ region (!b) (zielonkaSolve G U) := by
    cases b <;> simp only [region, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ite_false, ite_true] at hb ⊢
    · exact hmem.resolve_left hb
    · exact hmem.resolve_right hb
  have hdisj := Set.disjoint_left.mp ((liveGame G U hU).disjoint_winningRegion (player b))
  exact False.elim (hdisj hw (by simpa only [player_not] using hsound (!b) v hother))

private theorem relative_correct {n : ℕ} (G : EncodedParityGame n) :
    ∀ (U : Finset (Fin n)) (hU : ∀ v ∈ U, ∃ w ∈ U, G.move v w = true) (b : Bool)
      (v : Fin n), v ∈ U → (v ∈ region b (zielonkaSolve G U) ↔
        v ∈ (liveGame G U hU).WinningRegion (player b)) := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hU
    rcases U.eq_empty_or_nonempty with rfl | hNon
    · intro b v hv
      exact False.elim (Finset.notMem_empty v hv)
    let p := decide (G.maxPriorityIn U % 2 = 1)
    let A := G.attractorIn p (G.maxPositionsIn U) U
    let C := U \ A
    let hC := complement_serial G p (G.maxPositionsIn U) U hU
    let W₁ := zielonkaSolve G C
    let Opp := if p then W₁.1 else W₁.2
    let B := G.attractorIn (!p) Opp U
    let D := U \ B
    let hD := complement_serial G (!p) Opp U hU
    let W₂ := zielonkaSolve G D
    let K := liveGame G U hU
    have hrec := zielonkaSolve_recurrence G U hNon
    change C ⊂ U ∧ (Opp ≠ ∅ → D ⊂ U) ∧
      (Opp = ∅ → zielonkaSolve G U = if p then (∅, U) else (U, ∅)) ∧
      (Opp ≠ ∅ → zielonkaSolve G U =
        (W₂.1 ∪ (if p then B else ∅), W₂.2 ∪ (if p then ∅ else B))) at hrec
    have hIC := ih C hrec.1 hC
    have hOppC : Opp ⊆ C := by
      have hs := zielonkaSolve_subset G C
      cases hp : p
      · simpa [Opp, W₁, hp] using hs.2
      · simpa [Opp, W₁, hp] using hs.1
    have hOppwin : ∀ v ∈ Opp, v ∈ (liveGame G C hC).WinningRegion (player (!p)) := by
      intro v hv
      apply (hIC (!p) v (hOppC hv)).mp
      simpa only [opposite_region] using hv
    by_cases hOpp : Opp = ∅
    · have hwinC : ∀ v ∈ C, v ∈ (liveGame G C hC).WinningRegion (player p) := by
        intro v hv
        apply (hIC p v hv).mp
        have hmem := Finset.mem_union.mp ((zielonkaSolve_partition G C).1.symm ▸ hv)
        have ho : region (!p) W₁ = ∅ := by simpa only [opposite_region] using hOpp
        cases hp : p <;> simp only [region, hp, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ite_false, ite_true] at ho ⊢
        · exact hmem.resolve_right (by change v ∉ W₁.2; rw [ho]; exact Finset.notMem_empty v)
        · exact hmem.resolve_left (by change v ∉ W₁.1; rw [ho]; exact Finset.notMem_empty v)
      have hwin := empty_opponent_win G U hU p rfl hC hwinC
      apply correct_of_sound G U hU
      intro b v hv
      rw [hrec.2.2.1 hOpp] at hv
      cases hp : p <;> cases b <;> simp [region, hp] at hv
      · simpa only [hp, player] using hwin v hv
      · simpa only [hp, player] using hwin v hv
    · have hID := ih D (hrec.2.1 hOpp) hD
      have hAtrap := K.isTrap_compl_attractor (player p) (↑(G.maxPositionsIn U ∩ U))
      rw [attractor_eq] at hAtrap
      have hclosedC : ∀ v ∈ C, K.owner v ≠ player (!p) → ∀ w, K.Move v w → w ∈ C := by
        intro v hv ho w hw
        have hown : K.owner v = player p :=
          (Player.eq_or_eq_opponent (player p) _).resolve_right
            (by simpa only [player_not] using ho)
        exact Finset.mem_sdiff.mpr ⟨((liveMove G U hU (Finset.mem_sdiff.mp hv).1).mp hw).2,
          (hAtrap v (Finset.mem_sdiff.mp hv).2).1 hown w hw⟩
      obtain ⟨σ₁, hσ₁⟩ := (liveGame G C hC).uniform_positional_determinacy.2.1 (player (!p))
      let τ := Classical.choice (K.nonempty_positionalStrategy (player (!p)))
      have hOppK : ∀ v ∈ Opp, v ∈ K.WinningRegion (player (!p)) := by
        intro v hv
        exact ⟨_, extendStrategy_win G (player (!p)) U C Finset.sdiff_subset hU hC
          hclosedC σ₁ τ (hOppC hv) (hσ₁ v (hOppwin v hv))⟩
      have hBwin : ∀ v ∈ B, v ∈ K.WinningRegion (player (!p)) := by
        intro v hv
        apply attractor_winning K (player (!p)) (↑(Opp ∩ U))
          (fun w hw => hOppK w (Finset.mem_inter.mp hw).1)
        rw [attractor_eq]
        exact hv
      have hBtrap := K.isTrap_compl_attractor (player (!p)) (↑(Opp ∩ U))
      rw [attractor_eq] at hBtrap
      have hclosedD : ∀ v ∈ D, K.owner v ≠ player p → ∀ w, K.Move v w → w ∈ D := by
        intro v hv ho w hw
        have hown : K.owner v = player (!p) := by
          simpa only [player_not] using (Player.eq_or_eq_opponent (player p) _).resolve_left ho
        exact Finset.mem_sdiff.mpr ⟨((liveMove G U hU (Finset.mem_sdiff.mp hv).1).mp hw).2,
          (hBtrap v (Finset.mem_sdiff.mp hv).2).1 hown w hw⟩
      obtain ⟨σ₂, hσ₂⟩ := (liveGame G D hD).uniform_positional_determinacy.2.1 (player p)
      let τ₂ := Classical.choice (K.nonempty_positionalStrategy (player p))
      have hpK : ∀ v ∈ region p W₂, v ∈ K.WinningRegion (player p) := by
        intro v hv
        have hvD : v ∈ D := by
          have hs := zielonkaSolve_subset G D
          cases hp : p
          · apply hs.1
            simpa [region, W₂, hp] using hv
          · apply hs.2
            simpa [region, W₂, hp] using hv
        exact ⟨_, extendStrategy_win G (player p) U D Finset.sdiff_subset hU hD hclosedD
          σ₂ τ₂ hvD (hσ₂ v ((hID p v hvD).mp hv))⟩
      have hqK : ∀ v ∈ region (!p) W₂, v ∈ K.WinningRegion (player (!p)) := by
        intro v hv
        have hvD : v ∈ D := by
          have hs := zielonkaSolve_subset G D
          cases hp : p
          · apply hs.2
            simpa [region, W₂, hp] using hv
          · apply hs.1
            simpa [region, W₂, hp] using hv
        obtain ⟨σ, τ, h⟩ := K.exists_forall_winsFrom_or_winsFrom (player p)
        rcases h v with hpwin | hqwin
        · have hr := restrict_winning G (player p) U B hU hD
            (fun w hw => by simpa only [player_not] using hBwin w hw) hvD ⟨σ, hpwin⟩
          exact False.elim (Set.disjoint_left.mp
            ((liveGame G D hD).disjoint_winningRegion (player p))
            hr (by simpa only [player_not] using (hID (!p) v hvD).mp hv))
        · simpa only [player_not] using
            (show v ∈ K.WinningRegion (player p).opponent from ⟨τ, hqwin⟩)
      have houtp : region p (zielonkaSolve G U) = region p W₂ := by
        rw [hrec.2.2.2 hOpp]
        cases p <;> simp [region]
      have houtq : region (!p) (zielonkaSolve G U) = region (!p) W₂ ∪ B := by
        rw [hrec.2.2.2 hOpp]
        cases p <;> simp [region]
      apply correct_of_sound G U hU
      intro b v hv
      by_cases hb : b = p
      · subst b
        exact hpK v (houtp ▸ hv)
      · have hb' : b = !p := by
          cases b <;> cases hp : p <;>
            simp_all only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
              not_true_eq_false]
        subst b
        rcases Finset.mem_union.mp (houtq ▸ hv) with hw | hw
        · exact hqK v hw
        · exact hBwin v hw

private theorem liveGame_univ {n : ℕ} (G : EncodedParityGame n)
    (hser : ∀ v, ∃ w, G.move v w = true) :
    liveGame G Finset.univ (fun v _ => by
      obtain ⟨w, hw⟩ := hser v
      exact ⟨w, Finset.mem_univ w, hw⟩) = G.toParityGame hser := by
  unfold liveGame EncodedParityGame.toParityGame player
  congr 1
  funext v w
  simp

/-- Source: W. Zielonka, "Infinite games on finitely coloured graphs with
applications to automata on infinite trees", *Theoretical Computer Science*
200 (1998), 135-183 (the recursive solver and its correctness). -/
public theorem zielonka_solver_wanted :
    (∀ {n : ℕ} (G : EncodedParityGame n) (U : Finset (Fin n)),
      (zielonkaSolve G U).1 ⊆ U ∧ (zielonkaSolve G U).2 ⊆ U) ∧
    (∀ {n : ℕ} (G : EncodedParityGame n) (U : Finset (Fin n)),
      (zielonkaSolve G U).1 ∪ (zielonkaSolve G U).2 = U ∧
        ((zielonkaSolve G U).1 ∩ (zielonkaSolve G U).2) = ∅) ∧
    (∀ {n : ℕ} (G : EncodedParityGame n) (U : Finset (Fin n)) (hU : U.Nonempty),
      let d := G.maxPriorityIn U
      let p := decide (d % 2 = 1)
      let M := G.maxPositionsIn U
      let A := G.attractorIn p M U
      let U' := U \ A
      let W' := zielonkaSolve G U'
      let Opp := if p then W'.1 else W'.2
      let B := G.attractorIn (!p) Opp U
      let U'' := U \ B
      let W'' := zielonkaSolve G U''
      (U' ⊂ U) ∧ (Opp ≠ ∅ → U'' ⊂ U) ∧
      (Opp = ∅ → zielonkaSolve G U = (if p then (∅, U) else (U, ∅))) ∧
      (Opp ≠ ∅ → zielonkaSolve G U =
        (W''.1 ∪ (if p then B else ∅), W''.2 ∪ (if p then ∅ else B)))) ∧
    (∀ {n : ℕ} (G : EncodedParityGame n) (hser : ∀ v, ∃ w, G.move v w = true)
      (v : Fin n),
      (v ∈ (zielonkaSolve G Finset.univ).1 ↔
        v ∈ (G.toParityGame hser).WinningRegion Player.even) ∧
      (v ∈ (zielonkaSolve G Finset.univ).2 ↔
        v ∈ (G.toParityGame hser).WinningRegion Player.odd))
    := by
  refine ⟨fun G U => zielonkaSolve_subset G U,
    fun G U => zielonkaSolve_partition G U,
    fun G U hU => zielonkaSolve_recurrence G U hU, ?_⟩
  intro n G hser v
  let hU : ∀ v ∈ (Finset.univ : Finset (Fin n)), ∃ w ∈ Finset.univ, G.move v w = true :=
    fun v _ => by
      obtain ⟨w, hw⟩ := hser v
      exact ⟨w, Finset.mem_univ w, hw⟩
  have heven := relative_correct G Finset.univ hU false v (Finset.mem_univ v)
  have hodd := relative_correct G Finset.univ hU true v (Finset.mem_univ v)
  rw [liveGame_univ G hser] at heven hodd
  exact ⟨heven, hodd⟩

end Cslib.ZielonkaSolverWanted
