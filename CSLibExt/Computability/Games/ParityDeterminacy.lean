/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Positional determinacy of finite parity games
-/
module

public import CSLibExt.Computability.Games.Attractor
import Mathlib.Data.Fintype.Lattice

/-!
# Positional determinacy of finite parity games

In a parity game with finitely many positions, every position is won by one of the two players
with a positional (memoryless) strategy, and one positional strategy for each player wins from
every position of its winning region. The proof is Zielonka's recursion on the largest priority,
here by induction on the number of positions, built on the attractors and traps of
`CSLibExt.Computability.Games.Attractor`.

## Main results

* `Cslib.Games.ParityGame.mem_winningRegion_or_mem_winningRegion_opponent`: in a parity game with
  finitely many positions whose priorities are bounded by `d`, every position lies in the winning
  region of a player or in that of the opponent.
* `Cslib.Games.ParityGame.uniform_positional_determinacy`: in a parity game with finitely many
  positions, every position lies in exactly one of the two winning regions, each player has one
  positional strategy that wins from every position of its winning region, and every play that
  conforms to a positional strategy, from a position where that strategy wins, stays in the
  winning region.

Both rest on `Cslib.Games.ParityGame.exists_forall_winsFrom_or_winsFrom`: in a finite parity
game, a player and the opponent have positional strategies `σ` and `τ` such that every position
is won by `σ` or by `τ`.

## Proof

In a game with finitely many positions, at least one, let `d` be the largest priority, `p` the
player who wins the plays whose largest recurring priority is `d`, and `A` the attractor for `p`
of the positions of priority `d`. The complement of `A` is a trap for `p`, so it carries a subgame
with fewer positions, which by induction has one positional strategy for each player covering all
of its positions.

* If the opponent's strategy wins from no position of that subgame, `p` wins everywhere: it
  follows the attractor strategy in `A` and its strategy of the subgame outside `A`. A play that
  visits `A` infinitely often visits priority `d` infinitely often; a play that eventually stays
  outside `A` is eventually a play of the subgame.
* Otherwise, let `W` be the positions of the subgame won by the opponent's strategy, and `B` the
  attractor of `W` for the opponent. The opponent wins from `B`: it follows the attractor strategy
  until the play reaches `W`, and its strategy of the subgame there, which keeps the play in `W`,
  since `p` cannot leave the complement of `A`. The complement of `B` is a trap for the opponent
  and carries a second subgame with fewer positions, whose two strategies keep winning in the
  game: the opponent cannot leave it, and a move of `p` out of it enters `B`.

Subgames are parity games on subtypes, so the attractor and trap API applies to them unchanged;
the strategies of the game are glued from attractor strategies and strategies of the subgames,
and `attractorStrategy_reaches_of_mem_attractor_of_conformsOn` shows that a glued strategy
attracts the play as the attractor strategy does.

## References

* W. Zielonka, "Infinite games on finitely coloured graphs with applications to automata on
  infinite trees", *Theoretical Computer Science* 200 (1998), 135-183: Section 2.3 (attractors and
  attractor strategies) and Section 3, Theorem 6 (p. 147; positional determinacy of parity games,
  stated there for arenas in which moves alternate between the two players and colourings may be
  partial).
* M. Jurdziński, "Small progress measures for solving parity games", *STACS 2000*, LNCS 1770,
  Springer, 2000, 290-301, Theorem 1 (memoryless determinacy, stated there for the condition on the
  least priority occurring infinitely often).
-/

@[expose] public section

namespace Cslib.Games.ParityGame

open ωSequence Filter

universe u

variable {Pos : Type u}

/-! ## Subgames on traps -/

/-- Every position of a trap has a move into the trap. -/
private theorem IsTrap.exists_move {G : ParityGame Pos} {p : Player} {U : Set Pos}
    (hU : G.IsTrap p U) : ∀ v ∈ U, ∃ w, G.Move v w ∧ w ∈ U := by
  intro v hv
  by_cases hown : G.owner v = p
  · obtain ⟨w, hw⟩ := G.serial v
    exact ⟨w, hw, (hU v hv).1 hown w hw⟩
  · exact (hU v hv).2 hown

/-- The subgame of `G` on a set `U` of positions each of which has a move into `U`: its positions
are those of `U`, with the owners, moves and priorities they have in `G`. -/
private def subgame (G : ParityGame Pos) (U : Set Pos) (hU : ∀ v ∈ U, ∃ w, G.Move v w ∧ w ∈ U) :
    ParityGame U where
  owner v := G.owner v
  Move v w := G.Move v w
  priority v := G.priority v
  serial v := by
    obtain ⟨w, hw, hwU⟩ := hU v v.2
    exact ⟨⟨w, hwU⟩, hw⟩

/-- A play of `G` that stays in `U` and follows a subgame strategy `σ` at the positions of `p` is
won by `p` when `σ` wins the subgame from its first position. -/
private theorem wonBy_of_subgame {G : ParityGame Pos} {U : Set Pos}
    {hU : ∀ v ∈ U, ∃ w, G.Move v w ∧ w ∈ U} {p : Player}
    {σ : (G.subgame U hU).PositionalStrategy p} {u : U} (hwin : WinsFrom σ u)
    {π : ωSequence Pos} (hπ : G.IsPlay π) (h0 : π 0 = u) (hmem : ∀ i, π i ∈ U)
    (hconf : ∀ i, G.owner (π i) = p → π (i + 1) = σ.next ⟨π i, hmem i⟩) : G.WonBy p π :=
  hwin ⟨fun i => ⟨π i, hmem i⟩⟩ (fun i => hπ i) (Subtype.ext h0)
    (fun i hi => Subtype.ext (hconf i hi))

open Classical in
/-- The positional strategy of `p` in `G` that follows the subgame strategy `σ₁` on `U` and the
strategy `σ` elsewhere. -/
private noncomputable def glue {G : ParityGame Pos} {p : Player} (U : Set Pos)
    (hU : ∀ v ∈ U, ∃ w, G.Move v w ∧ w ∈ U) (σ₁ : (G.subgame U hU).PositionalStrategy p)
    (σ : G.PositionalStrategy p) : G.PositionalStrategy p where
  next v := if h : v ∈ U then σ₁.next ⟨v, h⟩ else σ.next v
  legal v hv := by
    by_cases h : v ∈ U
    · rw [dite_eq_left h]
      exact σ₁.legal ⟨v, h⟩ hv
    · rw [dite_eq_right h]
      exact σ.legal v hv

private theorem glue_next_of_mem {G : ParityGame Pos} {p : Player} {U : Set Pos}
    {hU : ∀ v ∈ U, ∃ w, G.Move v w ∧ w ∈ U} {σ₁ : (G.subgame U hU).PositionalStrategy p}
    {σ : G.PositionalStrategy p} {v : Pos} (h : v ∈ U) :
    (glue U hU σ₁ σ).next v = σ₁.next ⟨v, h⟩ :=
  dite_eq_left h

private theorem glue_next_of_notMem {G : ParityGame Pos} {p : Player} {U : Set Pos}
    {hU : ∀ v ∈ U, ∃ w, G.Move v w ∧ w ∈ U} {σ₁ : (G.subgame U hU).PositionalStrategy p}
    {σ : G.PositionalStrategy p} {v : Pos} (h : v ∉ U) :
    (glue U hU σ₁ σ).next v = σ.next v :=
  dite_eq_right h

open Classical in
/-- The positional strategy of `p` that follows `σ` on `S` and `σ'` elsewhere. -/
private noncomputable def piecewise {G : ParityGame Pos} {p : Player} (S : Set Pos)
    (σ σ' : G.PositionalStrategy p) : G.PositionalStrategy p where
  next v := if v ∈ S then σ.next v else σ'.next v
  legal v hv := by
    by_cases h : v ∈ S
    · rw [ite_eq_left h]
      exact σ.legal v hv
    · rw [ite_eq_right h]
      exact σ'.legal v hv

private theorem piecewise_next_of_mem {G : ParityGame Pos} {p : Player} {S : Set Pos}
    {σ σ' : G.PositionalStrategy p} {v : Pos} (h : v ∈ S) :
    (piecewise S σ σ').next v = σ.next v :=
  ite_eq_left h

private theorem piecewise_next_of_notMem {G : ParityGame Pos} {p : Player} {S : Set Pos}
    {σ σ' : G.PositionalStrategy p} {v : Pos} (h : v ∉ S) :
    (piecewise S σ σ').next v = σ'.next v :=
  ite_eq_right h

/-! ## The largest priority -/

/-- The player favored by a priority `d`: the even player if `d` is even, the odd player
otherwise. -/
private def favored (d : ℕ) : Player := if Even d then .even else .odd

private theorem wins_favored {ps : ωSequence ℕ} {d : ℕ} (h : IsMaxInfOcc ps d) :
    (favored d).Wins ps := by
  unfold favored
  split_ifs with hd
  · exact ⟨d, hd, h⟩
  · exact ⟨d, Nat.not_even_iff_odd.mp hd, h⟩

/-- If every priority is at most `d`, a sequence of positions in which priority `d` occurs
infinitely often is won by the player favored by `d`. -/
private theorem wonBy_favored {G : ParityGame Pos} {d : ℕ} (hd : ∀ v, G.priority v ≤ d)
    {π : ωSequence Pos} (hfreq : ∃ᶠ i in atTop, G.priority (π i) = d) :
    G.WonBy (favored d) π :=
  wins_favored ⟨hfreq, fun m hm => by
    obtain ⟨k, hk⟩ := hm.exists
    exact hk ▸ hd (π k)⟩

/-! ## Zielonka's induction step -/

/-- The step of Zielonka's induction, in a game with finitely many positions: if every proper
subgame is positionally determined with one strategy for each player, so is the game, for the
player favored by its largest priority. -/
private theorem step [Finite Pos] (G : ParityGame Pos)
    (ih : ∀ (U : Set Pos) (hU : ∀ v ∈ U, ∃ w, G.Move v w ∧ w ∈ U), U ≠ Set.univ →
      ∀ p : Player, ∃ (σ : (G.subgame U hU).PositionalStrategy p)
        (τ : (G.subgame U hU).PositionalStrategy p.opponent), ∀ v, WinsFrom σ v ∨ WinsFrom τ v)
    {d : ℕ} (hd : ∀ v, G.priority v ≤ d) {v₀ : Pos} (hv₀ : G.priority v₀ = d) :
    ∃ (σ : G.PositionalStrategy (favored d)) (τ : G.PositionalStrategy (favored d).opponent),
      ∀ v, WinsFrom σ v ∨ WinsFrom τ v := by
  classical
  -- `N`: the positions of the largest priority `d`; `A`: their attractor for `favored d`.
  obtain ⟨N, hN⟩ : ∃ N : Set Pos, N = {v | G.priority v = d} := ⟨_, rfl⟩
  have hv₀N : v₀ ∈ N := hN ▸ hv₀
  have hAtrap : G.IsTrap (favored d) (G.attractor (favored d) N)ᶜ :=
    isTrap_compl_attractor G _ N
  have hAne : (G.attractor (favored d) N)ᶜ ≠ Set.univ := fun h =>
    (h ▸ Set.mem_univ v₀ : v₀ ∈ (G.attractor (favored d) N)ᶜ) (G.subset_attractor _ N hv₀N)
  obtain ⟨σ₁, τ₁, h₁⟩ := ih _ hAtrap.exists_move hAne (favored d)
  by_cases hW : ∃ u, WinsFrom τ₁ u
  · -- The opponent wins somewhere in the subgame: `W` is where, `B` its attractor.
    obtain ⟨u₁, hu₁⟩ := hW
    obtain ⟨W, hWdef⟩ : ∃ W : Set Pos,
        W = {v | ∃ h : v ∈ (G.attractor (favored d) N)ᶜ, WinsFrom τ₁ ⟨v, h⟩} := ⟨_, rfl⟩
    have hWA : ∀ v ∈ W, v ∈ (G.attractor (favored d) N)ᶜ := fun v hv => by
      rw [hWdef] at hv
      exact hv.1
    have hWwin₁ : ∀ v (hv : v ∈ W), WinsFrom τ₁ ⟨v, hWA v hv⟩ := fun v hv => by
      rw [hWdef] at hv
      exact hv.2
    have hu₁W : (u₁ : Pos) ∈ W := by
      rw [hWdef]
      exact ⟨u₁.2, hu₁⟩
    have hBtrap : G.IsTrap (favored d).opponent (G.attractor (favored d).opponent W)ᶜ :=
      isTrap_compl_attractor G _ W
    have hBne : (G.attractor (favored d).opponent W)ᶜ ≠ Set.univ := fun h =>
      (h ▸ Set.mem_univ (u₁ : Pos) : (u₁ : Pos) ∈ (G.attractor (favored d).opponent W)ᶜ)
        (G.subset_attractor _ W hu₁W)
    obtain ⟨σ₂, τ₂, h₂⟩ := ih _ hBtrap.exists_move hBne (favored d)
    -- The strategies: `σ` follows `σ₂` outside `B`; `τ` follows `τ₁` on `W`, the attractor
    -- strategy on the rest of `B`, and `τ₂` outside `B`.
    obtain ⟨σ, hσ⟩ : ∃ σ : G.PositionalStrategy (favored d),
        ∀ v (h : v ∈ (G.attractor (favored d).opponent W)ᶜ), σ.next v = σ₂.next ⟨v, h⟩ :=
      ⟨glue _ hBtrap.exists_move σ₂ (G.attractorStrategy (favored d) N),
        fun v h => glue_next_of_mem h⟩
    obtain ⟨τ, hτW, hτB, hτ₂⟩ : ∃ τ : G.PositionalStrategy (favored d).opponent,
        (∀ v (h : v ∈ W), τ.next v = τ₁.next ⟨v, hWA v h⟩) ∧
        (∀ v, v ∈ G.attractor (favored d).opponent W → v ∉ W →
          τ.next v = (G.attractorStrategy (favored d).opponent W).next v) ∧
        (∀ v (h : v ∈ (G.attractor (favored d).opponent W)ᶜ), τ.next v = τ₂.next ⟨v, h⟩) := by
      refine ⟨piecewise W (glue _ hAtrap.exists_move τ₁
          (G.attractorStrategy (favored d).opponent W))
        (glue _ hBtrap.exists_move τ₂ (G.attractorStrategy (favored d).opponent W)),
        fun v h => ?_, fun v hB hnW => ?_, fun v h => ?_⟩
      · rw [piecewise_next_of_mem h, glue_next_of_mem (hWA v h)]
      · rw [piecewise_next_of_notMem hnW, glue_next_of_notMem (not_not.mpr hB)]
      · rw [piecewise_next_of_notMem (fun hv => h (G.subset_attractor _ W hv)),
          glue_next_of_mem h]
    -- `τ` wins from `W`: the play stays in `W` and follows `τ₁`.
    have hτwinW : ∀ v ∈ W, WinsFrom τ v := by
      intro v hv π hπ h0 hconf
      have hstay : ∀ i, π i ∈ W := by
        intro i
        induction i with
        | zero => exact h0 ▸ hv
        | succ i ih =>
          have hwin := hWwin₁ _ ih
          rw [hWdef]
          by_cases hown : G.owner (π i) = (favored d).opponent
          · have hnext : π (i + 1) = τ₁.next ⟨π i, hWA _ ih⟩ := by
              rw [hconf i hown, hτW _ ih]
            have hA' : π (i + 1) ∈ (G.attractor (favored d) N)ᶜ :=
              hnext ▸ (τ₁.next ⟨π i, hWA _ ih⟩).2
            have hsub : (⟨π (i + 1), hA'⟩ : ↥(G.attractor (favored d) N)ᶜ) =
                τ₁.next ⟨π i, hWA _ ih⟩ := Subtype.ext hnext
            exact ⟨hA', hsub ▸ hwin.of_move τ₁ (τ₁.legal _ hown) (fun _ => rfl)⟩
          · have hown' : G.owner (π i) = favored d :=
              (Player.eq_or_eq_opponent _ _).resolve_right hown
            have hA' : π (i + 1) ∈ (G.attractor (favored d) N)ᶜ :=
              (hAtrap _ (hWA _ ih)).1 hown' _ (hπ i)
            exact ⟨hA', hwin.of_move τ₁ (w := ⟨π (i + 1), hA'⟩) (hπ i)
              (fun h => absurd h hown)⟩
      exact wonBy_of_subgame (hWwin₁ v hv) hπ h0 (fun i => hWA _ (hstay i))
        (fun i hown => by rw [hconf i hown, hτW _ (hstay i)])
    -- `τ` wins from `B`: the attractor strategy reaches `W`.
    have hτwinB : ∀ v ∈ G.attractor (favored d).opponent W, WinsFrom τ v := by
      intro v hv π hπ h0 hconf
      obtain ⟨k, -, hk⟩ := attractorStrategy_reaches_of_mem_attractor_of_conformsOn hπ
        (fun i hiB hiW hown => by rw [hconf i hown, hτB _ hiB hiW]) (h0 ▸ hv)
      rw [← wonBy_drop_iff _ _ k]
      exact hτwinW _ hk _ (hπ.drop k) (by simp) (hconf.drop k)
    -- Outside `B`, `σ₂` and `τ₂` keep winning in `G`.
    have hσwin : ∀ u, WinsFrom σ₂ u → WinsFrom σ u := by
      intro u hu π hπ h0 hconf
      have hstay : ∀ i, π i ∈ (G.attractor (favored d).opponent W)ᶜ := by
        intro i
        induction i with
        | zero => exact h0 ▸ u.2
        | succ i ih =>
          by_cases hown : G.owner (π i) = favored d
          · rw [hconf i hown, hσ _ ih]
            exact (σ₂.next ⟨π i, ih⟩).2
          · exact (hBtrap _ ih).1 ((Player.eq_or_eq_opponent _ _).resolve_left hown) _ (hπ i)
      exact wonBy_of_subgame hu hπ h0 hstay (fun i hown => by rw [hconf i hown, hσ _ (hstay i)])
    have hτwin : ∀ u, WinsFrom τ₂ u → WinsFrom τ u := by
      intro u hu π hπ h0 hconf
      by_cases hB : ∃ k, π k ∈ G.attractor (favored d).opponent W
      · obtain ⟨k, hk⟩ := hB
        rw [← wonBy_drop_iff _ _ k]
        exact hτwinB _ hk _ (hπ.drop k) (by simp) (hconf.drop k)
      · simp only [not_exists] at hB
        exact wonBy_of_subgame hu hπ h0 hB (fun i hown => by rw [hconf i hown, hτ₂ _ (hB i)])
    refine ⟨σ, τ, fun v => ?_⟩
    by_cases hvB : v ∈ G.attractor (favored d).opponent W
    · exact Or.inr (hτwinB v hvB)
    · rcases h₂ ⟨v, hvB⟩ with h | h
      · exact Or.inl (hσwin _ h)
      · exact Or.inr (hτwin _ h)
  · -- The player favored by `d` wins the whole subgame, hence the whole game.
    have hσ₁ : ∀ u, WinsFrom σ₁ u := fun u => (h₁ u).resolve_right fun h => hW ⟨u, h⟩
    obtain ⟨σ, hσA, hσ₁'⟩ : ∃ σ : G.PositionalStrategy (favored d),
        (∀ v, v ∈ G.attractor (favored d) N →
          σ.next v = (G.attractorStrategy (favored d) N).next v) ∧
        (∀ v (h : v ∈ (G.attractor (favored d) N)ᶜ), σ.next v = σ₁.next ⟨v, h⟩) :=
      ⟨glue _ hAtrap.exists_move σ₁ (G.attractorStrategy (favored d) N),
        fun v hv => glue_next_of_notMem (not_not.mpr hv), fun v h => glue_next_of_mem h⟩
    refine ⟨σ, Classical.choice (G.nonempty_positionalStrategy _), fun v => Or.inl ?_⟩
    intro π hπ h0 hconf
    by_cases hfreq : ∃ᶠ i in atTop, π i ∈ G.attractor (favored d) N
    · -- Each visit to the attractor is followed by a visit to `N`.
      refine wonBy_favored hd (frequently_atTop.mpr fun a => ?_)
      obtain ⟨b, hb, hbA⟩ := frequently_atTop.mp hfreq a
      obtain ⟨k, -, hk⟩ := attractorStrategy_reaches_of_mem_attractor_of_conformsOn (hπ.drop b)
        (fun i hiA _ hown => by
          rw [hconf.drop b i hown, hσA _ hiA]) (by simpa using hbA)
      refine ⟨b + k, by omega, ?_⟩
      have hk' : π (b + k) ∈ N := by simpa using hk
      rw [hN] at hk'
      exact hk'
    · -- Eventually the play stays in the subgame, where `σ₁` wins.
      rw [not_frequently] at hfreq
      obtain ⟨j, hj⟩ := eventually_atTop.mp hfreq
      rw [← wonBy_drop_iff _ _ j]
      have hmem : ∀ i, π.drop j i ∈ (G.attractor (favored d) N)ᶜ := fun i => by
        simpa using hj (j + i) (by omega)
      exact wonBy_of_subgame (hσ₁ ⟨π j, hj j le_rfl⟩) (hπ.drop j) (by simp) hmem
        (fun i hown => by rw [hconf.drop j i hown, hσ₁' _ (hmem i)])

/-- One strategy for each player covering every position, with the roles of the players
exchanged. -/
private theorem swap {G : ParityGame Pos} {p : Player}
    (h : ∃ (σ : G.PositionalStrategy p) (τ : G.PositionalStrategy p.opponent),
      ∀ v, WinsFrom σ v ∨ WinsFrom τ v) :
    ∃ (σ : G.PositionalStrategy p.opponent) (τ : G.PositionalStrategy p.opponent.opponent),
      ∀ v, WinsFrom σ v ∨ WinsFrom τ v := by
  obtain ⟨σ, τ, h⟩ := h
  cases p
  · exact ⟨τ, σ, fun v => (h v).symm⟩
  · exact ⟨τ, σ, fun v => (h v).symm⟩

/-- Positional determinacy with one strategy for each player, for a given number of
positions. -/
private theorem aux (n : ℕ) : ∀ {Pos : Type u} [Finite Pos], Nat.card Pos = n →
    ∀ (G : ParityGame Pos) (p : Player), ∃ (σ : G.PositionalStrategy p)
      (τ : G.PositionalStrategy p.opponent), ∀ v, WinsFrom σ v ∨ WinsFrom τ v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Pos _ hcard G p
    rcases isEmpty_or_nonempty Pos with hPos | hPos
    · exact ⟨Classical.choice (G.nonempty_positionalStrategy p),
        Classical.choice (G.nonempty_positionalStrategy _), fun v => isEmptyElim v⟩
    obtain ⟨v₀, hv₀⟩ := Finite.exists_max G.priority
    have key := step G (fun U hU hne p' =>
      ih _ (hcard ▸ (Nat.card_coe_set_eq U).trans_lt (Set.ncard_lt_card hne)) rfl
        (G.subgame U hU) p') hv₀ rfl
    rcases Player.eq_or_eq_opponent (favored (G.priority v₀)) p with h | h
    · subst h
      exact key
    · subst h
      exact swap key

-- In a parity game with finitely many positions, one positional strategy for each player,
-- together winning from every position: Zielonka's recursion (`aux`). With
-- `disjoint_winningRegion`, each wins from every position of its winning region.
theorem exists_forall_winsFrom_or_winsFrom [Finite Pos] (G : ParityGame Pos) (p : Player) :
    ∃ (σ : G.PositionalStrategy p) (τ : G.PositionalStrategy p.opponent),
      ∀ v, WinsFrom σ v ∨ WinsFrom τ v :=
  aux _ rfl G p

/-- **Every position of a finite parity game is won positionally by one player.** Let $G$ be a
parity game with finitely many positions, with the max-parity winning condition and, as in the
definition of a parity game, at least one move from every position, and let $d \in \mathbb{N}$
bound every priority of $G$. Then for every position $v$ and every player $p$, the position $v$
lies in the winning region of $p$ or in the winning region of the opponent of $p$, where the
winning region of a player is the set of positions from which that player has a positional
strategy that wins every play starting there and conforming to it.

Such a bound $d$ exists for every game with finitely many positions, which have finitely many
priorities.

Source: W. Zielonka, "Infinite games on finitely coloured graphs with applications to automata on
infinite trees", *Theoretical Computer Science* 200 (1998), 135-183, Section 3, Theorem 6
(p. 147), stated there for arenas in which moves alternate between the two players and colourings
may be partial. -/
theorem mem_winningRegion_or_mem_winningRegion_opponent :
    ∀ {Pos : Type u} [Finite Pos] (G : ParityGame Pos) (d : ℕ), (∀ v, G.priority v ≤ d) →
      ∀ (v : Pos) (p : Player), v ∈ G.WinningRegion p ∨ v ∈ G.WinningRegion p.opponent := by
  intro Pos _ G _ _ v p
  obtain ⟨σ, τ, h⟩ := exists_forall_winsFrom_or_winsFrom G p
  exact (h v).imp (fun h => ⟨σ, h⟩) (fun h => ⟨τ, h⟩)

/-- **Uniform positional strategies of a finite parity game.** Let $G$ be a parity game with
finitely many positions, with the max-parity winning condition and, as in the definition of a
parity game, at least one move from every position. Then:

* every position lies in exactly one of the winning regions of the even player and of the odd
  player;
* each player $p$ has a single positional strategy $\sigma$ that wins from every position of the
  winning region of $p$: every play starting there and conforming to $\sigma$ is won by $p$;
* every positional strategy $\sigma$ of a player $p$ keeps the plays it wins inside the winning
  region of $p$: if $\sigma$ wins from a position $v$, then every position of every play starting
  at $v$ and conforming to $\sigma$ lies in the winning region of $p$.

Source: W. Zielonka, "Infinite games on finitely coloured graphs with applications to automata on
infinite trees", *Theoretical Computer Science* 200 (1998), 135-183, Section 3, Theorem 6
(p. 147), stated there for arenas in which moves alternate between the two players and colourings
may be partial. -/
theorem uniform_positional_determinacy [Finite Pos] (G : ParityGame Pos) :
    (∀ v, Xor (v ∈ G.WinningRegion .even) (v ∈ G.WinningRegion .odd)) ∧
    (∀ p : Player, ∃ σ : G.PositionalStrategy p, ∀ v ∈ G.WinningRegion p, WinsFrom σ v) ∧
    ∀ (p : Player) (σ : G.PositionalStrategy p) (v : Pos), WinsFrom σ v →
      ∀ π, G.IsPlay π → π 0 = v → Conforms σ π → ∀ i, π i ∈ G.WinningRegion p := by
  refine ⟨fun v => ?_, fun p => ?_, fun p σ v hσ π hπ h0 hconf i => ⟨σ, ?_⟩⟩
  · -- Every position is in one region (positional determinacy) and in at most one.
    have hdisj := Set.disjoint_left.mp (disjoint_winningRegion G .even)
    have : Nonempty Pos := ⟨v⟩
    obtain ⟨m, hm⟩ := Finite.exists_max G.priority
    rcases mem_winningRegion_or_mem_winningRegion_opponent G _ hm v .even with h | h
    · exact Or.inl ⟨h, hdisj h⟩
    · exact Or.inr ⟨h, fun h' => hdisj h' h⟩
  · -- The strategy of `p` from `exists_forall_winsFrom_or_winsFrom` wins on the whole region.
    obtain ⟨σ, τ, h⟩ := exists_forall_winsFrom_or_winsFrom G p
    exact ⟨σ, fun v hv => (h v).resolve_right fun hτ =>
      Set.disjoint_left.mp (disjoint_winningRegion G p) hv ⟨τ, hτ⟩⟩
  · -- A strategy winning from `v` keeps winning along every play that conforms to it.
    induction i with
    | zero => exact h0 ▸ hσ
    | succ i ih => exact ih.of_move σ (hπ i) (hconf i)

end Cslib.Games.ParityGame
