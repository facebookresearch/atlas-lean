/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.GR1
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Tests for GR(1) games

Small game structures whose winning regions are known by hand, computed from the nested fixpoint
and, through `winningRegion_eq_gr1Fixpoint`, as winning regions.

* `deadlockGame`, on three states: no input is allowed at `0`, so the system wins there; at `1`
  the environment may choose an input after which no output is allowed, so the system loses
  there; from `2` the environment must move to `0`. The fixpoint and the winning region are
  `{0, 2}`, and both deadlocks are also checked directly against the definition of winning.
* `alternateGame`: the system chooses the output and must visit both of its values infinitely
  often; it wins everywhere.
* `envGame`: the environment chooses the input and can avoid the guarantee forever; the system
  wins nowhere.
* `copyGame`: the system must copy the input and must output `true` infinitely often. It wins
  everywhere under the assumption that the input is `true` infinitely often, and nowhere without
  it.
* `flipStrategy`, a strategy of `envGame` with Boolean memory that flips its memory at each move:
  a history of one move built with `Strategy.Reaches.zero` and `Strategy.Reaches.snoc` reaches the
  memory `true`; started there with `Strategy.withInit`, which changes only the initial memory, the
  strategy answers the next input with the memory `false`, and it still wins.
-/

@[expose] public section

namespace Cslib.Games.GameStructure.GR1Tests

open OrderHom

section Helpers

variable {X Y : Type} (G : GameStructure X Y)

/-- With the assumption "all states", the innermost greatest fixed point is its constant part. -/
theorem gfp_innerStep_univ (B : Set (X × Y)) : (G.innerStep B Set.univ).gfp = B := by
  have h : ∀ S, G.innerStep B Set.univ S = B := fun S => by
    ext s
    simp [innerStep]
  apply le_antisymm
  · rw [← (G.innerStep B Set.univ).map_gfp, h]
  · exact (G.innerStep B Set.univ).le_gfp (by rw [h])

/-- With the single assumption "all states", the middle operator is `Y ↦ (qⱼ ∩ Cpre Z) ∪ Cpre Y`. -/
theorem middleStep_univ {n : ℕ} (q : Fin n → Set (X × Y)) (Z : Set (X × Y)) (j : Fin n)
    (S : Set (X × Y)) :
    G.middleStep (fun _ : Fin 1 => Set.univ) q Z j S = q j ∩ G.cpre Z ∪ G.cpre S := by
  change (⋃ _ : Fin 1, (G.innerStep (q j ∩ G.cpre Z ∪ G.cpre S) Set.univ).gfp) = _
  rw [gfp_innerStep_univ, Set.iUnion_const]

/-- The constant part of the innermost operator lies in its greatest fixed point. -/
theorem subset_gfp_innerStep (B P : Set (X × Y)) : B ⊆ (G.innerStep B P).gfp := by
  rw [← (G.innerStep B P).map_gfp]
  exact Set.subset_union_left

end Helpers

/-! ## Deadlocks -/

/-- Three states on `Fin 3`, with a single output value: no input is allowed at `0`; at `1` the
inputs `0` and `2` are allowed, and no output is allowed after the input `2`; at `2` only the
input `0` is allowed. -/
def deadlockGame : GameStructure (Fin 3) Unit where
  θe := Set.univ
  θs := Set.univ
  ρe s x := (s.1 = 1 ∧ x ≠ 1) ∨ (s.1 = 2 ∧ x = 0)
  ρs s x _ := ¬ (s.1 = 1 ∧ x = 2)

theorem cpre_deadlockGame (S : Set (Fin 3 × Unit)) :
    deadlockGame.cpre S = {s | s.1 = 0 ∨ (s.1 = 2 ∧ ((0 : Fin 3), ()) ∈ S)} := by
  ext ⟨a, u⟩
  fin_cases a <;> simp [cpre, deadlockGame, Fin.forall_fin_succ]
  exact ⟨fun ⟨_, hx⟩ => hx, fun h => ⟨(), h⟩⟩

/-- The states other than `1`. -/
def deadlockWin : Set (Fin 3 × Unit) := {s | s.1 ≠ 1}

theorem cpre_deadlockGame_of_mem {S : Set (Fin 3 × Unit)} (h0 : ((0 : Fin 3), ()) ∈ S) :
    deadlockGame.cpre S = deadlockWin := by
  rw [cpre_deadlockGame]
  ext ⟨a, u⟩
  fin_cases a <;> simp [deadlockWin, h0]

theorem lfp_deadlockGame {Z : Set (Fin 3 × Unit)} (h0 : ((0 : Fin 3), ()) ∈ Z) :
    (deadlockGame.middleStep (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => Set.univ) Z 0).lfp =
      deadlockWin := by
  have hstep : ∀ S, deadlockGame.middleStep (fun _ : Fin 1 => Set.univ)
      (fun _ : Fin 1 => Set.univ) Z 0 S = deadlockWin ∪ deadlockGame.cpre S := by
    intro S
    rw [middleStep_univ, Set.univ_inter, cpre_deadlockGame_of_mem h0]
  apply le_antisymm
  · apply lfp_le
    rw [hstep, cpre_deadlockGame_of_mem (by simp [deadlockWin]), Set.union_self]
  · rw [← map_lfp, hstep]
    exact Set.subset_union_left

/-- With no real assumption or guarantee, the nested fixpoint of `deadlockGame` is `{0, 2}`. -/
theorem gr1Fixpoint_deadlockGame :
    deadlockGame.gr1Fixpoint (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => Set.univ) =
      deadlockWin := by
  have houter : ∀ Z, ((0 : Fin 3), ()) ∈ Z → deadlockGame.outerStep (fun _ : Fin 1 => Set.univ)
      (fun _ : Fin 1 => Set.univ) Z = deadlockWin := by
    intro Z h0
    change (⋂ j : Fin 1, (deadlockGame.middleStep _ _ Z j).lfp) = _
    ext s
    simp only [Set.mem_iInter]
    constructor
    · intro h
      have := h 0
      rwa [lfp_deadlockGame h0] at this
    · intro h j
      rw [Subsingleton.elim j 0, lfp_deadlockGame h0]
      exact h
  have h0W : ((0 : Fin 3), ()) ∈ deadlockWin := by simp [deadlockWin]
  have hle : deadlockWin ⊆ deadlockGame.gr1Fixpoint (fun _ : Fin 1 => Set.univ)
      (fun _ : Fin 1 => Set.univ) := le_gfp _ (by rw [houter _ h0W])
  refine le_antisymm ?_ hle
  have hfix : deadlockGame.gr1Fixpoint (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => Set.univ) =
      deadlockGame.outerStep (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => Set.univ)
        (deadlockGame.gr1Fixpoint (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => Set.univ)) :=
    (map_gfp _).symm
  rw [hfix, houter _ (hle h0W)]

/-- So the winning region of `deadlockGame` is `{0, 2}`. -/
theorem winningRegion_deadlockGame :
    deadlockGame.winningRegion (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => Set.univ) =
      deadlockWin := by
  rw [winningRegion_eq_gr1Fixpoint _ _ _ Nat.one_pos Nat.one_pos, gr1Fixpoint_deadlockGame]

/-- Directly: the system wins from `0`, where no input is allowed, even with a strategy that
never answers. -/
theorem zero_mem_winningRegion_deadlockGame :
    ((0 : Fin 3), ()) ∈
      deadlockGame.winningRegion (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => Set.univ) := by
  let f : deadlockGame.Strategy Unit :=
    { init := (), move := fun _ _ _ => none, legal := fun _ h => by cases h }
  refine ⟨Unit, f, fun k π ⟨h0, μ, _, hmoves, _⟩ x hx => ?_, fun π ⟨_, μ, _, hmoves⟩ => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [h0] at hx
      simp [deadlockGame] at hx
    · exact absurd (hmoves 0 hk).2 (by simp [f])
  · exact absurd (hmoves 0).2 (by simp [f])

/-- Directly: the system loses from `1`, where the environment may choose the input `2`, after
which no output is allowed, whatever strategy it uses. -/
theorem one_notMem_winningRegion_deadlockGame :
    ((1 : Fin 3), ()) ∉
      deadlockGame.winningRegion (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => Set.univ) := by
  rintro ⟨M, f, hf⟩
  have hnone : f.move f.init ((1 : Fin 3), ()) 2 = none := by
    cases h : f.move f.init ((1 : Fin 3), ()) 2 with
    | none => rfl
    | some r =>
      have := f.legal (by simp [deadlockGame]) h
      simp [deadlockGame] at this
  have hplay : f.IsFinitePlay ((1 : Fin 3), ()) 0 (fun _ => ((1 : Fin 3), ())) :=
    ⟨rfl, fun _ => f.init, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      Or.inr ⟨2, by simp [deadlockGame], hnone⟩⟩
  exact hf.1 0 _ hplay 0 (by simp [deadlockGame])

/-! ## The system chooses -/

/-- One input value; the system chooses any output in `Bool`. -/
def alternateGame : GameStructure Unit Bool where
  θe := Set.univ
  θs := Set.univ
  ρe _ _ := True
  ρs _ _ _ := True

/-- The two guarantees: output `true`, and output `false`. -/
def alternateGuarantees : Fin 2 → Set (Unit × Bool) := ![{s | s.2 = true}, {s | s.2 = false}]

theorem cpre_alternateGame (S : Set (Unit × Bool)) :
    alternateGame.cpre S = {_s | ∃ y, ((), y) ∈ S} := by
  ext s
  simp only [cpre, alternateGame, true_implies, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- The system can visit both output values infinitely often from every state. -/
theorem gr1Fixpoint_alternateGame :
    alternateGame.gr1Fixpoint (fun _ : Fin 1 => Set.univ) alternateGuarantees = Set.univ := by
  refine (Set.subset_univ _).antisymm (le_gfp _ fun s _ => Set.mem_iInter.2 fun j => ?_)
  set L := (alternateGame.middleStep (fun _ : Fin 1 => Set.univ) alternateGuarantees
    Set.univ j).lfp with hLdef
  have hL : L = alternateGuarantees j ∩ alternateGame.cpre Set.univ ∪ alternateGame.cpre L := by
    rw [← middleStep_univ, hLdef, map_lfp]
  have hq : ∃ y, ((), y) ∈ alternateGuarantees j := by
    fin_cases j
    · exact ⟨true, by simp [alternateGuarantees]⟩
    · exact ⟨false, by simp [alternateGuarantees]⟩
  have hqL : ∃ y, ((), y) ∈ L := by
    obtain ⟨y, hy⟩ := hq
    refine ⟨y, ?_⟩
    rw [hL]
    exact Or.inl ⟨hy, by rw [cpre_alternateGame]; exact ⟨true, Set.mem_univ _⟩⟩
  rw [hL]
  exact Or.inr (by rw [cpre_alternateGame]; exact hqL)

theorem winningRegion_alternateGame :
    alternateGame.winningRegion (fun _ : Fin 1 => Set.univ) alternateGuarantees = Set.univ := by
  rw [winningRegion_eq_gr1Fixpoint _ _ _ Nat.one_pos (by decide), gr1Fixpoint_alternateGame]

/-! ## The environment chooses -/

/-- The environment chooses any input in `Bool`; one output value. -/
def envGame : GameStructure Bool Unit where
  θe := Set.univ
  θs := Set.univ
  ρe _ _ := True
  ρs _ _ _ := True

theorem cpre_envGame (S : Set (Bool × Unit)) : envGame.cpre S = {_s | ∀ x, (x, ()) ∈ S} := by
  ext s
  simp only [cpre, envGame, true_implies, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h x => let ⟨_, hy⟩ := h x; hy, fun h x => ⟨(), h x⟩⟩

/-- The environment can avoid the input `true` forever: the system wins nowhere. -/
theorem gr1Fixpoint_envGame :
    envGame.gr1Fixpoint (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => {s | s.1 = true}) = ∅ := by
  set Z := envGame.gr1Fixpoint (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => {s | s.1 = true})
    with hZdef
  have hZ : Z = (envGame.middleStep (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => {s | s.1 = true})
      Z 0).lfp := by
    have h : Z = envGame.outerStep (fun _ : Fin 1 => Set.univ)
        (fun _ : Fin 1 => {s | s.1 = true}) Z := (map_gfp _).symm
    refine h.trans ?_
    change (⋂ j : Fin 1, _) = _
    ext t
    simp only [Set.mem_iInter, Fin.forall_fin_one]
  have hcpre_q : envGame.cpre {s : Bool × Unit | s.1 = true} = ∅ := by
    rw [cpre_envGame]
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨false, by simp⟩
  have hZq : Z ⊆ {s | s.1 = true} := by
    rw [hZ]
    apply lfp_le
    rw [middleStep_univ, hcpre_q, Set.union_empty]
    exact Set.inter_subset_left
  have hcpreZ : envGame.cpre Z = ∅ := by
    rw [cpre_envGame]
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨false, fun h => by simpa using hZq h⟩
  rw [hZ]
  apply Set.eq_empty_of_subset_empty
  apply lfp_le
  rw [middleStep_univ, hcpreZ, Set.inter_empty, Set.empty_union, cpre_envGame]
  intro s hs
  simpa using hs false

theorem winningRegion_envGame :
    envGame.winningRegion (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => {s | s.1 = true}) = ∅ := by
  rw [winningRegion_eq_gr1Fixpoint _ _ _ Nat.one_pos Nat.one_pos, gr1Fixpoint_envGame]

/-! ## Histories and continuations -/

/-- A strategy of `envGame` with Boolean memory, starting at `false`, that answers every input
with the only output and flips its memory. -/
def flipStrategy : envGame.Strategy Bool where
  init := false
  move m _ _ := some (!m, ())
  legal _ _ := trivial

/-- One move from `(true, ())`, with the input `false`, extends the empty history: it reaches the
state `(false, ())` with the memory flipped to `true`. -/
theorem flipStrategy_reaches :
    flipStrategy.Reaches (true, ()) 1 (Function.update (fun _ => (true, ())) 1 (false, ()))
      (Function.update (fun _ => flipStrategy.init) 1 true) :=
  (Strategy.Reaches.zero (true, ())).snoc (x := false) trivial rfl

/-- The history's last state and memory: `(false, ())` and `true`, unlike the initial memory. -/
example : Function.update (fun _ : ℕ => ((true, ()) : Bool × Unit)) 1 (false, ()) 1 = (false, ()) ∧
    Function.update (fun _ : ℕ => flipStrategy.init) 1 true 1 = true ∧ flipStrategy.init = false :=
  ⟨by simp, by simp, rfl⟩

/-- Started at the reached memory `true`, the strategy answers the next input, `true` at
`(false, ())`, with the memory `false`. -/
example : (flipStrategy.withInit true).move (flipStrategy.withInit true).init (false, ()) true =
    some (false, ()) := rfl

/-- `withInit` changes only the initial memory. -/
example (m : Bool) : (flipStrategy.withInit m).init = m ∧
    (flipStrategy.withInit m).move = flipStrategy.move := ⟨rfl, rfl⟩

/-- With the assumption "no state", `flipStrategy` wins from every state, as it answers every
input. -/
theorem flipStrategy_winsFrom (s : Bool × Unit) :
    flipStrategy.WinsFrom (fun _ : Fin 1 => (∅ : Set (Bool × Unit)))
      (fun _ : Fin 1 => {t | t.1 = true}) s := by
  refine ⟨fun k π ⟨_, μ, _, _, hstop⟩ x hx => ?_, fun π _ hp => absurd (hp 0) (by simp)⟩
  rcases hstop with hno | ⟨x', _, hnone⟩
  · exact hno x hx
  · simp [flipStrategy] at hnone

/-- Through `WinsFrom.withInit`, the strategy started at the reached memory still wins from the
reached state. -/
example : (flipStrategy.withInit true).WinsFrom (fun _ : Fin 1 => (∅ : Set (Bool × Unit)))
    (fun _ : Fin 1 => {t | t.1 = true}) (false, ()) := by
  simpa using (flipStrategy_winsFrom (true, ())).withInit flipStrategy_reaches

/-! ## The assumption matters -/

/-- The environment chooses any input in `Bool`, and the system must copy it as its output. -/
def copyGame : GameStructure Bool Bool where
  θe := Set.univ
  θs := Set.univ
  ρe _ _ := True
  ρs _ x y := y = x

theorem cpre_copyGame (S : Set (Bool × Bool)) : copyGame.cpre S = {_s | ∀ x, (x, x) ∈ S} := by
  ext s
  simp only [cpre, copyGame, true_implies, Set.mem_ofPred_eq]
  exact ⟨fun h x => let ⟨_, hy, hS⟩ := h x; hy ▸ hS, fun h x => ⟨x, rfl, h x⟩⟩

/-- Under the assumption that the input is `true` infinitely often, the system, which copies the
input, outputs `true` infinitely often: it wins everywhere. -/
theorem gr1Fixpoint_copyGame :
    copyGame.gr1Fixpoint (fun _ : Fin 1 => {s | s.1 = true}) (fun _ : Fin 1 => {s | s.2 = true}) =
      Set.univ := by
  refine (Set.subset_univ _).antisymm (le_gfp _ fun s _ => Set.mem_iInter.2 fun j => ?_)
  rw [Subsingleton.elim j 0]
  set L := (copyGame.middleStep (fun _ : Fin 1 => {s | s.1 = true})
    (fun _ : Fin 1 => {s | s.2 = true}) Set.univ 0).lfp with hLdef
  set B := {s : Bool × Bool | s.2 = true} ∩ copyGame.cpre Set.univ ∪ copyGame.cpre L with hBdef
  have hL : L = (copyGame.innerStep B {s | s.1 = true}).gfp := by
    have h : L = copyGame.middleStep (fun _ : Fin 1 => {s | s.1 = true})
        (fun _ : Fin 1 => {s | s.2 = true}) Set.univ 0 L := (map_lfp _).symm
    rw [h]
    change (⋃ _ : Fin 1, _) = _
    rw [Set.iUnion_const]
  have hcpre_univ : copyGame.cpre Set.univ = Set.univ := by
    rw [cpre_copyGame]
    ext s
    simp
  -- The states with output `true` or input `false` lie in `L`.
  have hX1 : {s : Bool × Bool | s.2 = true ∨ s.1 = false} ⊆ L := by
    rw [hL]
    refine le_gfp _ fun t ht => ?_
    rcases ht with ht | ht
    · exact Or.inl (Or.inl ⟨ht, by rw [hcpre_univ]; trivial⟩)
    · refine Or.inr ⟨by simp [ht], ?_⟩
      rw [cpre_copyGame]
      intro x
      cases x <;> simp
  have hcpreL : copyGame.cpre L = Set.univ := by
    rw [cpre_copyGame]
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro x
    exact hX1 (by cases x <;> simp)
  have hB : B = Set.univ := by
    rw [hBdef, hcpreL, Set.union_univ]
  rw [hL]
  exact subset_gfp_innerStep copyGame B _ (by rw [hB]; trivial)

/-- Without the assumption, the environment can always choose `false`: the system wins nowhere. -/
theorem gr1Fixpoint_copyGame_univ :
    copyGame.gr1Fixpoint (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => {s | s.2 = true}) = ∅ := by
  set Z := copyGame.gr1Fixpoint (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => {s | s.2 = true})
    with hZdef
  have hZ : Z = (copyGame.middleStep (fun _ : Fin 1 => Set.univ)
      (fun _ : Fin 1 => {s | s.2 = true}) Z 0).lfp := by
    have h : Z = copyGame.outerStep (fun _ : Fin 1 => Set.univ)
        (fun _ : Fin 1 => {s | s.2 = true}) Z := (map_gfp _).symm
    refine h.trans ?_
    change (⋂ j : Fin 1, _) = _
    ext t
    simp only [Set.mem_iInter, Fin.forall_fin_one]
  have hcpre_q : copyGame.cpre {s : Bool × Bool | s.2 = true} = ∅ := by
    rw [cpre_copyGame]
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨false, by simp⟩
  have hZq : Z ⊆ {s | s.2 = true} := by
    rw [hZ]
    apply lfp_le
    rw [middleStep_univ, hcpre_q, Set.union_empty]
    exact Set.inter_subset_left
  have hcpreZ : copyGame.cpre Z = ∅ := by
    rw [cpre_copyGame]
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨false, fun h => by simpa using hZq h⟩
  rw [hZ]
  apply Set.eq_empty_of_subset_empty
  apply lfp_le
  rw [middleStep_univ, hcpreZ, Set.inter_empty, Set.empty_union, cpre_copyGame]
  intro s hs
  simpa using hs false

theorem winningRegion_copyGame :
    copyGame.winningRegion (fun _ : Fin 1 => {s | s.1 = true}) (fun _ : Fin 1 => {s | s.2 = true}) =
      Set.univ := by
  rw [winningRegion_eq_gr1Fixpoint _ _ _ Nat.one_pos Nat.one_pos, gr1Fixpoint_copyGame]

theorem winningRegion_copyGame_univ :
    copyGame.winningRegion (fun _ : Fin 1 => Set.univ) (fun _ : Fin 1 => {s | s.2 = true}) = ∅ := by
  rw [winningRegion_eq_gr1Fixpoint _ _ _ Nat.one_pos Nat.one_pos, gr1Fixpoint_copyGame_univ]

/-! ## The GR(1) condition -/

/-- With the assumption "no state", every sequence satisfies the GR(1) condition. -/
example (π : ℕ → Bool × Bool) :
    GR1Holds (fun _ : Fin 1 => (∅ : Set (Bool × Bool))) (fun _ : Fin 1 => {s | s.2 = true}) π :=
  fun h => absurd (h 0) (by simp)

/-- The constant sequence at `(false, false)` violates "output `true` infinitely often" while
meeting the assumption "all states". -/
example : ¬ GR1Holds (fun _ : Fin 1 => (Set.univ : Set (Bool × Bool)))
    (fun _ : Fin 1 => {s | s.2 = true}) (fun _ => (false, false)) := fun h => by
  have := h (fun _ => Filter.frequently_atTop.2 fun a => ⟨a, le_rfl, trivial⟩) 0
  simp at this

end Cslib.Games.GameStructure.GR1Tests
