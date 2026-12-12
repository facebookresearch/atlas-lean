/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestChildFrame

@[expose] public section

/-! # Enumerating allowed short-move children on a Boolean-stack machine -/

namespace Cslib.Complexity.ClosestShortChildren

open Turing Function MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PolynomialEncoding ClosestValidityTools
open ClosestShortMove (Choice moveAt width moveAt_isSome)

set_option autoImplicit false

/- The persistent mask, scan copy, final output, and the two checked child workspaces. -/
inductive K | mask | scan | temp | output
  | move (k : ClosestShortMove.K) | frame (k : ClosestChildFrame.K)
  deriving DecidableEq

instance : Fintype K where
  elems := {.mask, .scan, .temp, .output} ∪ Finset.univ.image K.move ∪ Finset.univ.image K.frame
  complete k := by cases k <;> simp

/- The flags and move tags remember which of the at most three calls come next. -/
inductive Lab | copy | restore | loop | bump | finish | clean | done
  | move (tri : Bool) (c : Choice) (l : ClosestShortMove.Lab)
  | frame (tri : Bool) (c : Choice) (l : ClosestChildFrame.Lab)
  deriving DecidableEq, Fintype

/- Canonical source row and the fixed child budget. -/
abbrev rowStack : K := .move .source
/- The unary budget is preserved by every emitted child. -/
abbrev budgetStack : K := .frame .budget

abbrev index : K := .move .index
abbrev reverseOutput : K := .frame .acc

def moveEmb : SEmb (fun _ : ClosestShortMove.K => Bool) (fun _ : K => Bool) where
  e := K.move
  inj _ _ h := K.move.inj h
  ι _ := Equiv.refl Bool

def frameEmb : SEmb (fun _ : ClosestChildFrame.K => Bool) (fun _ : K => Bool) where
  e := fun k => if k = .moved then .move .output else .frame k
  inj a b h := by
    by_cases ha : a = .moved <;> by_cases hb : b = .moved <;> simp_all
  ι _ := Equiv.refl Bool

def after (tri : Bool) : Choice → Lab
  | .swap2 => if tri then .move true .left3 .copy else .bump
  | .left3 => .move true .right3 .copy
  | .right3 => .bump

def moveLabel (tri : Bool) (c : Choice) : ClosestShortMove.Lab → Lab
  | .done true => .frame tri c .copy
  | .done false => after tri c
  | l => .move tri c l

def frameLabel (tri : Bool) (c : Choice) : ClosestChildFrame.Lab → Lab
  | .done => after tri c
  | l => .frame tri c l

def onWindow : Option Bool → Lab
  | none => .bump
  | some tri => .move tri .swap2 .copy

/- Build children left to right. The bounded lookahead reads at most three mask cells and restores
any looked-ahead cell after the current position. Each emitted move runs the actual short mover. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .mask .temp some id .copy .restore
  | .restore => splitB .temp .mask .scan some id id .restore .loop
  | .loop => .peek .scan (fun _ o => o.isSome) <| .branch id
      (.pop .scan (fun _ o => o.getD false) <| .branch id
        (.peek .scan (fun _ o => o.getD false) <| .branch id
          (.pop .scan (fun v _ => v) <| .peek .scan (fun _ o => o.getD false) <|
            .push .scan (fun _ => true) (.goto fun tri => .move tri .swap2 .copy))
          (.goto fun _ => .bump))
        (.goto fun _ => .bump))
      (.goto fun _ => .finish)
  | .bump => .push index (fun _ => true) (.goto fun _ => .loop)
  | .move tri c l => mapS moveEmb (moveLabel tri c) (ClosestShortMove.prog c l)
  | .frame tri c l => mapS frameEmb (frameLabel tri c) (ClosestChildFrame.prog l)
  | .finish => moveB reverseOutput .output some id .finish .clean
  | .clean => cleanS [index] .clean .done
  | .done => .halt

private theorem embeds_move (tri : Bool) (c : Choice) :
    Embeds moveEmb (moveLabel tri c) (ClosestShortMove.prog c) prog := by
  intro l
  cases l with
  | done => exact Or.inr rfl
  | _ => exact Or.inl rfl

private theorem embeds_frame (tri : Bool) (c : Choice) :
    Embeds frameEmb (frameLabel tri c) ClosestChildFrame.prog prog := by
  intro l
  cases l with
  | done => exact Or.inr rfl
  | _ => exact Or.inl rfl

/- Complete layout at a call boundary: preserved mask and row, mask suffix and unary position,
fixed child budget, reversed children, previous output, and optional completed moved row. -/
def st (m s w : List Bool) (i r : ℕ) (a o z : List Bool) : K → List Bool
  | .mask => m
  | .scan => s
  | .temp => []
  | .output => o
  | .move k => ClosestShortMove.initial w i z k
  | .frame k => ClosestChildFrame.initial [] r a k

/- The generator's initially populated input and optional output stacks. -/
abbrev initial (m w : List Bool) (r : ℕ) (o : List Bool) : K → List Bool :=
  st m [] w 0 r [] o []

private theorem copy_mask (m w o : List Bool) (r : ℕ) (v : Bool) :
    RunLe prog (2 * m.length + 2) ⟨some .copy, v, initial m w r o⟩
      ⟨some .loop, false, st m m w 0 r [] o []⟩ := by
  have hr := copy_run (M := prog) (a := K.mask) (b := K.scan) (t := K.temp)
    (first := .copy) (second := .restore) (next := .loop)
    rfl rfl (by decide) (by decide) (by decide) (initial m w r o) v rfl
  have he : update (initial m w r o) .scan (m ++ []) = st m m w 0 r [] o [] := by
    funext k
    cases k <;> simp [st]
  exact he ▸ hr

private theorem update_scan (m s w : List Bool) (i r : ℕ) (a o t : List Bool) :
    update (st m s w i r a o []) .scan t = st m t w i r a o [] := by
  funext k
  cases k <;> rfl

private theorem probe (m : List Bool) (b : Bool) (s w : List Bool) (i r : ℕ)
    (a o : List Bool) (v : Bool) :
    RunLe prog 1 ⟨some .loop, v, st m (b :: s) w i r a o []⟩
      ⟨some (onWindow (window (b :: s))), (window (b :: s)).getD false,
        st m s w i r a o []⟩ := by
  apply (Run.single ?_).le le_rfl
  cases b with
  | false =>
    exact congrArg (fun S => (⟨some Lab.bump, false, S⟩ : TM2.Cfg _ Lab Bool))
      (update_scan m (false :: s) w i r a o s)
  | true =>
    cases s with
    | nil =>
      exact congrArg (fun S => (⟨some Lab.bump, false, S⟩ : TM2.Cfg _ Lab Bool))
        (update_scan m [true] w i r a o [])
    | cons b s =>
      cases b with
      | false =>
        exact congrArg (fun S => (⟨some Lab.bump, false, S⟩ : TM2.Cfg _ Lab Bool))
          (update_scan m (true :: false :: s) w i r a o (false :: s))
      | true =>
        have hs : update (update (update (st m (true :: true :: s) w i r a o []) .scan
            (true :: s)) .scan s) .scan (true :: s) = st m (true :: s) w i r a o [] := by
          simp only [update_scan]
        have he := congrArg (fun S =>
          (⟨some (.move (s.headD false) .swap2 .copy), s.headD false, S⟩ : TM2.Cfg _ Lab Bool)) hs
        cases s <;> exact he

private theorem bump (m s w : List Bool) (i r : ℕ) (a o : List Bool) (v : Bool) :
    RunLe prog 1 ⟨some .bump, v, st m s w i r a o []⟩
      ⟨some .loop, v, st m s w (i + 1) r a o []⟩ := by
  apply (Run.single ?_).le le_rfl
  have he : update (st m s w i r a o []) index (true :: cnt true i) =
      st m s w (i + 1) r a o [] := by
    funext k
    cases k with
    | move j => cases j <;> rfl
    | mask | scan | temp | output | frame j => rfl
  exact congrArg (fun S => (⟨some Lab.loop, v, S⟩ : TM2.Cfg _ Lab Bool)) he

private theorem agree_move (m s w : List Bool) (i r : ℕ) (a o z : List Bool) :
    Agree moveEmb (ClosestShortMove.initial w i z) (st m s w i r a o z) := by
  intro k
  simp [moveEmb, st]

private theorem agree_frame (m s w : List Bool) (i r : ℕ) (a o z : List Bool) :
    Agree frameEmb (ClosestChildFrame.initial z r a) (st m s w i r a o z) := by
  intro k
  cases k <;> simp [frameEmb, st, ClosestChildFrame.st, ClosestShortMove.st]

/- Uniform cost of one short move followed by framing its result. -/
def oneCost (w r : ℕ) : ℕ := 35 * w + 3 * r + 37

private theorem one_child (tri : Bool) (c : Choice) (row moved : List ℕ) (m s : List Bool)
    (i r : ℕ) (a o : List Bool) (v : Bool) (h : moveAt c i row = some moved) :
    let w := bitEncode row
    ∃ v', RunLe prog (oneCost w.length r) ⟨some (.move tri c .copy), v, st m s w i r a o []⟩
      ⟨some (after tri c), v',
        st m s w i r ((delimit (payload r moved)).reverse ++ a) o []⟩ := by
  let w := bitEncode row
  let z := bitEncode moved
  obtain ⟨v₁, localRun⟩ := ClosestShortMove.run_some c row moved i [] v h
  simp only [List.append_nil] at localRun
  have h₁ := embed_to (M := prog) (embeds_move tri c) localRun
    (agree_move m s w i r a o []) (agree_move m s w i r a o z)
    (by intro k hk; cases k with | move k => exact (hk k rfl).elim | _ => rfl)
  obtain ⟨v', frameRun⟩ := ClosestChildFrame.run z r a v₁
  let a' := (delimit (payload r moved)).reverse ++ a
  have h₂ := embed_to (M := prog) (embeds_frame tri c) frameRun
    (agree_frame m s w i r a o z) (agree_frame m s w i r a' o []) (by
      intro k hk
      cases k with
      | move k =>
        cases k with
        | output => exact (hk .moved rfl).elim
        | _ => rfl
      | frame k =>
        cases k with
        | acc => exact (hk .acc rfl).elim
        | _ => rfl
      | mask | scan | temp | output => rfl)
  have hz : z.length = w.length := encode_length_of_moveAt h
  refine ⟨v', (h₁.trans h₂).mono ?_⟩
  unfold oneCost
  change 30 * (w.length + 1) + (5 * z.length + 3 * r + 7) ≤ 35 * w.length + 3 * r + 37
  omega

/- Uniform cost per mask bit, regardless of which choices are permitted. -/
def positionCost (w r : ℕ) : ℕ := 3 * oneCost w r + 2

private theorem legal_choice {row : List ℕ} {i : ℕ} {s : List Bool} {c : Choice}
    (hm : i + s.length = row.length) (hc : c ∈ choices s) :
    ∃ moved, moveAt c i row = some moved := by
  have hl := congrArg List.length (mem_choices c s |>.mp hc)
  simp only [List.length_take, List.length_replicate] at hl
  have hh : (moveAt c i row).isSome := (moveAt_isSome c i row).mpr (by omega)
  exact Option.isSome_iff_exists.mp hh

private theorem position (m : List Bool) (b : Bool) (s : List Bool) (row : List ℕ)
    (i r : ℕ) (a o : List Bool) (v : Bool) (hm : i + (b :: s).length = row.length) :
    let w := bitEncode row
    ∃ v', RunLe prog (positionCost w.length r)
      ⟨some .loop, v, st m (b :: s) w i r a o []⟩
      ⟨some .loop, v',
        st m s w (i + 1) r ((framedAt row i (b :: s) r).reverse ++ a) o []⟩ := by
  let w := bitEncode row
  have hp := probe m b s w i r a o v
  cases hwin : window (b :: s) with
  | none =>
    simp only [hwin, onWindow, Option.getD_none] at hp
    refine ⟨false, ?_⟩
    have hr := (hp.trans (bump m s w i r a o false)).mono
      (B' := positionCost w.length r) (by unfold positionCost; dsimp only [w]; omega)
    simpa [framedAt, rowsAt, choices, hwin] using hr
  | some tri =>
    cases tri with
    | false =>
      obtain ⟨x, hx⟩ := legal_choice hm (c := .swap2) (by simp [choices, hwin])
      have h₁ := one_child false .swap2 row x m s i r a o false hx
      obtain ⟨v₁, h₁⟩ := h₁
      let a₁ := (delimit (payload r x)).reverse ++ a
      have hlast := bump m s w i r a₁ o v₁
      simp only [hwin, onWindow, Option.getD_some] at hp
      have hr := ((hp.trans h₁).trans hlast).mono (B' := positionCost w.length r)
        (by unfold positionCost; dsimp only [w]; omega)
      refine ⟨v₁, ?_⟩
      simpa [framedAt, rowsAt, choices, hwin, hx, a₁] using hr
    | true =>
      obtain ⟨x, hx⟩ := legal_choice hm (c := .swap2) (by simp [choices, hwin])
      obtain ⟨y, hy⟩ := legal_choice hm (c := .left3) (by simp [choices, hwin])
      obtain ⟨z, hz⟩ := legal_choice hm (c := .right3) (by simp [choices, hwin])
      let a₁ := (delimit (payload r x)).reverse ++ a
      let a₂ := (delimit (payload r y)).reverse ++ a₁
      let a₃ := (delimit (payload r z)).reverse ++ a₂
      obtain ⟨v₁, h₁⟩ := one_child true .swap2 row x m s i r a o true hx
      obtain ⟨v₂, h₂⟩ := one_child true .left3 row y m s i r a₁ o v₁ hy
      obtain ⟨v₃, h₃⟩ := one_child true .right3 row z m s i r a₂ o v₂ hz
      have hlast := bump m s w i r a₃ o v₃
      simp only [hwin, onWindow, Option.getD_some] at hp
      have hr := ((((hp.trans h₁).trans h₂).trans h₃).trans hlast).mono
        (B' := positionCost w.length r) (by unfold positionCost; dsimp only [w]; omega)
      refine ⟨v₃, ?_⟩
      simpa [framedAt, rowsAt, choices, hwin, hx, hy, hz, a₁, a₂, a₃,
        List.reverse_append, List.append_assoc] using hr

private theorem scan_all (m s : List Bool) (row : List ℕ) (i r : ℕ) (a o : List Bool) (v : Bool)
    (hm : i + s.length = row.length) :
    let w := bitEncode row
    RunLe prog (positionCost w.length r * s.length + 1)
      ⟨some .loop, v, st m s w i r a o []⟩
      ⟨some .finish, false,
        st m [] w (i + s.length) r ((framed row i s r).reverse ++ a) o []⟩ := by
  induction s generalizing i a v with
  | nil => exact (Run.single rfl).le le_rfl
  | cons b s ih =>
    obtain ⟨v', h₁⟩ := position m b s row i r a o v hm
    have h₂ := ih (i + 1) ((framedAt row i (b :: s) r).reverse ++ a) v' (by simp at hm; omega)
    have hr := h₁.trans h₂
    rw [framed_cons, List.reverse_append, List.append_assoc]
    rw [show i + (b :: s).length = i + 1 + s.length by simp; omega]
    refine hr.mono ?_
    rw [List.length_cons, Nat.mul_succ]
    omega

private theorem finish_all (m w a o : List Bool) (i r : ℕ) (v : Bool) :
    RunLe prog (a.length + i + 2) ⟨some .finish, v, st m [] w i r a o []⟩
      ⟨some .done, false, initial m w r (a.reverse ++ o)⟩ := by
  obtain ⟨v', hr⟩ := move_run (M := prog) (a := reverseOutput) (b := K.output)
    (self := .finish) (next := .clean) rfl (by decide) (st m [] w i r a o []) v
  have he : update (update (st m [] w i r a o []) reverseOutput []) .output (a.reverse ++ o) =
      st m [] w i r [] (a.reverse ++ o) [] := by
    funext k
    cases k with
    | frame j => cases j <;> rfl
    | mask | scan | temp | output | move j => rfl
  change RunLe prog (a.length + 1) _
    ⟨some .clean, v', update (update (st m [] w i r a o []) reverseOutput []) .output
      (a.reverse ++ o)⟩ at hr
  rw [he] at hr
  have hc := ClosestValidityTools.clear_run (M := prog) (a := index)
    (self := .clean) (next := .done) rfl (st m [] w i r [] (a.reverse ++ o) []) v'
  have he' : update (st m [] w i r [] (a.reverse ++ o) []) index [] =
      initial m w r (a.reverse ++ o) := by
    funext k
    cases k with
    | move j => cases j <;> rfl
    | mask | scan | temp | output | frame j => rfl
  rw [he'] at hc
  have hl : (st m [] w i r [] (a.reverse ++ o) [] index).length = i := by
    change (cnt true i).length = i
    simp
  rw [hl] at hc
  exact (hr.trans hc).mono (by omega)

/- Polynomial bound in the canonical row bit length, mask length and unary child budget. -/
def bound (w n r : ℕ) : ℕ :=
  2 * n + 2 + (positionCost w r * n + 1) + (3 * n * (4 * w + 2 * r + 3) + n + 2)

/- Enumerate all allowed children in ascending mask-position and swap/left/right order. The
machine preserves all three input stacks and clears scratch. It prepends exactly the worklist word
of the children to any earlier output suffix. -/
theorem run (m : List Bool) (row : List ℕ) (r : ℕ) (o : List Bool) (v : Bool)
    (hm : m.length = row.length) :
    let w := bitEncode row
    RunLe prog (bound w.length m.length r) ⟨some .copy, v, initial m w r o⟩
      ⟨some .done, false, initial m w r (framed row 0 m r ++ o)⟩ := by
  let w := bitEncode row
  have h₁ := copy_mask m w o r v
  have h₂ := scan_all m m row 0 r [] o false (by simpa using hm)
  simp only [Nat.zero_add, List.append_nil] at h₂
  have h₃ := finish_all m w (framed row 0 m r).reverse o m.length r false
  simp only [List.reverse_reverse, List.length_reverse] at h₃
  have hl : (framed row 0 m r).length ≤ 3 * m.length * (4 * w.length + 2 * r + 3) :=
    framed_length_le row 0 m r
  refine ((h₁.trans h₂).trans h₃).mono ?_
  unfold bound
  dsimp only [w] at hl ⊢
  omega

/- Callable child generation preserves all caller stacks outside its workspace. -/
theorem run_embedded {J L : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → L) {M : L → TM2.Stmt Γ L Bool}
    (he : Embeds E φ prog M) (m : List Bool) (row : List ℕ) (r : ℕ) (o : List Bool)
    (v : Bool) (hm : m.length = row.length) (S : ∀ j, List (Γ j))
    (hs : Agree E (initial m (bitEncode row) r o) S) :
    let w := bitEncode row
    ∃ T, RunLe M (bound w.length m.length r) ⟨some (φ .copy), v, S⟩
      ⟨some (φ .done), false, T⟩ ∧ Frame E S T ∧
      Agree E (initial m w r (framed row 0 m r ++ o)) T := by
  obtain ⟨T, hr, ha, hf⟩ := runLe_embed φ he (run m row r o v hm) hs
  exact ⟨T, hr, hf, ha⟩

end Cslib.Complexity.ClosestShortChildren
