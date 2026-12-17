/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentCols
public import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentPos
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatMachine
public import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Tactic.Linarith

/-!
# The verifier machine for k-Flow Weight Assignment

The machine reads two bit strings `X` and `W`. It decodes `X` frame by frame into sixteen
columns and `W` into nine columns, each with the list decoder `ListNatMachine` writing the
canonical encoding of the column onto the stack where a phase reads it (`colX`, `colW`), and
rejects unless both decode as lists of lists of naturals with exactly that many entries. It then
runs the walk, position, arc and flow phases, each embedded on its own stacks, and accepts when
all four accept. `full_run` says it halts at `yes` exactly when `colsOk X W` holds, within a
polynomial number of steps.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Top

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF

/- The stacks: the inputs, a read buffer, the stacks of the list decoder, and the stacks of the
four phases. -/
inductive TK | X | W | Q | LI | LA | NK (k : NormalizeMachine.K) | WK (k : Walk.K) | PK (k : Pos.K)
  | AK (k : Arcs.K) | FK (k : Flows.K) | D
  deriving DecidableEq

/- Every stack is named by a small sum type. -/
def tkOf : (Fin 6 ⊕ NormalizeMachine.K ⊕ Walk.K ⊕ Pos.K ⊕ Arcs.K ⊕ Flows.K) → TK
  | .inl i => match i with | 0 => .X | 1 => .W | 2 => .Q | 3 => .LI | 4 => .LA | _ => .D
  | .inr (.inl k) => .NK k
  | .inr (.inr (.inl k)) => .WK k
  | .inr (.inr (.inr (.inl k))) => .PK k
  | .inr (.inr (.inr (.inr (.inl k)))) => .AK k
  | .inr (.inr (.inr (.inr (.inr k)))) => .FK k

instance : Fintype TK :=
  Fintype.ofSurjective tkOf fun k => by
    cases k with
    | X => exact ⟨.inl 0, rfl⟩
    | W => exact ⟨.inl 1, rfl⟩
    | Q => exact ⟨.inl 2, rfl⟩
    | LI => exact ⟨.inl 3, rfl⟩
    | LA => exact ⟨.inl 4, rfl⟩
    | D => exact ⟨.inl 5, rfl⟩
    | NK k => exact ⟨.inr (.inl k), rfl⟩
    | WK k => exact ⟨.inr (.inr (.inl k)), rfl⟩
    | PK k => exact ⟨.inr (.inr (.inr (.inl k))), rfl⟩
    | AK k => exact ⟨.inr (.inr (.inr (.inr (.inl k)))), rfl⟩
    | FK k => exact ⟨.inr (.inr (.inr (.inr (.inr k)))), rfl⟩

/- The labels. The decoding labels carry the side (`true` for `X`, `false` for `W`) and the
column. -/
inductive TL | rd (b : Bool) (i : Fin 16) | mv (b : Bool) (i : Fin 16)
  | ln (b : Bool) (i : Fin 16) (l : ListNatMachine.Lab) | fin (b : Bool)
  | wk (l : Walk.Lab) | pk (l : Pos.Lab) | ak (l : Arcs.Lab) | fk (l : Flows.Lab) | yes | no
  deriving DecidableEq

/- Every label is named by a small sum type. -/
def tlOf : ((Bool × Fin 16) ⊕ (Bool × Fin 16) ⊕ (Bool × Fin 16 × ListNatMachine.Lab) ⊕ Bool ⊕
    Walk.Lab ⊕ Pos.Lab ⊕ Arcs.Lab ⊕ Flows.Lab ⊕ Bool) → TL
  | .inl q => .rd q.1 q.2
  | .inr (.inl q) => .mv q.1 q.2
  | .inr (.inr (.inl q)) => .ln q.1 q.2.1 q.2.2
  | .inr (.inr (.inr (.inl b))) => .fin b
  | .inr (.inr (.inr (.inr (.inl l)))) => .wk l
  | .inr (.inr (.inr (.inr (.inr (.inl l))))) => .pk l
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))) => .ak l
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))) => .fk l
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr b))))))) => if b then .yes else .no

instance : Fintype TL :=
  Fintype.ofSurjective tlOf fun l => by
    cases l with
    | rd b i => exact ⟨.inl (b, i), rfl⟩
    | mv b i => exact ⟨.inr (.inl (b, i)), rfl⟩
    | ln b i l => exact ⟨.inr (.inr (.inl (b, i, l))), rfl⟩
    | fin b => exact ⟨.inr (.inr (.inr (.inl b))), rfl⟩
    | wk l => exact ⟨.inr (.inr (.inr (.inr (.inl l)))), rfl⟩
    | pk l => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl l))))), rfl⟩
    | ak l => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))), rfl⟩
    | fk l => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))), rfl⟩
    | yes => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr true))))))), rfl⟩
    | no => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr false))))))), rfl⟩

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Kit
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification

/- The number of columns on each side. -/
def nCols (b : Bool) : ℕ := if b then 16 else 9

/- The input stack of each side. -/
def inp (b : Bool) : TK := if b then .X else .W

/- The stack each instance column is written to. -/
def colX : Fin 16 → TK :=
  ![.WK .S, .WK .T, .WK .E, .WK .F, .PK .U, .PK .P, .AK .S, .AK .T, .AK .U, .AK .V, .AK .IU,
    .AK .IV, .FK .U, .FK .V, .FK .C, .FK .P]

/- The stack each certificate column is written to; columns past the ninth are unused. -/
def colW : Fin 16 → TK :=
  ![.WK .W, .WK .U, .WK .V, .AK .R, .AK .RH, .AK .IR, .FK .W, .FK .EU, .FK .EV, .D, .D, .D, .D,
    .D, .D, .D]

/- The column stacks of each side. -/
def col (b : Bool) (i : Fin 16) : TK := if b then colX i else colW i

theorem col_ne (b : Bool) (i : Fin 16) :
    col b i ≠ .X ∧ col b i ≠ .W ∧ col b i ≠ .Q ∧ col b i ≠ .LI ∧ col b i ≠ .LA ∧
      ∀ k, col b i ≠ .NK k := by
  cases b <;> fin_cases i <;> simp [col, colX, colW]

/- The list decoder of column `i` of side `b`. -/
def lnE (b : Bool) (i : Fin 16) :
    SEmb (fun _ : ListNatMachine.K => Bool) (fun _ : TK => Bool) where
  e | .input => .LI | .acc => .LA | .output => col b i | .nat k => .NK k
  inj x y h := by
    have hc := col_ne b i
    rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | y <;> simp_all [eq_comm]
  ι _ := Equiv.refl Bool

/- Where decoding goes after column `i` of side `b`. -/
def next (b : Bool) (i : Fin 16) : TL :=
  if h : i.1 + 1 < nCols b then .rd b ⟨i.1 + 1, by unfold nCols at h; split at h <;> omega⟩
  else .fin b

/- The label map of the list decoder of column `i` of side `b`. -/
def lnL (b : Bool) (i : Fin 16) : ListNatMachine.Lab → TL
  | .good => next b i
  | .bad => .no
  | l => .ln b i l

/- The walk phase runs on the `WK` stacks. -/
def wkE : SEmb (fun _ : Walk.K => Bool) (fun _ : TK => Bool) where
  e := TK.WK
  inj _ _ h := TK.WK.inj h
  ι _ := Equiv.refl Bool

/- The position phase runs on the `PK` stacks. -/
def pkE : SEmb (fun _ : Pos.K => Bool) (fun _ : TK => Bool) where
  e := TK.PK
  inj _ _ h := TK.PK.inj h
  ι _ := Equiv.refl Bool

/- The arc phase runs on the `AK` stacks. -/
def akE : SEmb (fun _ : Arcs.K => Bool) (fun _ : TK => Bool) where
  e := TK.AK
  inj _ _ h := TK.AK.inj h
  ι _ := Equiv.refl Bool

/- The flow phase runs on the `FK` stacks. -/
def fkE : SEmb (fun _ : Flows.K => Bool) (fun _ : TK => Bool) where
  e := TK.FK
  inj _ _ h := TK.FK.inj h
  ι _ := Equiv.refl Bool

/- The label map of the walk phase. -/
def wkL : Walk.Lab → TL | .yes => .pk .c0 | .no => .no | l => .wk l
/- The label map of the position phase. -/
def pkL : Pos.Lab → TL | .yes => .ak .st0 | .no => .no | l => .pk l
/- The label map of the arc phase. -/
def akL : Arcs.Lab → TL | .yes => .fk .o0 | .no => .no | l => .ak l
/- The label map of the flow phase. -/
def fkL : Flows.Lab → TL | .yes => .yes | .no => .no | l => .fk l

/- The verifier program. -/
def prog : TL → TM2.Stmt (fun _ : TK => Bool) TL Bool
  | .rd b i => readB (inp b) .Q (.rd b i) (.mv b i) .no
  | .mv b i => moveAll .Q .LI (.mv b i) (.ln b i .loop)
  | .ln b i l => mapS (lnE b i) (lnL b i) (ListNatMachine.prog l)
  | .fin b => peekB (inp b) .no .no (if b then .rd false 0 else .wk .st0)
  | .wk l => mapS wkE wkL (Walk.prog l)
  | .pk l => mapS pkE pkL (Pos.prog l)
  | .ak l => mapS akE akL (Arcs.prog l)
  | .fk l => mapS fkE fkL (Flows.prog l)
  | .yes | .no => .halt

theorem embeds_ln (b : Bool) (i : Fin 16) :
    Embeds (lnE b i) (lnL b i) ListNatMachine.prog prog := by
  intro l; cases l with
  | good | bad => exact Or.inr rfl
  | _ => exact Or.inl rfl

theorem embeds_wk : Embeds wkE wkL Walk.prog prog := by
  intro l; cases l with
  | yes | no => exact Or.inr rfl
  | _ => exact Or.inl rfl

theorem embeds_pk : Embeds pkE pkL Pos.prog prog := by
  intro l; cases l with
  | yes | no => exact Or.inr rfl
  | _ => exact Or.inl rfl

theorem embeds_ak : Embeds akE akL Arcs.prog prog := by
  intro l; cases l with
  | yes | no => exact Or.inr rfl
  | _ => exact Or.inl rfl

theorem embeds_fk : Embeds fkE fkL Flows.prog prog := by
  intro l; cases l with
  | yes | no => exact Or.inr rfl
  | _ => exact Or.inl rfl

/-! ## Decoding -/

/- The stacks with the inputs `xin` and `win`, the columns `c true` (instance) and `c false`
(certificate) on their phase stacks, and every other stack empty. -/
def tst (xin win : List Bool) (c : Bool → Fin 16 → List Bool) : TK → List Bool
  | .X => xin | .W => win
  | .WK .S => c true 0 | .WK .T => c true 1 | .WK .E => c true 2 | .WK .F => c true 3
  | .WK .W => c false 0 | .WK .U => c false 1 | .WK .V => c false 2
  | .PK .U => c true 4 | .PK .P => c true 5
  | .AK .S => c true 6 | .AK .T => c true 7 | .AK .U => c true 8 | .AK .V => c true 9
  | .AK .IU => c true 10 | .AK .IV => c true 11
  | .AK .R => c false 3 | .AK .RH => c false 4 | .AK .IR => c false 5
  | .FK .U => c true 12 | .FK .V => c true 13 | .FK .C => c true 14 | .FK .P => c true 15
  | .FK .W => c false 6 | .FK .EU => c false 7 | .FK .EV => c false 8
  | _ => []

theorem tst_col (xin win : List Bool) (c : Bool → Fin 16 → List Bool) (b : Bool) (i : Fin 16)
    (hi : i.1 < nCols b) : tst xin win c (col b i) = c b i := by
  cases b <;> fin_cases i <;> simp [nCols] at hi ⊢ <;> rfl

theorem tst_inp (xin win : List Bool) (c : Bool → Fin 16 → List Bool) (b : Bool) :
    tst xin win c (inp b) = if b then xin else win := by
  cases b <;> rfl

theorem col_inj (b : Bool) {i j : Fin 16} (hi : i.1 < nCols b) (hj : j.1 < nCols b)
    (h : col b i = col b j) : i = j := by
  cases b <;> fin_cases i <;> fin_cases j <;> simp_all [nCols, col, colX, colW]

/- The stacks after decoding column `i` of side `b` as `as`, with the rest `r` of the input. -/
def tstAfter (b : Bool) (i : Fin 16) (r : List Bool) (as : List ℕ) (xin win : List Bool)
    (c : Bool → Fin 16 → List Bool) : TK → List Bool :=
  tst (if b then r else xin) (if b then win else r)
    (Function.update c b (Function.update (c b) i (bitEncode as)))

theorem decoder_agree (b : Bool) (i : Fin 16) (hi : i.1 < nCols b) (xin win : List Bool)
    (c : Bool → Fin 16 → List Bool) (hc : c b i = []) (p : List Bool) :
    Agree (lnE b i) (ListNatMachine.st p [] [] (NormalizeMachine.st [] [] []))
      (update (tst xin win c) .LI p) := by
  intro k
  rcases k with _ | _ | _ | k
  · simp [lnE, ListNatMachine.st]
  · simp [lnE, ListNatMachine.st, tst]
  · have := (col_ne b i).2.2.2.1
    simp only [lnE, ListNatMachine.st, update_of_ne this, tst_col xin win c b i hi, hc]
    rfl
  · cases k <;> simp [lnE, ListNatMachine.st, NormalizeMachine.st, tst]

theorem read_move (b : Bool) (i : Fin 16) (xin win : List Bool) (c : Bool → Fin 16 → List Bool)
    (p r : List Bool) (hin : (if b then xin else win) = delimit p ++ r) (v : Bool) :
    ∃ v', RunLe prog (2 * p.length + 2) ⟨some (.rd b i), v, tst xin win c⟩
      ⟨some (.ln b i .loop), v', update (tst (if b then r else xin) (if b then win else r) c) .LI
        p⟩ := by
  have h₁ := readB_rch (M := prog) (self := .rd b i) (good := .mv b i) (bad := .no) rfl
    (by cases b <;> decide) (S := tst xin win c) (q := p) (rest := r)
    (by rw [tst_inp]; exact hin)
  have h₂ := moveAll_rch (M := prog) (self := .mv b i) (next := .ln b i .loop) rfl (by decide)
    (update (update (tst xin win c) (inp b) r) .Q (p.reverse ++ tst xin win c .Q))
  obtain ⟨v', hr⟩ := (h₁.trans h₂) v
  refine ⟨v', ?_⟩
  have h := hr.mono (B' := 2 * p.length + 2) (by simp [tst]; omega)
  have e : update (update (update (update (tst xin win c) (inp b) r) .Q
      (p.reverse ++ tst xin win c .Q)) .Q []) .LI ((update (update (tst xin win c) (inp b) r) .Q
        (p.reverse ++ tst xin win c .Q) .Q).reverse ++ update (update (tst xin win c) (inp b) r)
          .Q (p.reverse ++ tst xin win c .Q) .LI) =
      update (tst (if b then r else xin) (if b then win else r) c) .LI p := by
    funext k
    cases b <;> cases k <;> (try rename_i k; cases k) <;> simp [tst, inp]
  rw [e] at h
  exact h

/- The column held by each stack, if any. -/
def pos : TK → Option (Bool × Fin 16)
  | .WK .S => some (true, 0) | .WK .T => some (true, 1) | .WK .E => some (true, 2)
  | .WK .F => some (true, 3) | .WK .W => some (false, 0) | .WK .U => some (false, 1)
  | .WK .V => some (false, 2) | .PK .U => some (true, 4) | .PK .P => some (true, 5)
  | .AK .S => some (true, 6) | .AK .T => some (true, 7) | .AK .U => some (true, 8)
  | .AK .V => some (true, 9) | .AK .IU => some (true, 10) | .AK .IV => some (true, 11)
  | .AK .R => some (false, 3) | .AK .RH => some (false, 4) | .AK .IR => some (false, 5)
  | .FK .U => some (true, 12) | .FK .V => some (true, 13) | .FK .C => some (true, 14)
  | .FK .P => some (true, 15) | .FK .W => some (false, 6) | .FK .EU => some (false, 7)
  | .FK .EV => some (false, 8)
  | _ => none

theorem tst_eq (xin win : List Bool) (c : Bool → Fin 16 → List Bool) (k : TK) :
    tst xin win c k = if k = .X then xin else if k = .W then win else
      match pos k with | some q => c q.1 q.2 | none => [] := by
  cases k <;> (try rename_i k; cases k) <;> rfl

theorem pos_spec {k : TK} {q : Bool × Fin 16} (h : pos k = some q) :
    col q.1 q.2 = k ∧ q.2.1 < nCols q.1 := by
  cases k <;> (try rename_i k; cases k) <;>
    simp only [pos, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> decide

theorem tst_update_ne (xin win : List Bool) (c : Bool → Fin 16 → List Bool) (b : Bool)
    (i : Fin 16) (v : List Bool) {k : TK} (hk : k ≠ col b i) :
    tst xin win (Function.update c b (Function.update (c b) i v)) k = tst xin win c k := by
  rw [tst_eq, tst_eq]
  split_ifs
  · rfl
  · rfl
  · cases h : pos k with
    | none => rfl
    | some q =>
      obtain ⟨hq, -⟩ := pos_spec h
      simp only
      by_cases hb : q.1 = b
      · have hi : q.2 ≠ i := by
          rintro hi; apply hk; rw [← hq, hb, hi]
        rw [hb, Function.update_self, Function.update_of_ne hi]
      · rw [Function.update_of_ne hb]

theorem frame_ok (b : Bool) (i : Fin 16) {k : TK} (h₁ : k ≠ col b i) (h₂ : k ≠ .LI)
    (h₃ : k ≠ .LA) (h₄ : ∀ k', k ≠ .NK k') : ∀ j, (lnE b i).e j ≠ k := by
  intro j
  rcases j with _ | _ | _ | j
  · exact Ne.symm h₂
  · exact Ne.symm h₃
  · exact Ne.symm h₁
  · exact Ne.symm (h₄ j)

/- **Decoding one column.** From `rd b i`, with the frame `p` on top of the input of side `b`,
the machine decodes `p` with the list decoder: if `p` decodes as `as`, it reaches `next b i` with
the column written; otherwise it reaches `no`. -/
theorem col_step (b : Bool) (i : Fin 16) (hi : i.1 < nCols b) (xin win : List Bool)
    (c : Bool → Fin 16 → List Bool) (hc : c b i = []) (p r : List Bool)
    (hin : (if b then xin else win) = delimit p ++ r) (v : Bool) :
    (bitDecode (α := List ℕ) p = none →
      ∃ v' T, RunLe prog (13 * p.length + 4) ⟨some (.rd b i), v, tst xin win c⟩
        ⟨some .no, v', T⟩) ∧
    ∀ as, bitDecode (α := List ℕ) p = some as →
      ∃ v', RunLe prog (13 * p.length + 4) ⟨some (.rd b i), v, tst xin win c⟩
        ⟨some (next b i), v', tstAfter b i r as xin win c⟩ := by
  obtain ⟨v₁, r₁⟩ := read_move b i xin win c p r hin v
  have ag := decoder_agree b i hi (if b then r else xin) (if b then win else r) c hc p
  obtain ⟨v₂, T, r₂, hf, ha⟩ := ListNatMachine.run_embedded (lnE b i) (lnL b i) (embeds_ln b i) p
    v₁ _ ag
  have hB : 2 * p.length + 2 + (11 * p.length + 2) ≤ 13 * p.length + 4 := by omega
  constructor
  · intro hp
    rw [hp] at r₂
    exact ⟨v₂, T, (r₁.trans r₂).mono hB⟩
  · intro as hp
    rw [hp] at r₂
    have ha := ha as hp
    have hT : T = tstAfter b i r as xin win c := by
      funext k
      by_cases h₁ : k = col b i
      · subst h₁
        have := ha .output
        simp only [lnE, ListNatMachine.st] at this
        rw [this, tstAfter, tst_col _ _ _ b i hi]
        simp
      · rcases k with _ | _ | _ | _ | _ | k | k | k | k | k | _
        · rw [hf _ (frame_ok b i h₁ (by simp) (by simp) (by simp)), tstAfter,
            tst_update_ne _ _ _ b i _ h₁]
          simp [tst]
        · rw [hf _ (frame_ok b i h₁ (by simp) (by simp) (by simp)), tstAfter,
            tst_update_ne _ _ _ b i _ h₁]
          simp [tst]
        · rw [hf _ (frame_ok b i h₁ (by simp) (by simp) (by simp)), tstAfter,
            tst_update_ne _ _ _ b i _ h₁]
          simp [tst]
        · simpa [lnE, ListNatMachine.st, tstAfter, tst] using ha .input
        · simpa [lnE, ListNatMachine.st, tstAfter, tst] using ha .acc
        · cases k <;> simpa [lnE, ListNatMachine.st, NormalizeMachine.st, tstAfter, tst] using
            ha (.nat _)
        all_goals
          rw [hf _ (frame_ok b i h₁ (by simp) (by simp) (by simp)), tstAfter,
            tst_update_ne _ _ _ b i _ h₁]
          simp [tst]
    rw [hT] at r₂
    exact ⟨v₂, (r₁.trans r₂).mono hB⟩

/- A missing or malformed frame on the input of side `b` sends `rd b i` to `no`. -/
theorem col_none (b : Bool) (i : Fin 16) (xin win : List Bool) (c : Bool → Fin 16 → List Bool)
    (hin : undelimit (if b then xin else win) = none) (v : Bool) :
    ∃ v' T, RunLe prog ((if b then xin else win).length + 1)
      ⟨some (.rd b i), v, tst xin win c⟩ ⟨some .no, v', T⟩ :=
  Block.run_none (M := prog) (a := inp b) (b := .Q) (self := .rd b i) (good := .mv b i)
    (bad := .no) rfl (by cases b <;> decide) id (fun _ => rfl) _ v _
    (by rw [tst_inp]; simp) hin

/-! ## The decoding loop -/

/- The decoding of a bit string as exactly `k` columns. -/
def decN (k : ℕ) (x : List Bool) : Option (List (List ℕ)) :=
  match bitDecode (α := List (List ℕ)) x with
  | some ds => if ds.length = k then some ds else none
  | none => none

theorem decN_delimit (k : ℕ) (p r : List Bool) :
    decN (k + 1) (delimit p ++ r) =
      (bitDecode (α := List ℕ) p).bind fun a => (decN k r).map (a :: ·) := by
  unfold decN
  rw [decode_list_delimit]
  cases bitDecode (α := List ℕ) p with
  | none => rfl
  | some a =>
    cases bitDecode (α := List (List ℕ)) r with
    | none => rfl
    | some ds => by_cases h : ds.length = k <;> simp [h]

theorem decN_none_frame (k : ℕ) {x : List Bool} (h : undelimit x = none) :
    decN (k + 1) x = none := by
  by_cases hx : x = []
  · subst hx; rfl
  · unfold decN; rw [decode_list_none_of_undelimit_none hx h]

theorem decN_zero (x : List Bool) : decN 0 x = if x = [] then some [] else none := by
  by_cases hx : x = []
  · subst hx; rfl
  · simp only [hx, ite_false]
    cases hu : undelimit x with
    | none => unfold decN; rw [decode_list_none_of_undelimit_none hx hu]
    | some pr =>
      obtain ⟨p, r⟩ := pr
      obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
      unfold decN
      rw [decode_list_delimit]
      cases bitDecode (α := List ℕ) p with
      | none => rfl
      | some a => cases bitDecode (α := List (List ℕ)) r <;> simp

/- The label decoding column `i` of side `b`, or the final check past the last column. -/
def lab (b : Bool) (i : ℕ) : TL :=
  if h : i < nCols b then .rd b ⟨i, by unfold nCols at h; split at h <;> omega⟩ else .fin b

theorem next_eq (b : Bool) (i : Fin 16) : next b i = lab b (i.1 + 1) := rfl

/- Where the machine goes once side `b` is decoded. -/
def after (b : Bool) : TL := if b then .rd false 0 else .wk .st0

/- The columns after writing `ds` from column `i` of side `b` on. -/
def fillC (b : Bool) (i : ℕ) (ds : List (List ℕ)) (c : Bool → Fin 16 → List Bool) :
    Bool → Fin 16 → List Bool :=
  Function.update c b fun j =>
    if i ≤ j.1 ∧ j.1 < i + ds.length then bitEncode (ds.getD (j.1 - i) []) else c b j

theorem fillC_nil (b : Bool) (i : ℕ) (c : Bool → Fin 16 → List Bool) : fillC b i [] c = c := by
  unfold fillC
  have : (fun j : Fin 16 => if i ≤ j.1 ∧ j.1 < i + ([] : List (List ℕ)).length then
      bitEncode (([] : List (List ℕ)).getD (j.1 - i) []) else c b j) = c b := by
    funext j; simp only [List.length_nil, Nat.add_zero]; split_ifs with h
    · omega
    · rfl
  rw [this, Function.update_eq_self]

theorem fillC_cons (b : Bool) (i : ℕ) (hi : i < 16) (a : List ℕ) (ds : List (List ℕ))
    (c : Bool → Fin 16 → List Bool) :
    fillC b (i + 1) ds (Function.update c b (Function.update (c b) ⟨i, hi⟩ (bitEncode a))) =
      fillC b i (a :: ds) c := by
  funext b' j
  unfold fillC
  by_cases hb : b' = b
  · subst hb
    simp only [Function.update_self, List.length_cons]
    by_cases h : j.1 = i
    · have hj : j = ⟨i, hi⟩ := Fin.ext h
      subst hj
      simp
    · have hj : j ≠ ⟨i, hi⟩ := fun e => h (by rw [e])
      rw [Function.update_of_ne hj]
      by_cases h₂ : i + 1 ≤ j.1 ∧ j.1 < i + 1 + ds.length
      · have h₃ : i ≤ j.1 ∧ j.1 < i + (ds.length + 1) := by omega
        simp only [h₂, h₃]
        obtain ⟨m, hm⟩ : ∃ m, j.1 - i = m + 1 := ⟨j.1 - i - 1, by omega⟩
        rw [hm, show j.1 - (i + 1) = m by omega]
        rfl
      · have h₃ : ¬ (i ≤ j.1 ∧ j.1 < i + (ds.length + 1)) := by omega
        simp only [h₂, h₃, ↓reduceIte]
  · simp only [Function.update_of_ne hb]

/- **The decoding loop of one side.** From column `i`, with `k` columns left to decode, the
machine reaches `no` when the input of side `b` does not decode as exactly `k` columns, and
otherwise the next stage with the columns written. -/
theorem dec_loop (b : Bool) : ∀ (k i : ℕ), i + k = nCols b → ∀ (xin win : List Bool)
    (c : Bool → Fin 16 → List Bool), (∀ j : Fin 16, i ≤ j.1 → c b j = []) → ∀ v : Bool,
    (decN k (if b then xin else win) = none → ∃ v' T,
      RunLe prog (k * (13 * (if b then xin else win).length + 5) + 1)
        ⟨some (lab b i), v, tst xin win c⟩ ⟨some .no, v', T⟩) ∧
    ∀ ds, decN k (if b then xin else win) = some ds → ∃ v',
      RunLe prog (k * (13 * (if b then xin else win).length + 5) + 1)
        ⟨some (lab b i), v, tst xin win c⟩
        ⟨some (after b), v', tst (if b then [] else xin) (if b then win else []) (fillC b i ds c)⟩
  | 0, i, hik, xin, win, c, hc, v => by
      have hl : lab b i = .fin b := by simp [lab, show ¬ i < nCols b by omega]
      rw [hl]
      have hp := peekB_rch (M := prog) (self := .fin b) rfl (tst xin win c)
      rw [tst_inp] at hp
      obtain ⟨v', r⟩ := hp v
      rw [decN_zero]
      by_cases hx : (if b then xin else win) = []
      · simp only [hx, ite_true, Option.some_inj, reduceCtorEq, IsEmpty.forall_iff,
          true_and]
        rw [hx] at r
        intro ds hds
        subst hds
        refine ⟨v', r.mono (B' := 0 * (13 * ([] : List Bool).length + 5) + 1) (by simp)
          |> fun h => ?_⟩
        rw [fillC_nil]
        have : tst (if b then [] else xin) (if b then win else []) c = tst xin win c := by
          cases b <;> simp_all
        rw [this]
        exact h
      · simp only [hx, ite_false, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true,
          forall_const]
        obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hx
        rw [hy] at r
        refine ⟨v', tst xin win c, r.mono
          (B' := 0 * (13 * (y :: ys).length + 5) + 1) (by simp) |> fun h => ?_⟩
        cases y <;> simpa using h
  | k + 1, i, hik, xin, win, c, hc, v => by
      have hi : i < nCols b := by omega
      have hi16 : i < 16 := by unfold nCols at hi; split at hi <;> omega
      have hl : lab b i = .rd b ⟨i, hi16⟩ := by simp [lab, hi]
      rw [hl]
      set inS := if b then xin else win with hinS
      cases hu : undelimit inS with
      | none =>
        rw [decN_none_frame k hu]
        refine ⟨fun _ => ?_, fun ds h => absurd h (by simp)⟩
        obtain ⟨v', T, r⟩ := col_none b ⟨i, hi16⟩ xin win c hu v
        exact ⟨v', T, r.mono (by nlinarith)⟩
      | some pr =>
        obtain ⟨p, r⟩ := pr
        have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
        have hlen : inS.length = 2 * p.length + 1 + r.length := by
          rw [hx, List.length_append, length_delimit]
        have hc0 : c b ⟨i, hi16⟩ = [] := hc _ le_rfl
        obtain ⟨cs₁, cs₂⟩ := col_step b ⟨i, hi16⟩ hi xin win c hc0 p r hx v
        rw [hx, decN_delimit]
        cases hp : bitDecode (α := List ℕ) p with
        | none =>
          refine ⟨fun _ => ?_, fun ds h => absurd h (by simp)⟩
          obtain ⟨v', T, r₁⟩ := cs₁ hp
          exact ⟨v', T, r₁.mono (by rw [← hx, hlen]; nlinarith)⟩
        | some a =>
          obtain ⟨v₁, r₁⟩ := cs₂ a hp
          rw [next_eq] at r₁
          set c' := Function.update c b (Function.update (c b) ⟨i, hi16⟩ (bitEncode a))
          have hc' : ∀ j : Fin 16, i + 1 ≤ j.1 → c' b j = [] := by
            intro j hj
            simp only [c', Function.update_self]
            rw [Function.update_of_ne (by intro e; rw [e] at hj; simp at hj)]
            exact hc j (by omega)
          have ih := dec_loop b k (i + 1) (by omega) (if b then r else xin) (if b then win else r)
            c' hc' v₁
          have hin' : (if b then (if b then r else xin) else (if b then win else r)) = r := by
            cases b <;> rfl
          rw [hin'] at ih
          obtain ⟨ih₁, ih₂⟩ := ih
          simp only [Option.bind_some]
          constructor
          · intro h
            cases hd : decN k r with
            | some ds => rw [hd] at h; simp at h
            | none =>
              obtain ⟨v', T, r₂⟩ := ih₁ hd
              refine ⟨v', T, (r₁.trans r₂).mono ?_⟩
              rw [← hx, hlen]; nlinarith
          · intro ds h
            cases hd : decN k r with
            | none => rw [hd] at h; simp at h
            | some ds' =>
              rw [hd] at h
              simp only [Option.map_some, Option.some_inj] at h
              subst h
              obtain ⟨v', r₂⟩ := ih₂ ds' hd
              have hst : tst (if b then [] else (if b then r else xin))
                  (if b then (if b then win else r) else []) (fillC b (i + 1) ds' c') =
                  tst (if b then [] else xin) (if b then win else []) (fillC b i (a :: ds') c) := by
                rw [fillC_cons b i hi16 a ds' c]
                cases b <;> rfl
              rw [hst] at r₂
              refine ⟨v', (r₁.trans r₂).mono ?_⟩
              rw [← hx, hlen]; nlinarith

/-! ## Column lengths and step bounds -/

theorem decN_col_le : ∀ (k : ℕ) (x : List Bool) (ds : List (List ℕ)), decN k x = some ds →
    ∀ j, (bitEncode (ds.getD j [])).length ≤ 3 * x.length
  | 0, x, ds, h, j => by
      rw [decN_zero] at h
      split_ifs at h with hx
      · simp only [Option.some_inj] at h; subst h
        simp [show bitEncode ([] : List ℕ) = [] from rfl]
  | k + 1, x, ds, h, j => by
      cases hu : undelimit x with
      | none => rw [decN_none_frame k hu] at h; simp at h
      | some pr =>
        obtain ⟨p, r⟩ := pr
        obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
        rw [decN_delimit] at h
        cases hp : bitDecode (α := List ℕ) p with
        | none => rw [hp] at h; simp at h
        | some a =>
          rw [hp] at h
          cases hd : decN k r with
          | none => rw [hd] at h; simp at h
          | some ds' =>
            rw [hd] at h
            simp only [Option.bind_some, Option.map_some, Option.some_inj] at h
            subst h
            have hl : (delimit p ++ r).length = 2 * p.length + 1 + r.length := by
              simp [length_delimit]
            cases j with
            | zero =>
              have := decoded_list_nat_encode_length_le hp
              simp only [List.getD_cons_zero]; rw [hl]; omega
            | succ j =>
              have := decN_col_le k r ds' hd j
              simp only [List.getD_cons_succ]; rw [hl]; omega

theorem decN_length {k : ℕ} {x : List Bool} {ds : List (List ℕ)} (h : decN k x = some ds) :
    ds.length = k := by
  unfold decN at h
  split at h
  · split_ifs at h with hl
    · simp only [Option.some_inj] at h; subst h; exact hl
  · simp at h

theorem pow_facts {M : ℕ} (hM : 1 ≤ M) : M ≤ M ^ 3 ∧ M ^ 2 ≤ M ^ 3 := by
  refine ⟨?_, Nat.pow_le_pow_right hM (by norm_num)⟩
  calc M = M ^ 1 := (pow_one M).symm
    _ ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)

theorem walk_bound_le {L M : ℕ} (h : L ≤ 21 * M) (hM : 1 ≤ M) :
    Walk.bound L ≤ 6000 * M ^ 3 := by
  unfold Walk.bound
  have h₁ := Nat.mul_le_mul (show L + 1 ≤ 22 * M by omega) (show 8 * L + 48 ≤ 216 * M by omega)
  have e₁ : 22 * M * (216 * M) = 4752 * M ^ 2 := by ring
  obtain ⟨m₁, m₂⟩ := pow_facts hM
  have : 12 * L + 30 ≤ 282 * M := by omega
  linarith

theorem pos_bound_le {a b M : ℕ} (ha : a ≤ 3 * M) (hb : b ≤ 3 * M) (hM : 1 ≤ M) :
    Pos.bound a b ≤ 1000 * M ^ 3 := by
  unfold Pos.bound
  have h₁ := Nat.mul_le_mul ha (show 4 * a + 11 ≤ 23 * M by omega)
  have h₂ := Nat.mul_le_mul (show b + 1 ≤ 4 * M by omega) (show 6 * b + 13 ≤ 31 * M by omega)
  have e₁ : 3 * M * (23 * M) = 69 * M ^ 2 := by ring
  have e₂ : 4 * M * (31 * M) = 124 * M ^ 2 := by ring
  obtain ⟨m₁, m₂⟩ := pow_facts hM
  linarith

theorem arcs_bound_le {L M : ℕ} (h : L ≤ 27 * M) (hM : 1 ≤ M) :
    Arcs.bound L ≤ 100000 * M ^ 3 := by
  unfold Arcs.bound
  have h₁ := Nat.mul_le_mul (show L + 1 ≤ 28 * M by omega) (show 40 * L + 64 ≤ 1144 * M by omega)
  have e₁ : 28 * M * (1144 * M) = 32032 * M ^ 2 := by ring
  obtain ⟨m₁, m₂⟩ := pow_facts hM
  linarith

theorem flows_bound_le {L M : ℕ} (h : L ≤ 21 * M) (hM : 1 ≤ M) :
    Flows.bound L ≤ 1000000 * M ^ 3 := by
  unfold Flows.bound
  have h₁ : L + 1 ≤ 22 * M := by omega
  have h₂ := Nat.mul_le_mul h₁ (show 60 * L + 60 ≤ 1320 * M by omega)
  have h₃ : (L + 1) * (60 * L + 60) + 20 * L + 34 ≤ 22 * M * (1320 * M) + 454 * M := by omega
  have h₄ := Nat.mul_le_mul h₁ h₃
  have e₁ : 22 * M * (22 * M * (1320 * M) + 454 * M) = 638880 * M ^ 3 + 9988 * M ^ 2 := by ring
  obtain ⟨m₁, m₂⟩ := pow_facts hM
  linarith

/-! ## The full run -/

/- What the machine decides: `X` decodes as sixteen columns, `W` as nine, and the phases accept
them. -/
def colsOk (X W : List Bool) : Bool :=
  match decN 16 X, decN 9 W with
  | some xs, some ws => colsSem xs ws
  | _, _ => false

theorem embed_rch {K' Λ' : Type} [DecidableEq K']
    {M' : Λ' → TM2.Stmt (fun _ : K' => Bool) Λ' Bool}
    (E : SEmb (fun _ : K' => Bool) (fun _ : TK => Bool)) (φ : Λ' → TL)
    (hm : Embeds E φ M' prog) {B : ℕ} {l l' : Λ'} {A A' : K' → List Bool}
    (h : Rch M' B l A l' A') {S : TK → List Bool} (hA : Agree E A S) (v : Bool) :
    ∃ v' T, RunLe prog B ⟨some (φ l), v, S⟩ ⟨some (φ l'), v', T⟩ ∧ Frame E S T := by
  obtain ⟨v', r⟩ := h v
  obtain ⟨T, rT, -, hf⟩ := runLe_embed φ hm r hA
  exact ⟨v', T, rT, hf⟩

/- The columns once both sides are decoded. -/
def cfin (xs ws : List (List ℕ)) : Bool → Fin 16 → List Bool :=
  fillC false 0 ws (fillC true 0 xs fun _ _ => [])

theorem cfin_true (xs ws : List (List ℕ)) (hx : xs.length = 16) (j : Fin 16) :
    cfin xs ws true j = bitEncode (xs.getD j []) := by
  simp [cfin, fillC, hx, j.2]

theorem cfin_false (xs ws : List (List ℕ)) (hw : ws.length = 9) (j : Fin 16) (hj : j.1 < 9) :
    cfin xs ws false j = bitEncode (ws.getD j []) := by
  simp [cfin, fillC, hw, hj]

theorem cfin_false' (xs : List (List ℕ)) (j : Fin 16) :
    fillC true 0 xs (fun _ _ => []) false j = [] := by
  simp [fillC]

/- The step bound of the verifier. -/
noncomputable def bound : Polynomial ℕ := Polynomial.C 2000000 * (Polynomial.X + 1) ^ 3

theorem eval_bound (n : ℕ) : bound.eval n = 2000000 * (n + 1) ^ 3 := by simp [bound]

/- **The four phases.** From the walk phase's start with the decoded columns on their stacks, the
machine reaches `yes` exactly when `colsSem xs ws` holds. -/
theorem phases_run (xs ws : List (List ℕ)) (hx : xs.length = 16) (hw : ws.length = 9) (v : Bool) :
    ∃ v' T, RunLe prog
      (Walk.bound ((bitEncode (xs.getD 0 [])).length + (bitEncode (xs.getD 1 [])).length +
          (bitEncode (xs.getD 2 [])).length + (bitEncode (xs.getD 3 [])).length +
          (bitEncode (ws.getD 0 [])).length + (bitEncode (ws.getD 1 [])).length +
          (bitEncode (ws.getD 2 [])).length) +
        Pos.bound (bitEncode (xs.getD 4 [])).length (bitEncode (xs.getD 5 [])).length +
        Arcs.bound (Arcs.otot (bitEncode (xs.getD 6 [])) (bitEncode (xs.getD 7 [])) (xs.getD 8 [])
          (xs.getD 9 []) (ws.getD 3 []) (ws.getD 4 []) (xs.getD 10 []) (xs.getD 11 [])
          (ws.getD 5 [])) +
        Flows.bound (Flows.otot (xs.getD 12 []) (xs.getD 13 []) (xs.getD 14 []) (xs.getD 15 [])
          (ws.getD 6 []) (ws.getD 7 []) (ws.getD 8 [])))
      ⟨some (.wk .st0), v, tst [] [] (cfin xs ws)⟩
      ⟨some (if colsSem xs ws then .yes else .no), v', T⟩ := by
  set S₁ := tst [] [] (cfin xs ws)
  have ct := cfin_true xs ws hx
  have cf := cfin_false xs ws hw
  -- the walk phase
  obtain ⟨SW, hW⟩ := Walk.run (xs.getD 0 []) (xs.getD 1 []) (xs.getD 2 []) (xs.getD 3 [])
    (ws.getD 0 []) (ws.getD 1 []) (ws.getD 2 [])
  have ag₁ : Agree wkE (Walk.st (bitEncode (xs.getD 0 [])) (bitEncode (xs.getD 1 []))
      (bitEncode (xs.getD 2 [])) (bitEncode (xs.getD 3 [])) (bitEncode (ws.getD 0 []))
      (bitEncode (ws.getD 1 [])) (bitEncode (ws.getD 2 [])) [] [] []) S₁ := by
    intro k
    cases k <;> simp [wkE, Walk.st, S₁, tst, ct, cf]
  obtain ⟨v₁, T₁, r₁, f₁⟩ := embed_rch wkE wkL embeds_wk hW ag₁ v
  have hcs : colsSem xs ws = (Walk.phaseSem (xs.getD 0 []) (xs.getD 1 []) (xs.getD 2 [])
      (xs.getD 3 []) (ws.getD 0 []) (ws.getD 1 []) (ws.getD 2 []) &&
      (xs.getD 5 []).all (· < (xs.getD 4 []).length) &&
      Arcs.phaseSem (xs.getD 6 []) (xs.getD 7 []) (xs.getD 8 []) (xs.getD 9 []) (ws.getD 3 [])
        (ws.getD 4 []) (xs.getD 10 []) (xs.getD 11 []) (ws.getD 5 []) &&
      Flows.phaseSem (xs.getD 12 []) (xs.getD 13 []) (xs.getD 14 []) (xs.getD 15 [])
        (ws.getD 6 []) (ws.getD 7 []) (ws.getD 8 [])) := by
    simp [colsSem, hx, hw, Bool.and_assoc]
  rw [hcs]
  cases hw₁ : Walk.phaseSem (xs.getD 0 []) (xs.getD 1 []) (xs.getD 2 []) (xs.getD 3 [])
      (ws.getD 0 []) (ws.getD 1 []) (ws.getD 2 []) with
  | false =>
    rw [hw₁] at r₁
    exact ⟨v₁, T₁, r₁.mono (by omega)⟩
  | true =>
  rw [hw₁] at r₁
  -- the position phase
  obtain ⟨SP, hP⟩ := Pos.run (xs.getD 4 []) (xs.getD 5 [])
  have ag₂ : Agree pkE (Pos.st (bitEncode (xs.getD 4 [])) (bitEncode (xs.getD 5 [])) [] []) T₁ := by
    intro k
    rw [show pkE.e k = .PK k from rfl, f₁ _ (by intro j; simp [wkE])]
    cases k <;> simp [pkE, Pos.st, S₁, tst, ct]
  obtain ⟨v₂, T₂, r₂, f₂⟩ := embed_rch pkE pkL embeds_pk hP ag₂ v₁
  cases hp₁ : (xs.getD 5 []).all (· < (xs.getD 4 []).length) with
  | false =>
    rw [hp₁] at r₂
    exact ⟨v₂, T₂, (r₁.trans r₂).mono (by simp; omega)⟩
  | true =>
  rw [hp₁] at r₂
  -- the arc phase
  obtain ⟨SA, hA⟩ := Arcs.run (xs.getD 6 []) (xs.getD 7 []) (xs.getD 8 []) (xs.getD 9 [])
    (ws.getD 3 []) (ws.getD 4 []) (xs.getD 10 []) (xs.getD 11 []) (ws.getD 5 [])
  have ag₃ : Agree akE (Arcs.oregs (bitEncode (xs.getD 6 [])) (bitEncode (xs.getD 7 []))
      (xs.getD 8 []) (xs.getD 9 []) (ws.getD 3 []) (ws.getD 4 []) (xs.getD 10 []) (xs.getD 11 [])
      (ws.getD 5 [])).stk T₂ := by
    intro k
    rw [show akE.e k = .AK k from rfl, f₂ _ (by intro j; simp [pkE]),
      f₁ _ (by intro j; simp [wkE])]
    cases k <;> simp [akE, Arcs.oregs, Arcs.Regs.stk, S₁, tst, ct, cf]
  obtain ⟨v₃, T₃, r₃, f₃⟩ := embed_rch akE akL embeds_ak hA ag₃ v₂
  cases ha₁ : Arcs.phaseSem (xs.getD 6 []) (xs.getD 7 []) (xs.getD 8 []) (xs.getD 9 [])
      (ws.getD 3 []) (ws.getD 4 []) (xs.getD 10 []) (xs.getD 11 []) (ws.getD 5 []) with
  | false =>
    rw [ha₁] at r₃
    exact ⟨v₃, T₃, ((r₁.trans r₂).trans r₃).mono (by simp)⟩
  | true =>
  rw [ha₁] at r₃
  -- the flow phase
  obtain ⟨SF, hF⟩ := Flows.run (xs.getD 12 []) (xs.getD 13 []) (xs.getD 14 []) (xs.getD 15 [])
    (ws.getD 6 []) (ws.getD 7 []) (ws.getD 8 [])
  have ag₄ : Agree fkE (Flows.oregs (xs.getD 12 []) (xs.getD 13 []) (xs.getD 14 [])
      (xs.getD 15 []) (ws.getD 6 []) (ws.getD 7 []) (ws.getD 8 []) 0).stk T₃ := by
    intro k
    rw [show fkE.e k = .FK k from rfl, f₃ _ (by intro j; simp [akE]),
      f₂ _ (by intro j; simp [pkE]), f₁ _ (by intro j; simp [wkE])]
    cases k <;> simp [fkE, Flows.oregs, Flows.Regs.stk, S₁, tst, ct, cf,
      show Computability.encodeNat 0 = [] from rfl]
  obtain ⟨v₄, T₄, r₄, -⟩ := embed_rch fkE fkL embeds_fk hF ag₄ v₃
  refine ⟨v₄, T₄, ?_⟩
  cases hf₁ : Flows.phaseSem (xs.getD 12 []) (xs.getD 13 []) (xs.getD 14 []) (xs.getD 15 [])
      (ws.getD 6 []) (ws.getD 7 []) (ws.getD 8 []) <;> rw [hf₁] at r₄ <;>
    exact (((r₁.trans r₂).trans r₃).trans r₄).mono (by simp)

/- **The verifier machine decides `colsOk`.** Started on `X` and `W`, it reaches `yes` exactly
when `colsOk X W` holds, and `no` otherwise, within `bound` of the input length many steps. -/
theorem full_run (x w : List Bool) :
    ∃ v S', RunLe prog (bound.eval (x.length + w.length))
      ⟨some (.rd true 0), false, update (update (fun _ => []) TK.X (x.map id)) TK.W (w.map id)⟩
      ⟨some (if colsOk x w then .yes else .no), v, S'⟩ := by
  set N := x.length + w.length
  have hM : 1 ≤ N + 1 := by omega
  obtain ⟨m₁, m₂⟩ := pow_facts hM
  rw [eval_bound]
  have h0 : update (update (fun _ => ([] : List Bool)) TK.X (x.map id)) TK.W (w.map id) =
      tst x w (fun _ _ => []) := by
    funext k; cases k <;> (try rename_i k; cases k) <;> simp [tst]
  rw [h0]
  have hl0 : (TL.rd true 0 : TL) = lab true 0 := rfl
  rw [hl0]
  obtain ⟨dx₁, dx₂⟩ := dec_loop true 16 0 rfl x w (fun _ _ => []) (fun _ _ => rfl) false
  simp only [ite_true] at dx₁ dx₂
  have bX : 16 * (13 * x.length + 5) + 1 ≤ 300 * (N + 1) := by omega
  cases hX : decN 16 x with
  | none =>
    obtain ⟨v, T, r⟩ := dx₁ hX
    have hc : colsOk x w = false := by simp [colsOk, hX]
    rw [hc]
    exact ⟨v, T, r.mono (by linarith)⟩
  | some xs =>
    obtain ⟨v₁, r₁⟩ := dx₂ xs hX
    have hxs := decN_length hX
    have hcx := decN_col_le 16 x xs hX
    obtain ⟨dw₁, dw₂⟩ := dec_loop false 9 0 rfl [] w (fillC true 0 xs fun _ _ => [])
      (fun j _ => cfin_false' xs j) v₁
    simp only [Bool.false_eq_true, ite_false] at dw₁ dw₂
    have bW : 9 * (13 * w.length + 5) + 1 ≤ 200 * (N + 1) := by omega
    have ha : after true = lab false 0 := rfl
    rw [ha] at r₁
    cases hW : decN 9 w with
    | none =>
      obtain ⟨v, T, r⟩ := dw₁ hW
      have hc : colsOk x w = false := by simp [colsOk, hX, hW]
      rw [hc]
      exact ⟨v, T, (r₁.trans r).mono (by linarith)⟩
    | some ws =>
      obtain ⟨v₂, r₂⟩ := dw₂ ws hW
      have hws := decN_length hW
      have hcw := decN_col_le 9 w ws hW
      have hc : colsOk x w = colsSem xs ws := by simp [colsOk, hX, hW]
      rw [hc]
      obtain ⟨v₃, T, r₃⟩ := phases_run xs ws hxs hws v₂
      refine ⟨v₃, T, ((r₁.trans r₂).trans r₃).mono ?_⟩
      have cx : ∀ j, (bitEncode (xs.getD j [])).length ≤ 3 * (N + 1) := fun j => by
        have := hcx j; omega
      have cw : ∀ j, (bitEncode (ws.getD j [])).length ≤ 3 * (N + 1) := fun j => by
        have := hcw j; omega
      have b₁ := walk_bound_le (L := (bitEncode (xs.getD 0 [])).length +
        (bitEncode (xs.getD 1 [])).length + (bitEncode (xs.getD 2 [])).length +
        (bitEncode (xs.getD 3 [])).length + (bitEncode (ws.getD 0 [])).length +
        (bitEncode (ws.getD 1 [])).length + (bitEncode (ws.getD 2 [])).length)
        (by have := cx 0; have := cx 1; have := cx 2; have := cx 3; have := cw 0; have := cw 1;
            have := cw 2; omega) hM
      have b₂ := pos_bound_le (cx 4) (cx 5) hM
      have b₃ := arcs_bound_le (L := Arcs.otot (bitEncode (xs.getD 6 [])) (bitEncode (xs.getD 7 []))
        (xs.getD 8 []) (xs.getD 9 []) (ws.getD 3 []) (ws.getD 4 []) (xs.getD 10 [])
        (xs.getD 11 []) (ws.getD 5 []))
        (by unfold Arcs.otot; have := cx 6; have := cx 7; have := cx 8; have := cx 9;
            have := cw 3; have := cw 4; have := cx 10; have := cx 11; have := cw 5; omega) hM
      have b₄ := flows_bound_le (L := Flows.otot (xs.getD 12 []) (xs.getD 13 []) (xs.getD 14 [])
        (xs.getD 15 []) (ws.getD 6 []) (ws.getD 7 []) (ws.getD 8 []))
        (by unfold Flows.otot; have := cx 12; have := cx 13; have := cx 14; have := cx 15;
            have := cw 6; have := cw 7; have := cw 8; omega) hM
      have e₀ : ([] : List Bool).length = 0 := rfl
      linarith

/- The verifier as a host component. -/
noncomputable abbrev comp : Cslib.Complexity.Host.Comp where
  K := TK
  Γ := fun _ => Bool
  finΓ := fun _ => inferInstance
  L := TL
  prog := prog
  ks := (Finset.univ : Finset TK).toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := Finset.mem_toList.2 (Finset.mem_univ k)

/- **The column check is computable in polynomial time.** -/
theorem isPolyTime_colsOk :
    MetaMathlibExt.ComplexityTheory.IsPolyTime fun q : List Bool × List Bool => colsOk q.1 q.2 :=
  Cslib.Complexity.Host.isPolyTime_verifier (c := comp) (cX := TK.X) (cW := TK.W)
    (gX := id) (gW := id) (start := TL.rd true 0) (yes := TL.yes) (no := TL.no)
    colsOk bound (by decide) (by decide) rfl rfl full_run

end Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Top
