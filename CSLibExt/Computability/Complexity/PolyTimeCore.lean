/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.TuringMachine.Composition
public import MathlibExt.Computability.TuringMachine.Iteration
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
public import CSLibExt.Computability.Complexity.EncodingConverters
import Mathlib.Tactic.Ring

/-!
# Core polynomial-time combinators for `TM2ComputableInPolyTime`

A compositional core of polynomial-time building blocks for
`MetaMathlibExt.ComplexityTheory.IsPolyTime` over canonical `BitstringEncoding` types:

* `isPolyTime_id`, `isPolyTime_const`, `isPolyTime_fst`, `isPolyTime_snd`, `isPolyTime_dup`,
  `isPolyTime_prodMap`, `isPolyTime_pair`, `isPolyTime_cond`, `isPolyTime_ite`, `isPolyTime_beq`;
* `isPolyTime_cons`, `isPolyTime_isEmpty`, `isPolyTime_tail`, `isPolyTime_headD`,
  `isPolyTime_append`;
* `isPolyTime_encodeNatBits`, `bitsToNat` (abbreviating `MetaMathlibExt.TM2Recursive.bitsVal`),
  `isPolyTime_bitsToNat`;
* `isPolyTime_iterate_poly` (generalizing `TM2Iteration` to arbitrary polynomial intermediate
  length bounds) and `isPolyTime_foldl_poly`.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeCore

open Turing Function MetaMathlibExt MetaMathlibExt.BitstringEncoding
  MetaMathlibExt.ComplexityTheory MetaMathlibExt.TM2Program
  MetaMathlibExt.TM2Composition MetaMathlibExt.TM2Iteration

/-! ### Encoding lemmas -/

theorem bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

theorem bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

theorem bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

theorem bitEncode_append {α : Type} [BitstringEncoding α] (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, bitEncode_cons, List.append_assoc, ih]

theorem bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

theorem bitEncode_injective {α : Type} [BitstringEncoding α] :
    Injective (bitEncode (α := α)) := fun a b h => by
  have h' : bitDecode (α := α) (bitEncode a) = bitDecode (α := α) (bitEncode b) :=
    congrArg (bitDecode (α := α)) h
  simpa using h'

theorem length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair, List.length_append, length_delimit]

theorem length_bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    (bitEncode (a :: l)).length = 2 * (bitEncode a).length + 1 + (bitEncode l).length := by
  rw [bitEncode_cons, List.length_append, length_delimit]

theorem length_le_length_bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    l.length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp [bitEncode_nil]
  | cons a t ih => rw [List.length_cons, length_bitEncode_cons]; omega

theorem length_bitEncode_list_bool (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [length_bitEncode_cons, bitEncode_bool, List.length_singleton, ih, List.length_cons]
    omega

private def delimitBody (l : List Bool) : List Bool :=
  l.flatMap fun b => [true, b]

private theorem delimit_eq_body (l : List Bool) :
    delimit l = delimitBody l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, delimitBody, ih]

private theorem delimitBody_append_singleton (r : List Bool) (c : Bool) :
    delimitBody (r ++ [c]) = delimitBody r ++ [true, c] := by
  simp [delimitBody, List.flatMap_append]

/-! ### Helper for constructing `TM2ComputableInPolyTime` on `Bool` alphabets -/

private theorem map_cast_symm {γ : Type} (h : γ = Bool) (l : List Bool) :
    l.map (Equiv.cast h).invFun = h ▸ l := by
  subst h; simp

private theorem mkBoolPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (M : FinTM2) (hK0 : M.Γ M.k₀ = Bool) (hK1 : M.Γ M.k₁ = Bool)
    (T : Polynomial ℕ)
    (hrun : ∀ a : α, ∃ s ≤ T.eval (bitEncode a).length,
      TM2Program.Run M.m s
        (initList M (hK0 ▸ bitEncode a))
        (haltList M (hK1 ▸ bitEncode (f a)))) :
    IsPolyTime f := by
  refine ⟨{
    tm := M
    inputAlphabet := Equiv.cast hK0
    outputAlphabet := Equiv.cast hK1
    time := T
    outputsFun := fun a => Classical.choice <| by
      obtain ⟨s, hs, hr⟩ := hrun a
      refine ⟨{ steps := s, evals_in_steps := ?_, steps_le_m := hs }⟩
      change (flip bind (TM2.step M.m))^[s]
          (some (initList M ((bitEncode a).map (Equiv.cast hK0).invFun))) =
        Option.map (haltList M) (some ((bitEncode (f a)).map (Equiv.cast hK1).invFun))
      rw [map_cast_symm hK0, map_cast_symm hK1]
      exact hr }⟩

/-! ### Identity and constant -/

/-- **Identity is polynomial-time.** -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) := by
  let M : FinTM2 := {
    K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
    σ := Unit, initialState := (), Γk₀Fin := inferInstance, m := fun _ => .halt }
  refine mkBoolPolyTime M rfl rfl (Polynomial.C 1) fun a => ?_
  refine ⟨1, by simp, Run.single ?_⟩
  simp [M, haltList, TM2.stepAux]

namespace ConstTM

private inductive Stk | inp | out deriving DecidableEq
private instance : Fintype Stk :=
  ⟨⟨↑[Stk.inp, .out], by decide⟩, fun k => by cases k <;> decide⟩

private def stk (i o : List Bool) : Stk → List Bool
  | .inp => i
  | .out => o

@[simp] private theorem update_inp (i o l : List Bool) : update (stk i o) .inp l = stk l o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_out (i o l : List Bool) : update (stk i o) .out l = stk i l := by
  funext k; cases k <;> rfl

private def prog (target : List Bool) : Option (Fin (target.length + 1)) →
    TM2.Stmt (fun _ : Stk => Bool) (Option (Fin (target.length + 1))) Bool
  | none =>
      .pop .inp (fun _ o => o.isSome) <| .branch id
        (.goto fun _ => none)
        (.goto fun _ => some ⟨0, Nat.zero_lt_succ _⟩)
  | some i =>
      if h : i.val < target.length then
        .push .out (fun _ => target[target.length - 1 - i.val]'(by omega))
          (.goto fun _ => some ⟨i.val + 1, by omega⟩)
      else
        .halt

private def tm (target : List Bool) : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Option (Fin (target.length + 1))
  main := none
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstance
  m := prog target

private theorem clear_run (target : List Bool) (x : List Bool) :
    ∀ (o : List Bool) (v : Bool),
      Run (prog target) (x.length + 1) ⟨some none, v, stk x o⟩
        ⟨some (some ⟨0, Nat.zero_lt_succ _⟩), false, stk [] o⟩ := by
  induction x with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons b x ih =>
      intro o v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih o true)

private theorem emit_run (target : List Bool) :
    ∀ (k : ℕ) (hk : k ≤ target.length) (o : List Bool),
      Run (prog target) (target.length - k + 1)
        ⟨some (some ⟨k, by omega⟩), false, stk [] o⟩
        ⟨none, false, stk [] (target.take (target.length - k) ++ o)⟩ := by
  intro k hk
  induction hrem : target.length - k generalizing k with
  | zero =>
      intro o
      have hkeq : k = target.length := by omega
      subst hkeq
      exact Run.single (by simp [prog, TM2.stepAux])
  | succ r ih =>
      intro o
      have hlt : k < target.length := by omega
      have hstep : TM2.step (prog target) ⟨some (some ⟨k, by omega⟩), false, stk [] o⟩ =
          some ⟨some (some ⟨k + 1, by omega⟩), false,
            stk [] (target[target.length - 1 - k]'(by omega) :: o)⟩ := by
        simp [TM2.step, prog, hlt, TM2.stepAux, stk]
      have hnext := ih (k + 1) (by omega) (by omega)
        (target[target.length - 1 - k]'(by omega) :: o)
      have htake : target.take r ++ target[target.length - 1 - k]'(by omega) :: o =
          target.take (r + 1) ++ o := by
        have hr : target.length - 1 - k = r := by omega
        simp only [hr, List.take_succ_eq_append_getElem (by omega : r < target.length),
          List.append_assoc, List.singleton_append]
      rw [htake] at hnext
      exact (Run.head hstep hnext).of_eq (by omega)

end ConstTM

/-- **Constant functions are polynomial-time.** -/
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let target := bitEncode c
  refine mkBoolPolyTime (ConstTM.tm target) rfl rfl
    (Polynomial.X + Polynomial.C (target.length + 2)) fun a => ?_
  have h1 := ConstTM.clear_run target (bitEncode a) [] false
  have h2 := ConstTM.emit_run target 0 (Nat.zero_le _) []
  simp only [Nat.sub_zero, List.take_length, List.append_nil] at h2
  refine ⟨(bitEncode a).length + 1 + (target.length + 1), by simp; omega, ?_⟩
  have hinit : initList (ConstTM.tm target) (bitEncode a) =
      ⟨some none, false, ConstTM.stk (bitEncode a) []⟩ := by
    simp only [initList, ConstTM.tm]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList (ConstTM.tm target) target =
      ⟨none, false, ConstTM.stk [] target⟩ := by
    simp only [haltList, ConstTM.tm]; congr 1; funext k; cases k <;> rfl
  rw [hinit, hhalt]
  exact h1.trans h2

/-! ### Shared three-stack and four-stack layouts -/

namespace ThreeStk

private inductive Stk | inp | out | buf deriving DecidableEq
private instance : Fintype Stk :=
  ⟨⟨↑[Stk.inp, .out, .buf], by decide⟩, fun k => by cases k <;> decide⟩

private def stk (i o b : List Bool) : Stk → List Bool
  | .inp => i
  | .out => o
  | .buf => b

@[simp] private theorem update_inp (i o b l : List Bool) :
    update (stk i o b) .inp l = stk l o b := by funext k; cases k <;> rfl

@[simp] private theorem update_out (i o b l : List Bool) :
    update (stk i o b) .out l = stk i l b := by funext k; cases k <;> rfl

@[simp] private theorem update_buf (i o b l : List Bool) :
    update (stk i o b) .buf l = stk i o l := by funext k; cases k <;> rfl

end ThreeStk

namespace FourStk

private inductive Stk | inp | out | s1 | s2 deriving DecidableEq
private instance : Fintype Stk :=
  ⟨⟨↑[Stk.inp, .out, .s1, .s2], by decide⟩, fun k => by cases k <;> decide⟩

private def stk (i o a b : List Bool) : Stk → List Bool
  | .inp => i
  | .out => o
  | .s1 => a
  | .s2 => b

@[simp] private theorem update_inp (i o a b l : List Bool) :
    update (stk i o a b) .inp l = stk l o a b := by funext k; cases k <;> rfl

@[simp] private theorem update_out (i o a b l : List Bool) :
    update (stk i o a b) .out l = stk i l a b := by funext k; cases k <;> rfl

@[simp] private theorem update_s1 (i o a b l : List Bool) :
    update (stk i o a b) .s1 l = stk i o l b := by funext k; cases k <;> rfl

@[simp] private theorem update_s2 (i o a b l : List Bool) :
    update (stk i o a b) .s2 l = stk i o a l := by funext k; cases k <;> rfl

end FourStk

/-! ### Pair projections (`fst`, `snd`) and duplication (`dup`) -/

namespace FstTM

open ThreeStk

private inductive Lab | read | drop | emit deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.read, .drop, .emit], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .push .buf (fun o => o.getD false) <| .goto fun _ => .read)
        (.load (fun _ => none) <| .goto fun _ => .drop)
  | .drop =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.goto fun _ => .drop)
        (.goto fun _ => .emit)
  | .emit =>
      .pop .buf (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .read
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem read_run (x : List Bool) :
    ∀ (rest o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read, v, stk (delimit x ++ rest) o b⟩
        ⟨some .drop, none, stk rest o (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro rest o b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest o b v
      have h := ih rest o (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem drop_run (x : List Bool) :
    ∀ (o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .drop, v, stk x o b⟩ ⟨some .emit, none, stk [] o b⟩ := by
  induction x with
  | nil => intro o b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih o b (some c))

private theorem emit_run (b : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emit, v, stk [] o b⟩
        ⟨none, none, stk [] (b.reverse ++ o) []⟩ := by
  induction b with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end FstTM

/-- **First projection is polynomial-time.** -/
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine mkBoolPolyTime FstTM.tm rfl rfl
    (Polynomial.X + Polynomial.C 3) fun ⟨a, b⟩ => ?_
  have h1 := FstTM.read_run (bitEncode a) (bitEncode b) [] [] none
  have h2 := FstTM.drop_run (bitEncode b) [] (bitEncode a).reverse none
  have h3 := FstTM.emit_run (bitEncode a).reverse [] none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h3
  have hlen := length_bitEncode_pair a b
  refine ⟨(bitEncode a).length + 1 + ((bitEncode b).length + 1) + ((bitEncode a).length + 1),
    by simp; omega, ?_⟩
  have hinit : initList FstTM.tm (bitEncode (a, b)) =
      ⟨some .read, none, ThreeStk.stk (delimit (bitEncode a) ++ bitEncode b) [] []⟩ := by
    simp only [initList, FstTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList FstTM.tm (bitEncode a) =
      ⟨none, none, ThreeStk.stk [] (bitEncode a) []⟩ := by
    simp only [haltList, FstTM.tm]; congr 1; funext k; cases k <;> rfl
  rw [hinit, hhalt]
  exact (h1.trans h2).trans h3

namespace SndTM

open ThreeStk

private inductive Lab | skip | read | emit deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.skip, .read, .emit], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .skip =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .goto fun _ => .skip)
        (.load (fun _ => none) <| .goto fun _ => .read)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .buf (fun o => o.getD false) <| .goto fun _ => .read)
        (.goto fun _ => .emit)
  | .emit =>
      .pop .buf (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .skip
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem skip_run (x : List Bool) :
    ∀ (rest o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .skip, v, stk (delimit x ++ rest) o b⟩
        ⟨some .read, none, stk rest o b⟩ := by
  induction x with
  | nil => intro rest o b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest o b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) (ih rest o b (some c))

private theorem read_run (x : List Bool) :
    ∀ (o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read, v, stk x o b⟩
        ⟨some .emit, none, stk [] o (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro o b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o b v
      have h := ih o (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emit_run (b : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emit, v, stk [] o b⟩
        ⟨none, none, stk [] (b.reverse ++ o) []⟩ := by
  induction b with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end SndTM

/-- **Second projection is polynomial-time.** -/
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine mkBoolPolyTime SndTM.tm rfl rfl
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) fun ⟨a, b⟩ => ?_
  have h1 := SndTM.skip_run (bitEncode a) (bitEncode b) [] [] none
  have h2 := SndTM.read_run (bitEncode b) [] [] none
  have h3 := SndTM.emit_run (bitEncode b).reverse [] none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
  have hlen := length_bitEncode_pair a b
  refine ⟨(bitEncode a).length + 1 + ((bitEncode b).length + 1) + ((bitEncode b).length + 1),
    by simp; omega, ?_⟩
  have hinit : initList SndTM.tm (bitEncode (a, b)) =
      ⟨some .skip, none, ThreeStk.stk (delimit (bitEncode a) ++ bitEncode b) [] []⟩ := by
    simp only [initList, SndTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList SndTM.tm (bitEncode b) =
      ⟨none, none, ThreeStk.stk [] (bitEncode b) []⟩ := by
    simp only [haltList, SndTM.tm]; congr 1; funext k; cases k <;> rfl
  rw [hinit, hhalt]
  exact (h1.trans h2).trans h3

namespace DupTM

open FourStk

private inductive Lab | read | emit2 | sep | emit1 deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.read, .emit2, .sep, .emit1], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .s1 (fun o => o.getD false) <| .push .s2 (fun o => o.getD false) <|
          .goto fun _ => .read)
        (.goto fun _ => .emit2)
  | .emit2 =>
      .pop .s2 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit2)
        (.goto fun _ => .sep)
  | .sep =>
      .push .out (fun _ => false) <| .goto fun _ => .emit1
  | .emit1 =>
      .pop .s1 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .push .out (fun _ => true) <|
          .goto fun _ => .emit1)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .read
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem read_run (x : List Bool) :
    ∀ (o a b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read, v, stk x o a b⟩
        ⟨some .emit2, none, stk [] o (x.reverse ++ a) (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro o a b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o a b v
      have h := ih o (c :: a) (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emit2_run (b : List Bool) :
    ∀ (o a : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emit2, v, stk [] o a b⟩
        ⟨some .sep, none, stk [] (b.reverse ++ o) a []⟩ := by
  induction b with
  | nil => intro o a v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o a v
      have h := ih (c :: o) a (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem sep_run (o a : List Bool) :
    Run prog 1 ⟨some .sep, none, stk [] o a []⟩ ⟨some .emit1, none, stk [] (false :: o) a []⟩ :=
  Run.single (by simp [prog, TM2.stepAux, stk])

private theorem emit1_run (a : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (a.length + 1) ⟨some .emit1, v, stk [] o a []⟩
        ⟨none, none, stk [] (delimitBody a.reverse ++ o) [] []⟩ := by
  induction a with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk, delimitBody])
  | cons c a ih =>
      intro o v
      have h := ih (true :: c :: o) (some c)
      simp only [List.reverse_cons, delimitBody_append_singleton, List.append_assoc,
        List.cons_append, List.nil_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end DupTM

/-- **Duplication `a ↦ (a, a)` is polynomial-time.** -/
theorem isPolyTime_dup {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun a : α => (a, a)) := by
  refine mkBoolPolyTime DupTM.tm rfl rfl
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) fun a => ?_
  have h1 := DupTM.read_run (bitEncode a) [] [] [] none
  have h2 := DupTM.emit2_run (bitEncode a).reverse [] (bitEncode a).reverse none
  have h3 := DupTM.sep_run (bitEncode a) (bitEncode a).reverse
  have h4 := DupTM.emit1_run (bitEncode a).reverse (false :: bitEncode a) none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h4
  have hdel : delimitBody (bitEncode a) ++ false :: bitEncode a =
      delimit (bitEncode a) ++ bitEncode a := by
    rw [delimit_eq_body, List.append_assoc, List.singleton_append]
  rw [hdel] at h4
  refine ⟨(bitEncode a).length + 1 + ((bitEncode a).length + 1) + 1 + ((bitEncode a).length + 1),
    by simp; omega, ?_⟩
  have hinit : initList DupTM.tm (bitEncode a) =
      ⟨some .read, none, FourStk.stk (bitEncode a) [] [] []⟩ := by
    simp only [initList, DupTM.tm]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList DupTM.tm (bitEncode (a, a)) =
      ⟨none, none, FourStk.stk [] (delimit (bitEncode a) ++ bitEncode a) [] []⟩ := by
    simp only [haltList, DupTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  rw [hinit, hhalt]
  exact ((h1.trans h2).trans h3).trans h4

/-! ### Product map `Prod.map f g` and pairing -/

namespace ProdMapTM

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private inductive PLab
  | split1 | split2 | load1 | save1 | load2 | save2 | emit2 | sep | emit1
  deriving DecidableEq

private instance : Fintype PLab :=
  ⟨⟨↑[PLab.split1, .split2, .load1, .save1, .load2, .save2, .emit2, .sep, .emit1], by decide⟩,
    fun l => by cases l <;> decide⟩

variable (M₁ M₂ : FinTM2)

private abbrev PK := M₁.K ⊕ M₂.K ⊕ FourStk.Stk

@[reducible] private def PΓ : PK M₁ M₂ → Type
  | .inl k => M₁.Γ k
  | .inr (.inl k) => M₂.Γ k
  | .inr (.inr _) => Bool

private abbrev PΛ := M₁.Λ ⊕ M₂.Λ ⊕ PLab
private abbrev Pσ := M₁.σ × M₂.σ × Option Bool

private def mkStk (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b : List Bool) : ∀ k, List (PΓ M₁ M₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr k) => FourStk.stk i o a b k

private theorem update_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b : List Bool) (k : M₁.K) (l : List (M₁.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inl k) l = mkStk M₁ M₂ (update S₁ k l) S₂ i o a b := by
  funext x
  rcases x with x | x | x
  · by_cases h : x = k
    · subst h; simp [mkStk]
    · simp [mkStk, h]
  · simp [mkStk]
  · simp [mkStk]

private theorem update_inr_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b : List Bool) (k : M₂.K) (l : List (M₂.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inr (.inl k)) l =
      mkStk M₁ M₂ S₁ (update S₂ k l) i o a b := by
  funext x
  rcases x with x | x | x
  · simp [mkStk]
  · by_cases h : x = k
    · subst h; simp [mkStk]
    · simp [mkStk, h]
  · simp [mkStk]

private theorem update_inp (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b l : List Bool) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inr (.inr .inp)) l = mkStk M₁ M₂ S₁ S₂ l o a b := by
  funext x
  rcases x with x | x | x
  · simp [mkStk]
  · simp [mkStk]
  · cases x <;> simp [mkStk, FourStk.stk]

private theorem update_out (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b l : List Bool) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inr (.inr .out)) l = mkStk M₁ M₂ S₁ S₂ i l a b := by
  funext x
  rcases x with x | x | x
  · simp [mkStk]
  · simp [mkStk]
  · cases x <;> simp [mkStk, FourStk.stk]

private theorem update_s1 (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b l : List Bool) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inr (.inr .s1)) l = mkStk M₁ M₂ S₁ S₂ i o l b := by
  funext x
  rcases x with x | x | x
  · simp [mkStk]
  · simp [mkStk]
  · cases x <;> simp [mkStk, FourStk.stk]

private theorem update_s2 (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b l : List Bool) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inr (.inr .s2)) l = mkStk M₁ M₂ S₁ S₂ i o a l := by
  funext x
  rcases x with x | x | x
  · simp [mkStk]
  · simp [mkStk]
  · cases x <;> simp [mkStk, FourStk.stk]

private def lift₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (PΓ M₁ M₂) (PΛ M₁ M₂) (Pσ M₁ M₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (lift₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (lift₁ q₁) (lift₁ q₂)
  | .goto f => .goto fun s => .inl (f s.1)
  | .halt => .goto fun _ => .inr (.inr .save1)

private def lift₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (PΓ M₁ M₂) (PΛ M₁ M₂) (Pσ M₁ M₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (lift₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (lift₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (lift₂ q₁) (lift₂ q₂)
  | .goto f => .goto fun s => .inr (.inl (f s.2.1))
  | .halt => .goto fun _ => .inr (.inr .save2)

variable (in₁ : Bool → M₁.Γ M₁.k₀) (out₁ : M₁.Γ M₁.k₁ → Bool)
  (in₂ : Bool → M₂.Γ M₂.k₀) (out₂ : M₂.Γ M₂.k₁ → Bool)

private def prog : PΛ M₁ M₂ → TM2.Stmt (PΓ M₁ M₂) (PΛ M₁ M₂) (Pσ M₁ M₂)
  | .inl l => lift₁ M₁ M₂ (M₁.m l)
  | .inr (.inl l) => lift₂ M₁ M₂ (M₂.m l)
  | .inr (.inr .split1) =>
      .pop (.inr (.inr .inp)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2 == some true)
          (.pop (.inr (.inr .inp)) (fun s o => (s.1, s.2.1, o)) <|
            .push (.inr (.inr .s1)) (fun s => s.2.2.getD false) <|
              .goto fun _ => .inr (.inr .split1))
          (.load (fun s => (s.1, s.2.1, none)) <| .goto fun _ => .inr (.inr .split2))
  | .inr (.inr .split2) =>
      .pop (.inr (.inr .inp)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr .s2)) (fun s => s.2.2.getD false) <|
            .goto fun _ => .inr (.inr .split2))
          (.goto fun _ => .inr (.inr .load1))
  | .inr (.inr .load1) =>
      .pop (.inr (.inr .s1)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inl M₁.k₀) (fun s => in₁ (s.2.2.getD false)) <|
            .goto fun _ => .inr (.inr .load1))
          (.goto fun _ => .inl M₁.main)
  | .inr (.inr .save1) =>
      .pop (.inl M₁.k₁) (fun s o => (s.1, s.2.1, o.map out₁)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr .s1)) (fun s => s.2.2.getD false) <|
            .goto fun _ => .inr (.inr .save1))
          (.goto fun _ => .inr (.inr .load2))
  | .inr (.inr .load2) =>
      .pop (.inr (.inr .s2)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inl M₂.k₀)) (fun s => in₂ (s.2.2.getD false)) <|
            .goto fun _ => .inr (.inr .load2))
          (.goto fun _ => .inr (.inl M₂.main))
  | .inr (.inr .save2) =>
      .pop (.inr (.inl M₂.k₁)) (fun s o => (s.1, s.2.1, o.map out₂)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr .s2)) (fun s => s.2.2.getD false) <|
            .goto fun _ => .inr (.inr .save2))
          (.goto fun _ => .inr (.inr .emit2))
  | .inr (.inr .emit2) =>
      .pop (.inr (.inr .s2)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr .out)) (fun s => s.2.2.getD false) <|
            .goto fun _ => .inr (.inr .emit2))
          (.goto fun _ => .inr (.inr .sep))
  | .inr (.inr .sep) =>
      .push (.inr (.inr .out)) (fun _ => false) <| .goto fun _ => .inr (.inr .emit1)
  | .inr (.inr .emit1) =>
      .pop (.inr (.inr .s1)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr .out)) (fun s => s.2.2.getD false) <|
            .push (.inr (.inr .out)) (fun _ => true) <|
              .goto fun _ => .inr (.inr .emit1))
          .halt

private def tm : FinTM2 where
  K := PK M₁ M₂
  k₀ := .inr (.inr .inp)
  k₁ := .inr (.inr .out)
  Γ := PΓ M₁ M₂
  Λ := PΛ M₁ M₂
  main := .inr (.inr .split1)
  σ := Pσ M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := prog M₁ M₂ in₁ out₁ in₂ out₂

private def lab₁ : Option M₁.Λ → PΛ M₁ M₂
  | some l => .inl l
  | none => .inr (.inr .save1)

private def lab₂ : Option M₂.Λ → PΛ M₁ M₂
  | some l => .inr (.inl l)
  | none => .inr (.inr .save2)

private theorem stepAux_lift₁ (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ) (S₁ : ∀ k, List (M₁.Γ k))
    (v₂ : M₂.σ) (o : Option Bool) (S₂ : ∀ k, List (M₂.Γ k)) (i out a b : List Bool) :
    TM2.stepAux (lift₁ M₁ M₂ q) (v, v₂, o) (mkStk M₁ M₂ S₁ S₂ i out a b) =
      ⟨some (lab₁ M₁ M₂ (TM2.stepAux q v S₁).l), ((TM2.stepAux q v S₁).var, v₂, o),
        mkStk M₁ M₂ (TM2.stepAux q v S₁).stk S₂ i out a b⟩ := by
  induction q generalizing v S₁ with
  | push k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ i out a b (.inl k) = S₁ k from rfl, update_inl, ih]
  | peek k f q ih => simp only [lift₁, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ i out a b (.inl k) = S₁ k from rfl, update_inl, ih]
  | load f q ih => simp only [lift₁, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ => simp only [lift₁, TM2.stepAux]; cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₁, TM2.stepAux, lab₁]
  | halt => simp [lift₁, TM2.stepAux, lab₁]

private theorem stepAux_lift₂ (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ) (S₂ : ∀ k, List (M₂.Γ k))
    (v₁ : M₁.σ) (o : Option Bool) (S₁ : ∀ k, List (M₁.Γ k)) (i out a b : List Bool) :
    TM2.stepAux (lift₂ M₁ M₂ q) (v₁, v, o) (mkStk M₁ M₂ S₁ S₂ i out a b) =
      ⟨some (lab₂ M₁ M₂ (TM2.stepAux q v S₂).l), (v₁, (TM2.stepAux q v S₂).var, o),
        mkStk M₁ M₂ S₁ (TM2.stepAux q v S₂).stk i out a b⟩ := by
  induction q generalizing v S₂ with
  | push k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ i out a b (.inr (.inl k)) = S₂ k from rfl, update_inr_inl, ih]
  | peek k f q ih => simp only [lift₂, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ i out a b (.inr (.inl k)) = S₂ k from rfl, update_inr_inl, ih]
  | load f q ih => simp only [lift₂, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ => simp only [lift₂, TM2.stepAux]; cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₂, TM2.stepAux, lab₂]
  | halt => simp [lift₂, TM2.stepAux, lab₂]

private def emb₁ (b : List Bool) (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) :
    TM2.Cfg (PΓ M₁ M₂) (PΛ M₁ M₂) (Pσ M₁ M₂) :=
  ⟨some (lab₁ M₁ M₂ c.l), (c.var, M₂.initialState, none),
    mkStk M₁ M₂ c.stk (fun _ => []) [] [] [] b⟩

private def emb₂ (a : List Bool) (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) :
    TM2.Cfg (PΓ M₁ M₂) (PΛ M₁ M₂) (Pσ M₁ M₂) :=
  ⟨some (lab₂ M₁ M₂ c.l), (M₁.initialState, c.var, none),
    mkStk M₁ M₂ (fun _ => []) c.stk [] [] a []⟩

private theorem step_emb₁ (b : List Bool) {c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ}
    (h : TM2.step M₁.m c = some c') :
    TM2.step (prog M₁ M₂ in₁ out₁ in₂ out₂) (emb₁ M₁ M₂ b c) = some (emb₁ M₁ M₂ b c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h; subst h
    simp only [emb₁, lab₁, TM2.step, prog]
    rw [stepAux_lift₁]; rfl

private theorem step_emb₂ (a : List Bool) {c c' : TM2.Cfg M₂.Γ M₂.Λ M₂.σ}
    (h : TM2.step M₂.m c = some c') :
    TM2.step (prog M₁ M₂ in₁ out₁ in₂ out₂) (emb₂ M₁ M₂ a c) = some (emb₂ M₁ M₂ a c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h; subst h
    simp only [emb₂, lab₂, TM2.step, prog]
    rw [stepAux_lift₂]; rfl

private theorem split1_run (x : List Bool) :
    ∀ (rest a b : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (x.length + 1)
        ⟨some (.inr (.inr .split1)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) (delimit x ++ rest) [] a b⟩
        ⟨some (.inr (.inr .split2)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) rest [] (x.reverse ++ a) b⟩ := by
  induction x with
  | nil =>
      intro rest a b o
      exact Run.single (by simp [prog, TM2.stepAux, delimit, mkStk, FourStk.stk, update_inp])
  | cons c x ih =>
      intro rest a b o
      have h := ih rest (c :: a) b (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, delimit, mkStk, FourStk.stk, update_inp, update_s1]

private theorem split2_run (y : List Bool) :
    ∀ (a b : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (y.length + 1)
        ⟨some (.inr (.inr .split2)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) y [] a b⟩
        ⟨some (.inr (.inr .load1)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] [] a (y.reverse ++ b)⟩ := by
  induction y with
  | nil =>
      intro a b o
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_inp])
  | cons c y ih =>
      intro a b o
      have h := ih a (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, update_inp, update_s2]

private theorem load1_run (a : List Bool) :
    ∀ (S₁ : ∀ k, List (M₁.Γ k)) (b : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (a.length + 1)
        ⟨some (.inr (.inr .load1)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ S₁ (fun _ => []) [] [] a b⟩
        ⟨some (.inl M₁.main), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (update S₁ M₁.k₀ ((a.reverse.map in₁) ++ S₁ M₁.k₀)) (fun _ => [])
            [] [] [] b⟩ := by
  induction a with
  | nil =>
      intro S₁ b o
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_s1])
  | cons c a ih =>
      intro S₁ b o
      have h := ih (update S₁ M₁.k₀ (in₁ c :: S₁ M₁.k₀)) b (some c)
      simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, update_idem, update_self] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, update_s1, update_inl]

private theorem save1_run (ys : List (M₁.Γ M₁.k₁)) :
    ∀ (S₁ : ∀ k, List (M₁.Γ k)) (a b : List Bool) (o : Option Bool), S₁ M₁.k₁ = ys →
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (ys.length + 1)
        ⟨some (.inr (.inr .save1)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ S₁ (fun _ => []) [] [] a b⟩
        ⟨some (.inr (.inr .load2)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (update S₁ M₁.k₁ []) (fun _ => []) [] [] ((ys.map out₁).reverse ++ a) b⟩ := by
  induction ys with
  | nil =>
      intro S₁ a b o hy
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, hy, update_inl])
  | cons y ys ih =>
      intro S₁ a b o hy
      have h := ih (update S₁ M₁.k₁ ys) (out₁ y :: a) b (some (out₁ y)) (update_self _ _ _)
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        update_idem] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, hy, update_inl, update_s1]

private theorem load2_run (b : List Bool) :
    ∀ (S₂ : ∀ k, List (M₂.Γ k)) (a : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (b.length + 1)
        ⟨some (.inr (.inr .load2)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) S₂ [] [] a b⟩
        ⟨some (.inr (.inl M₂.main)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (update S₂ M₂.k₀ ((b.reverse.map in₂) ++ S₂ M₂.k₀))
            [] [] a []⟩ := by
  induction b with
  | nil =>
      intro S₂ a o
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_s2])
  | cons c b ih =>
      intro S₂ a o
      have h := ih (update S₂ M₂.k₀ (in₂ c :: S₂ M₂.k₀)) a (some c)
      simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, update_idem, update_self] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, update_s2, update_inr_inl]

private theorem save2_run (ys : List (M₂.Γ M₂.k₁)) :
    ∀ (S₂ : ∀ k, List (M₂.Γ k)) (a b : List Bool) (o : Option Bool), S₂ M₂.k₁ = ys →
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (ys.length + 1)
        ⟨some (.inr (.inr .save2)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) S₂ [] [] a b⟩
        ⟨some (.inr (.inr .emit2)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (update S₂ M₂.k₁ []) [] [] a ((ys.map out₂).reverse ++ b)⟩ := by
  induction ys with
  | nil =>
      intro S₂ a b o hy
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, hy, update_inr_inl])
  | cons y ys ih =>
      intro S₂ a b o hy
      have h := ih (update S₂ M₂.k₁ ys) a (out₂ y :: b) (some (out₂ y)) (update_self _ _ _)
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        update_idem] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, hy, update_inr_inl, update_s2]

private theorem emit2_run (b : List Bool) :
    ∀ (out a : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (b.length + 1)
        ⟨some (.inr (.inr .emit2)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] out a b⟩
        ⟨some (.inr (.inr .sep)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] (b.reverse ++ out) a []⟩ := by
  induction b with
  | nil =>
      intro out a o
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_s2])
  | cons c b ih =>
      intro out a o
      have h := ih (c :: out) a (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, update_s2, update_out]

private theorem sep_run (out a : List Bool) :
    Run (prog M₁ M₂ in₁ out₁ in₂ out₂) 1
      ⟨some (.inr (.inr .sep)), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] out a []⟩
      ⟨some (.inr (.inr .emit1)), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] (false :: out) a []⟩ :=
  Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_out])

private theorem emit1_run (a : List Bool) :
    ∀ (out : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (a.length + 1)
        ⟨some (.inr (.inr .emit1)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] out a []⟩
        ⟨none, (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] (delimitBody a.reverse ++ out) [] []⟩ := by
  induction a with
  | nil =>
      intro out o
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_s1, delimitBody])
  | cons c a ih =>
      intro out o
      have h := ih (true :: c :: out) (some c)
      simp only [List.reverse_cons, delimitBody_append_singleton, List.append_assoc,
        List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, update_s1, update_out]

end ProdMapTM

/-- **Product map `Prod.map f g` is polynomial-time.** -/
theorem isPolyTime_prodMap {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [BitstringEncoding δ] {f : α → γ} {g : β → δ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (Prod.map f g) := by
  obtain ⟨h₁⟩ := hf
  obtain ⟨h₂⟩ := hg
  let M := ProdMapTM.tm h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun
  let T : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 10 +
      (Polynomial.C (2 * pushBound h₁.tm + 1)) * h₁.time +
      (Polynomial.C (2 * pushBound h₂.tm + 1)) * h₂.time +
      Polynomial.C 4 * Polynomial.X
  refine mkBoolPolyTime M rfl rfl T fun ⟨a, b⟩ => ?_
  set la := bitEncode a
  set lb := bitEncode b
  set lfa := bitEncode (f a)
  set lgb := bitEncode (g b)
  set N := (bitEncode (a, b)).length
  have hN : N = 2 * la.length + 1 + lb.length := length_bitEncode_pair a b
  obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := h₁.outputsFun a
  obtain ⟨⟨s₂, e₂⟩, hs₂⟩ := h₂.outputsFun b
  change (flip bind (TM2.step h₁.tm.m))^[s₁]
      (some (initList h₁.tm (la.map h₁.inputAlphabet.invFun))) =
    some (haltList h₁.tm (lfa.map h₁.outputAlphabet.invFun)) at e₁
  change (flip bind (TM2.step h₂.tm.m))^[s₂]
      (some (initList h₂.tm (lb.map h₂.inputAlphabet.invFun))) =
    some (haltList h₂.tm (lgb.map h₂.outputAlphabet.invFun)) at e₂
  change s₁ ≤ h₁.time.eval la.length at hs₁
  change s₂ ≤ h₂.time.eval lb.length at hs₂
  have hlen₁ := length_iter h₁.tm h₁.tm.k₁ _ _ _ e₁
  rw [haltList_stk_self] at hlen₁
  have hinit₁ := initList_stk_length_le h₁.tm (la.map h₁.inputAlphabet.invFun) h₁.tm.k₁
  have hlen₂ := length_iter h₂.tm h₂.tm.k₁ _ _ _ e₂
  rw [haltList_stk_self] at hlen₂
  have hinit₂ := initList_stk_length_le h₂.tm (lb.map h₂.inputAlphabet.invFun) h₂.tm.k₁
  have hfa_le : lfa.length ≤ la.length + pushBound h₁.tm * h₁.time.eval la.length := by
    simp only [List.length_map] at hlen₁ hinit₁
    have := Nat.mul_le_mul_left (pushBound h₁.tm) hs₁
    omega
  have hgb_le : lgb.length ≤ lb.length + pushBound h₂.tm * h₂.time.eval lb.length := by
    simp only [List.length_map] at hlen₂ hinit₂
    have := Nat.mul_le_mul_left (pushBound h₂.tm) hs₂
    omega
  have ht₁_le : h₁.time.eval la.length ≤ h₁.time.eval N := eval_mono h₁.time (by omega)
  have ht₂_le : h₂.time.eval lb.length ≤ h₂.time.eval N := eval_mono h₂.time (by omega)
  have r1 := ProdMapTM.split1_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun la lb [] [] none
  have r2 := ProdMapTM.split2_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lb (la.reverse ++ []) [] none
  have r3 := ProdMapTM.load1_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun la.reverse (fun _ => []) lb.reverse none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r1 r2 r3
  have hload1_cfg :
      (⟨some (.inl h₁.tm.main), (h₁.tm.initialState, h₂.tm.initialState, none),
        ProdMapTM.mkStk h₁.tm h₂.tm
          (update (fun _ => []) h₁.tm.k₀ (la.map h₁.inputAlphabet.invFun))
          (fun _ => []) [] [] [] lb.reverse⟩ :
        TM2.Cfg (ProdMapTM.PΓ h₁.tm h₂.tm) (ProdMapTM.PΛ h₁.tm h₂.tm)
          (ProdMapTM.Pσ h₁.tm h₂.tm)) =
      ProdMapTM.emb₁ h₁.tm h₂.tm lb.reverse (initList h₁.tm (la.map h₁.inputAlphabet.invFun)) := by
    simp only [ProdMapTM.emb₁, ProdMapTM.lab₁, initList]
    congr 1; funext x
    rcases x with x | x | x
    · by_cases h : x = h₁.tm.k₀
      · subst h; simp [ProdMapTM.mkStk]
      · simp [ProdMapTM.mkStk, h]
    · simp [ProdMapTM.mkStk]
    · simp [ProdMapTM.mkStk]
  rw [hload1_cfg] at r3
  have r4 : Run M.m s₁
      (ProdMapTM.emb₁ h₁.tm h₂.tm lb.reverse (initList h₁.tm (la.map h₁.inputAlphabet.invFun)))
      (ProdMapTM.emb₁ h₁.tm h₂.tm lb.reverse
        (haltList h₁.tm (lfa.map h₁.outputAlphabet.invFun))) :=
    iter_sim (ProdMapTM.emb₁ h₁.tm h₂.tm lb.reverse)
      (fun _ _ h => ProdMapTM.step_emb₁ h₁.tm h₂.tm h₁.inputAlphabet.invFun
        h₁.outputAlphabet.toFun h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lb.reverse h)
      s₁ _ _ e₁
  have r5 := ProdMapTM.save1_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun (lfa.map h₁.outputAlphabet.invFun)
    (haltList h₁.tm (lfa.map h₁.outputAlphabet.invFun)).stk [] lb.reverse none
    (haltList_stk_self _ _)
  rw [update_haltList_stk] at r5
  have hmap1 : (lfa.map h₁.outputAlphabet.invFun).map h₁.outputAlphabet.toFun = lfa := by
    simp [List.map_map, Function.comp_def]
  rw [hmap1, List.append_nil, List.length_map] at r5
  have r6 := ProdMapTM.load2_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lb.reverse (fun _ => []) lfa.reverse none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r6
  have hload2_cfg :
      (⟨some (.inr (.inl h₂.tm.main)), (h₁.tm.initialState, h₂.tm.initialState, none),
        ProdMapTM.mkStk h₁.tm h₂.tm (fun _ => [])
          (update (fun _ => []) h₂.tm.k₀ (lb.map h₂.inputAlphabet.invFun))
          [] [] lfa.reverse []⟩ :
        TM2.Cfg (ProdMapTM.PΓ h₁.tm h₂.tm) (ProdMapTM.PΛ h₁.tm h₂.tm)
          (ProdMapTM.Pσ h₁.tm h₂.tm)) =
      ProdMapTM.emb₂ h₁.tm h₂.tm lfa.reverse (initList h₂.tm (lb.map h₂.inputAlphabet.invFun)) := by
    simp only [ProdMapTM.emb₂, ProdMapTM.lab₂, initList]
    congr 1; funext x
    rcases x with x | x | x
    · simp [ProdMapTM.mkStk]
    · by_cases h : x = h₂.tm.k₀
      · subst h; simp [ProdMapTM.mkStk]
      · simp [ProdMapTM.mkStk, h]
    · simp [ProdMapTM.mkStk]
  rw [hload2_cfg] at r6
  have r7 : Run M.m s₂
      (ProdMapTM.emb₂ h₁.tm h₂.tm lfa.reverse (initList h₂.tm (lb.map h₂.inputAlphabet.invFun)))
      (ProdMapTM.emb₂ h₁.tm h₂.tm lfa.reverse
        (haltList h₂.tm (lgb.map h₂.outputAlphabet.invFun))) :=
    iter_sim (ProdMapTM.emb₂ h₁.tm h₂.tm lfa.reverse)
      (fun _ _ h => ProdMapTM.step_emb₂ h₁.tm h₂.tm h₁.inputAlphabet.invFun
        h₁.outputAlphabet.toFun h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lfa.reverse h)
      s₂ _ _ e₂
  have r8 := ProdMapTM.save2_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun (lgb.map h₂.outputAlphabet.invFun)
    (haltList h₂.tm (lgb.map h₂.outputAlphabet.invFun)).stk lfa.reverse [] none
    (haltList_stk_self _ _)
  rw [update_haltList_stk] at r8
  have hmap2 : (lgb.map h₂.outputAlphabet.invFun).map h₂.outputAlphabet.toFun = lgb := by
    simp [List.map_map, Function.comp_def]
  rw [hmap2, List.append_nil, List.length_map] at r8
  have r9 := ProdMapTM.emit2_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lgb.reverse [] lfa.reverse none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r9
  have r10 := ProdMapTM.sep_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lgb lfa.reverse
  have r11 := ProdMapTM.emit1_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lfa.reverse (false :: lgb) none
  simp only [List.reverse_reverse, List.length_reverse] at r11
  have hdel : delimitBody lfa ++ false :: lgb = delimit lfa ++ lgb := by
    rw [delimit_eq_body, List.append_assoc, List.singleton_append]
  rw [hdel] at r11
  have rAll := (((((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans
    r8).trans r9).trans r10).trans r11
  have hinit : initList M (bitEncode (a, b)) =
      ⟨some (.inr (.inr .split1)), (h₁.tm.initialState, h₂.tm.initialState, none),
        ProdMapTM.mkStk h₁.tm h₂.tm (fun _ => []) (fun _ => [])
          (delimit la ++ lb) [] [] []⟩ := by
    simp only [initList, M, ProdMapTM.tm, bitEncode_pair, la, lb]
    congr 1; funext x
    rcases x with x | x | x
    · simp [ProdMapTM.mkStk]
    · simp [ProdMapTM.mkStk]
    · cases x <;> rfl
  have hhalt : haltList M (bitEncode (Prod.map f g (a, b))) =
      ⟨none, (h₁.tm.initialState, h₂.tm.initialState, none),
        ProdMapTM.mkStk h₁.tm h₂.tm (fun _ => []) (fun _ => [])
          [] (delimit lfa ++ lgb) [] []⟩ := by
    simp only [haltList, M, ProdMapTM.tm, Prod.map_apply, bitEncode_pair, lfa, lgb]
    congr 1; funext x
    rcases x with x | x | x
    · simp [ProdMapTM.mkStk]
    · simp [ProdMapTM.mkStk]
    · cases x <;> rfl
  erw [← hinit, ← hhalt] at rAll
  refine ⟨_, ?_, rAll⟩
  simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hmul1 : pushBound h₁.tm * h₁.time.eval la.length ≤ pushBound h₁.tm * h₁.time.eval N :=
    Nat.mul_le_mul_left _ ht₁_le
  have hmul2 : pushBound h₂.tm * h₂.time.eval lb.length ≤ pushBound h₂.tm * h₂.time.eval N :=
    Nat.mul_le_mul_left _ ht₂_le
  change _ ≤ 4 * N + 10 + (2 * pushBound h₁.tm + 1) * h₁.time.eval N +
    (2 * pushBound h₂.tm + 1) * h₂.time.eval N + 4 * N
  nlinarith

/-- **Pairing `x ↦ (f x, g x)` is polynomial-time.** -/
theorem isPolyTime_pair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) :=
  isPolyTime_dup.comp (isPolyTime_prodMap hf hg)

/-! ### Conditional (`cond`, `ite`) and equality (`beq`) -/

namespace CondTM

open ThreeStk

private inductive Lab | start | readFst | dropSnd | skipFst | readSnd | emit deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.start, .readFst, .dropSnd, .skipFst, .readSnd, .emit], by decide⟩,
    fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .start =>
      .pop .inp (fun _ _ => none) <| .pop .inp (fun _ o => o) <| .pop .inp (fun s _ => s) <|
        .branch (fun o => o == some true)
          (.load (fun _ => none) <| .goto fun _ => .readFst)
          (.load (fun _ => none) <| .goto fun _ => .skipFst)
  | .readFst =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .push .buf (fun o => o.getD false) <| .goto fun _ => .readFst)
        (.load (fun _ => none) <| .goto fun _ => .dropSnd)
  | .dropSnd =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.goto fun _ => .dropSnd)
        (.goto fun _ => .emit)
  | .skipFst =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .goto fun _ => .skipFst)
        (.load (fun _ => none) <| .goto fun _ => .readSnd)
  | .readSnd =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .buf (fun o => o.getD false) <| .goto fun _ => .readSnd)
        (.goto fun _ => .emit)
  | .emit =>
      .pop .buf (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .start
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem readFst_run (x : List Bool) :
    ∀ (rest o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .readFst, v, stk (delimit x ++ rest) o b⟩
        ⟨some .dropSnd, none, stk rest o (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro rest o b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest o b v
      have h := ih rest o (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem dropSnd_run (x : List Bool) :
    ∀ (o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .dropSnd, v, stk x o b⟩ ⟨some .emit, none, stk [] o b⟩ := by
  induction x with
  | nil => intro o b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih o b (some c))

private theorem skipFst_run (x : List Bool) :
    ∀ (rest o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .skipFst, v, stk (delimit x ++ rest) o b⟩
        ⟨some .readSnd, none, stk rest o b⟩ := by
  induction x with
  | nil => intro rest o b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest o b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) (ih rest o b (some c))

private theorem readSnd_run (x : List Bool) :
    ∀ (o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .readSnd, v, stk x o b⟩
        ⟨some .emit, none, stk [] o (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro o b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o b v
      have h := ih o (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emit_run (b : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emit, v, stk [] o b⟩
        ⟨none, none, stk [] (b.reverse ++ o) []⟩ := by
  induction b with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end CondTM

/-- **Conditional branch `(b, (x, y)) ↦ if b then x else y` is polynomial-time.** -/
theorem isPolyTime_cond {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : Bool × (α × α) => if p.1 then p.2.1 else p.2.2) := by
  refine mkBoolPolyTime CondTM.tm rfl rfl
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun ⟨c, x, y⟩ => ?_
  have henc : bitEncode (c, (x, y)) =
      true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y) := rfl
  have hlen : (bitEncode (c, (x, y))).length =
      3 + (2 * (bitEncode x).length + 1 + (bitEncode y).length) := by
    rw [henc, List.length_cons, List.length_cons, List.length_cons, List.length_append,
      length_delimit]; omega
  have hinit : initList CondTM.tm (bitEncode (c, (x, y))) =
      ⟨some .start, none,
        ThreeStk.stk (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ := by
    simp only [initList, CondTM.tm, henc]; congr 1; funext k; cases k <;> rfl
  cases c with
  | true =>
      have h0 : Run CondTM.prog 1
          ⟨some .start, none,
            ThreeStk.stk (true :: true :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩
          ⟨some .readFst, none, ThreeStk.stk (delimit (bitEncode x) ++ bitEncode y) [] []⟩ :=
        Run.single (by simp [CondTM.prog, TM2.stepAux, ThreeStk.stk])
      have h1 := CondTM.readFst_run (bitEncode x) (bitEncode y) [] [] none
      have h2 := CondTM.dropSnd_run (bitEncode y) [] (bitEncode x).reverse none
      have h3 := CondTM.emit_run (bitEncode x).reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h3
      have hhalt : haltList CondTM.tm (bitEncode x) =
          ⟨none, none, ThreeStk.stk [] (bitEncode x) []⟩ := by
        simp only [haltList, CondTM.tm]; congr 1; funext k; cases k <;> rfl
      have hrun := ((h0.trans h1).trans h2).trans h3
      erw [← hinit, ← hhalt] at hrun
      simp only [ite_true]
      refine ⟨_, ?_, hrun⟩; simp; omega
  | false =>
      have h0 : Run CondTM.prog 1
          ⟨some .start, none,
            ThreeStk.stk (true :: false :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩
          ⟨some .skipFst, none, ThreeStk.stk (delimit (bitEncode x) ++ bitEncode y) [] []⟩ :=
        Run.single (by simp [CondTM.prog, TM2.stepAux, ThreeStk.stk])
      have h1 := CondTM.skipFst_run (bitEncode x) (bitEncode y) [] [] none
      have h2 := CondTM.readSnd_run (bitEncode y) [] [] none
      have h3 := CondTM.emit_run (bitEncode y).reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
      have hhalt : haltList CondTM.tm (bitEncode y) =
          ⟨none, none, ThreeStk.stk [] (bitEncode y) []⟩ := by
        simp only [haltList, CondTM.tm]; congr 1; funext k; cases k <;> rfl
      have hrun := ((h0.trans h1).trans h2).trans h3
      erw [← hinit, ← hhalt] at hrun
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨_, ?_, hrun⟩; simp; omega

/-- **If-then-else of polynomial-time functions is polynomial-time.** -/
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  (isPolyTime_pair hc (isPolyTime_pair ht he)).comp isPolyTime_cond

namespace BeqTM

open FourStk

private inductive Lab | read1 | read2 | cmp | clear1 | clear2 deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.read1, .read2, .cmp, .clear1, .clear2], by decide⟩, fun l => by cases l <;> decide⟩

private abbrev St := Option Bool × Option Bool

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab St
  | .read1 =>
      .pop .inp (fun _ o => (o, none)) <| .branch (fun s => s.1 == some true)
        (.pop .inp (fun _ o => (o, none)) <| .push .s1 (fun s => s.1.getD false) <|
          .goto fun _ => .read1)
        (.load (fun _ => (none, none)) <| .goto fun _ => .read2)
  | .read2 =>
      .pop .inp (fun _ o => (o, none)) <| .branch (fun s => s.1.isSome)
        (.push .s2 (fun s => s.1.getD false) <| .goto fun _ => .read2)
        (.load (fun _ => (none, none)) <| .goto fun _ => .cmp)
  | .cmp =>
      .pop .s1 (fun _ o => (o, none)) <| .pop .s2 (fun s o => (s.1, o)) <|
        .branch (fun s => s.1 == s.2)
          (.branch (fun s => s.1.isNone)
            (.load (fun _ => (none, none)) <| .push .out (fun _ => true) <| .halt)
            (.load (fun _ => (none, none)) <| .goto fun _ => .cmp))
          (.load (fun _ => (none, none)) <| .goto fun _ => .clear1)
  | .clear1 =>
      .pop .s1 (fun _ o => (o, none)) <| .branch (fun s => s.1.isSome)
        (.goto fun _ => .clear1)
        (.load (fun _ => (none, none)) <| .goto fun _ => .clear2)
  | .clear2 =>
      .pop .s2 (fun _ o => (o, none)) <| .branch (fun s => s.1.isSome)
        (.goto fun _ => .clear2)
        (.load (fun _ => (none, none)) <| .push .out (fun _ => false) <| .halt)

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .read1
  σ := St
  initialState := (none, none)
  Γk₀Fin := inferInstance
  m := prog

private theorem read1_run (x : List Bool) :
    ∀ (rest a b : List Bool) (v : St),
      Run prog (x.length + 1) ⟨some .read1, v, stk (delimit x ++ rest) [] a b⟩
        ⟨some .read2, (none, none), stk rest [] (x.reverse ++ a) b⟩ := by
  induction x with
  | nil => intro rest a b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest a b v
      have h := ih rest (c :: a) b (some c, none)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem read2_run (x : List Bool) :
    ∀ (a b : List Bool) (v : St),
      Run prog (x.length + 1) ⟨some .read2, v, stk x [] a b⟩
        ⟨some .cmp, (none, none), stk [] [] a (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro a b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro a b v
      have h := ih a (c :: b) (some c, none)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem clear1_run (a : List Bool) :
    ∀ (b : List Bool) (v : St),
      Run prog (a.length + 1) ⟨some .clear1, v, stk [] [] a b⟩
        ⟨some .clear2, (none, none), stk [] [] [] b⟩ := by
  induction a with
  | nil => intro b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c a ih =>
      intro b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih b (some c, none))

private theorem clear2_run (b : List Bool) :
    ∀ (v : St),
      Run prog (b.length + 1) ⟨some .clear2, v, stk [] [] [] b⟩
        ⟨none, (none, none), stk [] [false] [] []⟩ := by
  induction b with
  | nil => intro v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih (some c, none))

private theorem cmp_run (a : List Bool) :
    ∀ (b : List Bool),
      ∃ s ≤ a.length + b.length + 3,
        Run prog s ⟨some .cmp, (none, none), stk [] [] a b⟩
          ⟨none, (none, none), stk [] [decide (a = b)] [] []⟩ := by
  induction a with
  | nil =>
      intro b
      cases b with
      | nil =>
          exact ⟨1, by omega, Run.single (by simp [prog, TM2.stepAux, stk])⟩
      | cons d b =>
          have h0 : Run prog 1 ⟨some .cmp, (none, none), stk [] [] [] (d :: b)⟩
              ⟨some .clear1, (none, none), stk [] [] [] b⟩ :=
            Run.single (by simp [prog, TM2.stepAux, stk])
          have h1 := clear1_run [] b (none, none)
          have h2 := clear2_run b (none, none)
          exact ⟨1 + 1 + (b.length + 1), by simp; omega, (h0.trans h1).trans h2⟩
  | cons c a ih =>
      intro b
      cases b with
      | nil =>
          have h0 : Run prog 1 ⟨some .cmp, (none, none), stk [] [] (c :: a) []⟩
              ⟨some .clear1, (none, none), stk [] [] a []⟩ :=
            Run.single (by simp [prog, TM2.stepAux, stk])
          have h1 := clear1_run a [] (none, none)
          have h2 := clear2_run [] (none, none)
          exact ⟨1 + (a.length + 1) + 1, by simp; omega, (h0.trans h1).trans h2⟩
      | cons d b =>
          by_cases hcd : c = d
          · subst hcd
            obtain ⟨s, hs, hr⟩ := ih b
            have h0 : Run prog 1 ⟨some .cmp, (none, none), stk [] [] (c :: a) (c :: b)⟩
                ⟨some .cmp, (none, none), stk [] [] a b⟩ :=
              Run.single (by simp [prog, TM2.stepAux, stk])
            refine ⟨1 + s, by simp; omega, ?_⟩
            simpa only [List.cons.injEq, true_and] using h0.trans hr
          · have hne : (some c == some d) = false := by simp [beq_eq_false_iff_ne, hcd]
            have h0 : Run prog 1 ⟨some .cmp, (none, none), stk [] [] (c :: a) (d :: b)⟩
                ⟨some .clear1, (none, none), stk [] [] a b⟩ :=
              Run.single (by simp [prog, TM2.stepAux, stk, hne])
            have h1 := clear1_run a b (none, none)
            have h2 := clear2_run b (none, none)
            refine ⟨1 + (a.length + 1) + (b.length + 1), by simp; omega, ?_⟩
            have hdec : decide (c :: a = d :: b) = false := by simp [hcd]
            rw [hdec]
            exact (h0.trans h1).trans h2

end BeqTM

/-- **Decidable equality on any canonical bitstring-encoded type is polynomial-time.** -/
theorem isPolyTime_beq {α : Type} [DecidableEq α] [BitstringEncoding α] :
    IsPolyTime (fun p : α × α => decide (p.1 = p.2)) := by
  refine mkBoolPolyTime BeqTM.tm rfl rfl
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 5) fun ⟨a, b⟩ => ?_
  have h1 := BeqTM.read1_run (bitEncode a) (bitEncode b) [] [] (none, none)
  have h2 := BeqTM.read2_run (bitEncode b) (bitEncode a).reverse [] (none, none)
  simp only [List.append_nil] at h1 h2
  obtain ⟨s, hs, h3⟩ := BeqTM.cmp_run (bitEncode a).reverse (bitEncode b).reverse
  have heq : decide ((bitEncode a).reverse = (bitEncode b).reverse) = decide (a = b) := by
    simp only [List.reverse_inj, bitEncode_injective.eq_iff]
  rw [heq] at h3
  have hlen := length_bitEncode_pair a b
  simp only [List.length_reverse] at hs
  have hinit : initList BeqTM.tm (bitEncode (a, b)) =
      ⟨some .read1, (none, none),
        FourStk.stk (delimit (bitEncode a) ++ bitEncode b) [] [] []⟩ := by
    simp only [initList, BeqTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList BeqTM.tm (bitEncode (decide (a = b))) =
      ⟨none, (none, none), FourStk.stk [] [decide (a = b)] [] []⟩ := by
    simp only [haltList, BeqTM.tm, bitEncode_bool]; congr 1; funext k; cases k <;> rfl
  have hrun := (h1.trans h2).trans h3
  erw [← hinit, ← hhalt] at hrun
  exact ⟨_, by simp; omega, hrun⟩

/-! ### List primitives (`cons`, `isEmpty`, `tail`, `headD`, `append`) -/

/-- **List `cons` is polynomial-time (bit-identical to pair encoding).** -/
theorem isPolyTime_cons {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) := by
  let M : FinTM2 := {
    K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool, Λ := Unit, main := (),
    σ := Unit, initialState := (), Γk₀Fin := inferInstance, m := fun _ => .halt }
  refine mkBoolPolyTime M rfl rfl (Polynomial.C 1) fun ⟨a, l⟩ => ?_
  refine ⟨1, by simp, Run.single ?_⟩
  simp [M, haltList, TM2.stepAux, bitEncode_pair, bitEncode_cons]

namespace IsEmptyTM

open ConstTM

private inductive Lab | start | drain deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.start, .drain], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab Bool
  | .start =>
      .pop .inp (fun _ o => o.isSome) <| .branch id
        (.goto fun _ => .drain)
        (.push .out (fun _ => true) <| .halt)
  | .drain =>
      .pop .inp (fun _ o => o.isSome) <| .branch id
        (.goto fun _ => .drain)
        (.push .out (fun _ => false) <| .halt)

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .start
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstance
  m := prog

private theorem drain_run (x : List Bool) :
    ∀ (v : Bool),
      Run prog (x.length + 1) ⟨some .drain, v, stk x []⟩ ⟨none, false, stk [] [false]⟩ := by
  induction x with
  | nil => intro v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih true)

end IsEmptyTM

/-- **`List.isEmpty` is polynomial-time.** -/
theorem isPolyTime_isEmpty {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun l : List α => l.isEmpty) := by
  refine mkBoolPolyTime IsEmptyTM.tm rfl rfl
    (Polynomial.X + Polynomial.C 2) fun l => ?_
  have hinit : initList IsEmptyTM.tm (bitEncode l) =
      ⟨some .start, false, ConstTM.stk (bitEncode l) []⟩ := by
    simp only [initList, IsEmptyTM.tm]; congr 1; funext k; cases k <;> rfl
  cases l with
  | nil =>
      have hhalt : haltList IsEmptyTM.tm (bitEncode true) =
          ⟨none, false, ConstTM.stk [] [true]⟩ := by
        simp only [haltList, IsEmptyTM.tm, bitEncode_bool]; congr 1; funext k; cases k <;> rfl
      have hrun : Run IsEmptyTM.prog 1
          ⟨some .start, false, ConstTM.stk [] []⟩ ⟨none, false, ConstTM.stk [] [true]⟩ :=
        Run.single (by simp [IsEmptyTM.prog, TM2.stepAux, ConstTM.stk])
      rw [bitEncode_nil] at hinit
      erw [← hinit, ← hhalt] at hrun
      simp only [List.isEmpty_nil]
      exact ⟨1, by simp, hrun⟩
  | cons a rest =>
      have hne : bitEncode (a :: rest) ≠ [] := by
        intro h
        have hlen := length_bitEncode_cons a rest
        simp [h] at hlen
        omega
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
      have h0 : Run IsEmptyTM.prog 1
          ⟨some .start, false, ConstTM.stk (c :: cs) []⟩
          ⟨some .drain, true, ConstTM.stk cs []⟩ :=
        Run.single (by simp [IsEmptyTM.prog, TM2.stepAux, ConstTM.stk])
      have h1 := IsEmptyTM.drain_run cs true
      have hlen_cs : (bitEncode (a :: rest)).length = cs.length + 1 := by simp [hcs]
      have hhalt : haltList IsEmptyTM.tm (bitEncode false) =
          ⟨none, false, ConstTM.stk [] [false]⟩ := by
        simp only [haltList, IsEmptyTM.tm, bitEncode_bool]; congr 1; funext k; cases k <;> rfl
      have hrun := h0.trans h1
      rw [← hcs] at hrun
      erw [← hinit, ← hhalt] at hrun
      simp only [List.isEmpty_cons]
      exact ⟨1 + (cs.length + 1), by simp; omega, hrun⟩

namespace TailTM

open ThreeStk

private inductive Lab | start | skip | read | emit deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.start, .skip, .read, .emit], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .start =>
      .peek .inp (fun _ o => o) <| .branch Option.isSome
        (.load (fun _ => none) <| .goto fun _ => .skip)
        .halt
  | .skip =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .goto fun _ => .skip)
        (.load (fun _ => none) <| .goto fun _ => .read)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .buf (fun o => o.getD false) <| .goto fun _ => .read)
        (.goto fun _ => .emit)
  | .emit =>
      .pop .buf (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .start
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem skip_run (x : List Bool) :
    ∀ (rest o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .skip, v, stk (delimit x ++ rest) o b⟩
        ⟨some .read, none, stk rest o b⟩ := by
  induction x with
  | nil => intro rest o b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest o b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) (ih rest o b (some c))

private theorem read_run (x : List Bool) :
    ∀ (o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read, v, stk x o b⟩
        ⟨some .emit, none, stk [] o (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro o b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o b v
      have h := ih o (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emit_run (b : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emit, v, stk [] o b⟩
        ⟨none, none, stk [] (b.reverse ++ o) []⟩ := by
  induction b with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end TailTM

/-- **`List.tail` is polynomial-time.** -/
theorem isPolyTime_tail {α : Type} [BitstringEncoding α] :
    IsPolyTime (List.tail : List α → List α) := by
  refine mkBoolPolyTime TailTM.tm rfl rfl
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun l => ?_
  have hinit : initList TailTM.tm (bitEncode l) =
      ⟨some .start, none, ThreeStk.stk (bitEncode l) [] []⟩ := by
    simp only [initList, TailTM.tm]; congr 1; funext k; cases k <;> rfl
  cases l with
  | nil =>
      have hhalt : haltList TailTM.tm (bitEncode ([] : List α)) =
          ⟨none, none, ThreeStk.stk [] [] []⟩ := by
        simp only [haltList, TailTM.tm, bitEncode_nil]; congr 1; funext k; cases k <;> rfl
      have hrun : Run TailTM.prog 1
          ⟨some .start, none, ThreeStk.stk [] [] []⟩ ⟨none, none, ThreeStk.stk [] [] []⟩ :=
        Run.single (by simp [TailTM.prog, TM2.stepAux, ThreeStk.stk])
      rw [bitEncode_nil] at hinit
      erw [← hinit, ← hhalt] at hrun
      simp only [List.tail_nil]
      exact ⟨1, by simp, hrun⟩
  | cons a rest =>
      have hne : (bitEncode (a :: rest)).head?.isSome = true := by
        have h := length_bitEncode_cons a rest
        cases hcons : bitEncode (a :: rest) with
        | nil => simp [hcons] at h; omega
        | cons _ _ => rfl
      have h0 : Run TailTM.prog 1
          ⟨some .start, none, ThreeStk.stk (bitEncode (a :: rest)) [] []⟩
          ⟨some .skip, none, ThreeStk.stk (delimit (bitEncode a) ++ bitEncode rest) [] []⟩ := by
        refine Run.single ?_
        simp only [TailTM.prog, TM2.stepAux, ThreeStk.stk, hne, Bool.cond_true]
        rw [bitEncode_cons]
      have h1 := TailTM.skip_run (bitEncode a) (bitEncode rest) [] [] none
      have h2 := TailTM.read_run (bitEncode rest) [] [] none
      have h3 := TailTM.emit_run (bitEncode rest).reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
      have hlen := length_bitEncode_cons a rest
      have hhalt : haltList TailTM.tm (bitEncode rest) =
          ⟨none, none, ThreeStk.stk [] (bitEncode rest) []⟩ := by
        simp only [haltList, TailTM.tm]; congr 1; funext k; cases k <;> rfl
      have hrun := ((h0.trans h1).trans h2).trans h3
      erw [← hinit, ← hhalt] at hrun
      simp only [List.tail_cons]
      refine ⟨_, ?_, hrun⟩; simp; omega

namespace HeadDTM

open FourStk

private inductive Lab | readL | checkL | readD | emitS2 | revL | dropD | unDel | clearS2 | emitS1
  deriving DecidableEq

private instance : Fintype Lab :=
  ⟨⟨↑[Lab.readL, .checkL, .readD, .emitS2, .revL, .dropD, .unDel, .clearS2, .emitS1], by decide⟩,
    fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .readL =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .push .s1 (fun o => o.getD false) <| .goto fun _ => .readL)
        (.load (fun _ => none) <| .goto fun _ => .checkL)
  | .checkL =>
      .peek .s1 (fun _ o => o) <| .branch Option.isSome
        (.load (fun _ => none) <| .goto fun _ => .revL)
        (.load (fun _ => none) <| .goto fun _ => .readD)
  | .readD =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .s2 (fun o => o.getD false) <| .goto fun _ => .readD)
        (.goto fun _ => .emitS2)
  | .emitS2 =>
      .pop .s2 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emitS2)
        .halt
  | .revL =>
      .pop .s1 (fun _ o => o) <| .branch Option.isSome
        (.push .s2 (fun o => o.getD false) <| .goto fun _ => .revL)
        (.goto fun _ => .dropD)
  | .dropD =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.goto fun _ => .dropD)
        (.goto fun _ => .unDel)
  | .unDel =>
      .pop .s2 (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .s2 (fun _ o => o) <| .push .s1 (fun o => o.getD false) <| .goto fun _ => .unDel)
        (.load (fun _ => none) <| .goto fun _ => .clearS2)
  | .clearS2 =>
      .pop .s2 (fun _ o => o) <| .branch Option.isSome
        (.goto fun _ => .clearS2)
        (.goto fun _ => .emitS1)
  | .emitS1 =>
      .pop .s1 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emitS1)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .readL
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem readL_run (x : List Bool) :
    ∀ (rest a b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .readL, v, stk (delimit x ++ rest) [] a b⟩
        ⟨some .checkL, none, stk rest [] (x.reverse ++ a) b⟩ := by
  induction x with
  | nil => intro rest a b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest a b v
      have h := ih rest (c :: a) b (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem readD_run (x : List Bool) :
    ∀ (b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .readD, v, stk x [] [] b⟩
        ⟨some .emitS2, none, stk [] [] [] (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro b v
      have h := ih (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emitS2_run (b : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emitS2, v, stk [] o [] b⟩
        ⟨none, none, stk [] (b.reverse ++ o) [] []⟩ := by
  induction b with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem revL_run (a : List Bool) :
    ∀ (i b : List Bool) (v : Option Bool),
      Run prog (a.length + 1) ⟨some .revL, v, stk i [] a b⟩
        ⟨some .dropD, none, stk i [] [] (a.reverse ++ b)⟩ := by
  induction a with
  | nil => intro i b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c a ih =>
      intro i b v
      have h := ih i (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem dropD_run (x : List Bool) :
    ∀ (b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .dropD, v, stk x [] [] b⟩
        ⟨some .unDel, none, stk [] [] [] b⟩ := by
  induction x with
  | nil => intro b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih b (some c))

private theorem unDel_run (x : List Bool) :
    ∀ (rest a : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .unDel, v, stk [] [] a (delimit x ++ rest)⟩
        ⟨some .clearS2, none, stk [] [] (x.reverse ++ a) rest⟩ := by
  induction x with
  | nil => intro rest a v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest a v
      have h := ih rest (c :: a) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem clearS2_run (b : List Bool) :
    ∀ (a : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .clearS2, v, stk [] [] a b⟩
        ⟨some .emitS1, none, stk [] [] a []⟩ := by
  induction b with
  | nil => intro a v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro a v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih a (some c))

private theorem emitS1_run (a : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (a.length + 1) ⟨some .emitS1, v, stk [] o a []⟩
        ⟨none, none, stk [] (a.reverse ++ o) [] []⟩ := by
  induction a with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c a ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end HeadDTM

/-- **`List.headD` is polynomial-time.** -/
theorem isPolyTime_headD {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × α => p.1.headD p.2) := by
  refine mkBoolPolyTime HeadDTM.tm rfl rfl
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 8) fun ⟨l, d⟩ => ?_
  have h1 := HeadDTM.readL_run (bitEncode l) (bitEncode d) [] [] none
  simp only [List.append_nil] at h1
  have hlen := length_bitEncode_pair l d
  have hinit : initList HeadDTM.tm (bitEncode (l, d)) =
      ⟨some .readL, none, FourStk.stk (delimit (bitEncode l) ++ bitEncode d) [] [] []⟩ := by
    simp only [initList, HeadDTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  cases l with
  | nil =>
      have hchk : Run HeadDTM.prog 1
          ⟨some .checkL, none, FourStk.stk (bitEncode d) [] [] []⟩
          ⟨some .readD, none, FourStk.stk (bitEncode d) [] [] []⟩ :=
        Run.single (by simp [HeadDTM.prog, TM2.stepAux, FourStk.stk])
      have h2 := HeadDTM.readD_run (bitEncode d) [] none
      have h3 := HeadDTM.emitS2_run (bitEncode d).reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
      have hhalt : haltList HeadDTM.tm (bitEncode d) =
          ⟨none, none, FourStk.stk [] (bitEncode d) [] []⟩ := by
        simp only [haltList, HeadDTM.tm]; congr 1; funext k; cases k <;> rfl
      simp only [bitEncode_nil, List.reverse_nil] at h1
      have hrun := ((h1.trans hchk).trans h2).trans h3
      rw [bitEncode_nil] at hinit
      erw [← hinit, ← hhalt] at hrun
      simp only [List.headD_nil]
      refine ⟨_, ?_, hrun⟩; simp; omega
  | cons a rest =>
      have hne : (bitEncode (a :: rest)).reverse.head?.isSome = true := by
        have h := length_bitEncode_cons a rest
        cases hrev : (bitEncode (a :: rest)).reverse with
        | nil =>
            have : (bitEncode (a :: rest)).length = 0 := by
              simpa [List.length_reverse] using congrArg List.length hrev
            omega
        | cons _ _ => rfl
      have hchk : Run HeadDTM.prog 1
          ⟨some .checkL, none, FourStk.stk (bitEncode d) [] (bitEncode (a :: rest)).reverse []⟩
          ⟨some .revL, none, FourStk.stk (bitEncode d) [] (bitEncode (a :: rest)).reverse []⟩ :=
        Run.single (by simp only [HeadDTM.prog, TM2.stepAux, FourStk.stk, hne, Bool.cond_true])
      have h2 := HeadDTM.revL_run (bitEncode (a :: rest)).reverse (bitEncode d) [] none
      have h3 := HeadDTM.dropD_run (bitEncode d) (bitEncode (a :: rest)) none
      have h4 := HeadDTM.unDel_run (bitEncode a) (bitEncode rest) [] none
      have h5 := HeadDTM.clearS2_run (bitEncode rest) (bitEncode a).reverse none
      have h6 := HeadDTM.emitS1_run (bitEncode a).reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3 h4 h5 h6
      have h2' : Run HeadDTM.prog ((bitEncode (a :: rest)).length + 1)
          ⟨some .revL, none, FourStk.stk (bitEncode d) [] (bitEncode (a :: rest)).reverse []⟩
          ⟨some .dropD, none, FourStk.stk (bitEncode d) [] [] (bitEncode (a :: rest))⟩ := h2
      have h3' : Run HeadDTM.prog ((bitEncode d).length + 1)
          ⟨some .dropD, none, FourStk.stk (bitEncode d) [] [] (bitEncode (a :: rest))⟩
          ⟨some .unDel, none,
            FourStk.stk [] [] [] (delimit (bitEncode a) ++ bitEncode rest)⟩ := by
        simpa only [bitEncode_cons] using h3
      have hlen_cons := length_bitEncode_cons a rest
      have hhalt : haltList HeadDTM.tm (bitEncode a) =
          ⟨none, none, FourStk.stk [] (bitEncode a) [] []⟩ := by
        simp only [haltList, HeadDTM.tm]; congr 1; funext k; cases k <;> rfl
      have hrun := (((((h1.trans hchk).trans h2').trans h3').trans h4).trans h5).trans h6
      erw [← hinit, ← hhalt] at hrun
      simp only [List.headD_cons]
      refine ⟨_, ?_, hrun⟩; simp; omega

namespace AppendTM

open FourStk

private inductive Lab | read1 | read2 | emit2 | emit1 deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.read1, .read2, .emit2, .emit1], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .read1 =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .push .s1 (fun o => o.getD false) <| .goto fun _ => .read1)
        (.load (fun _ => none) <| .goto fun _ => .read2)
  | .read2 =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .s2 (fun o => o.getD false) <| .goto fun _ => .read2)
        (.goto fun _ => .emit2)
  | .emit2 =>
      .pop .s2 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit2)
        (.goto fun _ => .emit1)
  | .emit1 =>
      .pop .s1 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit1)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .read1
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem read1_run (x : List Bool) :
    ∀ (rest a b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read1, v, stk (delimit x ++ rest) [] a b⟩
        ⟨some .read2, none, stk rest [] (x.reverse ++ a) b⟩ := by
  induction x with
  | nil => intro rest a b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest a b v
      have h := ih rest (c :: a) b (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem read2_run (x : List Bool) :
    ∀ (a b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read2, v, stk x [] a b⟩
        ⟨some .emit2, none, stk [] [] a (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro a b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro a b v
      have h := ih a (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emit2_run (b : List Bool) :
    ∀ (o a : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emit2, v, stk [] o a b⟩
        ⟨some .emit1, none, stk [] (b.reverse ++ o) a []⟩ := by
  induction b with
  | nil => intro o a v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o a v
      have h := ih (c :: o) a (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emit1_run (a : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (a.length + 1) ⟨some .emit1, v, stk [] o a []⟩
        ⟨none, none, stk [] (a.reverse ++ o) [] []⟩ := by
  induction a with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c a ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end AppendTM

/-- **`List.append` is polynomial-time.** -/
theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  refine mkBoolPolyTime AppendTM.tm rfl rfl
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun ⟨l₁, l₂⟩ => ?_
  have h1 := AppendTM.read1_run (bitEncode l₁) (bitEncode l₂) [] [] none
  have h2 := AppendTM.read2_run (bitEncode l₂) (bitEncode l₁).reverse [] none
  have h3 := AppendTM.emit2_run (bitEncode l₂).reverse [] (bitEncode l₁).reverse none
  have h4 := AppendTM.emit1_run (bitEncode l₁).reverse (bitEncode l₂) none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3 h4
  have hlen := length_bitEncode_pair l₁ l₂
  have hinit : initList AppendTM.tm (bitEncode (l₁, l₂)) =
      ⟨some .read1, none, FourStk.stk (delimit (bitEncode l₁) ++ bitEncode l₂) [] [] []⟩ := by
    simp only [initList, AppendTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList AppendTM.tm (bitEncode (l₁ ++ l₂)) =
      ⟨none, none, FourStk.stk [] (bitEncode l₁ ++ bitEncode l₂) [] []⟩ := by
    simp only [haltList, AppendTM.tm, bitEncode_append]; congr 1; funext k; cases k <;> rfl
  have hrun := ((h1.trans h2).trans h3).trans h4
  erw [← hinit, ← hhalt] at hrun
  exact ⟨_, by simp; omega, hrun⟩

/-! ### Natural-number bit conversion (`encodeNatBits` and `bitsToNat`) -/

/-- **Converting a natural number to its binary bit list (`Computability.encodeNat`) is
polynomial-time.** -/
theorem isPolyTime_encodeNatBits : IsPolyTime (fun n : ℕ => Computability.encodeNat n) := by
  refine ⟨{
    tm := Cslib.Complexity.DenseSAT.EncodeBits.tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Cslib.Complexity.DenseSAT.EncodeBits.computable.time
    outputsFun := fun n => Cslib.Complexity.DenseSAT.EncodeBits.computable.outputsFun
      (Computability.encodeNat n) }⟩

/-- **Least-significant-bit-first binary decoding of a bit list to `ℕ`.**
Abbreviates `MetaMathlibExt.TM2Recursive.bitsVal`. -/
abbrev bitsToNat : List Bool → ℕ := MetaMathlibExt.TM2Recursive.bitsVal

@[simp] theorem bitsToNat_nil : bitsToNat [] = 0 := rfl

@[simp] theorem bitsToNat_cons (b : Bool) (l : List Bool) :
    bitsToNat (b :: l) = 2 * bitsToNat l + if b then 1 else 0 := by
  cases b <;> rfl

/-- **`bitsToNat` inverts `Computability.encodeNat`.** -/
@[simp] theorem bitsToNat_encodeNat (n : ℕ) : bitsToNat (Computability.encodeNat n) = n :=
  MetaMathlibExt.TM2Recursive.bitsVal_encodeNat n

private theorem encodeNat_two_mul_succ (k : ℕ) :
    Computability.encodeNat (2 * (k + 1)) = false :: Computability.encodeNat (k + 1) := by
  have hpos : ∃ p : PosNum, ((k + 1 : ℕ) : Num) = Num.pos p := by
    cases h : ((k + 1 : ℕ) : Num) with
    | zero =>
        have := congrArg (fun x : Num => (x : ℕ)) h
        simp at this
    | pos p => exact ⟨p, rfl⟩
  obtain ⟨p, hp⟩ := hpos
  have hpval : (p : ℕ) = k + 1 := by
    have := congrArg (fun x : Num => (x : ℕ)) hp
    simpa using this.symm
  have h2 : ((2 * (k + 1) : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
    have hcast : ((Num.pos (PosNum.bit0 p) : Num) : ℕ) = 2 * (k + 1) := by
      simp [PosNum.cast_bit0, hpval]; omega
    rw [← hcast, Num.of_to_nat]
  simp only [Computability.encodeNat, h2, hp, Computability.encodeNum, Computability.encodePosNum]

private theorem encodeNat_two_mul_add_one (n : ℕ) :
    Computability.encodeNat (2 * n + 1) = true :: Computability.encodeNat n := by
  cases n with
  | zero => rfl
  | succ k =>
      have hpos : ∃ p : PosNum, ((k + 1 : ℕ) : Num) = Num.pos p := by
        cases h : ((k + 1 : ℕ) : Num) with
        | zero =>
            have := congrArg (fun x : Num => (x : ℕ)) h
            simp at this
        | pos p => exact ⟨p, rfl⟩
      obtain ⟨p, hp⟩ := hpos
      have hpval : (p : ℕ) = k + 1 := by
        have := congrArg (fun x : Num => (x : ℕ)) hp
        simpa using this.symm
      have h2 : ((2 * (k + 1) + 1 : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
        have hcast : ((Num.pos (PosNum.bit1 p) : Num) : ℕ) = 2 * (k + 1) + 1 := by
          simp [PosNum.cast_bit1, hpval]; omega
        rw [← hcast, Num.of_to_nat]
      simp only [Computability.encodeNat, h2, hp, Computability.encodeNum,
        Computability.encodePosNum]

private theorem dropWhile_append_false_of_eq_nil (xs : List Bool)
    (h : xs.dropWhile (fun x => !x) = []) : (xs ++ [false]).dropWhile (fun x => !x) = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      cases y with
      | false =>
          simp only [List.cons_append, List.dropWhile_cons, Bool.not_false, ite_true] at h ⊢
          exact ih h
      | true => simp at h

private theorem dropWhile_append_of_ne_nil (xs ys : List Bool)
    (h : xs.dropWhile (fun x => !x) ≠ []) :
    (xs ++ ys).dropWhile (fun x => !x) = xs.dropWhile (fun x => !x) ++ ys := by
  induction xs with
  | nil => simp at h
  | cons y zs ih =>
      cases y with
      | false =>
          simp only [List.cons_append, List.dropWhile_cons, Bool.not_false, ite_true] at h ⊢
          exact ih h
      | true => simp

private theorem dropWhile_append_true (xs : List Bool) :
    (xs ++ [true]).dropWhile (fun x => !x) = xs.dropWhile (fun x => !x) ++ [true] := by
  induction xs with
  | nil => simp
  | cons y zs ih =>
      cases y with
      | false =>
          simp only [List.cons_append, List.dropWhile_cons, Bool.not_false, ite_true]
          exact ih
      | true => simp

private theorem encodeNat_bitsToNat (l : List Bool) :
    Computability.encodeNat (bitsToNat l) = (l.reverse.dropWhile (fun b => !b)).reverse := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b with
      | false =>
          simp only [bitsToNat_cons, Bool.false_eq_true, ite_false, Nat.add_zero]
          cases hval : bitsToNat l with
          | zero =>
              have hempty : l.reverse.dropWhile (fun x => !x) = [] := by
                have : (l.reverse.dropWhile (fun x => !x)).reverse = [] := by
                  rw [← ih, hval]; rfl
                simpa using congrArg List.reverse this
              simp [List.reverse_cons, dropWhile_append_false_of_eq_nil _ hempty]
              rfl
          | succ k =>
              have hne : l.reverse.dropWhile (fun x => !x) ≠ [] := by
                intro hempty
                have : Computability.encodeNat (k + 1) = [] := by
                  rw [← hval, ih, hempty]; rfl
                have hlen := MetaMathlibExt.BinaryNatEncoding.length_encodeNat (k + 1)
                rw [this] at hlen
                have hpos : 0 < (k + 1).size := Nat.size_pos.mpr (Nat.succ_pos k)
                simp at hlen; omega
              rw [encodeNat_two_mul_succ, ← hval, ih, List.reverse_cons,
                dropWhile_append_of_ne_nil _ _ hne, List.reverse_append, List.reverse_singleton,
                List.singleton_append]
      | true =>
          simp only [bitsToNat_cons, ite_true]
          rw [encodeNat_two_mul_add_one, ih, List.reverse_cons, dropWhile_append_true,
            List.reverse_append, List.reverse_singleton, List.singleton_append]

namespace DecodeNatTM

open ThreeStk

private inductive Lab | read | strip | emit deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.read, .strip, .emit], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.pop .inp (fun _ o => o) <| .pop .inp (fun s _ => s) <|
          .push .buf (fun o => o.getD false) <| .goto fun _ => .read)
        (.goto fun _ => .strip)
  | .strip =>
      .peek .buf (fun _ o => o) <| .branch (fun o => o == some false)
        (.pop .buf (fun _ _ => none) <| .goto fun _ => .strip)
        (.load (fun _ => none) <| .goto fun _ => .emit)
  | .emit =>
      .pop .buf (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .read
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem read_run (l : List Bool) :
    ∀ (b : List Bool) (v : Option Bool),
      Run prog (l.length + 1) ⟨some .read, v, stk (bitEncode l) [] b⟩
        ⟨some .strip, none, stk [] [] (l.reverse ++ b)⟩ := by
  induction l with
  | nil => intro b v; exact Run.single (by simp [prog, TM2.stepAux, bitEncode_nil, stk])
  | cons c l ih =>
      intro b v
      have h := ih (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, bitEncode_cons, bitEncode_bool, delimit, stk]

private theorem strip_run (b : List Bool) :
    ∀ (v : Option Bool),
      ∃ s ≤ b.length + 1,
        Run prog s ⟨some .strip, v, stk [] [] b⟩
          ⟨some .emit, none, stk [] [] (b.dropWhile (fun x => !x))⟩ := by
  induction b with
  | nil => intro v; exact ⟨1, by omega, Run.single (by simp [prog, TM2.stepAux, stk])⟩
  | cons c b ih =>
      intro v
      cases c with
      | false =>
          obtain ⟨s, hs, hr⟩ := ih none
          refine ⟨1 + s, by simp; omega, ?_⟩
          have h0 : Run prog 1 ⟨some .strip, v, stk [] [] (false :: b)⟩
              ⟨some .strip, none, stk [] [] b⟩ :=
            Run.single (by simp [prog, TM2.stepAux, stk])
          simpa [List.dropWhile_cons] using h0.trans hr
      | true =>
          exact ⟨1, by simp, Run.single (by simp [prog, TM2.stepAux, stk])⟩

private theorem emit_run (b : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emit, v, stk [] o b⟩
        ⟨none, none, stk [] (b.reverse ++ o) []⟩ := by
  induction b with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end DecodeNatTM

/-- **`bitsToNat` is polynomial-time.** -/
theorem isPolyTime_bitsToNat : IsPolyTime bitsToNat := by
  refine mkBoolPolyTime DecodeNatTM.tm rfl rfl
    (Polynomial.X + Polynomial.C 3) fun l => ?_
  have h1 := DecodeNatTM.read_run l [] none
  simp only [List.append_nil] at h1
  obtain ⟨s2, hs2, h2⟩ := DecodeNatTM.strip_run l.reverse none
  have h3 := DecodeNatTM.emit_run (l.reverse.dropWhile (fun x => !x)) [] none
  simp only [List.append_nil] at h3
  have hlen_drop : (l.reverse.dropWhile (fun x => !x)).length ≤ l.length := by
    have := List.Sublist.length_le (List.dropWhile_sublist (l := l.reverse) (p := fun x => !x))
    simpa using this
  have hlen_enc := length_bitEncode_list_bool l
  simp only [List.length_reverse] at hs2
  have hinit : initList DecodeNatTM.tm (bitEncode l) =
      ⟨some .read, none, ThreeStk.stk (bitEncode l) [] []⟩ := by
    simp only [initList, DecodeNatTM.tm]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList DecodeNatTM.tm (bitEncode (bitsToNat l)) =
      ⟨none, none, ThreeStk.stk [] (l.reverse.dropWhile (fun x => !x)).reverse []⟩ := by
    simp only [haltList, DecodeNatTM.tm,
      MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, encodeNat_bitsToNat]
    congr 1; funext k; cases k <;> rfl
  have hrun := (h1.trans h2).trans h3
  erw [← hinit, ← hhalt] at hrun
  exact ⟨_, by simp; omega, hrun⟩

/-! ### Polynomial-bounded iteration and `List.foldl` -/

/-- **Bounded iteration with a polynomial intermediate length bound is polynomial-time.**
Generalizes `MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate` from an additive step bound to
any polynomial bound `L` on the encoding lengths of `f^[i] b` for `i ≤ (bitEncode b).length + 1`. -/
theorem isPolyTime_iterate_poly {β : Type} [BitstringEncoding β] {f : β → β}
    (hf : IsPolyTime f) (L : Polynomial ℕ)
    (hL : ∀ (b : β) (i : ℕ), i ≤ (bitEncode b).length + 1 →
      (bitEncode (f^[i] b)).length ≤ L.eval (bitEncode b).length) :
    IsPolyTime (fun b => f^[(bitEncode b).length + 1] b) := by
  obtain ⟨h⟩ := hf
  let T : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 +
      (Polynomial.X + 1) * (h.time.comp L + Polynomial.C 4 * L + Polynomial.C 3)
  refine ⟨{
    tm := iterTM h.tm (glue h h)
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := T
    outputsFun := fun b => Classical.choice <| by
      set N := (bitEncode b).length with hNdef
      let φ := glue h h
      have henc : (BitstringEncoding.toEncoding (α := β)).encode b = bitEncode b := rfl
      have hN : (inp h b).length = N := by simp [inp, henc, N]
      have P₁ := cnt_loop φ (inp h b) h.tm.initialState none
        (initList h.tm (inp h b)).stk [] [] (initList_stk_self _)
      rw [update_initList_stk] at P₁
      have P₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
        ((inp h b).reverse ++ [])
      have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
          inp h b := by simp
      rw [ht, update_nil_eq_initList] at P₂
      obtain ⟨s', hs', P₃⟩ := run_loop h (L.eval N) N b ((inp h b).reverse ++ [])
        (by simp [hN]) (fun i hi => hL b i hi)
      refine ⟨{
        steps := s' + (2 * ((inp h b).reverse ++ []).length + 1) + (2 * (inp h b).length + 1)
        evals_in_steps := ?_
        steps_le_m := ?_ }⟩
      · change (flip bind (iterTM h.tm φ).step)^[_]
            (some (initList (iterTM h.tm φ) (inp h b))) =
          Option.map (haltList (iterTM h.tm φ)) (some (out h (f^[N + 1] b)))
        simp only [Option.map]
        rw [initList_iterTM, haltList_iterTM]
        change (flip bind (TM2.step (TM2Iteration.prog h.tm φ)))^[_] _ = _
        erw [iterate_add_apply (flip bind (TM2.step (TM2Iteration.prog h.tm φ))),
          iterate_add_apply (flip bind (TM2.step (TM2Iteration.prog h.tm φ)))]
        erw [P₁, P₂]
        exact P₃
      · simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN]
        change _ ≤ T.eval N
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
        change s' ≤ (N + 1) * (h.time.eval (L.eval N) + 4 * L.eval N + 3) at hs'
        omega }⟩

private def foldStep {σ α : Type} (step : σ × α → σ) : σ × List α → σ × List α
  | (s, []) => (s, [])
  | (s, a :: rest) => (step (s, a), rest)

private theorem foldStep_iterate_eq_foldl {σ α : Type} (step : σ × α → σ) :
    ∀ (l : List α) (s : σ) (n : ℕ), l.length ≤ n →
      (foldStep step)^[n] (s, l) = (l.foldl (fun acc a => step (acc, a)) s, []) := by
  intro l
  induction l with
  | nil =>
      intro s n _
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply, foldStep]; exact ih (Nat.zero_le _)
  | cons a rest ih =>
      intro s n hn
      cases n with
      | zero => simp at hn
      | succ n =>
          rw [iterate_succ_apply, foldStep, List.foldl_cons]
          exact ih (step (s, a)) n (by simpa using hn)

private theorem foldStep_iterate_take {σ α : Type} (step : σ × α → σ) :
    ∀ (i : ℕ) (s : σ) (l : List α),
      (foldStep step)^[i] (s, l) =
        ((l.take i).foldl (fun acc a => step (acc, a)) s, l.drop i) := by
  intro i
  induction i with
  | zero => intro s l; simp
  | succ i ih =>
      intro s l
      cases l with
      | nil =>
          rw [iterate_succ_apply, foldStep, ih]
          simp
      | cons a rest =>
          rw [iterate_succ_apply, foldStep, ih]
          simp [List.take_succ_cons, List.drop_succ_cons, List.foldl_cons]

private theorem length_bitEncode_drop_le {α : Type} [BitstringEncoding α] (l : List α) (i : ℕ) :
    (bitEncode (l.drop i)).length ≤ (bitEncode l).length := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
      cases l with
      | nil => simp
      | cons a rest =>
          simp only [List.drop_succ_cons]
          exact (ih rest).trans (by rw [length_bitEncode_cons]; omega)

/-- **Polynomial-time `List.foldl`.** Given a polynomial-time step function `step : σ × α → σ`
and a polynomial bound `B` on the intermediate accumulator encoding lengths during the fold,
`fun (s₀, l) => l.foldl (fun acc a => step (acc, a)) s₀` is polynomial-time. -/
theorem isPolyTime_foldl_poly {σ α : Type} [BitstringEncoding σ] [BitstringEncoding α]
    [Inhabited α] {step : σ × α → σ} (hstep : IsPolyTime step) (B : Polynomial ℕ)
    (hB : ∀ (s₀ : σ) (l : List α) (i : ℕ), i ≤ l.length →
      (bitEncode ((l.take i).foldl (fun acc a => step (acc, a)) s₀)).length ≤
        B.eval (bitEncode (s₀, l)).length) :
    IsPolyTime (fun p : σ × List α => p.2.foldl (fun acc a => step (acc, a)) p.1) := by
  have hfoldStep : IsPolyTime (foldStep step) := by
    have h_eq : foldStep step = fun p : σ × List α =>
        if p.2.isEmpty then p
        else (step (p.1, p.2.headD default), p.2.tail) := by
      funext ⟨s, l⟩
      cases l <;> rfl
    rw [h_eq]
    refine isPolyTime_ite
      (isPolyTime_snd.comp isPolyTime_isEmpty)
      isPolyTime_id
      (isPolyTime_pair
        ((isPolyTime_pair isPolyTime_fst
          ((isPolyTime_pair isPolyTime_snd (isPolyTime_const default)).comp isPolyTime_headD)).comp
            hstep)
        (isPolyTime_snd.comp isPolyTime_tail))
  let L : Polynomial ℕ := Polynomial.C 2 * B + Polynomial.X + Polynomial.C 1
  have hiter := isPolyTime_iterate_poly hfoldStep L (fun ⟨s₀, l⟩ i _ => by
    rw [foldStep_iterate_take, length_bitEncode_pair]
    have htake : l.take i = l.take (min i l.length) := by
      by_cases h : i ≤ l.length
      · simp [Nat.min_eq_left h]
      · simp [Nat.min_eq_right (Nat.le_of_not_ge h), List.take_of_length_le (Nat.le_of_not_ge h)]
    have h1 := hB s₀ l (min i l.length) (Nat.min_le_right _ _)
    rw [← htake] at h1
    have h2 : (bitEncode (l.drop i)).length ≤ (bitEncode (s₀, l)).length := by
      have := length_bitEncode_drop_le l i
      have := length_bitEncode_pair s₀ l
      omega
    simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hcomp := hiter.comp isPolyTime_fst
  have hfun : Prod.fst ∘ (fun b : σ × List α => (foldStep step)^[(bitEncode b).length + 1] b) =
      fun p : σ × List α => p.2.foldl (fun acc a => step (acc, a)) p.1 := by
    funext ⟨s₀, l⟩
    simp only [Function.comp_apply]
    have hle : l.length ≤ (bitEncode (s₀, l)).length + 1 := by
      have := length_le_length_bitEncode_list l
      have := length_bitEncode_pair s₀ l
      omega
    rw [foldStep_iterate_eq_foldl step l s₀ _ hle]
  rwa [hfun] at hcomp

end Cslib.Complexity.PolyTimeCore
