/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.BitOps
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
public import Mathlib.Tactic.DeriveFintype

/-!
# A multi-stack machine deciding `a + b ≤ c`

The machine `prog` reads the binary encodings of three numbers, least significant bit first,
from three stacks and keeps a carry state in `Fin 3`. Each bit it reads is moved to a spare
stack. When all three operands are empty, the carry state says whether the first two sum to
at most the third; the machine then moves the operands back from the spare stacks and halts
with the answer. `run_value` and `run` bound the number of steps.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.AddLeMachine

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program Computability

/-- The natural number whose binary digits, least significant first, are the bits of the list
(`true` is `1`). -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

private theorem value_step (xs : List Bool) :
    value xs = (xs.headD false).toNat + 2 * value xs.tail := by
  cases xs <;> rfl

/-- `value` inverts Mathlib's binary encoding `Computability.encodeNat`. -/
theorem value_encodeNat (n : ℕ) : value (encodeNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rfl
    · rw [TM2Recursive.encodeNat_eq_cons hn, value, ih (n / 2) (by omega)]
      by_cases hp : n % 2 = 1 <;> simp [hp] <;> omega

/-- The carry state after one bit: with carry `q` and current bits `a`, `b`, `c`, the new
state is `⌊(a + b + q + 1 - c) / 2⌋`. -/
def borrow (q : Fin 3) (a b c : Bool) : Fin 3 :=
  ⟨(a.toNat + b.toNat + q.val + 1 - c.toNat) / 2, by
    have ha : a.toNat ≤ 1 := by cases a <;> decide
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hq := q.isLt
    omega⟩

private theorem borrow_step (q : Fin 3) (a b c : List Bool) :
    value a + value b + q.val ≤ value c ↔
      value a.tail + value b.tail +
        (borrow q (a.headD false) (b.headD false) (c.headD false)).val ≤ value c.tail := by
  nth_rw 1 [value_step a, value_step b, value_step c]
  have hnat : (c.headD false).toNat ≤ 1 := by cases c.headD false <;> decide
  change _ ↔ _ + (_ + _ + q.val + 1 - _) / 2 ≤ _
  omega

/-- The stacks of the machine: the operands `a`, `b`, `c` and a spare stack for each. -/
inductive K | a | b | c | ar | br | cr
  deriving DecidableEq

/-- The labels of the machine: comparing with carry state `q`, moving each operand back with
the answer `res`, and halting with `res`. -/
inductive Lab | compare (q : Fin 3) | restoreA (res : Bool)
  | restoreB (res : Bool) | restoreC (res : Bool) | done (res : Bool)
  deriving DecidableEq, Fintype

/-- The statements of the machine. -/
abbrev Stmt := TM2.Stmt (fun _ : K => Bool) Lab Bool

/-- If stack `k` is empty, continue with `f false`; otherwise pop its top bit, push it onto stack
`t` and continue with `f` of the bit. -/
def readBit (k t : K) (f : Bool → Stmt) : Stmt :=
  .peek k (fun _ o => o.isNone) <| .branch id (f false)
    (.pop k (fun _ o => o.getD false) <| .push t id <| .branch id (f true) (f false))

/-- Read one bit of each operand and go to the comparison with the updated carry state. -/
def stepBits (q : Fin 3) : Stmt :=
  readBit .a .ar fun a => readBit .b .br fun b => readBit .c .cr fun c =>
    .goto fun _ => .compare (borrow q a b c)

/-- The machine: compare bit by bit until all three operands are empty, then move them back
from the spare stacks and halt with the answer. -/
def prog : Lab → Stmt
  | .compare q =>
    .peek .a (fun _ o => o.isNone) <| .branch id
      (.peek .b (fun _ o => o.isNone) <| .branch id
        (.peek .c (fun _ o => o.isNone) <| .branch id
          (.goto fun _ => .restoreA (decide (q.val = 0))) (stepBits q))
        (stepBits q))
      (stepBits q)
  | .restoreA res => moveB .ar .a some id (.restoreA res) (.restoreB res)
  | .restoreB res => moveB .br .b some id (.restoreB res) (.restoreC res)
  | .restoreC res => moveB .cr .c some id (.restoreC res) (.done res)
  | .done _ => .halt

/-- The stack contents with operands `a`, `b`, `c` and spare stacks `ar`, `br`, `cr`. -/
def st (a b c ar br cr : List Bool) : K → List Bool
  | .a => a
  | .b => b
  | .c => c
  | .ar => ar
  | .br => br
  | .cr => cr

private def pushHead (xs ys : List Bool) : List Bool :=
  match xs with
  | [] => ys
  | b :: _ => b :: ys

private theorem tail_measure (a b c : List Bool)
    (h : a ≠ [] ∨ b ≠ [] ∨ c ≠ []) :
    a.tail.length + b.tail.length + c.tail.length < a.length + b.length + c.length := by
  cases a <;> cases b <;> cases c <;> simp at h ⊢ <;> omega

private theorem comparison_step (q : Fin 3) (a b c ar br cr : List Bool) (v : Bool)
    (h : a ≠ [] ∨ b ≠ [] ∨ c ≠ []) :
    ∃ v', TM2.step prog ⟨some (.compare q), v, st a b c ar br cr⟩ =
      some ⟨some (.compare (borrow q (a.headD false) (b.headD false) (c.headD false))),
        v', st a.tail b.tail c.tail (pushHead a ar) (pushHead b br) (pushHead c cr)⟩ := by
  refine ⟨c.headD true, ?_⟩
  rcases a with _ | ⟨_ | _, _⟩ <;> rcases b with _ | ⟨_ | _, _⟩ <;>
    rcases c with _ | ⟨_ | _, _⟩
  case nil.nil.nil => simp at h
  all_goals
    apply congrArg some
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    cases k <;> rfl

private theorem reverse_append_pushHead (xs ys : List Bool) :
    xs.tail.reverse ++ pushHead xs ys = xs.reverse ++ ys := by
  cases xs <;> simp [pushHead, List.reverse_cons, List.append_assoc]

private theorem comparison_run (q : Fin 3) (a b c ar br cr : List Bool) (v : Bool) :
    ∃ v', RunLe prog (a.length + b.length + c.length + 1)
      ⟨some (.compare q), v, st a b c ar br cr⟩
      ⟨some (.restoreA (decide (value a + value b + q.val ≤ value c))), v',
        st [] [] [] (a.reverse ++ ar) (b.reverse ++ br) (c.reverse ++ cr)⟩ := by
  by_cases h : a ≠ [] ∨ b ≠ [] ∨ c ≠ []
  · obtain ⟨v', hs⟩ := comparison_step q a b c ar br cr v h
    have hr := comparison_run
      (borrow q (a.headD false) (b.headD false) (c.headD false))
      a.tail b.tail c.tail (pushHead a ar) (pushHead b br) (pushHead c cr) v'
    simp only [← decide_eq_decide.mpr (borrow_step q a b c), reverse_append_pushHead] at hr
    obtain ⟨v'', hr⟩ := hr
    refine ⟨v'', ((Run.head hs (Run.zero _)).le le_rfl |>.trans hr).mono ?_⟩
    have hm := tail_measure a b c h
    omega
  · push Not at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    change ∃ v', RunLe prog 1 ⟨some (.compare q), v, st [] [] [] ar br cr⟩
        ⟨some (.restoreA (decide (0 + 0 + q.val ≤ 0))), v', st [] [] [] ar br cr⟩
    refine ⟨true, (Run.single ?_).le le_rfl⟩
    simp [prog, TM2.stepAux, st]
termination_by a.length + b.length + c.length
decreasing_by exact tail_measure a b c h

/-- If `prog self = moveB src dst some id self next` with `src ≠ dst`, `S src = xs.reverse` and
`S dst = []`, then from state `v` the run takes exactly `xs.length + 1` steps from `self` with
stacks `S` to `next` with stacks `T`, for some final state `v'`, whenever `T` is pointwise `S` with
`src` emptied and `dst` set to `xs`. -/
private theorem restore_one {self next : Lab} {src dst : K}
    (hM : prog self = moveB src dst some id self next) (hne : src ≠ dst)
    (xs : List Bool) (v : Bool) (S T : K → List Bool) (hs : S src = xs.reverse) (hd : S dst = [])
    (hT : ∀ k, T k = update (update S src []) dst xs k) :
    ∃ v', Run prog (xs.length + 1) ⟨some self, v, S⟩ ⟨some next, v', T⟩ := by
  obtain ⟨v', S', h, hs₁, hs₂, hs₃⟩ := moveB_run (M := prog) (d := some) (g := id) hM hne
    xs.reverse xs.reverse [] v S (by simp [hs]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have he : S' = T := by
    rw [funext hT, Function.eq_update_iff]
    refine ⟨by simpa [hd] using hs₂, fun k hkd => ?_⟩
    rcases eq_or_ne k src with rfl | hks
    · simpa using hs₁
    · simpa [hks] using hs₃ k hks hkd
  exact ⟨v', by simpa only [he, List.length_reverse] using h⟩

private theorem restore_run (a b c : List Bool) (v : Bool) (res : Bool) :
    ∃ v', Run prog (a.length + b.length + c.length + 3)
      ⟨some (.restoreA res), v, st [] [] [] a.reverse b.reverse c.reverse⟩
      ⟨some (.done res), v', st a b c [] [] []⟩ := by
  obtain ⟨v₁, h₁⟩ := restore_one (self := .restoreA res) (next := .restoreB res) (src := .ar)
    (dst := .a) rfl (by decide) a v (st [] [] [] a.reverse b.reverse c.reverse)
    (st a [] [] [] b.reverse c.reverse) rfl rfl (fun k => by cases k <;> rfl)
  obtain ⟨v₂, h₂⟩ := restore_one (self := .restoreB res) (next := .restoreC res) (src := .br)
    (dst := .b) rfl (by decide) b v₁ (st a [] [] [] b.reverse c.reverse)
    (st a b [] [] [] c.reverse) rfl rfl (fun k => by cases k <;> rfl)
  obtain ⟨v₃, h₃⟩ := restore_one (self := .restoreC res) (next := .done res) (src := .cr)
    (dst := .c) rfl (by decide) c v₂ (st a b [] [] [] c.reverse)
    (st a b c [] [] []) rfl rfl (fun k => by cases k <;> rfl)
  exact ⟨v₃, ((h₁.trans h₂).trans h₃).of_eq (by omega)⟩

/-- **The machine decides `value x + value y ≤ value z`.** Started in `compare 0` with operands
`x`, `y`, `z` and empty spare stacks, it halts in `done` with the answer within
`2 (|x| + |y| + |z|) + 4` steps and leaves its stacks as it found them. -/
theorem run_value (x y z : List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * (x.length + y.length + z.length) + 4)
      ⟨some (.compare 0), v, st x y z [] [] []⟩
      ⟨some (.done (decide (value x + value y ≤ value z))), v', st x y z [] [] []⟩ := by
  obtain ⟨v₁, h₁⟩ := comparison_run 0 x y z [] [] [] v
  have h₁' : RunLe prog (x.length + y.length + z.length + 1)
      ⟨some (.compare 0), v, st x y z [] [] []⟩
      ⟨some (.restoreA (decide (value x + value y ≤ value z))), v₁,
        st [] [] [] x.reverse y.reverse z.reverse⟩ := by
    simpa using h₁
  obtain ⟨v₂, h₂⟩ := restore_run x y z v₁ (decide (value x + value y ≤ value z))
  exact ⟨v₂, (h₁'.trans (h₂.le le_rfl)).mono (by omega)⟩

/-- **The machine decides `a + b ≤ c`.** On the binary encodings of `a`, `b` and `c` it halts in
`done (decide (a + b ≤ c))` within `2 (|x| + |y| + |z|) + 4` steps, where `x`, `y`, `z` are the
encodings, and leaves its stacks as it found them. -/
theorem run (a b c : ℕ) (v : Bool) :
    let x := encodeNat a
    let y := encodeNat b
    let z := encodeNat c
    ∃ v', RunLe prog (2 * (x.length + y.length + z.length) + 4)
      ⟨some (.compare 0), v, st x y z [] [] []⟩
      ⟨some (.done (decide (a + b ≤ c))), v', st x y z [] [] []⟩ := by
  intro x y z
  simpa only [x, y, z, value_encodeNat] using run_value x y z v

end Cslib.Complexity.PolynomialEncoding.AddLeMachine
