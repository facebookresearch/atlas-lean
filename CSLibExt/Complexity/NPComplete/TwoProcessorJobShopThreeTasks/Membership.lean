/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasksDefs

import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.NormalizeRun
import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.CookLevin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.BitOps
import MathlibExt.Computability.TuringMachine.Cleanup
import MathlibExt.Computability.TuringMachine.Program
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.StackEmbedding

/-!
# JOB-SHOP SCHEDULING with two processors and at most three tasks per job belongs to NP

A certificate for a yes-instance `(2, jobs, D)` is a schedule `sched : List (List ℕ)` giving one
start time per task, in the same nested list structure as `jobs`. Since every job is nonempty and
meets the deadline `D`, every start time is bounded by `D`, so the canonical encoding of `sched`
has length at most `|x| * (12 * |x| + 7)`.

Verification is split into three polynomial-time multi-stack Turing machine checks combined via
`StreamScan.polyCombinePair`:

* `LocalCheck`: verifies `m = 2`, `0 < D`, `1 ≤ job.length ≤ 3`, matching schedule row lengths,
  every processor in `{1, 2}`, alternating processors within each job, job precedence
  `σ(t_k[j]) + l(t_k[j]) ≤ σ(t_{k+1}[j])`, and deadline `σ(t_{n_j}[j]) + l(t_{n_j}[j]) ≤ D`.
* `ProcCheck false` and `ProcCheck true`: for processor `1` and processor `2` respectively,
  extracts all `(length, start)` pairs on that processor in normalized binary form onto one flat
  stack and runs `Pairwise` to verify strict separation `s + max l 1 ≤ s' ∨ s' + max l' 1 ≤ s`
  for every pair of distinct tasks on that processor (handling both distinct jobs and the first
  and third tasks of a three-task job, including zero-length tasks).

The bit-serial comparison kernel `Compare` is adapted from the private `Compare` of
`CSLibExt.Computability.Complexity.Karp.FlowShop.Verifier`, generalized at its entry label to
accept an initial borrow `q : Fin 3` so that `s + l + 1 ≤ s'` is checked for zero-length tasks.
The decision problem and well-formedness predicates are defined in
`CSLibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasksDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks

namespace Membership

open MetaMathlibExt MetaMathlibExt.BitstringEncoding Computability

/-! ### Common bitstring lemmas -/

private theorem undelimit_lt {x p r : List Bool} (h : undelimit x = some (p, r)) :
    r.length < x.length := by
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h]
  simp only [List.length_append, length_delimit]
  omega

private theorem block_length {x p r : List Bool} (h : undelimit x = some (p, r)) :
    2 * p.length + 1 + r.length = x.length := by
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h]
  simp only [List.length_append, length_delimit]

private theorem normalizeNat_eq_one_iff (p : List Bool) :
    Cslib.Complexity.FramedCNF.normalizeNat p = [true] ↔ decodeNat p = 1 := by
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  constructor
  · intro h
    have := congrArg decodeNat h
    rw [decode_encodeNat] at this
    exact this
  · intro h
    rw [h]
    rfl

private theorem normalizeNat_eq_two_iff (p : List Bool) :
    Cslib.Complexity.FramedCNF.normalizeNat p = [false, true] ↔ decodeNat p = 2 := by
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  constructor
  · intro h
    have := congrArg decodeNat h
    rw [decode_encodeNat] at this
    exact this
  · intro h
    rw [h]
    rfl

private theorem normalizeNat_ne_nil_iff (p : List Bool) :
    Cslib.Complexity.FramedCNF.normalizeNat p ≠ [] ↔ 0 < decodeNat p := by
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, ne_eq,
    Cslib.Complexity.Karp.Emit3.encodeNat_eq_nil]
  omega

/-! ### Bit-serial comparison `a + b + q ≤ c` with restore -/

namespace Compare

open Turing Function TM2Program TM2Recursive

private theorem bitsVal_step (xs : List Bool) :
    bitsVal xs = (xs.headD false).toNat + 2 * bitsVal xs.tail := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    cases b <;> simp only [bitsVal, List.foldr_cons, List.headD_cons, List.tail_cons,
      Bool.toNat_true, Bool.toNat_false, Bool.cond_true, Bool.cond_false] <;> omega

private def borrow (q : Fin 3) (a b c : Bool) : Fin 3 :=
  ⟨(a.toNat + b.toNat + q.val + 1 - c.toNat) / 2, by
    have ha : a.toNat ≤ 1 := by cases a <;> decide
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hq := q.isLt
    omega⟩

private theorem borrow_step (q : Fin 3) (a b c : List Bool) :
    bitsVal a + bitsVal b + q.val ≤ bitsVal c ↔
      bitsVal a.tail + bitsVal b.tail +
        (borrow q (a.headD false) (b.headD false) (c.headD false)).val ≤ bitsVal c.tail := by
  nth_rw 1 [bitsVal_step a, bitsVal_step b, bitsVal_step c]
  have hnat : (c.headD false).toNat ≤ 1 := by cases c.headD false <;> decide
  change _ ↔ _ + (_ + _ + q.val + 1 - _) / 2 ≤ _
  omega

private inductive K | a | b | c | ar | br | cr
  deriving DecidableEq

private inductive Lab | compare (q : Fin 3) | restoreA (res : Bool)
  | restoreB (res : Bool) | restoreC (res : Bool) | done (res : Bool)
  deriving DecidableEq, Fintype

private abbrev Stmt := TM2.Stmt (fun _ : K => Bool) Lab Bool

private def readBit (k t : K) (f : Bool → Stmt) : Stmt :=
  .peek k (fun _ o => o.isNone) <| .branch id (f false)
    (.pop k (fun _ o => o.getD false) <| .push t id <| .branch id (f true) (f false))

private def stepBits (q : Fin 3) : Stmt :=
  readBit .a .ar fun a => readBit .b .br fun b => readBit .c .cr fun c =>
    .goto fun _ => .compare (borrow q a b c)

private def prog : Lab → Stmt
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

private def st (a b c ar br cr : List Bool) : K → List Bool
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

private theorem tail_measure (a b c : List Bool) (h : a ≠ [] ∨ b ≠ [] ∨ c ≠ []) :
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
      ⟨some (.restoreA (decide (bitsVal a + bitsVal b + q.val ≤ bitsVal c))), v',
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

private theorem restore_run (a b c : List Bool) (v : Bool) (res : Bool) :
    ∃ v', Run prog (a.length + b.length + c.length + 3)
      ⟨some (.restoreA res), v, st [] [] [] a.reverse b.reverse c.reverse⟩
      ⟨some (.done res), v', st a b c [] [] []⟩ := by
  obtain ⟨v₁, u₁, h₁, ha₁, ha₂, ha₃⟩ := moveB_run (M := prog)
    (self := .restoreA res) (next := .restoreB res) (a := .ar) (b := .a) (d := some) (g := id)
    rfl (by decide) a.reverse a.reverse [] v (st [] [] [] a.reverse b.reverse c.reverse)
    (by simp [st]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have he₁ : u₁ = st a [] [] [] b.reverse c.reverse := by
    funext k
    cases k
    case a => simpa [st] using ha₂
    case ar => exact ha₁
    all_goals exact ha₃ _ (by decide) (by decide)
  rw [he₁, List.length_reverse] at h₁
  obtain ⟨v₂, u₂, h₂, hb₁, hb₂, hb₃⟩ := moveB_run (M := prog)
    (self := .restoreB res) (next := .restoreC res) (a := .br) (b := .b) (d := some) (g := id)
    rfl (by decide) b.reverse b.reverse [] v₁ (st a [] [] [] b.reverse c.reverse)
    (by simp [st]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have he₂ : u₂ = st a b [] [] [] c.reverse := by
    funext k
    cases k
    case b => simpa [st] using hb₂
    case br => exact hb₁
    all_goals exact hb₃ _ (by decide) (by decide)
  rw [he₂, List.length_reverse] at h₂
  obtain ⟨v₃, u₃, h₃, hc₁, hc₂, hc₃⟩ := moveB_run (M := prog)
    (self := .restoreC res) (next := .done res) (a := .cr) (b := .c) (d := some) (g := id)
    rfl (by decide) c.reverse c.reverse [] v₂ (st a b [] [] [] c.reverse)
    (by simp [st]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have he₃ : u₃ = st a b c [] [] [] := by
    funext k
    cases k
    case c => simpa [st] using hc₂
    case cr => exact hc₁
    all_goals exact hc₃ _ (by decide) (by decide)
  rw [he₃, List.length_reverse] at h₃
  exact ⟨v₃, ((h₁.trans h₂).trans h₃).of_eq (by omega)⟩

private theorem run_value (q : Fin 3) (x y z : List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * (x.length + y.length + z.length) + 4)
      ⟨some (.compare q), v, st x y z [] [] []⟩
      ⟨some (.done (decide (bitsVal x + bitsVal y + q.val ≤ bitsVal z))), v',
        st x y z [] [] []⟩ := by
  obtain ⟨v₁, h₁⟩ := comparison_run q x y z [] [] [] v
  have h₁' : RunLe prog (x.length + y.length + z.length + 1)
      ⟨some (.compare q), v, st x y z [] [] []⟩
      ⟨some (.restoreA (decide (bitsVal x + bitsVal y + q.val ≤ bitsVal z))), v₁,
        st [] [] [] x.reverse y.reverse z.reverse⟩ := by
    simpa using h₁
  obtain ⟨v₂, h₂⟩ := restore_run x y z v₁ (decide (bitsVal x + bitsVal y + q.val ≤ bitsVal z))
  exact ⟨v₂, (h₁'.trans (h₂.le le_rfl)).mono (by omega)⟩

end Compare

/-! ### Pairwise non-overlap check on a flat list of normalized `(length, start)` blocks -/

namespace Pairwise

open Turing Function TM2Program TM2Embedding TM2Recursive
open Cslib.Complexity.PolynomialEncoding

/-- Strict separation of two normalized `(length, start)` pairs: `sA + max lA 1 ≤ sB` or
`sB + max lB 1 ≤ sA`, using `l = []` for zero length. -/
private def sep (lA sA lB sB : List Bool) : Bool :=
  decide (bitsVal sA + bitsVal lA + (if lA = [] then 1 else 0) ≤ bitsVal sB) ||
  decide (bitsVal sB + bitsVal lB + (if lB = [] then 1 else 0) ≤ bitsVal sA)

/-- Pure inner scan checking `(lA, sA)` against every remaining `(lB, sB)` pair in `T`. -/
private def innerPairs (lA sA T : List Bool) : Bool :=
  if T = [] then true else
  match _h₁ : undelimit T with
  | none => false
  | some (lB, T₁) =>
    match _h₂ : undelimit T₁ with
    | none => false
    | some (sB, T₂) => sep lA sA lB sB && innerPairs lA sA T₂
termination_by T.length
decreasing_by
  have h1 := undelimit_lt _h₁
  have h2 := undelimit_lt _h₂
  omega

/-- Pure outer scan checking every pair of distinct `(length, start)` entries in `T`. -/
private def outerPairs (T : List Bool) : Bool :=
  if T = [] then true else
  match _h₁ : undelimit T with
  | none => false
  | some (lA, T₁) =>
    match _h₂ : undelimit T₁ with
    | none => false
    | some (sA, T₂) => innerPairs lA sA T₂ && outerPairs T₂
termination_by T.length
decreasing_by
  have h1 := undelimit_lt _h₁
  have h2 := undelimit_lt _h₂
  omega

private theorem innerPairs_none₁ {lA sA T : List Bool} (hT : T ≠ []) (h : undelimit T = none) :
    innerPairs lA sA T = false := by
  rw [innerPairs]
  simp only [hT, ↓reduceIte]
  split
  · rfl
  · rename_i _ _ he; rw [h] at he; cases he

private theorem innerPairs_none₂ {lA sA T lB T₁ : List Bool} (hT : T ≠ [])
    (h₁ : undelimit T = some (lB, T₁)) (h₂ : undelimit T₁ = none) :
    innerPairs lA sA T = false := by
  rw [innerPairs]
  simp only [hT, ↓reduceIte]
  split
  · rfl
  · rename_i _ _ he
    rw [h₁] at he; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    split
    · rfl
    · rename_i _ _ he₂; rw [h₂] at he₂; cases he₂

private theorem innerPairs_cons {lA sA T lB T₁ sB T₂ : List Bool} (hT : T ≠ [])
    (h₁ : undelimit T = some (lB, T₁)) (h₂ : undelimit T₁ = some (sB, T₂)) :
    innerPairs lA sA T = (sep lA sA lB sB && innerPairs lA sA T₂) := by
  rw [innerPairs]
  simp only [hT, ↓reduceIte]
  split
  · rename_i he; rw [h₁] at he; cases he
  · rename_i _ _ he
    rw [h₁] at he; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    split
    · rename_i he₂; rw [h₂] at he₂; cases he₂
    · rename_i _ _ he₂
      rw [h₂] at he₂; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₂)
      rfl

private theorem outerPairs_none₁ {T : List Bool} (hT : T ≠ []) (h : undelimit T = none) :
    outerPairs T = false := by
  rw [outerPairs]
  simp only [hT, ↓reduceIte]
  split
  · rfl
  · rename_i _ _ he; rw [h] at he; cases he

private theorem outerPairs_none₂ {T lA T₁ : List Bool} (hT : T ≠ [])
    (h₁ : undelimit T = some (lA, T₁)) (h₂ : undelimit T₁ = none) :
    outerPairs T = false := by
  rw [outerPairs]
  simp only [hT, ↓reduceIte]
  split
  · rfl
  · rename_i _ _ he
    rw [h₁] at he; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    split
    · rfl
    · rename_i _ _ he₂; rw [h₂] at he₂; cases he₂

private theorem outerPairs_cons {T lA T₁ sA T₂ : List Bool} (hT : T ≠ [])
    (h₁ : undelimit T = some (lA, T₁)) (h₂ : undelimit T₁ = some (sA, T₂)) :
    outerPairs T = (innerPairs lA sA T₂ && outerPairs T₂) := by
  rw [outerPairs]
  simp only [hT, ↓reduceIte]
  split
  · rename_i he; rw [h₁] at he; cases he
  · rename_i _ _ he
    rw [h₁] at he; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    split
    · rename_i he₂; rw [h₂] at he₂; cases he₂
    · rename_i _ _ he₂
      rw [h₂] at he₂; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₂)
      rfl

private def encodeTasks : List (ℕ × ℕ) → List Bool
  | [] => []
  | (l, s) :: rest => delimit (encodeNat l) ++ delimit (encodeNat s) ++ encodeTasks rest

private def sepPair (a b : ℕ × ℕ) : Prop :=
  a.2 + max a.1 1 ≤ b.2 ∨ b.2 + max b.1 1 ≤ a.2

private theorem sepPair_symm {a b : ℕ × ℕ} (h : sepPair a b) : sepPair b a := h.symm

private theorem sep_encode (la sa lb sb : ℕ) :
    sep (encodeNat la) (encodeNat sa) (encodeNat lb) (encodeNat sb) = true ↔
      sepPair (la, sa) (lb, sb) := by
  have ha : la + (if encodeNat la = [] then 1 else 0) = max la 1 := by
    by_cases h : la = 0
    · subst h; decide
    · have hne : encodeNat la ≠ [] :=
        fun hc => h (Cslib.Complexity.Karp.Emit3.encodeNat_eq_nil.mp hc)
      simp only [hne, ↓reduceIte, Nat.add_zero]
      omega
  have hb : lb + (if encodeNat lb = [] then 1 else 0) = max lb 1 := by
    by_cases h : lb = 0
    · subst h; decide
    · have hne : encodeNat lb ≠ [] :=
        fun hc => h (Cslib.Complexity.Karp.Emit3.encodeNat_eq_nil.mp hc)
      simp only [hne, ↓reduceIte, Nat.add_zero]
      omega
  simp only [sep, sepPair, Bool.or_eq_true, decide_eq_true_eq, bitsVal_encodeNat, Nat.add_assoc,
    ha, hb]

private theorem innerPairs_encodeTasks (la sa : ℕ) (ts : List (ℕ × ℕ)) :
    innerPairs (encodeNat la) (encodeNat sa) (encodeTasks ts) = true ↔
      ∀ p ∈ ts, sepPair (la, sa) p := by
  induction ts with
  | nil =>
    rw [innerPairs]
    simp [encodeTasks]
  | cons p ts ih =>
    obtain ⟨lb, sb⟩ := p
    have hne : encodeTasks ((lb, sb) :: ts) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      simp only [encodeTasks, List.length_append, length_delimit, List.length_nil] at hl
      omega
    have h₁ : undelimit (encodeTasks ((lb, sb) :: ts)) =
        some (encodeNat lb, delimit (encodeNat sb) ++ encodeTasks ts) := by
      simp [encodeTasks, List.append_assoc, undelimit_delimit]
    have h₂ : undelimit (delimit (encodeNat sb) ++ encodeTasks ts) =
        some (encodeNat sb, encodeTasks ts) := undelimit_delimit _ _
    rw [innerPairs_cons hne h₁ h₂]
    simp only [Bool.and_eq_true, sep_encode, ih, List.forall_mem_cons]

private theorem outerPairs_encodeTasks (ts : List (ℕ × ℕ)) :
    outerPairs (encodeTasks ts) = true ↔ ts.Pairwise sepPair := by
  induction ts with
  | nil =>
    rw [outerPairs]
    simp [encodeTasks]
  | cons p ts ih =>
    obtain ⟨la, sa⟩ := p
    have hne : encodeTasks ((la, sa) :: ts) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      simp only [encodeTasks, List.length_append, length_delimit, List.length_nil] at hl
      omega
    have h₁ : undelimit (encodeTasks ((la, sa) :: ts)) =
        some (encodeNat la, delimit (encodeNat sa) ++ encodeTasks ts) := by
      simp [encodeTasks, List.append_assoc, undelimit_delimit]
    have h₂ : undelimit (delimit (encodeNat sa) ++ encodeTasks ts) =
        some (encodeNat sa, encodeTasks ts) := undelimit_delimit _ _
    rw [outerPairs_cons hne h₁ h₂]
    simp only [Bool.and_eq_true, innerPairs_encodeTasks, ih, List.pairwise_cons]

private inductive K
  | tasks | tasksI | lA | sA | lB | sB | splitT | copyT | cmpA | cmpB | cmpC
  deriving DecidableEq

private def keys : List K :=
  [.tasks, .tasksI, .lA, .sA, .lB, .sB, .splitT, .copyT, .cmpA, .cmpB, .cmpC]

private theorem mem_keys (k : K) : k ∈ keys := by cases k <;> decide

private instance instFintypeK : Fintype K := Fintype.ofList keys mem_keys

private inductive SplitSite | la | sa | lb | sb
  deriving DecidableEq

private instance instFintypeSplitSite : Fintype SplitSite :=
  Fintype.ofList [.la, .sa, .lb, .sb] (fun s => by cases s <;> decide)

private inductive CmpSite | ab | ba
  deriving DecidableEq

private instance instFintypeCmpSite : Fintype CmpSite :=
  Fintype.ofList [.ab, .ba] (fun s => by cases s <;> decide)

private inductive Lab
  | outer
  | split (s : SplitSite) (l : PairSplit.Lab)
  | copy1 | copy2
  | inner
  | chk1 | chk2
  | cmp (s : CmpSite) (l : Compare.Lab)
  | cleanInner | cleanOuter
  | yes | no
  deriving DecidableEq, Fintype

private def splitIn : SplitSite → K
  | .la | .sa => .tasks
  | .lb | .sb => .tasksI

private def splitOut : SplitSite → K
  | .la => .lA
  | .sa => .sA
  | .lb => .lB
  | .sb => .sB

private def splitNext : SplitSite → Lab
  | .la => .split .sa .read
  | .sa => .copy1
  | .lb => .split .sb .read
  | .sb => .chk1

private def splitEmb (s : SplitSite) :
    SEmb (fun _ : PairSplit.K => Bool) (fun _ : K => Bool) where
  e
    | .input => splitIn s
    | .left => splitOut s
    | .scratch => .splitT
  inj := by cases s <;> intro k₁ k₂ h <;> cases k₁ <;> cases k₂ <;> first | rfl | cases h
  ι _ := Equiv.refl Bool

private def splitLabel (s : SplitSite) : PairSplit.Lab → Lab
  | .good => splitNext s
  | .bad => .no
  | l => .split s l

private def cmpEmb (s : CmpSite) :
    SEmb (fun _ : Compare.K => Bool) (fun _ : K => Bool) where
  e
    | .a => match s with | .ab => .sA | .ba => .sB
    | .b => match s with | .ab => .lA | .ba => .lB
    | .c => match s with | .ab => .sB | .ba => .sA
    | .ar => .cmpA
    | .br => .cmpB
    | .cr => .cmpC
  inj := by cases s <;> intro k₁ k₂ h <;> cases k₁ <;> cases k₂ <;> first | rfl | cases h
  ι _ := Equiv.refl Bool

private def cmpLabel (s : CmpSite) : Compare.Lab → Lab
  | .done true => .cleanInner
  | .done false => match s with | .ab => .chk2 | .ba => .no
  | l => .cmp s l

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .outer => .peek .tasks (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .yes) (.goto fun _ => .split .la .read)
  | .split s l => mapS (splitEmb s) (splitLabel s) (PairSplit.prog l)
  | .copy1 => moveB .tasks .copyT some id .copy1 .copy2
  | .copy2 => splitB .copyT .tasks .tasksI some id id .copy2 .inner
  | .inner => .peek .tasksI (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .cleanOuter) (.goto fun _ => .split .lb .read)
  | .chk1 => .peek .lA (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .cmp .ab (.compare 1)) (.goto fun _ => .cmp .ab (.compare 0))
  | .chk2 => .peek .lB (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .cmp .ba (.compare 1)) (.goto fun _ => .cmp .ba (.compare 0))
  | .cmp s l => mapS (cmpEmb s) (cmpLabel s) (Compare.prog l)
  | .cleanInner => cleanS [.lB, .sB] .cleanInner .inner
  | .cleanOuter => cleanS [.lA, .sA] .cleanOuter .outer
  | .yes | .no => .halt

private def st (tasks tasksI lA sA lB sB : List Bool) : K → List Bool
  | .tasks => tasks
  | .tasksI => tasksI
  | .lA => lA
  | .sA => sA
  | .lB => lB
  | .sB => sB
  | _ => []

private theorem split_embeds (s : SplitSite) :
    Embeds (splitEmb s) (splitLabel s) PairSplit.prog prog := by
  intro l
  cases l <;> first | exact .inl rfl | exact .inr rfl

private theorem cmp_embeds (s : CmpSite) :
    Embeds (cmpEmb s) (cmpLabel s) Compare.prog prog := by
  intro l
  cases l <;> first | exact .inl rfl | exact .inr rfl

private theorem split_run (s : SplitSite) (S : K → List Bool) (v : Bool)
    (ho : S (splitOut s) = []) (ht : S .splitT = []) :
    ∃ v' T, RunLe prog ((S (splitIn s)).length + 1)
      ⟨some (.split s .read), v, S⟩
      ⟨some (if (undelimit (S (splitIn s))).isSome then splitNext s else .no), v', T⟩ ∧
      ∀ p r, undelimit (S (splitIn s)) = some (p, r) →
        T = update (update S (splitIn s) r) (splitOut s) p := by
  have hag : Agree (splitEmb s) (PairSplit.st (S (splitIn s)) [] []) S := by
    intro k
    cases k with
    | input => simp [splitEmb, PairSplit.st]
    | left => simpa [splitEmb, PairSplit.st] using ho
    | scratch => simpa [splitEmb, PairSplit.st] using ht
  obtain ⟨v', T, hr, hfr, hgood⟩ := PairSplit.run_embedded (splitEmb s) (splitLabel s)
    (split_embeds s) (S (splitIn s)) v S hag
  have hlbl : splitLabel s (if (undelimit (S (splitIn s))).isSome then .good else .bad) =
      if (undelimit (S (splitIn s))).isSome then splitNext s else .no := by
    cases (undelimit (S (splitIn s))).isSome <;> rfl
  rw [hlbl] at hr
  refine ⟨v', T, hr, fun p r hu => ?_⟩
  have hga := hgood p r hu
  funext k
  by_cases h1 : k = splitOut s
  · subst h1
    simpa [splitEmb, PairSplit.st] using hga .left
  · by_cases h2 : k = splitIn s
    · subst h2
      simpa [splitEmb, PairSplit.st, h1] using hga .input
    · by_cases h3 : k = .splitT
      · subst h3
        rw [update_of_ne h1, update_of_ne h2, ht]
        simpa [splitEmb, PairSplit.st] using hga .scratch
      · rw [update_of_ne h1, update_of_ne h2]
        exact hfr k fun j => by cases j <;> simp [splitEmb, Ne.symm h1, Ne.symm h2, Ne.symm h3]

private theorem cmp_run (s : CmpSite) (q : Fin 3) (S : K → List Bool) (v : Bool)
    (ha : S .cmpA = []) (hb : S .cmpB = []) (hc : S .cmpC = []) :
    let x := S ((cmpEmb s).e .a)
    let y := S ((cmpEmb s).e .b)
    let z := S ((cmpEmb s).e .c)
    ∃ v', RunLe prog (2 * (x.length + y.length + z.length) + 4)
      ⟨some (.cmp s (.compare q)), v, S⟩
      ⟨some (cmpLabel s (.done (decide (bitsVal x + bitsVal y + q.val ≤ bitsVal z)))), v', S⟩ := by
  intro x y z
  have hag : Agree (cmpEmb s) (Compare.st x y z [] [] []) S := by
    intro k
    cases k <;> simp [cmpEmb, Compare.st, x, y, z, ha, hb, hc]
  obtain ⟨v', hr⟩ := Compare.run_value q x y z v
  obtain ⟨T, hr', hag', hfr⟩ := runLe_embed (cmpLabel s) (cmp_embeds s) hr hag
  have hT : T = S := by
    funext k
    by_cases h : ∃ j : Compare.K, (cmpEmb s).e j = k
    · obtain ⟨j, rfl⟩ := h
      have h1 := hag' j
      have h2 := hag j
      exact h1.trans h2.symm
    · push Not at h
      exact hfr k h
  exact ⟨v', hT ▸ hr'⟩

private theorem inner_loop (N : ℕ) (tasks lA sA : List Bool)
    (hlA : lA.length ≤ N) (hsA : sA.length ≤ N) :
    ∀ (m : ℕ) (T : List Bool), T.length = m → T.length ≤ N → ∀ v : Bool,
      ∃ v' S', RunLe prog ((16 * N + 20) * (m + 1))
        ⟨some .inner, v, st tasks T lA sA [] []⟩
        ⟨some (if innerPairs lA sA T then .cleanOuter else .no), v', S'⟩ ∧
        (innerPairs lA sA T = true → S' = st tasks [] lA sA [] []) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hm hTN v
    by_cases hT : T = []
    · subst hT
      have hi : innerPairs lA sA [] = true := by rw [innerPairs]; simp
      refine ⟨true, st tasks [] lA sA [] [], (Run.single ?_).le (by nlinarith), fun _ => rfl⟩
      simp [prog, TM2.stepAux, st, hi]
    · have hstep : Run prog 1 ⟨some .inner, v, st tasks T lA sA [] []⟩
          ⟨some (.split .lb .read), false, st tasks T lA sA [] []⟩ := by
        apply Run.single
        cases T with
        | nil => exact absurd rfl hT
        | cons b T => simp [prog, TM2.stepAux, st]
      obtain ⟨v₁, S₁, h₁, hS₁⟩ := split_run .lb (st tasks T lA sA [] []) false rfl rfl
      cases hu₁ : undelimit T with
      | none =>
        have hi : innerPairs lA sA T = false := innerPairs_none₁ hT hu₁
        refine ⟨v₁, S₁, ?_, fun h => by simp [hi] at h⟩
        simp only [splitIn, st, hu₁, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₁
        simpa [hi] using ((hstep.le le_rfl).trans h₁).mono (by nlinarith)
      | some pr₁ =>
        obtain ⟨lB, T₁⟩ := pr₁
        have hbl₁ := block_length hu₁
        have e₁ : S₁ = st tasks T₁ lA sA lB [] := by
          rw [hS₁ lB T₁ hu₁]
          funext k; cases k <;> rfl
        subst e₁
        simp only [splitIn, st, hu₁, Option.isSome_some, ↓reduceIte, splitNext] at h₁
        obtain ⟨v₂, S₂, h₂, hS₂⟩ := split_run .sb (st tasks T₁ lA sA lB []) v₁ rfl rfl
        cases hu₂ : undelimit T₁ with
        | none =>
          have hi : innerPairs lA sA T = false := innerPairs_none₂ hT hu₁ hu₂
          refine ⟨v₂, S₂, ?_, fun h => by simp [hi] at h⟩
          simp only [splitIn, st, hu₂, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₂
          simpa [hi] using (((hstep.le le_rfl).trans h₁).trans h₂).mono (by nlinarith)
        | some pr₂ =>
          obtain ⟨sB, T₂⟩ := pr₂
          have hbl₂ := block_length hu₂
          have e₂ : S₂ = st tasks T₂ lA sA lB sB := by
            rw [hS₂ sB T₂ hu₂]
            funext k; cases k <;> rfl
          subst e₂
          simp only [splitIn, st, hu₂, Option.isSome_some, ↓reduceIte, splitNext] at h₂
          set q₁ : Fin 3 := if lA = [] then 1 else 0 with hq₁
          have hchk₁ : Run prog 1 ⟨some .chk1, v₂, st tasks T₂ lA sA lB sB⟩
              ⟨some (.cmp .ab (.compare q₁)), lA.isEmpty, st tasks T₂ lA sA lB sB⟩ := by
            apply Run.single
            cases lA <;> simp [prog, TM2.stepAux, st, hq₁]
          obtain ⟨v₃, hcmp₁⟩ := cmp_run .ab q₁ (st tasks T₂ lA sA lB sB) lA.isEmpty rfl rfl rfl
          simp only [cmpEmb, st] at hcmp₁
          have hA := ((((hstep.le le_rfl).trans h₁).trans h₂).trans (hchk₁.le le_rfl)).trans hcmp₁
          have hstep_clean (v_in : Bool) :
              RunLe prog (N + 1) ⟨some .cleanInner, v_in, st tasks T₂ lA sA lB sB⟩
                ⟨some .inner, false, st tasks T₂ lA sA [] []⟩ := by
            have hc := clean_run (M := prog) (ks := [.lB, .sB]) (self := .cleanInner)
              (next := .inner) rfl (by decide) N v_in (st tasks T₂ lA sA lB sB) (by
                intro k hk
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl <;> simp [st] <;> omega)
            have he : (fun k => if k ∈ ([K.lB, K.sB] : List K) then [] else
                st tasks T₂ lA sA lB sB k) = st tasks T₂ lA sA [] [] := by
              funext k; cases k <;> rfl
            simpa only [he, Flag.tag, id_eq] using hc
          have hT₂lt : T₂.length < m := by omega
          have hT₂N : T₂.length ≤ N := by omega
          have hval₁ : q₁.val = if lA = [] then 1 else 0 := by
            by_cases h : lA = [] <;> simp [hq₁, h]
          rw [hval₁] at hA
          by_cases hc₁ : bitsVal sA + bitsVal lA + (if lA = [] then 1 else 0) ≤ bitsVal sB
          · simp only [hc₁, decide_true, cmpLabel] at hA
            have hsep : sep lA sA lB sB = true := by simp [sep, hc₁]
            have his : innerPairs lA sA T = innerPairs lA sA T₂ := by
              rw [innerPairs_cons hT hu₁ hu₂, hsep, Bool.true_and]
            obtain ⟨v₄, S₄, hrec, hS₄⟩ := ih T₂.length hT₂lt T₂ rfl hT₂N false
            refine ⟨v₄, S₄, ?_, ?_⟩
            · rw [his]
              exact ((hA.trans (hstep_clean v₃)).trans hrec).mono (by
                have : T₂.length + 1 ≤ m := by omega
                nlinarith)
            · rw [his]; exact hS₄
          · simp only [hc₁, decide_false, cmpLabel] at hA
            set q₂ : Fin 3 := if lB = [] then 1 else 0 with hq₂
            have hchk₂ : Run prog 1 ⟨some .chk2, v₃, st tasks T₂ lA sA lB sB⟩
                ⟨some (.cmp .ba (.compare q₂)), lB.isEmpty, st tasks T₂ lA sA lB sB⟩ := by
              apply Run.single
              cases lB <;> simp [prog, TM2.stepAux, st, hq₂]
            obtain ⟨v₄, hcmp₂⟩ := cmp_run .ba q₂ (st tasks T₂ lA sA lB sB) lB.isEmpty rfl rfl rfl
            simp only [cmpEmb, st] at hcmp₂
            have hB := (hA.trans (hchk₂.le le_rfl)).trans hcmp₂
            have hval₂ : q₂.val = if lB = [] then 1 else 0 := by
              by_cases h : lB = [] <;> simp [hq₂, h]
            rw [hval₂] at hB
            by_cases hc₂ : bitsVal sB + bitsVal lB + (if lB = [] then 1 else 0) ≤ bitsVal sA
            · simp only [hc₂, decide_true, cmpLabel] at hB
              have hsep : sep lA sA lB sB = true := by simp [sep, hc₂]
              have his : innerPairs lA sA T = innerPairs lA sA T₂ := by
                rw [innerPairs_cons hT hu₁ hu₂, hsep, Bool.true_and]
              obtain ⟨v₅, S₅, hrec, hS₅⟩ := ih T₂.length hT₂lt T₂ rfl hT₂N false
              refine ⟨v₅, S₅, ?_, ?_⟩
              · rw [his]
                exact ((hB.trans (hstep_clean v₄)).trans hrec).mono (by
                  have : T₂.length + 1 ≤ m := by omega
                  nlinarith)
              · rw [his]; exact hS₅
            · simp only [hc₂, decide_false, cmpLabel] at hB
              have hsep : sep lA sA lB sB = false := by simp [sep, hc₁, hc₂]
              have his : innerPairs lA sA T = false := by
                rw [innerPairs_cons hT hu₁ hu₂, hsep, Bool.false_and]
              refine ⟨v₄, st tasks T₂ lA sA lB sB, ?_, fun h => by simp [his] at h⟩
              rw [his]
              exact hB.mono (by nlinarith)

private theorem outer_loop (N : ℕ) :
    ∀ (m : ℕ) (T : List Bool), T.length = m → T.length ≤ N → ∀ v : Bool,
      ∃ v' S', RunLe prog ((16 * N + 25) * (N + 2) * (m + 1))
        ⟨some .outer, v, st T [] [] [] [] []⟩
        ⟨some (if outerPairs T then .yes else .no), v', S'⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hm hTN v
    have hbase : (16 * N + 25) * (N + 2) ≤ (16 * N + 25) * (N + 2) * (m + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    by_cases hT : T = []
    · subst hT
      have ho : outerPairs [] = true := by rw [outerPairs]; simp
      refine ⟨true, st [] [] [] [] [] [], (Run.single ?_).le (by nlinarith)⟩
      simp [prog, TM2.stepAux, st, ho]
    · have hstep : Run prog 1 ⟨some .outer, v, st T [] [] [] [] []⟩
          ⟨some (.split .la .read), false, st T [] [] [] [] []⟩ := by
        apply Run.single
        cases T with
        | nil => exact absurd rfl hT
        | cons b T => simp [prog, TM2.stepAux, st]
      obtain ⟨v₁, S₁, h₁, hS₁⟩ := split_run .la (st T [] [] [] [] []) false rfl rfl
      cases hu₁ : undelimit T with
      | none =>
        have ho : outerPairs T = false := outerPairs_none₁ hT hu₁
        refine ⟨v₁, S₁, ?_⟩
        simp only [splitIn, st, hu₁, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₁
        simpa [ho] using ((hstep.le le_rfl).trans h₁).mono (by nlinarith)
      | some pr₁ =>
        obtain ⟨lA, T₁⟩ := pr₁
        have hbl₁ := block_length hu₁
        have e₁ : S₁ = st T₁ [] lA [] [] [] := by
          rw [hS₁ lA T₁ hu₁]
          funext k; cases k <;> rfl
        subst e₁
        simp only [splitIn, st, hu₁, Option.isSome_some, ↓reduceIte, splitNext] at h₁
        obtain ⟨v₂, S₂, h₂, hS₂⟩ := split_run .sa (st T₁ [] lA [] [] []) v₁ rfl rfl
        cases hu₂ : undelimit T₁ with
        | none =>
          have ho : outerPairs T = false := outerPairs_none₂ hT hu₁ hu₂
          refine ⟨v₂, S₂, ?_⟩
          simp only [splitIn, st, hu₂, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₂
          simpa [ho] using (((hstep.le le_rfl).trans h₁).trans h₂).mono (by nlinarith)
        | some pr₂ =>
          obtain ⟨sA, T₂⟩ := pr₂
          have hbl₂ := block_length hu₂
          have e₂ : S₂ = st T₂ [] lA sA [] [] := by
            rw [hS₂ sA T₂ hu₂]
            funext k; cases k <;> rfl
          subst e₂
          simp only [splitIn, st, hu₂, Option.isSome_some, ↓reduceIte, splitNext] at h₂
          obtain ⟨S₃, hcopy, h3t, h3c, h3i, h3k⟩ := copyB_run (M := prog)
            (a := K.tasks) (b := .tasksI) (t := .copyT) (da := some) (dt := some)
            (ga := id) (gb := id) (gt := id) (first := .copy1) (second := .copy2)
            (next := .inner) rfl rfl (by decide) (by decide) (by decide)
            (fun _ => rfl) (fun _ => rfl) T₂ [] v₂ (st T₂ [] lA sA [] [])
            (by simp [st]) rfl rfl
          have e₃ : S₃ = st T₂ T₂ lA sA [] [] := by
            funext k
            cases k
            case tasks => exact h3t
            case tasksI => simpa [st] using h3i
            case copyT => exact h3c
            all_goals exact h3k _ (by decide) (by decide) (by decide)
          rw [e₃] at hcopy
          have hA := (((hstep.le le_rfl).trans h₁).trans h₂).trans (hcopy.le le_rfl)
          obtain ⟨v₄, S₄, hin, hS₄⟩ := inner_loop N T₂ lA sA (by omega) (by omega)
            T₂.length T₂ rfl (by omega) false
          have hB := hA.trans hin
          by_cases hi : innerPairs lA sA T₂ = true
          · rw [hi] at hB
            have e₄ : S₄ = st T₂ [] lA sA [] [] := hS₄ hi
            subst e₄
            have hcl : RunLe prog (N + 1) ⟨some .cleanOuter, v₄, st T₂ [] lA sA [] []⟩
                ⟨some .outer, false, st T₂ [] [] [] [] []⟩ := by
              have hc := clean_run (M := prog) (ks := [.lA, .sA]) (self := .cleanOuter)
                (next := .outer) rfl (by decide) N v₄ (st T₂ [] lA sA [] []) (by
                  intro k hk
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                  rcases hk with rfl | rfl <;> simp [st] <;> omega)
              have he : (fun k => if k ∈ ([K.lA, K.sA] : List K) then [] else
                  st T₂ [] lA sA [] [] k) = st T₂ [] [] [] [] [] := by
                funext k; cases k <;> rfl
              simpa only [he, Flag.tag, id_eq] using hc
            have hT₂lt : T₂.length < m := by omega
            obtain ⟨v₅, S₅, hrec⟩ := ih T₂.length hT₂lt T₂ rfl (by omega) false
            have ho : outerPairs T = outerPairs T₂ := by
              rw [outerPairs_cons hT hu₁ hu₂, hi, Bool.true_and]
            refine ⟨v₅, S₅, ?_⟩
            rw [ho]
            refine ((hB.trans hcl).trans hrec).mono ?_
            have h1' : (16 * N + 20) * (T₂.length + 1) ≤ (16 * N + 20) * (N + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            have h2' : (16 * N + 25) * (N + 2) * (T₂.length + 1) + (16 * N + 25) * (N + 2) ≤
                (16 * N + 25) * (N + 2) * (m + 1) := by
              have : (16 * N + 25) * (N + 2) * (T₂.length + 1 + 1) ≤
                  (16 * N + 25) * (N + 2) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
              linarith
            nlinarith
          · have hif : innerPairs lA sA T₂ = false := by cases h : innerPairs lA sA T₂ <;> simp_all
            have ho : outerPairs T = false := by
              rw [outerPairs_cons hT hu₁ hu₂, hif, Bool.false_and]
            refine ⟨v₄, S₄, ?_⟩
            rw [hif] at hB
            rw [ho]
            have h1' : (16 * N + 20) * (T₂.length + 1) ≤ (16 * N + 20) * (N + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            exact hB.mono (by nlinarith)

private theorem run (T : List Bool) (v : Bool) :
    ∃ v' S', RunLe prog (25 * (T.length + 2) ^ 3)
      ⟨some .outer, v, st T [] [] [] [] []⟩
      ⟨some (if outerPairs T then .yes else .no), v', S'⟩ := by
  obtain ⟨v', S', hr⟩ := outer_loop T.length T.length T rfl le_rfl v
  refine ⟨v', S', hr.mono ?_⟩
  have h1 : 16 * T.length + 25 ≤ 25 * (T.length + 2) := by omega
  have h2 : T.length + 1 ≤ T.length + 2 := by omega
  have h3 : (16 * T.length + 25) * (T.length + 2) * (T.length + 1) ≤
      25 * (T.length + 2) * (T.length + 2) * (T.length + 2) := by gcongr
  linarith [show 25 * (T.length + 2) * (T.length + 2) * (T.length + 2) =
    25 * (T.length + 2) ^ 3 by ring]

end Pairwise

/-! ### Extraction and processor non-overlap verification -/

namespace ProcCheck

open Turing Function TM2Program TM2Embedding
open Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding

private def procTarget (wantTwo : Bool) : ℕ := if wantTwo then 2 else 1

private def extractRow (wantTwo : Bool) (rj rs acc : List Bool) : Option (List Bool) :=
  if rj = [] ∧ rs = [] then some acc else
  match _h₁ : undelimit rj, undelimit rs with
  | some (t, rj'), some (ps, rs') =>
    match undelimit t with
    | none => none
    | some (pl, pp) =>
      let acc' :=
        if decodeNat pp = procTarget wantTwo then
          delimit (normalizeNat pl) ++ delimit (normalizeNat ps) ++ acc
        else acc
      extractRow wantTwo rj' rs' acc'
  | _, _ => none
termination_by rj.length
decreasing_by exact undelimit_lt _h₁

private def extractJobs (wantTwo : Bool) (J S acc : List Bool) : Option (List Bool) :=
  if J = [] ∧ S = [] then some acc else
  match _h₁ : undelimit J, undelimit S with
  | some (rj, J'), some (rs, S') =>
    match extractRow wantTwo rj rs acc with
    | none => none
    | some acc' => extractJobs wantTwo J' S' acc'
  | _, _ => none
termination_by J.length
decreasing_by exact undelimit_lt _h₁

private def procCheck (wantTwo : Bool) (x w : List Bool) : Bool :=
  match undelimit x with
  | none => false
  | some (_, R) =>
    match undelimit R with
    | none => false
    | some (Jp, _) =>
      match extractJobs wantTwo Jp w [] with
      | none => false
      | some tasks => Pairwise.outerPairs tasks

private theorem extractRow_nil (wantTwo : Bool) (acc : List Bool) :
    extractRow wantTwo [] [] acc = some acc := by
  rw [extractRow]; simp

private theorem extractRow_none₁ {wantTwo : Bool} {rj rs acc : List Bool}
    (hne : ¬(rj = [] ∧ rs = [])) (h₁ : undelimit rj = none) :
    extractRow wantTwo rj rs acc = none := by
  rw [extractRow]
  simp only [hne, ↓reduceIte]
  split
  · rename_i _ _ _ _ he₁ _; rw [h₁] at he₁; cases he₁
  · rfl

private theorem extractRow_none₂ {wantTwo : Bool} {rj rs acc : List Bool}
    (hne : ¬(rj = [] ∧ rs = []))
    (h₂ : undelimit rs = none) : extractRow wantTwo rj rs acc = none := by
  rw [extractRow]
  simp only [hne, ↓reduceIte]
  split
  · rename_i _ _ _ _ _ he₂; rw [h₂] at he₂; cases he₂
  · rfl

private theorem extractRow_none₃ {wantTwo : Bool} {rj rs acc t rj' ps rs' : List Bool}
    (hne : ¬(rj = [] ∧ rs = [])) (h₁ : undelimit rj = some (t, rj'))
    (h₂ : undelimit rs = some (ps, rs')) (h₃ : undelimit t = none) :
    extractRow wantTwo rj rs acc = none := by
  rw [extractRow]
  simp only [hne, ↓reduceIte]
  split
  · rename_i _ _ _ _ he₁ he₂
    rw [h₁] at he₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₁)
    rw [h₂] at he₂; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₂)
    rw [h₃]
  · rename_i h; exfalso; exact h _ _ _ _ h₁ h₂

private theorem extractRow_cons {wantTwo : Bool} {rj rs acc t rj' ps rs' pl pp : List Bool}
    (hne : ¬(rj = [] ∧ rs = [])) (h₁ : undelimit rj = some (t, rj'))
    (h₂ : undelimit rs = some (ps, rs')) (h₃ : undelimit t = some (pl, pp)) :
    extractRow wantTwo rj rs acc =
      extractRow wantTwo rj' rs'
        (if decodeNat pp = procTarget wantTwo then
          delimit (normalizeNat pl) ++ delimit (normalizeNat ps) ++ acc
        else acc) := by
  rw [extractRow]
  simp only [hne, ↓reduceIte]
  split
  · rename_i _ _ _ _ he₁ he₂
    rw [h₁] at he₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₁)
    rw [h₂] at he₂; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₂)
    rw [h₃]
  · rename_i h; exfalso; exact h _ _ _ _ h₁ h₂

private theorem extractJobs_nil (wantTwo : Bool) (acc : List Bool) :
    extractJobs wantTwo [] [] acc = some acc := by
  rw [extractJobs]; simp

private theorem extractJobs_none₁ {wantTwo : Bool} {J S acc : List Bool}
    (hne : ¬(J = [] ∧ S = [])) (h₁ : undelimit J = none) :
    extractJobs wantTwo J S acc = none := by
  rw [extractJobs]
  simp only [hne, ↓reduceIte]
  split
  · rename_i _ _ _ _ he₁ _; rw [h₁] at he₁; cases he₁
  · rfl

private theorem extractJobs_none₂ {wantTwo : Bool} {J S acc : List Bool}
    (hne : ¬(J = [] ∧ S = []))
    (h₂ : undelimit S = none) : extractJobs wantTwo J S acc = none := by
  rw [extractJobs]
  simp only [hne, ↓reduceIte]
  split
  · rename_i _ _ _ _ _ he₂; rw [h₂] at he₂; cases he₂
  · rfl

private theorem extractJobs_cons {wantTwo : Bool} {J S acc rj J' rs S' : List Bool}
    (hne : ¬(J = [] ∧ S = [])) (h₁ : undelimit J = some (rj, J'))
    (h₂ : undelimit S = some (rs, S')) :
    extractJobs wantTwo J S acc =
      match extractRow wantTwo rj rs acc with
      | none => none
      | some acc' => extractJobs wantTwo J' S' acc' := by
  rw [extractJobs]
  simp only [hne, ↓reduceIte]
  split
  · rename_i _ _ _ _ he₁ he₂
    rw [h₁] at he₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₁)
    rw [h₂] at he₂; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₂)
    rfl
  · rename_i h; exfalso; exact h _ _ _ _ h₁ h₂

private theorem extractRow_len (wantTwo : Bool) :
    ∀ (m : ℕ) (rj rs acc tasks : List Bool), rj.length = m →
      extractRow wantTwo rj rs acc = some tasks →
      tasks.length ≤ acc.length + 2 * (rj.length + rs.length) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rj rs acc tasks hm h
    by_cases hne : rj = [] ∧ rs = []
    · obtain ⟨rfl, rfl⟩ := hne
      rw [extractRow_nil] at h
      obtain rfl := Option.some.inj h
      omega
    · cases h₁ : undelimit rj with
      | none => rw [extractRow_none₁ hne h₁] at h; cases h
      | some pr₁ =>
        obtain ⟨t, rj'⟩ := pr₁
        cases h₂ : undelimit rs with
        | none => rw [extractRow_none₂ hne h₂] at h; cases h
        | some pr₂ =>
          obtain ⟨ps, rs'⟩ := pr₂
          cases h₃ : undelimit t with
          | none => rw [extractRow_none₃ hne h₁ h₂ h₃] at h; cases h
          | some pr₃ =>
            obtain ⟨pl, pp⟩ := pr₃
            rw [extractRow_cons hne h₁ h₂ h₃] at h
            have hb₁ := block_length h₁
            have hb₂ := block_length h₂
            have hb₃ := block_length h₃
            have hrec := ih rj'.length (by omega) rj' rs' _ tasks rfl h
            have hpl := length_normalizeNat_le pl
            have hps := length_normalizeNat_le ps
            split_ifs at hrec
            · simp only [List.length_append, length_delimit] at hrec
              omega
            · omega

private theorem extractJobs_len (wantTwo : Bool) :
    ∀ (m : ℕ) (J S acc tasks : List Bool), J.length = m →
      extractJobs wantTwo J S acc = some tasks →
      tasks.length ≤ acc.length + 2 * (J.length + S.length) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro J S acc tasks hm h
    by_cases hne : J = [] ∧ S = []
    · obtain ⟨rfl, rfl⟩ := hne
      rw [extractJobs_nil] at h
      obtain rfl := Option.some.inj h
      omega
    · cases h₁ : undelimit J with
      | none => rw [extractJobs_none₁ hne h₁] at h; cases h
      | some pr₁ =>
        obtain ⟨rj, J'⟩ := pr₁
        cases h₂ : undelimit S with
        | none => rw [extractJobs_none₂ hne h₂] at h; cases h
        | some pr₂ =>
          obtain ⟨rs, S'⟩ := pr₂
          rw [extractJobs_cons hne h₁ h₂] at h
          cases hr : extractRow wantTwo rj rs acc with
          | none => rw [hr] at h; cases h
          | some acc' =>
            rw [hr] at h
            have hb₁ := block_length h₁
            have hb₂ := block_length h₂
            have hl₁ := extractRow_len wantTwo rj.length rj rs acc acc' rfl hr
            have hl₂ := ih J'.length (by omega) J' S' acc' tasks rfl h
            omega

private inductive K
  | raw | jobs | sched | rj | rs | task | pl | ps | normOut | buf | splitT | normT
  | pw (k : Pairwise.K)
  deriving DecidableEq

private def keys : List K :=
  [.raw, .jobs, .sched, .rj, .rs, .task, .pl, .ps, .normOut, .buf, .splitT, .normT] ++
    Pairwise.keys.map K.pw

private theorem mem_keys (k : K) : k ∈ keys := by
  cases k with
  | pw k => exact List.mem_append_right _ (List.mem_map_of_mem (Pairwise.mem_keys k))
  | _ => decide

private instance instFintypeK : Fintype K := Fintype.ofList keys mem_keys

private inductive SplitSite | topM | topJ | rowJ | rowS | taskT | taskS | taskLP
  deriving DecidableEq

private instance instFintypeSplitSite : Fintype SplitSite :=
  Fintype.ofList [.topM, .topJ, .rowJ, .rowS, .taskT, .taskS, .taskLP]
    (fun s => by cases s <;> decide)

private inductive NormSite | pp | ps | pl
  deriving DecidableEq

private instance instFintypeNormSite : Fintype NormSite :=
  Fintype.ofList [.pp, .ps, .pl] (fun s => by cases s <;> decide)

private inductive Lab
  | split (s : SplitSite) (l : PairSplit.Lab)
  | cleanM
  | jobLoop
  | taskLoop
  | norm (s : NormSite) (l : NormalizeMachine.Lab)
  | chkP
  | emitPS | movePS | emitPL | movePL
  | skipClean
  | pw (l : Pairwise.Lab)
  | yes | no
  deriving DecidableEq, Fintype

private def splitIn : SplitSite → K
  | .topM | .topJ => .raw
  | .rowJ => .jobs
  | .rowS => .sched
  | .taskT => .rj
  | .taskS => .rs
  | .taskLP => .task

private def splitOut : SplitSite → K
  | .topM => .pl
  | .topJ => .jobs
  | .rowJ => .rj
  | .rowS => .rs
  | .taskT => .task
  | .taskS => .ps
  | .taskLP => .pl

private def splitNext : SplitSite → Lab
  | .topM => .cleanM
  | .topJ => .jobLoop
  | .rowJ => .split .rowS .read
  | .rowS => .taskLoop
  | .taskT => .split .taskS .read
  | .taskS => .split .taskLP .read
  | .taskLP => .norm .pp (.read none)

private def splitEmb (s : SplitSite) :
    SEmb (fun _ : PairSplit.K => Bool) (fun _ : K => Bool) where
  e
    | .input => splitIn s
    | .left => splitOut s
    | .scratch => .splitT
  inj := by cases s <;> intro k₁ k₂ h <;> cases k₁ <;> cases k₂ <;> first | rfl | cases h
  ι _ := Equiv.refl Bool

private def splitLabel (s : SplitSite) : PairSplit.Lab → Lab
  | .good => splitNext s
  | .bad => .no
  | l => .split s l

private def normIn : NormSite → K
  | .pp => .task
  | .ps => .ps
  | .pl => .pl

private def normNext : NormSite → Lab
  | .pp => .chkP
  | .ps => .emitPS
  | .pl => .emitPL

private def normEmb (s : NormSite) :
    SEmb (fun _ : NormalizeMachine.K => Bool) (fun _ : K => Bool) where
  e
    | .input => normIn s
    | .buffer => .normT
    | .output => .normOut
  inj := by cases s <;> intro k₁ k₂ h <;> cases k₁ <;> cases k₂ <;> first | rfl | cases h
  ι _ := Equiv.refl Bool

private def normLabel (s : NormSite) : NormalizeMachine.Lab → Lab
  | .done => normNext s
  | l => .norm s l

private def pwEmb : SEmb (fun _ : Pairwise.K => Bool) (fun _ : K => Bool) where
  e := K.pw
  inj _ _ h := K.pw.inj h
  ι _ := Equiv.refl Bool

private def pwLabel : Pairwise.Lab → Lab
  | .yes => .yes
  | .no => .no
  | l => .pw l

private def chkPStmt (wantTwo : Bool) : TM2.Stmt (fun _ : K => Bool) Lab Bool :=
  if wantTwo then
    .peek .normOut (fun _ o => decide (o = some false)) <| .branch id
      (.pop .normOut (fun _ _ => false) <|
        .peek .normOut (fun _ o => decide (o = some true)) <| .branch id
          (.pop .normOut (fun _ _ => false) <|
            .peek .normOut (fun _ o => o.isNone) <| .branch id
              (.goto fun _ => .norm .ps (.read none))
              (.goto fun _ => .skipClean))
          (.goto fun _ => .skipClean))
      (.goto fun _ => .skipClean)
  else
    .peek .normOut (fun _ o => decide (o = some true)) <| .branch id
      (.pop .normOut (fun _ _ => false) <|
        .peek .normOut (fun _ o => o.isNone) <| .branch id
          (.goto fun _ => .norm .ps (.read none))
          (.goto fun _ => .skipClean))
      (.goto fun _ => .skipClean)

private def prog (wantTwo : Bool) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .split s l => mapS (splitEmb s) (splitLabel s) (PairSplit.prog l)
  | .cleanM => cleanS [.pl] .cleanM (.split .topJ .read)
  | .jobLoop =>
    .peek .jobs (fun _ o => o.isNone) <| .branch id
      (.peek .sched (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .pw .outer) (.goto fun _ => .no))
      (.peek .sched (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .no) (.goto fun _ => .split .rowJ .read))
  | .taskLoop =>
    .peek .rj (fun _ o => o.isNone) <| .branch id
      (.peek .rs (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .jobLoop) (.goto fun _ => .no))
      (.peek .rs (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .no) (.goto fun _ => .split .taskT .read))
  | .norm s l => mapS (normEmb s) (normLabel s) (NormalizeMachine.prog l)
  | .chkP => chkPStmt wantTwo
  | .emitPS => emitFrame .normOut .buf some id .emitPS .movePS
  | .movePS => moveB .buf (.pw .tasks) some id .movePS (.norm .pl (.read none))
  | .emitPL => emitFrame .normOut .buf some id .emitPL .movePL
  | .movePL => moveB .buf (.pw .tasks) some id .movePL .taskLoop
  | .skipClean => cleanS [.pl, .ps, .normOut] .skipClean .taskLoop
  | .pw l => mapS pwEmb pwLabel (Pairwise.prog l)
  | .yes | .no => .halt

private def st (raw jobs sched rj rs task pl ps normOut buf tasks : List Bool) : K → List Bool
  | .raw => raw
  | .jobs => jobs
  | .sched => sched
  | .rj => rj
  | .rs => rs
  | .task => task
  | .pl => pl
  | .ps => ps
  | .normOut => normOut
  | .buf => buf
  | .pw .tasks => tasks
  | _ => []

private theorem split_embeds (wantTwo : Bool) (s : SplitSite) :
    Embeds (splitEmb s) (splitLabel s) PairSplit.prog (prog wantTwo) := by
  intro l
  cases l <;> first | exact .inl rfl | exact .inr rfl

private theorem norm_embeds (wantTwo : Bool) (s : NormSite) :
    Embeds (normEmb s) (normLabel s) NormalizeMachine.prog (prog wantTwo) := by
  intro l
  cases l <;> first | exact .inl rfl | exact .inr rfl

private theorem pw_embeds (wantTwo : Bool) :
    Embeds pwEmb pwLabel Pairwise.prog (prog wantTwo) := by
  intro l
  cases l <;> exact .inl rfl

private theorem split_run (wantTwo : Bool) (s : SplitSite) (S : K → List Bool) (v : Bool)
    (ho : S (splitOut s) = []) (ht : S .splitT = []) :
    ∃ v' T, RunLe (prog wantTwo) ((S (splitIn s)).length + 1)
      ⟨some (.split s .read), v, S⟩
      ⟨some (if (undelimit (S (splitIn s))).isSome then splitNext s else .no), v', T⟩ ∧
      ∀ p r, undelimit (S (splitIn s)) = some (p, r) →
        T = update (update S (splitIn s) r) (splitOut s) p := by
  have hag : Agree (splitEmb s) (PairSplit.st (S (splitIn s)) [] []) S := by
    intro k
    cases k with
    | input => simp [splitEmb, PairSplit.st]
    | left => simpa [splitEmb, PairSplit.st] using ho
    | scratch => simpa [splitEmb, PairSplit.st] using ht
  obtain ⟨v', T, hr, hfr, hgood⟩ := PairSplit.run_embedded (splitEmb s) (splitLabel s)
    (split_embeds wantTwo s) (S (splitIn s)) v S hag
  have hlbl : splitLabel s (if (undelimit (S (splitIn s))).isSome then .good else .bad) =
      if (undelimit (S (splitIn s))).isSome then splitNext s else .no := by
    cases (undelimit (S (splitIn s))).isSome <;> rfl
  rw [hlbl] at hr
  refine ⟨v', T, hr, fun p r hu => ?_⟩
  have hga := hgood p r hu
  funext k
  by_cases h1 : k = splitOut s
  · subst h1
    simpa [splitEmb, PairSplit.st] using hga .left
  · by_cases h2 : k = splitIn s
    · subst h2
      simpa [splitEmb, PairSplit.st, h1] using hga .input
    · by_cases h3 : k = .splitT
      · subst h3
        rw [update_of_ne h1, update_of_ne h2, ht]
        simpa [splitEmb, PairSplit.st] using hga .scratch
      · rw [update_of_ne h1, update_of_ne h2]
        exact hfr k fun j => by cases j <;> simp [splitEmb, Ne.symm h1, Ne.symm h2, Ne.symm h3]

private theorem norm_run (wantTwo : Bool) (s : NormSite) (S : K → List Bool) (v : Bool)
    (ht : S .normT = []) (ho : S .normOut = []) :
    ∃ v', RunLe (prog wantTwo) (2 * (S (normIn s)).length + 3)
      ⟨some (.norm s (.read none)), v, S⟩
      ⟨some (normNext s), v', update (update S (normIn s) []) .normOut
        (normalizeNat (S (normIn s)))⟩ := by
  have hag : Agree (normEmb s) (NormalizeMachine.st (S (normIn s)) [] []) S := by
    intro k
    cases k with
    | input => simp [normEmb, NormalizeMachine.st]
    | buffer => simpa [normEmb, NormalizeMachine.st] using ht
    | output => simpa [normEmb, NormalizeMachine.st] using ho
  obtain ⟨v', hr⟩ := normalizeNat_run_frame (S (normIn s)) [] v
  obtain ⟨T, hr', hag', hfr⟩ := runLe_embed (normLabel s) (norm_embeds wantTwo s) hr hag
  have hT : T = update (update S (normIn s) []) .normOut (normalizeNat (S (normIn s))) := by
    funext k
    by_cases h1 : k = .normOut
    · subst h1
      simpa [normEmb, NormalizeMachine.st] using hag' .output
    · by_cases h2 : k = normIn s
      · subst h2
        simpa [normEmb, NormalizeMachine.st, h1] using hag' .input
      · by_cases h3 : k = .normT
        · subst h3
          rw [update_of_ne h1, update_of_ne h2, ht]
          simpa [normEmb, NormalizeMachine.st] using hag' .buffer
        · rw [update_of_ne h1, update_of_ne h2]
          exact hfr k fun j => by cases j <;> simp [normEmb, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  exact ⟨v', hT ▸ hr'⟩

private theorem emit_delimit_run (wantTwo : Bool)
    {eL mL nextL : Lab}
    (he : prog wantTwo eL = emitFrame .normOut .buf some id eL mL)
    (hm : prog wantTwo mL = moveB .buf (.pw .tasks) some id mL nextL)
    (raw jobs sched rj rs task pl ps p tasks : List Bool) (v : Bool) :
    ∃ v', Run (prog wantTwo) (3 * p.length + 3)
      ⟨some eL, v, st raw jobs sched rj rs task pl ps p [] tasks⟩
      ⟨some nextL, v', st raw jobs sched rj rs task pl ps [] [] (delimit p ++ tasks)⟩ := by
  obtain ⟨S₁, r₁, h1a, h1b, h1k⟩ := emitFrame_run (M := prog wantTwo)
    (a := K.normOut) (b := .buf) (d := some) (g := id) (self := eL) (next := mL)
    he (by decide) id (fun _ => rfl) p [] v
    (st raw jobs sched rj rs task pl ps p [] tasks) rfl (by simp [st])
  have e₁ : S₁ = st raw jobs sched rj rs task pl ps [] (delimit p).reverse tasks := by
    funext k
    cases k with
    | normOut => exact h1a
    | buf => simpa [st] using h1b
    | pw j => cases j <;> exact h1k _ (by decide) (by decide)
    | _ => exact h1k _ (by decide) (by decide)
  rw [e₁] at r₁
  obtain ⟨v', S₂, r₂, h2a, h2b, h2k⟩ := moveB_run (M := prog wantTwo)
    (a := K.buf) (b := .pw .tasks) (d := some) (g := id) (self := mL) (next := nextL)
    hm (by decide) (delimit p).reverse (delimit p).reverse [] false
    (st raw jobs sched rj rs task pl ps [] (delimit p).reverse tasks) (by simp [st]) rfl rfl
  have e₂ : S₂ = st raw jobs sched rj rs task pl ps [] [] (delimit p ++ tasks) := by
    funext k
    cases k with
    | buf => exact h2a
    | pw j =>
      cases j with
      | tasks => simpa [st] using h2b
      | _ => exact h2k _ (by decide) (by decide)
    | _ => exact h2k _ (by decide) (by decide)
  rw [e₂] at r₂
  refine ⟨v', (r₁.trans r₂).of_eq ?_⟩
  simp only [List.length_reverse, length_delimit]
  omega

private theorem chkP_run (wantTwo : Bool)
    (raw jobs sched rj rs pl ps pp tasks : List Bool) (v : Bool) :
    ∃ v' rem, rem.length ≤ (normalizeNat pp).length ∧
      Run (prog wantTwo) 1
        ⟨some .chkP, v, st raw jobs sched rj rs [] pl ps (normalizeNat pp) [] tasks⟩
        ⟨some (if decodeNat pp = procTarget wantTwo then .norm .ps (.read none) else .skipClean),
          v', st raw jobs sched rj rs [] pl ps
            (if decodeNat pp = procTarget wantTwo then [] else rem) [] tasks⟩ := by
  cases wantTwo with
  | false =>
    have hiff : normalizeNat pp = [true] ↔ decodeNat pp = procTarget false :=
      normalizeNat_eq_one_iff pp
    rcases h : normalizeNat pp with _ | ⟨_ | _, _ | ⟨b, bs⟩⟩
    · have hne : decodeNat pp ≠ procTarget false := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, [], by simp, Run.single ?_⟩
      simp [prog, chkPStmt, hne, TM2.stepAux, st]
    · have hne : decodeNat pp ≠ procTarget false := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, [false], by simp, Run.single ?_⟩
      simp [prog, chkPStmt, hne, TM2.stepAux, st]
    · have hne : decodeNat pp ≠ procTarget false := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, false :: b :: bs, by simp, Run.single ?_⟩
      simp [prog, chkPStmt, hne, TM2.stepAux, st]
    · have heq : decodeNat pp = procTarget false := hiff.mp h
      refine ⟨true, [], by simp, Run.single ?_⟩
      simp only [prog, chkPStmt, Bool.false_eq_true, ↓reduceIte, heq, TM2.stepAux, st,
        List.head?_cons, decide_true, id_eq, Bool.cond_true, List.tail_cons, update_self,
        List.head?_nil, Option.isNone_none, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
    · have hne : decodeNat pp ≠ procTarget false := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, b :: bs, by simp, Run.single ?_⟩
      simp only [prog, chkPStmt, Bool.false_eq_true, ↓reduceIte, hne, TM2.stepAux, st,
        List.head?_cons, decide_true, id_eq, Bool.cond_true, List.tail_cons, update_self,
        Option.isNone_some, Bool.cond_false, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
  | true =>
    have hiff : normalizeNat pp = [false, true] ↔ decodeNat pp = procTarget true :=
      normalizeNat_eq_two_iff pp
    rcases h : normalizeNat pp with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, cs⟩⟩⟩
    · have hne : decodeNat pp ≠ procTarget true := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, [], by simp, Run.single ?_⟩
      simp [prog, chkPStmt, hne, TM2.stepAux, st]
    · have hne : decodeNat pp ≠ procTarget true := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, [], by simp, Run.single ?_⟩
      simp only [prog, chkPStmt, ↓reduceIte, hne, TM2.stepAux, st, List.head?_cons, decide_true,
        id_eq, Bool.cond_true, List.tail_cons, update_self, List.head?_nil, reduceCtorEq,
        decide_false, Bool.cond_false, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
    · have hne : decodeNat pp ≠ procTarget true := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, [false], by simp, Run.single ?_⟩
      simp only [prog, chkPStmt, ↓reduceIte, hne, TM2.stepAux, st, List.head?_cons, decide_true,
        id_eq, Bool.cond_true, List.tail_cons, update_self, Option.some.injEq, Bool.false_eq_true,
        decide_false, Bool.cond_false, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
    · have hne : decodeNat pp ≠ procTarget true := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, false :: c :: cs, by simp, Run.single ?_⟩
      simp only [prog, chkPStmt, ↓reduceIte, hne, TM2.stepAux, st, List.head?_cons, decide_true,
        id_eq, Bool.cond_true, List.tail_cons, update_self, Option.some.injEq, Bool.false_eq_true,
        decide_false, Bool.cond_false, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
    · have heq : decodeNat pp = procTarget true := hiff.mp h
      refine ⟨true, [], by simp, Run.single ?_⟩
      simp only [prog, chkPStmt, ↓reduceIte, heq, TM2.stepAux, st, List.head?_cons, decide_true,
        id_eq, Bool.cond_true, List.tail_cons, update_self, update_idem, List.head?_nil,
        Option.isNone_none, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
    · have hne : decodeNat pp ≠ procTarget true := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, c :: cs, by simp, Run.single ?_⟩
      simp only [prog, chkPStmt, ↓reduceIte, hne, TM2.stepAux, st, List.head?_cons, decide_true,
        id_eq, Bool.cond_true, List.tail_cons, update_self, update_idem, Option.isNone_some,
        Bool.cond_false, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
    · have hne : decodeNat pp ≠ procTarget true := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, [true], by simp, Run.single ?_⟩
      simp [prog, chkPStmt, hne, TM2.stepAux, st]
    · have hne : decodeNat pp ≠ procTarget true := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, [true, false], by simp, Run.single ?_⟩
      simp [prog, chkPStmt, hne, TM2.stepAux, st]
    · have hne : decodeNat pp ≠ procTarget true := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, true :: false :: c :: cs, by simp, Run.single ?_⟩
      simp [prog, chkPStmt, hne, TM2.stepAux, st]
    · have hne : decodeNat pp ≠ procTarget true := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, [true, true], by simp, Run.single ?_⟩
      simp [prog, chkPStmt, hne, TM2.stepAux, st]
    · have hne : decodeNat pp ≠ procTarget true := fun hc => by
        have := hiff.mpr hc; rw [h] at this; cases this
      refine ⟨false, true :: true :: c :: cs, by simp, Run.single ?_⟩
      simp [prog, chkPStmt, hne, TM2.stepAux, st]

private theorem row_loop (wantTwo : Bool) (N : ℕ) (raw jobs sched : List Bool) :
    ∀ (m : ℕ) (rj rs acc : List Bool), rj.length = m → rj.length ≤ N → rs.length ≤ N →
      ∀ v : Bool, ∃ v' S',
        RunLe (prog wantTwo) ((20 * N + 40) * (m + 1))
          ⟨some .taskLoop, v, st raw jobs sched rj rs [] [] [] [] [] acc⟩
          ⟨some (if (extractRow wantTwo rj rs acc).isSome then .jobLoop else .no), v', S'⟩ ∧
        ∀ acc', extractRow wantTwo rj rs acc = some acc' →
          S' = st raw jobs sched [] [] [] [] [] [] [] acc' := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rj rs acc hm hrj hrs v
    by_cases hboth : rj = [] ∧ rs = []
    · obtain ⟨rfl, rfl⟩ := hboth
      have hr : extractRow wantTwo [] [] acc = some acc := extractRow_nil wantTwo acc
      refine ⟨true, st raw jobs sched [] [] [] [] [] [] [] acc, (Run.single ?_).le (by nlinarith),
        fun acc' h => by rw [hr] at h; obtain rfl := Option.some.inj h; rfl⟩
      simp [prog, TM2.stepAux, st, hr]
    · by_cases hrj0 : rj = []
      · subst hrj0
        have hrsne : rs ≠ [] := fun h => hboth ⟨rfl, h⟩
        have hr : extractRow wantTwo [] rs acc = none := extractRow_none₁ hboth rfl
        refine ⟨false, st raw jobs sched [] rs [] [] [] [] [] acc,
          (Run.single ?_).le (by nlinarith), fun acc' h => by rw [hr] at h; cases h⟩
        cases rs with
        | nil => exact absurd rfl hrsne
        | cons _ _ => simp [prog, TM2.stepAux, st, hr]
      · by_cases hrs0 : rs = []
        · subst hrs0
          cases h₁ : undelimit rj with
          | none =>
            have hr : extractRow wantTwo rj [] acc = none := extractRow_none₁ hboth h₁
            refine ⟨true, st raw jobs sched rj [] [] [] [] [] [] acc,
              (Run.single ?_).le (by nlinarith), fun acc' h => by rw [hr] at h; cases h⟩
            cases rj with
            | nil => exact absurd rfl hrj0
            | cons _ _ => simp [prog, TM2.stepAux, st, hr]
          | some pr =>
            obtain ⟨t, rj'⟩ := pr
            have hr : extractRow wantTwo rj [] acc = none := extractRow_none₂ hboth rfl
            refine ⟨true, st raw jobs sched rj [] [] [] [] [] [] acc,
              (Run.single ?_).le (by nlinarith), fun acc' h => by rw [hr] at h; cases h⟩
            cases rj with
            | nil => exact absurd rfl hrj0
            | cons _ _ => simp [prog, TM2.stepAux, st, hr]
        · have hpeek : Run (prog wantTwo) 1
              ⟨some .taskLoop, v, st raw jobs sched rj rs [] [] [] [] [] acc⟩
              ⟨some (.split .taskT .read), false, st raw jobs sched rj rs [] [] [] [] [] acc⟩ := by
            apply Run.single
            cases rj with
            | nil => exact absurd rfl hrj0
            | cons _ _ =>
              cases rs with
              | nil => exact absurd rfl hrs0
              | cons _ _ => simp [prog, TM2.stepAux, st]
          obtain ⟨v₁, S₁, h₁, hS₁⟩ := split_run wantTwo .taskT
            (st raw jobs sched rj rs [] [] [] [] [] acc) false rfl rfl
          cases hu₁ : undelimit rj with
          | none =>
            have hr := extractRow_none₁ (wantTwo := wantTwo) (acc := acc) hboth hu₁
            refine ⟨v₁, S₁, ?_, fun acc' h => by rw [hr] at h; cases h⟩
            simp only [splitIn, st, hu₁, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₁
            simpa [hr] using ((hpeek.le le_rfl).trans h₁).mono (by nlinarith)
          | some pr₁ =>
            obtain ⟨t, rj'⟩ := pr₁
            have hb₁ := block_length hu₁
            have e₁ : S₁ = st raw jobs sched rj' rs t [] [] [] [] acc := by
              rw [hS₁ t rj' hu₁]; funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
            subst e₁
            simp only [splitIn, st, hu₁, Option.isSome_some, ↓reduceIte, splitNext] at h₁
            obtain ⟨v₂, S₂, h₂, hS₂⟩ := split_run wantTwo .taskS
              (st raw jobs sched rj' rs t [] [] [] [] acc) v₁ rfl rfl
            cases hu₂ : undelimit rs with
            | none =>
              have hr := extractRow_none₂ (wantTwo := wantTwo) (acc := acc) hboth hu₂
              refine ⟨v₂, S₂, ?_, fun acc' h => by rw [hr] at h; cases h⟩
              simp only [splitIn, st, hu₂, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₂
              simpa [hr] using (((hpeek.le le_rfl).trans h₁).trans h₂).mono (by nlinarith)
            | some pr₂ =>
              obtain ⟨ps, rs'⟩ := pr₂
              have hb₂ := block_length hu₂
              have e₂ : S₂ = st raw jobs sched rj' rs' t [] ps [] [] acc := by
                rw [hS₂ ps rs' hu₂]; funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
              subst e₂
              simp only [splitIn, st, hu₂, Option.isSome_some, ↓reduceIte, splitNext] at h₂
              obtain ⟨v₃, S₃, h₃, hS₃⟩ := split_run wantTwo .taskLP
                (st raw jobs sched rj' rs' t [] ps [] [] acc) v₂ rfl rfl
              cases hu₃ : undelimit t with
              | none =>
                have hr := extractRow_none₃ (wantTwo := wantTwo) (acc := acc) hboth hu₁ hu₂ hu₃
                refine ⟨v₃, S₃, ?_, fun acc' h => by rw [hr] at h; cases h⟩
                simp only [splitIn, st, hu₃, Option.isSome_none, Bool.false_eq_true,
                  ↓reduceIte] at h₃
                simpa [hr] using ((((hpeek.le le_rfl).trans h₁).trans h₂).trans h₃).mono
                  (by nlinarith)
              | some pr₃ =>
                obtain ⟨pl, pp⟩ := pr₃
                have hb₃ := block_length hu₃
                have e₃ : S₃ = st raw jobs sched rj' rs' pp pl ps [] [] acc := by
                  rw [hS₃ pl pp hu₃]; funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
                subst e₃
                simp only [splitIn, st, hu₃, Option.isSome_some, ↓reduceIte, splitNext] at h₃
                obtain ⟨v₄, h₄⟩ := norm_run wantTwo .pp
                  (st raw jobs sched rj' rs' pp pl ps [] [] acc) v₃ rfl rfl
                have e₄ : update (update (st raw jobs sched rj' rs' pp pl ps [] [] acc)
                    K.task []) .normOut (normalizeNat pp) =
                    st raw jobs sched rj' rs' [] pl ps (normalizeNat pp) [] acc := by
                  funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
                simp only [normIn, normNext, st] at h₄
                rw [e₄] at h₄
                obtain ⟨v₅, rem, hrem, h₅⟩ :=
                  chkP_run wantTwo raw jobs sched rj' rs' pl ps pp acc v₄
                have hA := (((((hpeek.le le_rfl).trans h₁).trans h₂).trans h₃).trans h₄).trans
                  (h₅.le le_rfl)
                have hcons := extractRow_cons (wantTwo := wantTwo) (acc := acc) hboth hu₁ hu₂ hu₃
                have hpp := length_normalizeNat_le pp
                have hpl := length_normalizeNat_le pl
                have hps := length_normalizeNat_le ps
                by_cases hmatch : decodeNat pp = procTarget wantTwo
                · simp only [hmatch, ↓reduceIte] at hA hcons
                  obtain ⟨v₆, h₆⟩ := norm_run wantTwo .ps
                    (st raw jobs sched rj' rs' [] pl ps [] [] acc) v₅ rfl rfl
                  have e₆ : update (update (st raw jobs sched rj' rs' [] pl ps [] [] acc)
                      K.ps []) .normOut (normalizeNat ps) =
                      st raw jobs sched rj' rs' [] pl [] (normalizeNat ps) [] acc := by
                    funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
                  simp only [normIn, normNext, st] at h₆
                  rw [e₆] at h₆
                  obtain ⟨v₇, h₇⟩ := emit_delimit_run wantTwo (eL := .emitPS) (mL := .movePS)
                    (nextL := .norm .pl (.read none)) rfl rfl
                    raw jobs sched rj' rs' [] pl [] (normalizeNat ps) acc v₆
                  obtain ⟨v₈, h₈⟩ := norm_run wantTwo .pl
                    (st raw jobs sched rj' rs' [] pl [] [] [] (delimit (normalizeNat ps) ++ acc))
                    v₇ rfl rfl
                  have e₈ : update (update (st raw jobs sched rj' rs' [] pl [] [] []
                      (delimit (normalizeNat ps) ++ acc)) K.pl []) .normOut
                      (normalizeNat pl) =
                      st raw jobs sched rj' rs' [] [] [] (normalizeNat pl) []
                        (delimit (normalizeNat ps) ++ acc) := by
                    funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
                  simp only [normIn, normNext, st] at h₈
                  rw [e₈] at h₈
                  obtain ⟨v₉, h₉⟩ := emit_delimit_run wantTwo (eL := .emitPL) (mL := .movePL)
                    (nextL := .taskLoop) rfl rfl
                    raw jobs sched rj' rs' [] [] [] (normalizeNat pl)
                    (delimit (normalizeNat ps) ++ acc) v₈
                  rw [← List.append_assoc] at h₉
                  obtain ⟨v₁₀, S₁₀, hrec, hS₁₀⟩ := ih rj'.length (by omega) rj' rs'
                    (delimit (normalizeNat pl) ++ delimit (normalizeNat ps) ++ acc)
                    rfl (by omega) (by omega) v₉
                  refine ⟨v₁₀, S₁₀, ?_, ?_⟩
                  · rw [hcons]
                    have htot := ((((hA.trans h₆).trans (h₇.le le_rfl)).trans h₈).trans
                      (h₉.le le_rfl)).trans hrec
                    exact htot.mono (by
                      have : rj'.length + 1 ≤ m := by omega
                      nlinarith)
                  · intro acc' h'; rw [hcons] at h'; exact hS₁₀ acc' h'
                · simp only [hmatch, ↓reduceIte] at hA hcons
                  have hcl : RunLe (prog wantTwo) (N + 2)
                      ⟨some .skipClean, v₅, st raw jobs sched rj' rs' [] pl ps rem [] acc⟩
                      ⟨some .taskLoop, false, st raw jobs sched rj' rs' [] [] [] [] [] acc⟩ := by
                    have hc := clean_run (M := prog wantTwo) (ks := [.pl, .ps, .normOut])
                      (self := .skipClean) (next := .taskLoop) rfl (by decide) (N + 1) v₅
                      (st raw jobs sched rj' rs' [] pl ps rem [] acc) (by
                        intro k hk
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                        rcases hk with rfl | rfl | rfl <;> simp [st] <;> omega)
                    have he : (fun k => if k ∈ ([K.pl, K.ps, K.normOut] : List K) then [] else
                        st raw jobs sched rj' rs' [] pl ps rem [] acc k) =
                        st raw jobs sched rj' rs' [] [] [] [] [] acc := by
                      funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
                    simpa only [he, Flag.tag, id_eq] using hc
                  obtain ⟨v₆, S₆, hrec, hS₆⟩ := ih rj'.length (by omega) rj' rs' acc
                    rfl (by omega) (by omega) false
                  refine ⟨v₆, S₆, ?_, ?_⟩
                  · rw [hcons]
                    exact ((hA.trans hcl).trans hrec).mono (by
                      have : rj'.length + 1 ≤ m := by omega
                      nlinarith)
                  · intro acc' h'; rw [hcons] at h'; exact hS₆ acc' h'

private theorem job_loop (wantTwo : Bool) (N : ℕ) (raw : List Bool) :
    ∀ (m : ℕ) (J S acc : List Bool), J.length = m → J.length ≤ N → S.length ≤ N →
      ∀ v : Bool, ∃ v' S',
        RunLe (prog wantTwo) ((25 * N + 50) * (N + 2) * (m + 1))
          ⟨some .jobLoop, v, st raw J S [] [] [] [] [] [] [] acc⟩
          ⟨some (if (extractJobs wantTwo J S acc).isSome then .pw .outer else .no), v', S'⟩ ∧
        ∀ tasks, extractJobs wantTwo J S acc = some tasks →
          S' = st raw [] [] [] [] [] [] [] [] [] tasks := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro J S acc hm hJN hSN v
    have hbase : (25 * N + 50) * (N + 2) ≤ (25 * N + 50) * (N + 2) * (m + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    by_cases hboth : J = [] ∧ S = []
    · obtain ⟨rfl, rfl⟩ := hboth
      have hj := extractJobs_nil wantTwo acc
      refine ⟨true, st raw [] [] [] [] [] [] [] [] [] acc, (Run.single ?_).le (by nlinarith),
        fun tasks h => by rw [hj] at h; obtain rfl := Option.some.inj h; rfl⟩
      simp [prog, TM2.stepAux, st, hj]
    · by_cases hJ0 : J = []
      · subst hJ0
        have hSne : S ≠ [] := fun h => hboth ⟨rfl, h⟩
        have hj := extractJobs_none₁ (wantTwo := wantTwo) (acc := acc) hboth rfl
        refine ⟨false, st raw [] S [] [] [] [] [] [] [] acc, (Run.single ?_).le (by nlinarith),
          fun tasks h => by rw [hj] at h; cases h⟩
        cases S with
        | nil => exact absurd rfl hSne
        | cons _ _ => simp [prog, TM2.stepAux, st, hj]
      · by_cases hS0 : S = []
        · subst hS0
          cases h₁ : undelimit J with
          | none =>
            have hj := extractJobs_none₁ (wantTwo := wantTwo) (acc := acc) hboth h₁
            refine ⟨true, st raw J [] [] [] [] [] [] [] [] acc, (Run.single ?_).le (by nlinarith),
              fun tasks h => by rw [hj] at h; cases h⟩
            cases J with
            | nil => exact absurd rfl hJ0
            | cons _ _ => simp [prog, TM2.stepAux, st, hj]
          | some pr =>
            obtain ⟨rj, J'⟩ := pr
            have hj := extractJobs_none₂ (wantTwo := wantTwo) (acc := acc) hboth rfl
            refine ⟨true, st raw J [] [] [] [] [] [] [] [] acc, (Run.single ?_).le (by nlinarith),
              fun tasks h => by rw [hj] at h; cases h⟩
            cases J with
            | nil => exact absurd rfl hJ0
            | cons _ _ => simp [prog, TM2.stepAux, st, hj]
        · have hpeek : Run (prog wantTwo) 1
              ⟨some .jobLoop, v, st raw J S [] [] [] [] [] [] [] acc⟩
              ⟨some (.split .rowJ .read), false, st raw J S [] [] [] [] [] [] [] acc⟩ := by
            apply Run.single
            cases J with
            | nil => exact absurd rfl hJ0
            | cons _ _ =>
              cases S with
              | nil => exact absurd rfl hS0
              | cons _ _ => simp [prog, TM2.stepAux, st]
          obtain ⟨v₁, S₁, h₁, hS₁⟩ := split_run wantTwo .rowJ
            (st raw J S [] [] [] [] [] [] [] acc) false rfl rfl
          cases hu₁ : undelimit J with
          | none =>
            have hj := extractJobs_none₁ (wantTwo := wantTwo) (acc := acc) hboth hu₁
            refine ⟨v₁, S₁, ?_, fun tasks h => by rw [hj] at h; cases h⟩
            simp only [splitIn, st, hu₁, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₁
            simpa [hj] using ((hpeek.le le_rfl).trans h₁).mono (by nlinarith)
          | some pr₁ =>
            obtain ⟨rj, J'⟩ := pr₁
            have hb₁ := block_length hu₁
            have e₁ : S₁ = st raw J' S rj [] [] [] [] [] [] acc := by
              rw [hS₁ rj J' hu₁]; funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
            subst e₁
            simp only [splitIn, st, hu₁, Option.isSome_some, ↓reduceIte, splitNext] at h₁
            obtain ⟨v₂, S₂, h₂, hS₂⟩ := split_run wantTwo .rowS
              (st raw J' S rj [] [] [] [] [] [] acc) v₁ rfl rfl
            cases hu₂ : undelimit S with
            | none =>
              have hj := extractJobs_none₂ (wantTwo := wantTwo) (acc := acc) hboth hu₂
              refine ⟨v₂, S₂, ?_, fun tasks h => by rw [hj] at h; cases h⟩
              simp only [splitIn, st, hu₂, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₂
              simpa [hj] using (((hpeek.le le_rfl).trans h₁).trans h₂).mono (by nlinarith)
            | some pr₂ =>
              obtain ⟨rs, S'⟩ := pr₂
              have hb₂ := block_length hu₂
              have e₂ : S₂ = st raw J' S' rj rs [] [] [] [] [] acc := by
                rw [hS₂ rs S' hu₂]; funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
              subst e₂
              simp only [splitIn, st, hu₂, Option.isSome_some, ↓reduceIte, splitNext] at h₂
              obtain ⟨v₃, S₃, hrow, hS₃⟩ := row_loop wantTwo N raw J' S' rj.length rj rs acc
                rfl (by omega) (by omega) v₂
              have hA := (((hpeek.le le_rfl).trans h₁).trans h₂).trans hrow
              have hcons := extractJobs_cons (wantTwo := wantTwo) (acc := acc) hboth hu₁ hu₂
              have hrowB : (20 * N + 40) * (rj.length + 1) ≤ (20 * N + 40) * (N + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              cases hr : extractRow wantTwo rj rs acc with
              | none =>
                rw [hr] at hcons hA
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hA
                refine ⟨v₃, S₃, ?_, fun tasks h => by rw [hcons] at h; cases h⟩
                rw [hcons]
                exact hA.mono (by nlinarith)
              | some acc' =>
                rw [hr] at hcons hA
                simp only [Option.isSome_some, ↓reduceIte] at hA
                have e₃ : S₃ = st raw J' S' [] [] [] [] [] [] [] acc' := hS₃ acc' hr
                subst e₃
                obtain ⟨v₄, S₄, hrec, hS₄⟩ := ih J'.length (by omega) J' S' acc'
                  rfl (by omega) (by omega) v₃
                refine ⟨v₄, S₄, ?_, ?_⟩
                · rw [hcons]
                  refine (hA.trans hrec).mono ?_
                  have hJ'm : (25 * N + 50) * (N + 2) * (J'.length + 1) +
                      (25 * N + 50) * (N + 2) ≤ (25 * N + 50) * (N + 2) * (m + 1) := by
                    have : (25 * N + 50) * (N + 2) * (J'.length + 1 + 1) ≤
                        (25 * N + 50) * (N + 2) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
                    linarith
                  nlinarith
                · intro tasks h'; rw [hcons] at h'; exact hS₄ tasks h'

private theorem run (wantTwo : Bool) (x w : List Bool) :
    ∃ v S', RunLe (prog wantTwo) (300 * (x.length + w.length + 2) ^ 3)
      ⟨some (.split .topM .read), false, st x [] w [] [] [] [] [] [] [] []⟩
      ⟨some (if procCheck wantTwo x w then .yes else .no), v, S'⟩ := by
  set N := x.length + w.length with hN
  have hN1 : N + 2 ≤ (N + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hN2 : (N + 2) ^ 2 ≤ (N + 2) ^ 3 := by
    have : (N + 2) ^ 2 * 1 ≤ (N + 2) ^ 2 * (N + 2) := Nat.mul_le_mul_left _ (by omega)
    simp [pow_succ]
  obtain ⟨v₁, S₁, h₁, hS₁⟩ := split_run wantTwo .topM
    (st x [] w [] [] [] [] [] [] [] []) false rfl rfl
  cases hu₁ : undelimit x with
  | none =>
    have hp : procCheck wantTwo x w = false := by unfold procCheck; rw [hu₁]
    refine ⟨v₁, S₁, ?_⟩
    simp only [splitIn, st, hu₁, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₁
    simpa [hp] using h₁.mono (by nlinarith)
  | some pr₁ =>
    obtain ⟨M, R⟩ := pr₁
    have hb₁ := block_length hu₁
    have e₁ : S₁ = st R [] w [] [] [] M [] [] [] [] := by
      rw [hS₁ M R hu₁]; funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
    subst e₁
    simp only [splitIn, st, hu₁, Option.isSome_some, ↓reduceIte, splitNext] at h₁
    have hclM : RunLe (prog wantTwo) (N + 1)
        ⟨some .cleanM, v₁, st R [] w [] [] [] M [] [] [] []⟩
        ⟨some (.split .topJ .read), false, st R [] w [] [] [] [] [] [] [] []⟩ := by
      have hc := clean_run (M := prog wantTwo) (ks := [.pl]) (self := .cleanM)
        (next := .split .topJ .read) rfl (by decide) N v₁
        (st R [] w [] [] [] M [] [] [] []) (by
          intro k hk
          simp only [List.mem_singleton] at hk
          subst hk; simp only [st]; omega)
      have he : (fun k => if k ∈ ([K.pl] : List K) then [] else
          st R [] w [] [] [] M [] [] [] [] k) = st R [] w [] [] [] [] [] [] [] [] := by
        funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
      simpa only [he, Flag.tag, id_eq] using hc
    obtain ⟨v₂, S₂, h₂, hS₂⟩ := split_run wantTwo .topJ
      (st R [] w [] [] [] [] [] [] [] []) false rfl rfl
    cases hu₂ : undelimit R with
    | none =>
      have hp : procCheck wantTwo x w = false := by unfold procCheck; rw [hu₁]; dsimp only; rw [hu₂]
      refine ⟨v₂, S₂, ?_⟩
      simp only [splitIn, st, hu₂, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₂
      simpa [hp] using ((h₁.trans hclM).trans h₂).mono (by nlinarith)
    | some pr₂ =>
      obtain ⟨Jp, E⟩ := pr₂
      have hb₂ := block_length hu₂
      have e₂ : S₂ = st E Jp w [] [] [] [] [] [] [] [] := by
        rw [hS₂ Jp E hu₂]; funext k; cases k with | pw j => cases j <;> rfl | _ => rfl
      subst e₂
      simp only [splitIn, st, hu₂, Option.isSome_some, ↓reduceIte, splitNext] at h₂
      obtain ⟨v₃, S₃, hjl, hS₃⟩ := job_loop wantTwo N E Jp.length Jp w []
        rfl (by omega) (by omega) v₂
      have hA := ((h₁.trans hclM).trans h₂).trans hjl
      have hjlB : (25 * N + 50) * (N + 2) * (Jp.length + 1) ≤ 25 * (N + 2) ^ 3 := by
        have h1' : 25 * N + 50 = 25 * (N + 2) := by ring
        have h2' : Jp.length + 1 ≤ N + 2 := by omega
        calc (25 * N + 50) * (N + 2) * (Jp.length + 1)
            = 25 * (N + 2) * (N + 2) * (Jp.length + 1) := by rw [h1']
          _ ≤ 25 * (N + 2) * (N + 2) * (N + 2) := Nat.mul_le_mul_left _ h2'
          _ = 25 * (N + 2) ^ 3 := by ring
      cases he : extractJobs wantTwo Jp w [] with
      | none =>
        have hp : procCheck wantTwo x w = false := by
          unfold procCheck; rw [hu₁]; dsimp only; rw [hu₂]; dsimp only; rw [he]
        rw [he] at hA
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hA
        refine ⟨v₃, S₃, ?_⟩
        rw [hp]
        exact hA.mono (by nlinarith)
      | some tasks =>
        have hp : procCheck wantTwo x w = Pairwise.outerPairs tasks := by
          unfold procCheck; rw [hu₁]; dsimp only; rw [hu₂]; dsimp only; rw [he]
        rw [he] at hA
        simp only [Option.isSome_some, ↓reduceIte] at hA
        have e₃ : S₃ = st E [] [] [] [] [] [] [] [] [] tasks := hS₃ tasks he
        subst e₃
        have hlen := extractJobs_len wantTwo Jp.length Jp w [] tasks rfl he
        simp only [List.length_nil, Nat.zero_add] at hlen
        have hag : Agree pwEmb (Pairwise.st tasks [] [] [] [] [])
            (st E [] [] [] [] [] [] [] [] [] tasks) := by
          intro k; cases k <;> simp [pwEmb, st, Pairwise.st]
        obtain ⟨v₄, T₄, hpw⟩ := Pairwise.run tasks v₃
        obtain ⟨S₄, hpw', -, -⟩ := runLe_embed pwLabel (pw_embeds wantTwo) hpw hag
        have hlbl : pwLabel (if Pairwise.outerPairs tasks then .yes else .no) =
            if Pairwise.outerPairs tasks then .yes else .no := by
          cases Pairwise.outerPairs tasks <;> rfl
        rw [hlbl] at hpw'
        have hpwB : 25 * (tasks.length + 2) ^ 3 ≤ 200 * (N + 2) ^ 3 := by
          have ht : tasks.length + 2 ≤ 2 * (N + 2) := by omega
          calc 25 * (tasks.length + 2) ^ 3
              ≤ 25 * (2 * (N + 2)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 3)
            _ = 200 * (N + 2) ^ 3 := by ring
        refine ⟨v₄, S₄, ?_⟩
        rw [hp]
        exact (hA.trans hpw').mono (by nlinarith)

private abbrev comp (wantTwo : Bool) : Cslib.Complexity.Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog wantTwo
  ks := keys
  ks_nodup := by decide
  mem_ks := mem_keys

private theorem isPolyTime_procCheck (wantTwo : Bool) :
    ComplexityTheory.IsPolyTime (fun q : List Bool × List Bool => procCheck wantTwo q.1 q.2) :=
  Cslib.Complexity.Host.isPolyTime_verifier
    (c := comp wantTwo) (cX := .raw) (cW := .sched) (gX := id) (gW := id)
    (start := .split .topM .read) (yes := .yes) (no := .no) (procCheck wantTwo)
    (Polynomial.C 300 * (Polynomial.X + Polynomial.C 2) ^ 3)
    (fun h => by cases h) (fun h => by cases h) rfl rfl
    fun x w => by
      obtain ⟨v, T, h⟩ := run wantTwo x w
      have hS : update (update (fun _ => ([] : List Bool)) K.raw (x.map id)) K.sched
          (w.map id) = st x [] w [] [] [] [] [] [] [] [] := by
        funext k; cases k with | pw j => cases j <;> rfl | _ => simp [st]
      refine ⟨v, T, ?_⟩
      rw [hS]
      simpa using h

end ProcCheck

/-! ### Local well-formedness, precedence, and deadline verification -/

namespace LocalCheck

open Turing Function TM2Program TM2Embedding TM2Recursive
open Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding

private def localRowRaw (D : ℕ) (cnt : Fin 4) (prevP : Fin 3) (prevS prevL : ℕ)
    (rj rs : List Bool) : Bool :=
  if rj = [] ∧ rs = [] then decide (cnt.val ≠ 0 ∧ prevS + prevL ≤ D) else
  if hcnt : cnt.val = 3 then false else
  match _h₁ : undelimit rj, _h₂ : undelimit rs with
  | some (t, rj'), some (ps, rs') =>
    match undelimit t with
    | none => false
    | some (pl, pp) =>
      let p := decodeNat pp
      let l := decodeNat pl
      let s := decodeNat ps
      if (p = 1 ∨ p = 2) ∧ p ≠ prevP.val ∧ prevS + prevL ≤ s then
        localRowRaw D ⟨cnt.val + 1, by omega⟩ (if p = 1 then 1 else 2) s l rj' rs'
      else false
  | _, _ => false
termination_by rj.length
decreasing_by exact undelimit_lt _h₁

private def localJobsRaw (D : ℕ) (J S : List Bool) : Bool :=
  if J = [] ∧ S = [] then true else
  match _h₁ : undelimit J, _h₂ : undelimit S with
  | some (rj, J'), some (rs, S') =>
    localRowRaw D 0 0 0 0 rj rs && localJobsRaw D J' S'
  | _, _ => false
termination_by J.length
decreasing_by exact undelimit_lt _h₁

private def localCheck (x w : List Bool) : Bool :=
  match undelimit x with
  | none => false
  | some (M, R) =>
    match undelimit R with
    | none => false
    | some (Jp, E) =>
      decide (decodeNat M = 2) && decide (0 < decodeNat E) && localJobsRaw (decodeNat E) Jp w

private theorem localRowRaw_nil (D : ℕ) (cnt : Fin 4) (prevP : Fin 3) (prevS prevL : ℕ) :
    localRowRaw D cnt prevP prevS prevL [] [] = decide (cnt.val ≠ 0 ∧ prevS + prevL ≤ D) := by
  rw [localRowRaw]; simp

private theorem localRowRaw_three {D : ℕ} {cnt : Fin 4} {prevP : Fin 3} {prevS prevL : ℕ}
    {rj rs : List Bool} (hne : ¬(rj = [] ∧ rs = [])) (hc : cnt.val = 3) :
    localRowRaw D cnt prevP prevS prevL rj rs = false := by
  rw [localRowRaw]
  simp only [hne, ↓reduceIte, hc, dite_true]

private theorem localRowRaw_none₁ {D : ℕ} {cnt : Fin 4} {prevP : Fin 3} {prevS prevL : ℕ}
    {rj rs : List Bool} (hne : ¬(rj = [] ∧ rs = [])) (hc : cnt.val ≠ 3)
    (h₁ : undelimit rj = none) : localRowRaw D cnt prevP prevS prevL rj rs = false := by
  rw [localRowRaw]
  simp only [hne, ↓reduceIte, hc, dite_false]
  split
  · rename_i _ _ _ _ he₁ _; rw [h₁] at he₁; cases he₁
  · rfl

private theorem localRowRaw_none₂ {D : ℕ} {cnt : Fin 4} {prevP : Fin 3} {prevS prevL : ℕ}
    {rj rs : List Bool} (hne : ¬(rj = [] ∧ rs = [])) (hc : cnt.val ≠ 3)
    (h₂ : undelimit rs = none) : localRowRaw D cnt prevP prevS prevL rj rs = false := by
  rw [localRowRaw]
  simp only [hne, ↓reduceIte, hc, dite_false]
  split
  · rename_i _ _ _ _ _ he₂; rw [h₂] at he₂; cases he₂
  · rfl

private theorem localRowRaw_none₃ {D : ℕ} {cnt : Fin 4} {prevP : Fin 3} {prevS prevL : ℕ}
    {rj rs t rj' ps rs' : List Bool} (hne : ¬(rj = [] ∧ rs = [])) (hc : cnt.val ≠ 3)
    (h₁ : undelimit rj = some (t, rj')) (h₂ : undelimit rs = some (ps, rs'))
    (h₃ : undelimit t = none) : localRowRaw D cnt prevP prevS prevL rj rs = false := by
  rw [localRowRaw]
  simp only [hne, ↓reduceIte, hc, dite_false]
  split
  · rename_i _ _ _ _ he₁ he₂
    rw [h₁] at he₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₁)
    rw [h₂] at he₂; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₂)
    rw [h₃]
  · rename_i h; exfalso; exact h _ _ _ _ h₁ h₂

private theorem localRowRaw_cons {D : ℕ} {cnt : Fin 4} {prevP : Fin 3} {prevS prevL : ℕ}
    {rj rs t rj' ps rs' pl pp : List Bool} (hne : ¬(rj = [] ∧ rs = [])) (hc : cnt.val ≠ 3)
    (h₁ : undelimit rj = some (t, rj')) (h₂ : undelimit rs = some (ps, rs'))
    (h₃ : undelimit t = some (pl, pp)) :
    localRowRaw D cnt prevP prevS prevL rj rs =
      if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val ∧
          prevS + prevL ≤ decodeNat ps then
        localRowRaw D ⟨cnt.val + 1, by omega⟩ (if decodeNat pp = 1 then 1 else 2)
          (decodeNat ps) (decodeNat pl) rj' rs'
      else false := by
  rw [localRowRaw]
  simp only [hne, ↓reduceIte, hc, dite_false]
  split
  · rename_i _ _ _ _ he₁ he₂
    rw [h₁] at he₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₁)
    rw [h₂] at he₂; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₂)
    rw [h₃]
  · rename_i h; exfalso; exact h _ _ _ _ h₁ h₂

private theorem localJobsRaw_nil (D : ℕ) : localJobsRaw D [] [] = true := by
  rw [localJobsRaw]; simp

private theorem localJobsRaw_none₁ {D : ℕ} {J S : List Bool} (hne : ¬(J = [] ∧ S = []))
    (h₁ : undelimit J = none) : localJobsRaw D J S = false := by
  rw [localJobsRaw]
  simp only [hne, ↓reduceIte]
  split
  · rename_i _ _ _ _ he₁ _; rw [h₁] at he₁; cases he₁
  · rfl

private theorem localJobsRaw_none₂ {D : ℕ} {J S : List Bool} (hne : ¬(J = [] ∧ S = []))
    (h₂ : undelimit S = none) : localJobsRaw D J S = false := by
  rw [localJobsRaw]
  simp only [hne, ↓reduceIte]
  split
  · rename_i _ _ _ _ _ he₂; rw [h₂] at he₂; cases he₂
  · rfl

private theorem localJobsRaw_cons {D : ℕ} {J S rj J' rs S' : List Bool}
    (hne : ¬(J = [] ∧ S = [])) (h₁ : undelimit J = some (rj, J'))
    (h₂ : undelimit S = some (rs, S')) :
    localJobsRaw D J S = (localRowRaw D 0 0 0 0 rj rs && localJobsRaw D J' S') := by
  rw [localJobsRaw]
  simp only [hne, ↓reduceIte]
  split
  · rename_i _ _ _ _ he₁ he₂
    rw [h₁] at he₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₁)
    rw [h₂] at he₂; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he₂)
    rfl
  · rename_i h; exfalso; exact h _ _ _ _ h₁ h₂

private inductive K
  | raw | jobs | sched | dd | rj | rs | task | pl | ps | prevL | prevS | curL | curS
  | normOut | splitT | normT | moveT | cmpA | cmpB | cmpC
  deriving DecidableEq

private def keys : List K :=
  [.raw, .jobs, .sched, .dd, .rj, .rs, .task, .pl, .ps, .prevL, .prevS, .curL, .curS,
    .normOut, .splitT, .normT, .moveT, .cmpA, .cmpB, .cmpC]

private theorem mem_keys (k : K) : k ∈ keys := by cases k <;> decide

private instance instFintypeK : Fintype K := Fintype.ofList keys mem_keys

private inductive SplitSite
  | topM | topJ | rowJ | rowS
  | taskT (c : Fin 3) (p : Fin 3)
  | taskS (c : Fin 3) (p : Fin 3)
  | taskLP (c : Fin 3) (p : Fin 3)
  deriving DecidableEq, Fintype

private inductive NormSite
  | m | d
  | pp (c : Fin 3) (p : Fin 3)
  | pl (c : Fin 3) (curP : Bool)
  | ps (c : Fin 3) (curP : Bool)
  deriving DecidableEq, Fintype

private inductive CmpSite
  | step (c : Fin 3) (curP : Bool)
  | jobEnd
  deriving DecidableEq, Fintype

private inductive Lab
  | split (s : SplitSite) (l : PairSplit.Lab)
  | norm (s : NormSite) (l : NormalizeMachine.Lab)
  | chkM | chkD
  | jobLoop
  | task (cnt : Fin 4) (prevP : Fin 3)
  | chkP (c : Fin 3) (prevP : Fin 3)
  | cmp (s : CmpSite) (l : Compare.Lab)
  | cleanPrev (c : Fin 3) (curP : Bool)
  | mvL1 (c : Fin 3) (curP : Bool) | mvL2 (c : Fin 3) (curP : Bool)
  | mvS1 (c : Fin 3) (curP : Bool) | mvS2 (c : Fin 3) (curP : Bool)
  | cleanJob
  | yes | no
  deriving DecidableEq, Fintype

private def splitIn : SplitSite → K
  | .topM | .topJ => .raw
  | .rowJ => .jobs
  | .rowS => .sched
  | .taskT _ _ => .rj
  | .taskS _ _ => .rs
  | .taskLP _ _ => .task

private def splitOut : SplitSite → K
  | .topM => .pl
  | .topJ => .jobs
  | .rowJ => .rj
  | .rowS => .rs
  | .taskT _ _ => .task
  | .taskS _ _ => .ps
  | .taskLP _ _ => .pl

private def splitNext : SplitSite → Lab
  | .topM => .norm .m (.read none)
  | .topJ => .norm .d (.read none)
  | .rowJ => .split .rowS .read
  | .rowS => .task 0 0
  | .taskT c p => .split (.taskS c p) .read
  | .taskS c p => .split (.taskLP c p) .read
  | .taskLP c p => .norm (.pp c p) (.read none)

private def splitEmb (s : SplitSite) :
    SEmb (fun _ : PairSplit.K => Bool) (fun _ : K => Bool) where
  e
    | .input => splitIn s
    | .left => splitOut s
    | .scratch => .splitT
  inj := by cases s <;> intro k₁ k₂ h <;> cases k₁ <;> cases k₂ <;> first | rfl | cases h
  ι _ := Equiv.refl Bool

private def splitLabel (s : SplitSite) : PairSplit.Lab → Lab
  | .good => splitNext s
  | .bad => .no
  | l => .split s l

private def normIn : NormSite → K
  | .m => .pl
  | .d => .raw
  | .pp _ _ => .task
  | .pl _ _ => .pl
  | .ps _ _ => .ps

private def normOut : NormSite → K
  | .m | .pp _ _ => .normOut
  | .d => .dd
  | .pl _ _ => .curL
  | .ps _ _ => .curS

private def normNext : NormSite → Lab
  | .m => .chkM
  | .d => .chkD
  | .pp c p => .chkP c p
  | .pl c curP => .norm (.ps c curP) (.read none)
  | .ps c curP => .cmp (.step c curP) (.compare 0)

private def normEmb (s : NormSite) :
    SEmb (fun _ : NormalizeMachine.K => Bool) (fun _ : K => Bool) where
  e
    | .input => normIn s
    | .buffer => .normT
    | .output => normOut s
  inj := by cases s <;> intro k₁ k₂ h <;> cases k₁ <;> cases k₂ <;> first | rfl | cases h
  ι _ := Equiv.refl Bool

private def normLabel (s : NormSite) : NormalizeMachine.Lab → Lab
  | .done => normNext s
  | l => .norm s l

private def cmpEmb (s : CmpSite) :
    SEmb (fun _ : Compare.K => Bool) (fun _ : K => Bool) where
  e
    | .a => .prevS
    | .b => .prevL
    | .c => match s with | .step _ _ => .curS | .jobEnd => .dd
    | .ar => .cmpA
    | .br => .cmpB
    | .cr => .cmpC
  inj := by cases s <;> intro k₁ k₂ h <;> cases k₁ <;> cases k₂ <;> first | rfl | cases h
  ι _ := Equiv.refl Bool

private def cmpLabel (s : CmpSite) : Compare.Lab → Lab
  | .done true => match s with | .step c curP => .cleanPrev c curP | .jobEnd => .cleanJob
  | .done false => .no
  | l => .cmp s l

private def chkPStmt (c : Fin 3) (prevP : Fin 3) : TM2.Stmt (fun _ : K => Bool) Lab Bool :=
  .peek .normOut (fun _ o => decide (o = some true)) <| .branch id
    (.pop .normOut (fun _ _ => false) <| .peek .normOut (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => if prevP = 1 then .no else .norm (.pl c false) (.read none))
      (.goto fun _ => .no))
    (.peek .normOut (fun _ o => decide (o = some false)) <| .branch id
      (.pop .normOut (fun _ _ => false) <|
        .peek .normOut (fun _ o => decide (o = some true)) <| .branch id
          (.pop .normOut (fun _ _ => false) <|
            .peek .normOut (fun _ o => o.isNone) <| .branch id
              (.goto fun _ => if prevP = 2 then .no else .norm (.pl c true) (.read none))
              (.goto fun _ => .no))
          (.goto fun _ => .no))
      (.goto fun _ => .no))

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .split s l => mapS (splitEmb s) (splitLabel s) (PairSplit.prog l)
  | .norm s l => mapS (normEmb s) (normLabel s) (NormalizeMachine.prog l)
  | .chkM =>
    .peek .normOut (fun _ o => decide (o = some false)) <| .branch id
      (.pop .normOut (fun _ _ => false) <|
        .peek .normOut (fun _ o => decide (o = some true)) <| .branch id
          (.pop .normOut (fun _ _ => false) <|
            .peek .normOut (fun _ o => o.isNone) <| .branch id
              (.goto fun _ => .split .topJ .read)
              (.goto fun _ => .no))
          (.goto fun _ => .no))
      (.goto fun _ => .no)
  | .chkD => .peek .dd (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .jobLoop) (.goto fun _ => .no)
  | .jobLoop =>
    .peek .jobs (fun _ o => o.isNone) <| .branch id
      (.peek .sched (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .yes) (.goto fun _ => .no))
      (.peek .sched (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .no) (.goto fun _ => .split .rowJ .read))
  | .task cnt prevP =>
    .peek .rj (fun _ o => o.isNone) <| .branch id
      (.peek .rs (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => if cnt.val = 0 then .no else .cmp .jobEnd (.compare 0))
        (.goto fun _ => .no))
      (.peek .rs (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .no)
        (.goto fun _ => if h : cnt.val = 3 then .no
          else .split (.taskT ⟨cnt.val, by omega⟩ prevP) .read))
  | .chkP c prevP => chkPStmt c prevP
  | .cmp s l => mapS (cmpEmb s) (cmpLabel s) (Compare.prog l)
  | .cleanPrev c curP => cleanS [.prevL, .prevS] (.cleanPrev c curP) (.mvL1 c curP)
  | .mvL1 c curP => moveB .curL .moveT some id (.mvL1 c curP) (.mvL2 c curP)
  | .mvL2 c curP => moveB .moveT .prevL some id (.mvL2 c curP) (.mvS1 c curP)
  | .mvS1 c curP => moveB .curS .moveT some id (.mvS1 c curP) (.mvS2 c curP)
  | .mvS2 c curP => moveB .moveT .prevS some id (.mvS2 c curP)
      (.task ⟨c.val + 1, by omega⟩ (if curP then 2 else 1))
  | .cleanJob => cleanS [.prevL, .prevS] .cleanJob .jobLoop
  | .yes | .no => .halt

private def st (raw jobs sched dd rj rs task pl ps prevL prevS curL curS normOut : List Bool) :
    K → List Bool
  | .raw => raw | .jobs => jobs | .sched => sched | .dd => dd
  | .rj => rj | .rs => rs | .task => task | .pl => pl | .ps => ps
  | .prevL => prevL | .prevS => prevS | .curL => curL | .curS => curS
  | .normOut => normOut | _ => []

private theorem split_embeds (s : SplitSite) :
    Embeds (splitEmb s) (splitLabel s) PairSplit.prog prog := by
  intro l; cases l <;> first | exact .inl rfl | exact .inr rfl

private theorem norm_embeds (s : NormSite) :
    Embeds (normEmb s) (normLabel s) NormalizeMachine.prog prog := by
  intro l; cases l <;> first | exact .inl rfl | exact .inr rfl

private theorem cmp_embeds (s : CmpSite) :
    Embeds (cmpEmb s) (cmpLabel s) Compare.prog prog := by
  intro l; cases l <;> first | exact .inl rfl | exact .inr rfl

private theorem split_run (s : SplitSite) (S : K → List Bool) (v : Bool)
    (ho : S (splitOut s) = []) (ht : S .splitT = []) :
    ∃ v' T, RunLe prog ((S (splitIn s)).length + 1)
      ⟨some (.split s .read), v, S⟩
      ⟨some (if (undelimit (S (splitIn s))).isSome then splitNext s else .no), v', T⟩ ∧
      ∀ p r, undelimit (S (splitIn s)) = some (p, r) →
        T = update (update S (splitIn s) r) (splitOut s) p := by
  have hag : Agree (splitEmb s) (PairSplit.st (S (splitIn s)) [] []) S := by
    intro k
    cases k with
    | input => simp [splitEmb, PairSplit.st]
    | left => simpa [splitEmb, PairSplit.st] using ho
    | scratch => simpa [splitEmb, PairSplit.st] using ht
  obtain ⟨v', T, hr, hfr, hgood⟩ := PairSplit.run_embedded (splitEmb s) (splitLabel s)
    (split_embeds s) (S (splitIn s)) v S hag
  have hlbl : splitLabel s (if (undelimit (S (splitIn s))).isSome then .good else .bad) =
      if (undelimit (S (splitIn s))).isSome then splitNext s else .no := by
    cases (undelimit (S (splitIn s))).isSome <;> rfl
  rw [hlbl] at hr
  refine ⟨v', T, hr, fun p r hu => ?_⟩
  have hga := hgood p r hu
  funext k
  by_cases h1 : k = splitOut s
  · subst h1; simpa [splitEmb, PairSplit.st] using hga .left
  · by_cases h2 : k = splitIn s
    · subst h2; simpa [splitEmb, PairSplit.st, h1] using hga .input
    · by_cases h3 : k = .splitT
      · subst h3
        rw [update_of_ne h1, update_of_ne h2, ht]
        simpa [splitEmb, PairSplit.st] using hga .scratch
      · rw [update_of_ne h1, update_of_ne h2]
        exact hfr k fun j => by cases j <;> simp [splitEmb, Ne.symm h1, Ne.symm h2, Ne.symm h3]

private theorem norm_run (s : NormSite) (S : K → List Bool) (v : Bool)
    (ht : S .normT = []) (ho : S (normOut s) = []) :
    ∃ v', RunLe prog (2 * (S (normIn s)).length + 3)
      ⟨some (.norm s (.read none)), v, S⟩
      ⟨some (normNext s), v', update (update S (normIn s) []) (normOut s)
        (normalizeNat (S (normIn s)))⟩ := by
  have hag : Agree (normEmb s) (NormalizeMachine.st (S (normIn s)) [] []) S := by
    intro k
    cases k with
    | input => simp [normEmb, NormalizeMachine.st]
    | buffer => simpa [normEmb, NormalizeMachine.st] using ht
    | output => simpa [normEmb, NormalizeMachine.st] using ho
  obtain ⟨v', hr⟩ := normalizeNat_run_frame (S (normIn s)) [] v
  obtain ⟨T, hr', hag', hfr⟩ := runLe_embed (normLabel s) (norm_embeds s) hr hag
  have hT : T = update (update S (normIn s) []) (normOut s) (normalizeNat (S (normIn s))) := by
    funext k
    by_cases h1 : k = normOut s
    · subst h1; simpa [normEmb, NormalizeMachine.st] using hag' .output
    · by_cases h2 : k = normIn s
      · subst h2; simpa [normEmb, NormalizeMachine.st, h1] using hag' .input
      · by_cases h3 : k = .normT
        · subst h3
          rw [update_of_ne h1, update_of_ne h2, ht]
          simpa [normEmb, NormalizeMachine.st] using hag' .buffer
        · rw [update_of_ne h1, update_of_ne h2]
          exact hfr k fun j => by cases j <;> simp [normEmb, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  exact ⟨v', hT ▸ hr'⟩

private theorem cmp_run (s : CmpSite) (S : K → List Bool) (v : Bool)
    (ha : S .cmpA = []) (hb : S .cmpB = []) (hc : S .cmpC = []) :
    let x := S ((cmpEmb s).e .a)
    let y := S ((cmpEmb s).e .b)
    let z := S ((cmpEmb s).e .c)
    ∃ v', RunLe prog (2 * (x.length + y.length + z.length) + 4)
      ⟨some (.cmp s (.compare 0)), v, S⟩
      ⟨some (cmpLabel s (.done (decide (bitsVal x + bitsVal y ≤ bitsVal z)))), v', S⟩ := by
  intro x y z
  have hag : Agree (cmpEmb s) (Compare.st x y z [] [] []) S := by
    intro k; cases k <;> simp [cmpEmb, Compare.st, x, y, z, ha, hb, hc]
  obtain ⟨v', hr⟩ := Compare.run_value 0 x y z v
  obtain ⟨T, hr', hag', hfr⟩ := runLe_embed (cmpLabel s) (cmp_embeds s) hr hag
  have hT : T = S := by
    funext k
    by_cases h : ∃ j : Compare.K, (cmpEmb s).e j = k
    · obtain ⟨j, rfl⟩ := h
      exact (hag' j).trans (hag j).symm
    · push Not at h
      exact hfr k h
  have hr'' := hT ▸ hr'
  simpa only [Fin.val_zero, Nat.add_zero] using ⟨v', hr''⟩

private theorem chkM_run (R w M : List Bool) (v : Bool) :
    ∃ v' S', Run prog 1
      ⟨some .chkM, v, st R [] w [] [] [] [] [] [] [] [] [] [] (normalizeNat M)⟩
      ⟨some (if decodeNat M = 2 then .split .topJ .read else .no), v', S'⟩ ∧
      (decodeNat M = 2 → S' = st R [] w [] [] [] [] [] [] [] [] [] [] []) := by
  have hiff := normalizeNat_eq_two_iff M
  have mkNo (xs : List Bool) (hne : decodeNat M ≠ 2)
      (hl : (TM2.stepAux (prog .chkM) v
        (st R [] w [] [] [] [] [] [] [] [] [] [] xs)).l = some .no) :
      ∃ v' S', Run prog 1
        ⟨some .chkM, v, st R [] w [] [] [] [] [] [] [] [] [] [] xs⟩
        ⟨some (if decodeNat M = 2 then .split .topJ .read else .no), v', S'⟩ ∧
        (decodeNat M = 2 → S' = st R [] w [] [] [] [] [] [] [] [] [] [] []) := by
    let cfg := TM2.stepAux (prog .chkM) v
      (st R [] w [] [] [] [] [] [] [] [] [] [] xs)
    refine ⟨cfg.var, cfg.stk, Run.single ?_, fun hc => absurd hc hne⟩
    simp only [hne, ↓reduceIte]
    change cfg = ⟨some .no, cfg.var, cfg.stk⟩
    cases hcfg : cfg with
    | mk l var stk =>
      change cfg.l = some .no at hl
      rw [hcfg] at hl
      exact congrArg (fun x => TM2.Cfg.mk x var stk) hl
  rcases h : normalizeNat M with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, cs⟩⟩⟩
  · exact mkNo _ (fun hc => by have := hiff.mpr hc; rw [h] at this; cases this)
      (by simp [prog, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by have := hiff.mpr hc; rw [h] at this; cases this)
      (by simp [prog, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by have := hiff.mpr hc; rw [h] at this; cases this)
      (by simp [prog, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by have := hiff.mpr hc; rw [h] at this; cases this)
      (by simp [prog, TM2.stepAux, st])
  · have heq : decodeNat M = 2 := hiff.mp h
    refine ⟨true, st R [] w [] [] [] [] [] [] [] [] [] [] [], Run.single ?_, fun _ => rfl⟩
    simp only [prog, heq, ↓reduceIte, TM2.stepAux, st, List.head?_cons, decide_true, id_eq,
      Bool.cond_true, List.tail_cons, update_self, update_idem, List.head?_nil,
      Option.isNone_none, TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> rfl
  · exact mkNo _ (fun hc => by have := hiff.mpr hc; rw [h] at this; cases this)
      (by simp [prog, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by have := hiff.mpr hc; rw [h] at this; cases this)
      (by simp [prog, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by have := hiff.mpr hc; rw [h] at this; cases this)
      (by simp [prog, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by have := hiff.mpr hc; rw [h] at this; cases this)
      (by simp [prog, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by have := hiff.mpr hc; rw [h] at this; cases this)
      (by simp [prog, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by have := hiff.mpr hc; rw [h] at this; cases this)
      (by simp [prog, TM2.stepAux, st])

private theorem chkP_run (c : Fin 3) (prevP : Fin 3)
    (jobs sched dd rj rs pl ps prevL prevS pp : List Bool) (v : Bool) :
    ∃ v' S', Run prog 1
      ⟨some (.chkP c prevP), v,
        st [] jobs sched dd rj rs [] pl ps prevL prevS [] [] (normalizeNat pp)⟩
      ⟨some (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val then
          .norm (.pl c (decide (decodeNat pp = 2))) (.read none) else .no), v', S'⟩ ∧
      ((decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val →
        S' = st [] jobs sched dd rj rs [] pl ps prevL prevS [] [] []) := by
  have h1 := normalizeNat_eq_one_iff pp
  have h2 := normalizeNat_eq_two_iff pp
  have mkNo (xs : List Bool)
      (hne : ¬((decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val))
      (hl : (TM2.stepAux (prog (.chkP c prevP)) v
        (st [] jobs sched dd rj rs [] pl ps prevL prevS [] [] xs)).l =
        some .no) :
      ∃ v' S', Run prog 1
        ⟨some (.chkP c prevP), v,
          st [] jobs sched dd rj rs [] pl ps prevL prevS [] [] xs⟩
        ⟨some (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val then
            .norm (.pl c (decide (decodeNat pp = 2))) (.read none) else .no), v', S'⟩ ∧
        ((decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val →
          S' = st [] jobs sched dd rj rs [] pl ps prevL prevS [] [] []) := by
    let cfg := TM2.stepAux (prog (.chkP c prevP)) v
      (st [] jobs sched dd rj rs [] pl ps prevL prevS [] [] xs)
    refine ⟨cfg.var, cfg.stk, Run.single ?_, fun hc => absurd hc hne⟩
    simp only [hne, ↓reduceIte]
    change cfg = ⟨some .no, cfg.var, cfg.stk⟩
    cases hcfg : cfg with
    | mk l var stk =>
      change cfg.l = some .no at hl
      rw [hcfg] at hl
      exact congrArg (fun x => TM2.Cfg.mk x var stk) hl
  rcases h : normalizeNat pp with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨b, bs⟩⟩⟩
  · exact mkNo _ (fun hc => by
        rcases hc.1 with h' | h'
        · have := h1.mpr h'; rw [h] at this; cases this
        · have := h2.mpr h'; rw [h] at this; cases this)
      (by simp [prog, chkPStmt, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by
        rcases hc.1 with h' | h'
        · have := h1.mpr h'; rw [h] at this; cases this
        · have := h2.mpr h'; rw [h] at this; cases this)
      (by simp [prog, chkPStmt, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by
        rcases hc.1 with h' | h'
        · have := h1.mpr h'; rw [h] at this; cases this
        · have := h2.mpr h'; rw [h] at this; cases this)
      (by simp [prog, chkPStmt, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by
        rcases hc.1 with h' | h'
        · have := h1.mpr h'; rw [h] at this; cases this
        · have := h2.mpr h'; rw [h] at this; cases this)
      (by simp [prog, chkPStmt, TM2.stepAux, st])
  · have he2 : decodeNat pp = 2 := h2.mp h
    by_cases hp2 : prevP = 2
    · exact mkNo _ (by simp [he2, hp2]) (by simp [prog, chkPStmt, TM2.stepAux, st, hp2])
    · have hne : prevP.val ≠ 2 := fun hc => hp2 (Fin.ext hc)
      have hok : (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val :=
        ⟨Or.inr he2, by omega⟩
      refine ⟨true, st [] jobs sched dd rj rs [] pl ps prevL prevS [] [] [], Run.single ?_,
        fun _ => rfl⟩
      have hif : (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val then
          Lab.norm (.pl c (decide (decodeNat pp = 2))) (.read none) else .no) =
          Lab.norm (.pl c true) (.read none) := by simp [he2, Ne.symm hne]
      rw [hif]
      simp only [prog, chkPStmt, hp2, ↓reduceIte, TM2.stepAux, st, List.head?_cons,
        Option.some.injEq, Bool.false_eq_true, decide_false, id_eq, Bool.cond_false,
        decide_true, Bool.cond_true, List.tail_cons, update_self, update_idem,
        List.head?_nil, Option.isNone_none, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
  · exact mkNo _ (fun hc => by
        rcases hc.1 with h' | h'
        · have := h1.mpr h'; rw [h] at this; cases this
        · have := h2.mpr h'; rw [h] at this; cases this)
      (by simp [prog, chkPStmt, TM2.stepAux, st])
  · have he1 : decodeNat pp = 1 := h1.mp h
    by_cases hp1 : prevP = 1
    · exact mkNo _ (by simp [he1, hp1]) (by simp [prog, chkPStmt, TM2.stepAux, st, hp1])
    · have hne : prevP.val ≠ 1 := fun hc => hp1 (Fin.ext hc)
      have hok : (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val :=
        ⟨Or.inl he1, by omega⟩
      refine ⟨true, st [] jobs sched dd rj rs [] pl ps prevL prevS [] [] [], Run.single ?_,
        fun _ => rfl⟩
      have hif : (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val then
          Lab.norm (.pl c (decide (decodeNat pp = 2))) (.read none) else .no) =
          Lab.norm (.pl c false) (.read none) := by simp [he1, Ne.symm hne]
      rw [hif]
      simp only [prog, chkPStmt, hp1, ↓reduceIte, TM2.stepAux, st, List.head?_cons,
        decide_true, id_eq, Bool.cond_true, List.tail_cons, update_self, List.head?_nil,
        Option.isNone_none, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
  · exact mkNo _ (fun hc => by
        rcases hc.1 with h' | h'
        · have := h1.mpr h'; rw [h] at this; cases this
        · have := h2.mpr h'; rw [h] at this; cases this)
      (by simp [prog, chkPStmt, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by
        rcases hc.1 with h' | h'
        · have := h1.mpr h'; rw [h] at this; cases this
        · have := h2.mpr h'; rw [h] at this; cases this)
      (by simp [prog, chkPStmt, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by
        rcases hc.1 with h' | h'
        · have := h1.mpr h'; rw [h] at this; cases this
        · have := h2.mpr h'; rw [h] at this; cases this)
      (by simp [prog, chkPStmt, TM2.stepAux, st])
  · exact mkNo _ (fun hc => by
        rcases hc.1 with h' | h'
        · have := h1.mpr h'; rw [h] at this; cases this
        · have := h2.mpr h'; rw [h] at this; cases this)
      (by simp [prog, chkPStmt, TM2.stepAux, st])

private theorem task_loop (N D : ℕ) (jobs sched dd : List Bool) (hdd : dd = encodeNat D)
    (hddN : dd.length ≤ N + 1) :
    ∀ (k : ℕ) (cnt : Fin 4) (prevP : Fin 3) (prevL prevS rj rs : List Bool),
      3 - cnt.val = k →
      prevL.length ≤ N + 1 → prevS.length ≤ N + 1 →
      rj.length ≤ N → rs.length ≤ N → ∀ v : Bool,
      ∃ v' S',
        RunLe prog ((35 * N + 60) * (k + 1))
          ⟨some (.task cnt prevP), v,
            st [] jobs sched dd rj rs [] [] [] prevL prevS [] [] []⟩
          ⟨some (if localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) rj rs
            then .jobLoop else .no), v', S'⟩ ∧
        (localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) rj rs = true →
          S' = st [] jobs sched dd [] [] [] [] [] [] [] [] [] []) := by
  intro k
  induction k with
  | zero =>
    intro cnt prevP prevL prevS rj rs hk hplN hpsN hrjN hrsN v
    have hcnt3 : cnt.val = 3 := by omega
    by_cases hboth : rj = [] ∧ rs = []
    · obtain ⟨rfl, rfl⟩ := hboth
      have hne0 : cnt.val ≠ 0 := by omega
      have hstep : Run prog 1
          ⟨some (.task cnt prevP), v, st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] []⟩
          ⟨some (.cmp .jobEnd (.compare 0)), true,
            st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] []⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, st, hne0]
      obtain ⟨v₁, hcmp⟩ := cmp_run .jobEnd
        (st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] []) true rfl rfl rfl
      simp only [cmpEmb, st] at hcmp
      have hvalD : bitsVal dd = D := by rw [hdd, bitsVal_encodeNat]
      simp only [hvalD] at hcmp
      have hrow := localRowRaw_nil D cnt prevP (bitsVal prevS) (bitsVal prevL)
      by_cases hle : bitsVal prevS + bitsVal prevL ≤ D
      · simp only [hle, decide_true, cmpLabel] at hcmp
        have hrowT : localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) [] [] = true := by
          rw [hrow]; simp [hne0, hle]
        have hcl : RunLe prog (N + 2)
            ⟨some .cleanJob, v₁, st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] []⟩
            ⟨some .jobLoop, false, st [] jobs sched dd [] [] [] [] [] [] [] [] [] []⟩ := by
          have hc := clean_run (M := prog) (ks := [.prevL, .prevS]) (self := .cleanJob)
            (next := .jobLoop) rfl (by decide) (N + 1) v₁
            (st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] []) (by
              intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> simp only [st] <;> omega)
          have he : (fun x => if x ∈ ([K.prevL, K.prevS] : List K) then [] else
              st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] [] x) =
              st [] jobs sched dd [] [] [] [] [] [] [] [] [] [] := by
            funext x; cases x <;> rfl
          simpa only [he, Flag.tag, id_eq] using hc
        refine ⟨false, st [] jobs sched dd [] [] [] [] [] [] [] [] [] [], ?_, fun _ => rfl⟩
        rw [hrowT]
        exact (((hstep.le le_rfl).trans hcmp).trans hcl).mono (by omega)
      · simp only [hle, decide_false, cmpLabel] at hcmp
        have hrowF : localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) [] [] = false := by
          rw [hrow]; simp [hne0, hle]
        refine ⟨v₁, st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] [], ?_,
          fun h => by rw [hrowF] at h; cases h⟩
        rw [hrowF]
        exact ((hstep.le le_rfl).trans hcmp).mono (by omega)
    · have hrowF : localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) rj rs = false :=
        localRowRaw_three hboth hcnt3
      cases rj with
      | nil =>
        cases rs with
        | nil => exact absurd ⟨rfl, rfl⟩ hboth
        | cons b bs =>
          refine ⟨false, st [] jobs sched dd [] (b :: bs) [] [] [] prevL prevS [] [] [],
            (Run.single ?_).le (by omega), fun h => by rw [hrowF] at h; cases h⟩
          simp [prog, TM2.stepAux, st, hrowF]
      | cons a as =>
        cases rs with
        | nil =>
          refine ⟨true, st [] jobs sched dd (a :: as) [] [] [] [] prevL prevS [] [] [],
            (Run.single ?_).le (by omega), fun h => by rw [hrowF] at h; cases h⟩
          simp [prog, TM2.stepAux, st, hrowF]
        | cons b bs =>
          refine ⟨false, st [] jobs sched dd (a :: as) (b :: bs) [] [] [] prevL prevS [] [] [],
            (Run.single ?_).le (by omega), fun h => by rw [hrowF] at h; cases h⟩
          simp [prog, TM2.stepAux, st, hrowF, hcnt3]
  | succ k ih =>
    intro cnt prevP prevL prevS rj rs hk hplN hpsN hrjN hrsN v
    have hcntNe3 : cnt.val ≠ 3 := by omega
    by_cases hboth : rj = [] ∧ rs = []
    · obtain ⟨rfl, rfl⟩ := hboth
      have hrow := localRowRaw_nil D cnt prevP (bitsVal prevS) (bitsVal prevL)
      by_cases hcnt0 : cnt.val = 0
      · have hrowF : localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) [] [] = false := by
          rw [hrow]; simp [hcnt0]
        refine ⟨true, st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] [],
          (Run.single ?_).le (by nlinarith), fun h => by rw [hrowF] at h; cases h⟩
        simp [prog, TM2.stepAux, st, hrowF, hcnt0]
      · have hstep : Run prog 1
            ⟨some (.task cnt prevP), v, st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] []⟩
            ⟨some (.cmp .jobEnd (.compare 0)), true,
              st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] []⟩ := by
          apply Run.single
          simp [prog, TM2.stepAux, st, hcnt0]
        obtain ⟨v₁, hcmp⟩ := cmp_run .jobEnd
          (st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] []) true rfl rfl rfl
        simp only [cmpEmb, st] at hcmp
        have hvalD : bitsVal dd = D := by rw [hdd, bitsVal_encodeNat]
        simp only [hvalD] at hcmp
        by_cases hle : bitsVal prevS + bitsVal prevL ≤ D
        · simp only [hle, decide_true, cmpLabel] at hcmp
          have hrowT : localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) [] [] = true := by
            rw [hrow]; simp [hcnt0, hle]
          have hcl : RunLe prog (N + 2)
              ⟨some .cleanJob, v₁, st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] []⟩
              ⟨some .jobLoop, false, st [] jobs sched dd [] [] [] [] [] [] [] [] [] []⟩ := by
            have hc := clean_run (M := prog) (ks := [.prevL, .prevS]) (self := .cleanJob)
              (next := .jobLoop) rfl (by decide) (N + 1) v₁
              (st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] []) (by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> simp only [st] <;> omega)
            have he : (fun x => if x ∈ ([K.prevL, K.prevS] : List K) then [] else
                st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] [] x) =
                st [] jobs sched dd [] [] [] [] [] [] [] [] [] [] := by
              funext x; cases x <;> rfl
            simpa only [he, Flag.tag, id_eq] using hc
          refine ⟨false, st [] jobs sched dd [] [] [] [] [] [] [] [] [] [], ?_, fun _ => rfl⟩
          rw [hrowT]
          exact (((hstep.le le_rfl).trans hcmp).trans hcl).mono (by nlinarith)
        · simp only [hle, decide_false, cmpLabel] at hcmp
          have hrowF : localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) [] [] = false := by
            rw [hrow]; simp [hcnt0, hle]
          refine ⟨v₁, st [] jobs sched dd [] [] [] [] [] prevL prevS [] [] [], ?_,
            fun h => by rw [hrowF] at h; cases h⟩
          rw [hrowF]
          exact ((hstep.le le_rfl).trans hcmp).mono (by nlinarith)
    · by_cases hrj0 : rj = []
      · subst hrj0
        have hrsne : rs ≠ [] := fun h => hboth ⟨rfl, h⟩
        have hrowF := localRowRaw_none₁ (D := D) (cnt := cnt) (prevP := prevP)
          (prevS := bitsVal prevS) (prevL := bitsVal prevL) hboth hcntNe3 rfl
        refine ⟨false, st [] jobs sched dd [] rs [] [] [] prevL prevS [] [] [],
          (Run.single ?_).le (by nlinarith), fun h => by rw [hrowF] at h; cases h⟩
        cases rs with
        | nil => exact absurd rfl hrsne
        | cons _ _ => simp [prog, TM2.stepAux, st, hrowF]
      · by_cases hrs0 : rs = []
        · subst hrs0
          have hrowF := localRowRaw_none₂ (D := D) (cnt := cnt) (prevP := prevP)
            (prevS := bitsVal prevS) (prevL := bitsVal prevL) hboth hcntNe3 rfl
          refine ⟨true, st [] jobs sched dd rj [] [] [] [] prevL prevS [] [] [],
            (Run.single ?_).le (by nlinarith), fun h => by rw [hrowF] at h; cases h⟩
          cases rj with
          | nil => exact absurd rfl hrj0
          | cons _ _ => simp [prog, TM2.stepAux, st, hrowF]
        · set c : Fin 3 := ⟨cnt.val, by omega⟩ with hcDef
          have hpeek : Run prog 1
              ⟨some (.task cnt prevP), v,
                st [] jobs sched dd rj rs [] [] [] prevL prevS [] [] []⟩
              ⟨some (.split (.taskT c prevP) .read), false,
                st [] jobs sched dd rj rs [] [] [] prevL prevS [] [] []⟩ := by
            apply Run.single
            cases rj with
            | nil => exact absurd rfl hrj0
            | cons _ _ =>
              cases rs with
              | nil => exact absurd rfl hrs0
              | cons _ _ => simp [prog, TM2.stepAux, st, hcntNe3, hcDef]
          obtain ⟨v₁, S₁, h₁, hS₁⟩ := split_run (.taskT c prevP)
            (st [] jobs sched dd rj rs [] [] [] prevL prevS [] [] []) false rfl rfl
          cases hu₁ : undelimit rj with
          | none =>
            have hrowF := localRowRaw_none₁ (D := D) (cnt := cnt) (prevP := prevP)
              (prevS := bitsVal prevS) (prevL := bitsVal prevL) hboth hcntNe3 hu₁
            refine ⟨v₁, S₁, ?_, fun h => by rw [hrowF] at h; cases h⟩
            simp only [splitIn, st, hu₁, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₁
            simpa [hrowF] using ((hpeek.le le_rfl).trans h₁).mono (by nlinarith)
          | some pr₁ =>
            obtain ⟨t, rj'⟩ := pr₁
            have hb₁ := block_length hu₁
            have e₁ : S₁ = st [] jobs sched dd rj' rs t [] [] prevL prevS [] [] [] := by
              rw [hS₁ t rj' hu₁]; funext x; cases x <;> rfl
            subst e₁
            simp only [splitIn, st, hu₁, Option.isSome_some, ↓reduceIte, splitNext] at h₁
            obtain ⟨v₂, S₂, h₂, hS₂⟩ := split_run (.taskS c prevP)
              (st [] jobs sched dd rj' rs t [] [] prevL prevS [] [] []) v₁ rfl rfl
            cases hu₂ : undelimit rs with
            | none =>
              have hrowF := localRowRaw_none₂ (D := D) (cnt := cnt) (prevP := prevP)
                (prevS := bitsVal prevS) (prevL := bitsVal prevL) hboth hcntNe3 hu₂
              refine ⟨v₂, S₂, ?_, fun h => by rw [hrowF] at h; cases h⟩
              simp only [splitIn, st, hu₂, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₂
              simpa [hrowF] using (((hpeek.le le_rfl).trans h₁).trans h₂).mono (by nlinarith)
            | some pr₂ =>
              obtain ⟨ps, rs'⟩ := pr₂
              have hb₂ := block_length hu₂
              have e₂ : S₂ = st [] jobs sched dd rj' rs' t [] ps prevL prevS [] [] [] := by
                rw [hS₂ ps rs' hu₂]; funext x; cases x <;> rfl
              subst e₂
              simp only [splitIn, st, hu₂, Option.isSome_some, ↓reduceIte, splitNext] at h₂
              obtain ⟨v₃, S₃, h₃, hS₃⟩ := split_run (.taskLP c prevP)
                (st [] jobs sched dd rj' rs' t [] ps prevL prevS [] [] []) v₂ rfl rfl
              cases hu₃ : undelimit t with
              | none =>
                have hrowF := localRowRaw_none₃ (D := D) (cnt := cnt) (prevP := prevP)
                  (prevS := bitsVal prevS) (prevL := bitsVal prevL) hboth hcntNe3 hu₁ hu₂ hu₃
                refine ⟨v₃, S₃, ?_, fun h => by rw [hrowF] at h; cases h⟩
                simp only [splitIn, st, hu₃, Option.isSome_none, Bool.false_eq_true,
                  ↓reduceIte] at h₃
                simpa [hrowF] using ((((hpeek.le le_rfl).trans h₁).trans h₂).trans h₃).mono
                  (by nlinarith)
              | some pr₃ =>
                obtain ⟨pl, pp⟩ := pr₃
                have hb₃ := block_length hu₃
                have e₃ : S₃ = st [] jobs sched dd rj' rs' pp pl ps prevL prevS [] [] [] := by
                  rw [hS₃ pl pp hu₃]; funext x; cases x <;> rfl
                subst e₃
                simp only [splitIn, st, hu₃, Option.isSome_some, ↓reduceIte, splitNext] at h₃
                obtain ⟨v₄, h₄⟩ := norm_run (.pp c prevP)
                  (st [] jobs sched dd rj' rs' pp pl ps prevL prevS [] [] []) v₃ rfl rfl
                have e₄ : update (update
                    (st [] jobs sched dd rj' rs' pp pl ps prevL prevS [] [] []) K.task [])
                    K.normOut (normalizeNat pp) =
                    st [] jobs sched dd rj' rs' [] pl ps prevL prevS [] [] (normalizeNat pp) := by
                  funext x; cases x <;> rfl
                simp only [normIn, normOut, normNext, st] at h₄
                rw [e₄] at h₄
                obtain ⟨v₅, S₅, h₅, hS₅⟩ := chkP_run c prevP jobs sched dd rj' rs' pl ps
                  prevL prevS pp v₄
                have hA := (((((hpeek.le le_rfl).trans h₁).trans h₂).trans h₃).trans h₄).trans
                  (h₅.le le_rfl)
                have hcons := localRowRaw_cons (D := D) (cnt := cnt) (prevP := prevP)
                  (prevS := bitsVal prevS) (prevL := bitsVal prevL) hboth hcntNe3 hu₁ hu₂ hu₃
                by_cases hpOk : (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val
                · have hifA : (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val
                      then Lab.norm (.pl c (decide (decodeNat pp = 2))) (.read none) else .no) =
                      Lab.norm (.pl c (decide (decodeNat pp = 2))) (.read none) := by simp [hpOk]
                  rw [hifA] at hA
                  have e₅ := hS₅ hpOk
                  subst e₅
                  set curP : Bool := decide (decodeNat pp = 2) with hcurP
                  obtain ⟨v₆, h₆⟩ := norm_run (.pl c curP)
                    (st [] jobs sched dd rj' rs' [] pl ps prevL prevS [] [] []) v₅ rfl rfl
                  have e₆ : update (update
                      (st [] jobs sched dd rj' rs' [] pl ps prevL prevS [] [] []) K.pl [])
                      K.curL (normalizeNat pl) =
                      st [] jobs sched dd rj' rs' [] [] ps prevL prevS (normalizeNat pl) [] [] := by
                    funext x; cases x <;> rfl
                  simp only [normIn, normOut, normNext, st] at h₆
                  rw [e₆] at h₆
                  obtain ⟨v₇, h₇⟩ := norm_run (.ps c curP)
                    (st [] jobs sched dd rj' rs' [] [] ps prevL prevS (normalizeNat pl) [] [])
                    v₆ rfl rfl
                  have e₇ : update (update
                      (st [] jobs sched dd rj' rs' [] [] ps prevL prevS (normalizeNat pl) [] [])
                      K.ps []) K.curS (normalizeNat ps) =
                      st [] jobs sched dd rj' rs' [] [] [] prevL prevS
                        (normalizeNat pl) (normalizeNat ps) [] := by
                    funext x; cases x <;> rfl
                  simp only [normIn, normOut, normNext, st] at h₇
                  rw [e₇] at h₇
                  obtain ⟨v₈, h₈⟩ := cmp_run (.step c curP)
                    (st [] jobs sched dd rj' rs' [] [] [] prevL prevS
                      (normalizeNat pl) (normalizeNat ps) []) v₇ rfl rfl rfl
                  simp only [cmpEmb, st] at h₈
                  have hvalS : bitsVal (normalizeNat ps) = decodeNat ps := by
                    rw [normalizeNat_eq_encode_decode, bitsVal_encodeNat]
                  have hvalL : bitsVal (normalizeNat pl) = decodeNat pl := by
                    rw [normalizeNat_eq_encode_decode, bitsVal_encodeNat]
                  simp only [hvalS] at h₈
                  have hB := ((hA.trans h₆).trans h₇).trans h₈
                  have hlenPL := length_normalizeNat_le pl
                  have hlenPS := length_normalizeNat_le ps
                  by_cases hle : bitsVal prevS + bitsVal prevL ≤ decodeNat ps
                  · simp only [hle, decide_true, cmpLabel] at hB
                    have hcl : RunLe prog (N + 2)
                        ⟨some (.cleanPrev c curP), v₈,
                          st [] jobs sched dd rj' rs' [] [] [] prevL prevS
                            (normalizeNat pl) (normalizeNat ps) []⟩
                        ⟨some (.mvL1 c curP), false,
                          st [] jobs sched dd rj' rs' [] [] [] [] []
                            (normalizeNat pl) (normalizeNat ps) []⟩ := by
                      have hc := clean_run (M := prog) (ks := [.prevL, .prevS])
                        (self := .cleanPrev c curP) (next := .mvL1 c curP) rfl (by decide)
                        (N + 1) v₈ (st [] jobs sched dd rj' rs' [] [] [] prevL prevS
                          (normalizeNat pl) (normalizeNat ps) []) (by
                            intro x hx
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl <;> simp only [st] <;> omega)
                      have he : (fun x => if x ∈ ([K.prevL, K.prevS] : List K) then [] else
                          st [] jobs sched dd rj' rs' [] [] [] prevL prevS
                            (normalizeNat pl) (normalizeNat ps) [] x) =
                          st [] jobs sched dd rj' rs' [] [] [] [] []
                            (normalizeNat pl) (normalizeNat ps) [] := by
                        funext x; cases x <;> rfl
                      simpa only [he, Flag.tag, id_eq] using hc
                    obtain ⟨v₉, S₉, hmvL, h9a, h9t, h9b, h9k⟩ := Cslib.Complexity.Host.move2_run
                      (M := prog) (a := K.curL) (t := .moveT) (b := .prevL) (d := some)
                      (gt := id) (dt := some) (g := id)
                      (l₁ := .mvL1 c curP) (l₂ := .mvL2 c curP) (l₃ := .mvS1 c curP)
                      rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl)
                      (normalizeNat pl) (normalizeNat pl) [] false
                      (st [] jobs sched dd rj' rs' [] [] [] [] []
                        (normalizeNat pl) (normalizeNat ps) [])
                      (by simp [st]) rfl rfl rfl
                    have e₉ : S₉ = st [] jobs sched dd rj' rs' [] [] [] (normalizeNat pl) []
                        [] (normalizeNat ps) [] := by
                      funext x
                      cases x
                      case curL => exact h9a
                      case moveT => exact h9t
                      case prevL => simpa [st] using h9b
                      all_goals exact h9k _ (by decide) (by decide) (by decide)
                    rw [e₉] at hmvL
                    obtain ⟨v₁₀, S₁₀, hmvS, h10a, h10t, h10b, h10k⟩ :=
                      Cslib.Complexity.Host.move2_run (M := prog) (a := K.curS) (t := .moveT)
                        (b := .prevS) (d := some) (gt := id) (dt := some) (g := id)
                        (l₁ := .mvS1 c curP) (l₂ := .mvS2 c curP)
                        (l₃ := .task ⟨c.val + 1, by omega⟩ (if curP then 2 else 1))
                        rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl)
                        (normalizeNat ps) (normalizeNat ps) [] v₉
                        (st [] jobs sched dd rj' rs' [] [] [] (normalizeNat pl) []
                          [] (normalizeNat ps) [])
                        (by simp [st]) rfl rfl rfl
                    have e₁₀ : S₁₀ = st [] jobs sched dd rj' rs' [] [] []
                        (normalizeNat pl) (normalizeNat ps) [] [] [] := by
                      funext x
                      cases x
                      case curS => exact h10a
                      case moveT => exact h10t
                      case prevS => simpa [st] using h10b
                      all_goals exact h10k _ (by decide) (by decide) (by decide)
                    rw [e₁₀] at hmvS
                    have hpEq : (if curP then (2 : Fin 3) else 1) =
                        (if decodeNat pp = 1 then 1 else 2) := by
                      rcases hpOk.1 with h' | h' <;> simp [hcurP, h']
                    have hcntEq : (⟨c.val + 1, by omega⟩ : Fin 4) = ⟨cnt.val + 1, by omega⟩ := by
                      ext; simp [hcDef]
                    obtain ⟨v₁₁, S₁₁, hrec, hS₁₁⟩ := ih ⟨c.val + 1, by omega⟩
                      (if curP then 2 else 1) (normalizeNat pl) (normalizeNat ps) rj' rs'
                      (by simp [hcDef]; omega) (by omega) (by omega) (by omega) (by omega) v₁₀
                    rw [hpEq, hcntEq] at hmvS
                    rw [hvalS, hvalL, hpEq, hcntEq] at hrec hS₁₁
                    have hrowEq : localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) rj rs =
                        localRowRaw D ⟨cnt.val + 1, by omega⟩ (if decodeNat pp = 1 then 1 else 2)
                          (decodeNat ps) (decodeNat pl) rj' rs' := by
                      rw [hcons]; simp [hpOk.1, hpOk.2, hle]
                    refine ⟨v₁₁, S₁₁, ?_, ?_⟩
                    · rw [hrowEq]
                      have htot := (((hB.trans hcl).trans (hmvL.le le_rfl)).trans
                        (hmvS.le le_rfl)).trans hrec
                      exact htot.mono (by nlinarith)
                    · rw [hrowEq]; exact hS₁₁
                  · simp only [hle, decide_false, cmpLabel] at hB
                    have hrowF : localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) rj rs =
                        false := by
                      rw [hcons]; simp [hle]
                    refine ⟨v₈, st [] jobs sched dd rj' rs' [] [] [] prevL prevS
                        (normalizeNat pl) (normalizeNat ps) [], ?_,
                      fun h => by rw [hrowF] at h; cases h⟩
                    rw [hrowF]
                    exact hB.mono (by nlinarith)
                · simp only [hpOk, ↓reduceIte] at hA
                  have hrowF : localRowRaw D cnt prevP (bitsVal prevS) (bitsVal prevL) rj rs =
                      false := by
                    rw [hcons]
                    have : ¬((decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val ∧
                        bitsVal prevS + bitsVal prevL ≤ decodeNat ps) := fun hc =>
                      hpOk ⟨hc.1, hc.2.1⟩
                    simp [this]
                  refine ⟨v₅, S₅, ?_, fun h => by rw [hrowF] at h; cases h⟩
                  rw [hrowF]
                  exact hA.mono (by nlinarith)

private theorem job_loop (N D : ℕ) (dd : List Bool) (hdd : dd = encodeNat D)
    (hddN : dd.length ≤ N + 1) :
    ∀ (m : ℕ) (J S : List Bool), J.length = m → J.length ≤ N → S.length ≤ N → ∀ v : Bool,
      ∃ v' S', RunLe prog ((150 * N + 260) * (m + 1))
        ⟨some .jobLoop, v, st [] J S dd [] [] [] [] [] [] [] [] [] []⟩
        ⟨some (if localJobsRaw D J S then .yes else .no), v', S'⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro J S hm hJN hSN v
    by_cases hboth : J = [] ∧ S = []
    · obtain ⟨rfl, rfl⟩ := hboth
      have hj := localJobsRaw_nil D
      refine ⟨true, st [] [] [] dd [] [] [] [] [] [] [] [] [] [],
        (Run.single ?_).le (by nlinarith)⟩
      simp [prog, TM2.stepAux, st, hj]
    · by_cases hJ0 : J = []
      · subst hJ0
        have hSne : S ≠ [] := fun h => hboth ⟨rfl, h⟩
        have hj := localJobsRaw_none₁ (D := D) hboth rfl
        refine ⟨false, st [] [] S dd [] [] [] [] [] [] [] [] [] [],
          (Run.single ?_).le (by nlinarith)⟩
        cases S with
        | nil => exact absurd rfl hSne
        | cons _ _ => simp [prog, TM2.stepAux, st, hj]
      · by_cases hS0 : S = []
        · subst hS0
          have hj := localJobsRaw_none₂ (D := D) hboth rfl
          refine ⟨true, st [] J [] dd [] [] [] [] [] [] [] [] [] [],
            (Run.single ?_).le (by nlinarith)⟩
          cases J with
          | nil => exact absurd rfl hJ0
          | cons _ _ => simp [prog, TM2.stepAux, st, hj]
        · have hpeek : Run prog 1
              ⟨some .jobLoop, v, st [] J S dd [] [] [] [] [] [] [] [] [] []⟩
              ⟨some (.split .rowJ .read), false, st [] J S dd [] [] [] [] [] [] [] [] [] []⟩ := by
            apply Run.single
            cases J with
            | nil => exact absurd rfl hJ0
            | cons _ _ =>
              cases S with
              | nil => exact absurd rfl hS0
              | cons _ _ => simp [prog, TM2.stepAux, st]
          obtain ⟨v₁, S₁, h₁, hS₁⟩ := split_run .rowJ
            (st [] J S dd [] [] [] [] [] [] [] [] [] []) false rfl rfl
          cases hu₁ : undelimit J with
          | none =>
            have hj := localJobsRaw_none₁ (D := D) hboth hu₁
            refine ⟨v₁, S₁, ?_⟩
            simp only [splitIn, st, hu₁, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₁
            simpa [hj] using ((hpeek.le le_rfl).trans h₁).mono (by nlinarith)
          | some pr₁ =>
            obtain ⟨rj, J'⟩ := pr₁
            have hb₁ := block_length hu₁
            have e₁ : S₁ = st [] J' S dd rj [] [] [] [] [] [] [] [] [] := by
              rw [hS₁ rj J' hu₁]; funext x; cases x <;> rfl
            subst e₁
            simp only [splitIn, st, hu₁, Option.isSome_some, ↓reduceIte, splitNext] at h₁
            obtain ⟨v₂, S₂, h₂, hS₂⟩ := split_run .rowS
              (st [] J' S dd rj [] [] [] [] [] [] [] [] []) v₁ rfl rfl
            cases hu₂ : undelimit S with
            | none =>
              have hj := localJobsRaw_none₂ (D := D) hboth hu₂
              refine ⟨v₂, S₂, ?_⟩
              simp only [splitIn, st, hu₂, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₂
              simpa [hj] using (((hpeek.le le_rfl).trans h₁).trans h₂).mono (by nlinarith)
            | some pr₂ =>
              obtain ⟨rs, S'⟩ := pr₂
              have hb₂ := block_length hu₂
              have e₂ : S₂ = st [] J' S' dd rj rs [] [] [] [] [] [] [] [] := by
                rw [hS₂ rs S' hu₂]; funext x; cases x <;> rfl
              subst e₂
              simp only [splitIn, st, hu₂, Option.isSome_some, ↓reduceIte, splitNext] at h₂
              obtain ⟨v₃, S₃, hrow, hS₃⟩ := task_loop N D J' S' dd hdd hddN 3 0 0 [] [] rj rs
                rfl (by simp) (by simp) (by omega) (by omega) v₂
              simp only [bitsVal, List.foldr_nil] at hrow hS₃
              have hA := (((hpeek.le le_rfl).trans h₁).trans h₂).trans hrow
              have hcons := localJobsRaw_cons (D := D) hboth hu₁ hu₂
              by_cases hr : localRowRaw D 0 0 0 0 rj rs = true
              · simp only [hr, ↓reduceIte, Bool.true_and] at hA hcons
                have e₃ := hS₃ hr
                subst e₃
                obtain ⟨v₄, S₄, hrec⟩ := ih J'.length (by omega) J' S' rfl (by omega) (by omega) v₃
                refine ⟨v₄, S₄, ?_⟩
                rw [hcons]
                exact (hA.trans hrec).mono (by
                  have : J'.length + 1 ≤ m := by omega
                  nlinarith)
              · have hrf : localRowRaw D 0 0 0 0 rj rs = false := by
                  cases h : localRowRaw D 0 0 0 0 rj rs <;> simp_all
                simp only [hrf, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hA hcons
                refine ⟨v₃, S₃, ?_⟩
                rw [hcons]
                exact hA.mono (by nlinarith)

private theorem run (x w : List Bool) :
    ∃ v S', RunLe prog (200 * (x.length + w.length + 2) ^ 2)
      ⟨some (.split .topM .read), false, st x [] w [] [] [] [] [] [] [] [] [] [] []⟩
      ⟨some (if localCheck x w then .yes else .no), v, S'⟩ := by
  set N := x.length + w.length with hN
  obtain ⟨v₁, S₁, h₁, hS₁⟩ := split_run .topM
    (st x [] w [] [] [] [] [] [] [] [] [] [] []) false rfl rfl
  cases hu₁ : undelimit x with
  | none =>
    have hl : localCheck x w = false := by unfold localCheck; rw [hu₁]
    refine ⟨v₁, S₁, ?_⟩
    simp only [splitIn, st, hu₁, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₁
    simpa [hl] using h₁.mono (by nlinarith)
  | some pr₁ =>
    obtain ⟨M, R⟩ := pr₁
    have hb₁ := block_length hu₁
    have e₁ : S₁ = st R [] w [] [] [] [] M [] [] [] [] [] [] := by
      rw [hS₁ M R hu₁]; funext k; cases k <;> rfl
    subst e₁
    simp only [splitIn, st, hu₁, Option.isSome_some, ↓reduceIte, splitNext] at h₁
    obtain ⟨v₂, h₂⟩ := norm_run .m
      (st R [] w [] [] [] [] M [] [] [] [] [] []) v₁ rfl rfl
    have e₂ : update (update (st R [] w [] [] [] [] M [] [] [] [] [] []) K.pl [])
        K.normOut (normalizeNat M) =
        st R [] w [] [] [] [] [] [] [] [] [] [] (normalizeNat M) := by
      funext k; cases k <;> rfl
    simp only [normIn, normOut, normNext, st] at h₂
    rw [e₂] at h₂
    obtain ⟨v₃, S₃, h₃, hS₃⟩ := chkM_run R w M v₂
    have hA := (h₁.trans h₂).trans (h₃.le le_rfl)
    by_cases hM : decodeNat M = 2
    · simp only [hM, ↓reduceIte] at hA
      have e₃ := hS₃ hM
      subst e₃
      obtain ⟨v₄, S₄, h₄, hS₄⟩ := split_run .topJ
        (st R [] w [] [] [] [] [] [] [] [] [] [] []) v₃ rfl rfl
      cases hu₂ : undelimit R with
      | none =>
        have hl : localCheck x w = false := by unfold localCheck; rw [hu₁]; dsimp only; rw [hu₂]
        refine ⟨v₄, S₄, ?_⟩
        simp only [splitIn, st, hu₂, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h₄
        simpa [hl] using (hA.trans h₄).mono (by nlinarith)
      | some pr₂ =>
        obtain ⟨Jp, E⟩ := pr₂
        have hb₂ := block_length hu₂
        have e₄ : S₄ = st E Jp w [] [] [] [] [] [] [] [] [] [] [] := by
          rw [hS₄ Jp E hu₂]; funext k; cases k <;> rfl
        subst e₄
        simp only [splitIn, st, hu₂, Option.isSome_some, ↓reduceIte, splitNext] at h₄
        obtain ⟨v₅, h₅⟩ := norm_run .d
          (st E Jp w [] [] [] [] [] [] [] [] [] [] []) v₄ rfl rfl
        have e₅ : update (update (st E Jp w [] [] [] [] [] [] [] [] [] [] []) K.raw [])
            K.dd (normalizeNat E) =
            st [] Jp w (normalizeNat E) [] [] [] [] [] [] [] [] [] [] := by
          funext k; cases k <;> rfl
        simp only [normIn, normOut, normNext, st] at h₅
        rw [e₅] at h₅
        have hB := (hA.trans h₄).trans h₅
        have hDlen := length_normalizeNat_le E
        have hDpos := normalizeNat_ne_nil_iff E
        by_cases hD : 0 < decodeNat E
        · have hDne : normalizeNat E ≠ [] := hDpos.mpr hD
          have hchkD : Run prog 1
              ⟨some .chkD, v₅, st [] Jp w (normalizeNat E) [] [] [] [] [] [] [] [] [] []⟩
              ⟨some .jobLoop, true, st [] Jp w (normalizeNat E) [] [] [] [] [] [] [] [] [] []⟩ := by
            apply Run.single
            cases hE : normalizeNat E with
            | nil => exact absurd hE hDne
            | cons _ _ => simp [prog, TM2.stepAux, st]
          obtain ⟨v₆, S₆, hjl⟩ := job_loop N (decodeNat E) (normalizeNat E)
            (normalizeNat_eq_encode_decode E) (by omega) Jp.length Jp w rfl (by omega) (by omega)
            true
          have hl : localCheck x w = localJobsRaw (decodeNat E) Jp w := by
            unfold localCheck; rw [hu₁]; dsimp only; rw [hu₂]; simp [hM, hD]
          refine ⟨v₆, S₆, ?_⟩
          rw [hl]
          exact ((hB.trans (hchkD.le le_rfl)).trans hjl).mono (by nlinarith)
        · have hDnil : normalizeNat E = [] := by
            by_contra hne; exact hD (hDpos.mp hne)
          have hchkD : Run prog 1
              ⟨some .chkD, v₅, st [] Jp w (normalizeNat E) [] [] [] [] [] [] [] [] [] []⟩
              ⟨some .no, false, st [] Jp w (normalizeNat E) [] [] [] [] [] [] [] [] [] []⟩ := by
            apply Run.single
            simp [prog, TM2.stepAux, st, hDnil]
          have hl : localCheck x w = false := by
            unfold localCheck; rw [hu₁]; dsimp only; rw [hu₂]; simp [hM, hD]
          refine ⟨false, st [] Jp w (normalizeNat E) [] [] [] [] [] [] [] [] [] [], ?_⟩
          rw [hl]
          exact (hB.trans (hchkD.le le_rfl)).mono (by nlinarith)
    · simp only [hM, ↓reduceIte] at hA
      have hl : localCheck x w = false := by
        unfold localCheck; rw [hu₁]; dsimp only
        cases undelimit R <;> simp [hM]
      refine ⟨v₃, S₃, ?_⟩
      rw [hl]
      exact hA.mono (by nlinarith)

private abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := keys
  ks_nodup := by decide
  mem_ks := mem_keys

private theorem isPolyTime_localCheck :
    ComplexityTheory.IsPolyTime (fun q : List Bool × List Bool => localCheck q.1 q.2) :=
  Cslib.Complexity.Host.isPolyTime_verifier
    (c := comp) (cX := .raw) (cW := .sched) (gX := id) (gW := id)
    (start := .split .topM .read) (yes := .yes) (no := .no) localCheck
    (Polynomial.C 200 * (Polynomial.X + Polynomial.C 2) ^ 2) (by decide) (by decide) rfl rfl
    fun x w => by
      obtain ⟨v, T, h⟩ := run x w
      have hS : update (update (fun _ => ([] : List Bool)) K.raw (x.map id)) K.sched
          (w.map id) = st x [] w [] [] [] [] [] [] [] [] [] [] [] := by
        funext k; cases k <;> simp [st]
      refine ⟨v, T, ?_⟩
      rw [hS]
      simpa using h

end LocalCheck

/-! ### Correctness, certificate bound, and NP membership -/

section Correctness

open Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding
open JobShopScheduling (JobShopSchedulingInstance JobShopSchedulingFeasible Task taskLength
  taskProcessor)

private theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) :
    bitDecode (α := α × β) x = match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none := rfl

private theorem decode_nat (p : List Bool) : bitDecode (α := ℕ) p = some (decodeNat p) := rfl

private theorem decode_nat_pair (t : List Bool) :
    bitDecode (α := ℕ × ℕ) t = match undelimit t with
      | none => none
      | some (pl, pp) => some (decodeNat pl, decodeNat pp) := by
  rw [decode_pair]
  cases undelimit t with
  | none => rfl
  | some pr => rfl

private theorem decode_instance (x : List Bool) :
    bitDecode (α := JobShopSchedulingInstance) x = match undelimit x with
      | none => none
      | some (M, R) => match undelimit R with
        | none => none
        | some (Jp, E) =>
          (bitDecode (α := List (List (ℕ × ℕ))) Jp).map fun jobs =>
            (decodeNat M, jobs, decodeNat E) := by
  rw [decode_pair]
  cases undelimit x with
  | none => rfl
  | some pr =>
    obtain ⟨M, R⟩ := pr
    dsimp only
    rw [decode_pair, decode_nat]
    cases undelimit R with
    | none => rfl
    | some qr =>
      obtain ⟨Jp, E⟩ := qr
      dsimp only
      rw [decode_nat]
      cases bitDecode (α := List (List (ℕ × ℕ))) Jp <;> rfl

private theorem dec_split {α : Type} [BitstringEncoding α] {x p r : List Bool}
    (h : undelimit x = some (p, r)) :
    bitDecode (α := List α) x = (bitDecode (α := α) p).bind fun a =>
      (bitDecode (α := List α) r).map (a :: ·) := by
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h]
  exact decode_list_delimit p r

private theorem dec_ne_nil {α : Type} [BitstringEncoding α] {x : List Bool}
    (hx : x ≠ []) : ∀ l, bitDecode (α := List α) x = some l → l ≠ [] := by
  intro l hl
  cases h : undelimit x with
  | none => rw [decode_list_none_of_undelimit_none hx h] at hl; cases hl
  | some pr =>
    obtain ⟨p, r⟩ := pr
    rw [dec_split h] at hl
    cases hp : bitDecode (α := α) p <;> cases hr : bitDecode (α := List α) r <;>
      simp only [hp, hr, Option.bind_some, Option.map_some, Option.bind_none,
        Option.map_none, reduceCtorEq, Option.some.injEq] at hl
    subst hl
    exact List.cons_ne_nil _ _

private theorem dec_eq_nil {α : Type} [BitstringEncoding α] {x : List Bool}
    (h : bitDecode (α := List α) x = some []) : x = [] := by
  by_contra hx
  exact dec_ne_nil hx [] h rfl

private theorem dec_eq_cons {α : Type} [BitstringEncoding α] {x : List Bool} {a : α}
    {as : List α} (h : bitDecode (α := List α) x = some (a :: as)) :
    ∃ p r, undelimit x = some (p, r) ∧ bitDecode (α := α) p = some a ∧
      bitDecode (α := List α) r = some as := by
  have hx : x ≠ [] := by rintro rfl; cases h
  cases hu : undelimit x with
  | none => rw [decode_list_none_of_undelimit_none hx hu] at h; cases h
  | some pr =>
    obtain ⟨p, r⟩ := pr
    rw [dec_split hu] at h
    cases hp : bitDecode (α := α) p <;> cases hr : bitDecode (α := List α) r <;>
      simp only [hp, hr, Option.bind_some, Option.map_some, Option.bind_none,
        Option.map_none, reduceCtorEq, Option.some.injEq, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨p, r, rfl, hp, hr⟩

/-! #### Decoded local check -/

private def localRowD (D : ℕ) (cnt : Fin 4) (prevP : Fin 3) (prevS prevL : ℕ) :
    List (ℕ × ℕ) → List ℕ → Bool
  | [], [] => decide (cnt.val ≠ 0 ∧ prevS + prevL ≤ D)
  | (l, p) :: ts, s :: ss =>
    if hcnt : cnt.val = 3 then false
    else if (p = 1 ∨ p = 2) ∧ p ≠ prevP.val ∧ prevS + prevL ≤ s then
      localRowD D ⟨cnt.val + 1, by omega⟩ (if p = 1 then 1 else 2) s l ts ss
    else false
  | _, _ => false

private def localJobsD (D : ℕ) : List (List (ℕ × ℕ)) → List (List ℕ) → Bool
  | [], [] => true
  | j :: js, s :: ss => localRowD D 0 0 0 0 j s && localJobsD D js ss
  | _, _ => false

private theorem localRowRaw_sound (D : ℕ) :
    ∀ (m : ℕ) (rj rs : List Bool) (cnt : Fin 4) (prevP : Fin 3) (prevS prevL : ℕ),
      rj.length = m → LocalCheck.localRowRaw D cnt prevP prevS prevL rj rs = true →
      ∃ job srow, bitDecode (α := List (ℕ × ℕ)) rj = some job ∧
        bitDecode (α := List ℕ) rs = some srow ∧
        localRowD D cnt prevP prevS prevL job srow = true := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rj rs cnt prevP prevS prevL hm h
    by_cases hboth : rj = [] ∧ rs = []
    · obtain ⟨rfl, rfl⟩ := hboth
      rw [LocalCheck.localRowRaw_nil] at h
      exact ⟨[], [], rfl, rfl, h⟩
    · by_cases hc : cnt.val = 3
      · rw [LocalCheck.localRowRaw_three hboth hc] at h; cases h
      · cases hu₁ : undelimit rj with
        | none => rw [LocalCheck.localRowRaw_none₁ hboth hc hu₁] at h; cases h
        | some pr₁ =>
          obtain ⟨t, rj'⟩ := pr₁
          cases hu₂ : undelimit rs with
          | none => rw [LocalCheck.localRowRaw_none₂ hboth hc hu₂] at h; cases h
          | some pr₂ =>
            obtain ⟨ps, rs'⟩ := pr₂
            cases hu₃ : undelimit t with
            | none => rw [LocalCheck.localRowRaw_none₃ hboth hc hu₁ hu₂ hu₃] at h; cases h
            | some pr₃ =>
              obtain ⟨pl, pp⟩ := pr₃
              rw [LocalCheck.localRowRaw_cons hboth hc hu₁ hu₂ hu₃] at h
              by_cases hok : (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val ∧
                  prevS + prevL ≤ decodeNat ps
              · have hif : (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val ∧
                    prevS + prevL ≤ decodeNat ps then
                    LocalCheck.localRowRaw D ⟨cnt.val + 1, by omega⟩
                      (if decodeNat pp = 1 then 1 else 2) (decodeNat ps) (decodeNat pl) rj' rs'
                    else false) =
                    LocalCheck.localRowRaw D ⟨cnt.val + 1, by omega⟩
                      (if decodeNat pp = 1 then 1 else 2) (decodeNat ps) (decodeNat pl) rj' rs' :=
                  by simp [hok]
                rw [hif] at h
                have hlt := undelimit_lt hu₁
                obtain ⟨ts, ss, hts, hss, hrow⟩ := ih rj'.length (by omega) rj' rs' _ _ _ _ rfl h
                refine ⟨(decodeNat pl, decodeNat pp) :: ts, decodeNat ps :: ss, ?_, ?_, ?_⟩
                · rw [dec_split hu₁, decode_nat_pair, hu₃]; simp [hts]
                · rw [dec_split hu₂, decode_nat]; simp [hss]
                · simp only [localRowD, hc, ↓reduceDIte]
                  have hif' : (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧
                      decodeNat pp ≠ prevP.val ∧ prevS + prevL ≤ decodeNat ps then
                      localRowD D ⟨cnt.val + 1, by omega⟩ (if decodeNat pp = 1 then 1 else 2)
                        (decodeNat ps) (decodeNat pl) ts ss else false) =
                      localRowD D ⟨cnt.val + 1, by omega⟩ (if decodeNat pp = 1 then 1 else 2)
                        (decodeNat ps) (decodeNat pl) ts ss := by simp [hok]
                  rw [hif']
                  exact hrow
              · have hif : (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val ∧
                    prevS + prevL ≤ decodeNat ps then
                    LocalCheck.localRowRaw D ⟨cnt.val + 1, by omega⟩
                      (if decodeNat pp = 1 then 1 else 2) (decodeNat ps) (decodeNat pl) rj' rs'
                    else false) = false := by simp [hok]
                rw [hif] at h
                cases h

private theorem localRowRaw_complete (D : ℕ) :
    ∀ (job : List (ℕ × ℕ)) (srow : List ℕ) (rj rs : List Bool)
      (cnt : Fin 4) (prevP : Fin 3) (prevS prevL : ℕ),
      bitDecode (α := List (ℕ × ℕ)) rj = some job →
      bitDecode (α := List ℕ) rs = some srow →
      localRowD D cnt prevP prevS prevL job srow = true →
      LocalCheck.localRowRaw D cnt prevP prevS prevL rj rs = true := by
  intro job
  induction job with
  | nil =>
    intro srow rj rs cnt prevP prevS prevL hrj hrs h
    cases srow with
    | nil =>
      obtain rfl := dec_eq_nil hrj
      obtain rfl := dec_eq_nil hrs
      rw [LocalCheck.localRowRaw_nil]
      exact h
    | cons _ _ => simp [localRowD] at h
  | cons tp ts ih =>
    obtain ⟨l, p⟩ := tp
    intro srow rj rs cnt prevP prevS prevL hrj hrs h
    cases srow with
    | nil => simp [localRowD] at h
    | cons s ss =>
      obtain ⟨t, rj', hu₁, ht, hrj'⟩ := dec_eq_cons hrj
      obtain ⟨ps, rs', hu₂, hps, hrs'⟩ := dec_eq_cons hrs
      rw [decode_nat_pair] at ht
      cases hu₃ : undelimit t with
      | none => rw [hu₃] at ht; cases ht
      | some pr₃ =>
        obtain ⟨pl, pp⟩ := pr₃
        rw [hu₃] at ht
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
        rw [decode_nat] at hps
        obtain rfl := Option.some.inj hps
        have hne : ¬(rj = [] ∧ rs = []) := by rintro ⟨rfl, -⟩; cases hrj
        by_cases hc : cnt.val = 3
        · simp only [localRowD, hc, ↓reduceDIte, Bool.false_eq_true] at h
        · simp only [localRowD, hc, ↓reduceDIte] at h
          by_cases hok : (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val ∧
              prevS + prevL ≤ decodeNat ps
          · have hifD : (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val ∧
                prevS + prevL ≤ decodeNat ps then
                localRowD D ⟨cnt.val + 1, by omega⟩ (if decodeNat pp = 1 then 1 else 2)
                  (decodeNat ps) (decodeNat pl) ts ss else false) =
                localRowD D ⟨cnt.val + 1, by omega⟩ (if decodeNat pp = 1 then 1 else 2)
                  (decodeNat ps) (decodeNat pl) ts ss := by simp [hok]
            rw [hifD] at h
            rw [LocalCheck.localRowRaw_cons hne hc hu₁ hu₂ hu₃]
            have hif : (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val ∧
                prevS + prevL ≤ decodeNat ps then
                LocalCheck.localRowRaw D ⟨cnt.val + 1, by omega⟩ (if decodeNat pp = 1 then 1 else 2)
                  (decodeNat ps) (decodeNat pl) rj' rs' else false) =
                LocalCheck.localRowRaw D ⟨cnt.val + 1, by omega⟩ (if decodeNat pp = 1 then 1 else 2)
                  (decodeNat ps) (decodeNat pl) rj' rs' := by simp [hok]
            rw [hif]
            exact ih ss rj' rs' _ _ _ _ hrj' hrs' h
          · have hifD : (if (decodeNat pp = 1 ∨ decodeNat pp = 2) ∧ decodeNat pp ≠ prevP.val ∧
                prevS + prevL ≤ decodeNat ps then
                localRowD D ⟨cnt.val + 1, by omega⟩ (if decodeNat pp = 1 then 1 else 2)
                  (decodeNat ps) (decodeNat pl) ts ss else false) = false := by simp [hok]
            rw [hifD] at h
            cases h

private theorem localJobsRaw_sound (D : ℕ) :
    ∀ (m : ℕ) (J S : List Bool), J.length = m → LocalCheck.localJobsRaw D J S = true →
      ∃ jobs sched, bitDecode (α := List (List (ℕ × ℕ))) J = some jobs ∧
        bitDecode (α := List (List ℕ)) S = some sched ∧
        localJobsD D jobs sched = true := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro J S hm h
    by_cases hboth : J = [] ∧ S = []
    · obtain ⟨rfl, rfl⟩ := hboth
      exact ⟨[], [], rfl, rfl, rfl⟩
    · cases hu₁ : undelimit J with
      | none => rw [LocalCheck.localJobsRaw_none₁ hboth hu₁] at h; cases h
      | some pr₁ =>
        obtain ⟨rj, J'⟩ := pr₁
        cases hu₂ : undelimit S with
        | none => rw [LocalCheck.localJobsRaw_none₂ hboth hu₂] at h; cases h
        | some pr₂ =>
          obtain ⟨rs, S'⟩ := pr₂
          rw [LocalCheck.localJobsRaw_cons hboth hu₁ hu₂, Bool.and_eq_true] at h
          obtain ⟨hrow, hrest⟩ := h
          obtain ⟨job, srow, hjob, hsrow, hdrow⟩ :=
            localRowRaw_sound D rj.length rj rs 0 0 0 0 rfl hrow
          have hlt := undelimit_lt hu₁
          obtain ⟨jobs, sched, hjobs, hsched, hdjobs⟩ :=
            ih J'.length (by omega) J' S' rfl hrest
          refine ⟨job :: jobs, srow :: sched, ?_, ?_, ?_⟩
          · rw [dec_split hu₁]; simp [hjob, hjobs]
          · rw [dec_split hu₂]; simp [hsrow, hsched]
          · simp [localJobsD, hdrow, hdjobs]

private theorem localJobsRaw_complete (D : ℕ) :
    ∀ (jobs : List (List (ℕ × ℕ))) (sched : List (List ℕ)) (J S : List Bool),
      bitDecode (α := List (List (ℕ × ℕ))) J = some jobs →
      bitDecode (α := List (List ℕ)) S = some sched →
      localJobsD D jobs sched = true →
      LocalCheck.localJobsRaw D J S = true := by
  intro jobs
  induction jobs with
  | nil =>
    intro sched J S hJ hS h
    cases sched with
    | nil =>
      obtain rfl := dec_eq_nil hJ
      obtain rfl := dec_eq_nil hS
      exact LocalCheck.localJobsRaw_nil D
    | cons _ _ => simp [localJobsD] at h
  | cons job jobs ih =>
    intro sched J S hJ hS h
    cases sched with
    | nil => simp [localJobsD] at h
    | cons srow sched =>
      obtain ⟨rj, J', hu₁, hrj, hJ'⟩ := dec_eq_cons hJ
      obtain ⟨rs, S', hu₂, hrs, hS'⟩ := dec_eq_cons hS
      have hne : ¬(J = [] ∧ S = []) := by rintro ⟨rfl, -⟩; cases hJ
      simp only [localJobsD, Bool.and_eq_true] at h
      rw [LocalCheck.localJobsRaw_cons hne hu₁ hu₂, Bool.and_eq_true]
      exact ⟨localRowRaw_complete D job srow rj rs 0 0 0 0 hrj hrs h.1,
        ih sched J' S' hJ' hS' h.2⟩

private theorem localCheck_iff (x w : List Bool) :
    LocalCheck.localCheck x w = true ↔ ∃ jobs D sched,
      bitDecode (α := JobShopSchedulingInstance) x = some (2, jobs, D) ∧
      bitDecode (α := List (List ℕ)) w = some sched ∧
      0 < D ∧ localJobsD D jobs sched = true := by
  rw [decode_instance]
  unfold LocalCheck.localCheck
  cases hx : undelimit x with
  | none => simp
  | some pr =>
    obtain ⟨M, R⟩ := pr
    dsimp only
    cases hR : undelimit R with
    | none => simp
    | some qr =>
      obtain ⟨Jp, E⟩ := qr
      dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hM, hE⟩, hj⟩
        obtain ⟨jobs, sched, hJ, hS, hjd⟩ := localJobsRaw_sound _ Jp.length Jp w rfl hj
        exact ⟨jobs, decodeNat E, sched, by simp [hJ, hM], hS, hE, hjd⟩
      · rintro ⟨jobs, D, sched, hd, hS, hD, hjd⟩
        cases hJ : bitDecode (α := List (List (ℕ × ℕ))) Jp with
        | none => rw [hJ] at hd; cases hd
        | some jobs' =>
          rw [hJ] at hd
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hM, rfl, rfl⟩ := hd
          exact ⟨⟨hM, hD⟩, localJobsRaw_complete _ jobs' sched Jp w hJ hS hjd⟩

private theorem localRowD_len_eq {D : ℕ} {cnt : Fin 4} {prevP : Fin 3} {prevS prevL : ℕ}
    {job : List (ℕ × ℕ)} {srow : List ℕ}
    (h : localRowD D cnt prevP prevS prevL job srow = true) :
    srow.length = job.length ∧ cnt.val + job.length ≤ 3 := by
  induction job generalizing srow cnt prevP prevS prevL with
  | nil =>
    cases srow with
    | nil => exact ⟨rfl, by simp only [List.length_nil, Nat.add_zero]; omega⟩
    | cons _ _ => simp [localRowD] at h
  | cons tp ts ih =>
    obtain ⟨l, p⟩ := tp
    cases srow with
    | nil => simp [localRowD] at h
    | cons s ss =>
      by_cases hc : cnt.val = 3
      · simp only [localRowD, hc, ↓reduceDIte, Bool.false_eq_true] at h
      · simp only [localRowD, hc, ↓reduceDIte] at h
        by_cases hok : (p = 1 ∨ p = 2) ∧ p ≠ prevP.val ∧ prevS + prevL ≤ s
        · have hif : (if (p = 1 ∨ p = 2) ∧ p ≠ prevP.val ∧ prevS + prevL ≤ s then
              localRowD D ⟨cnt.val + 1, by omega⟩ (if p = 1 then 1 else 2) s l ts ss
              else false) =
              localRowD D ⟨cnt.val + 1, by omega⟩ (if p = 1 then 1 else 2) s l ts ss := by
            simp [hok]
          rw [hif] at h
          obtain ⟨h1, h2⟩ := ih h
          simp only [List.length_cons] at h2 ⊢
          exact ⟨by omega, by omega⟩
        · have hif : (if (p = 1 ∨ p = 2) ∧ p ≠ prevP.val ∧ prevS + prevL ≤ s then
              localRowD D ⟨cnt.val + 1, by omega⟩ (if p = 1 then 1 else 2) s l ts ss
              else false) = false := by simp [hok]
          rw [hif] at h
          cases h

private theorem localRowD_one (D l₀ p₀ s₀ : ℕ) :
    localRowD D 0 0 0 0 [(l₀, p₀)] [s₀] = true ↔ (p₀ = 1 ∨ p₀ = 2) ∧ s₀ + l₀ ≤ D := by
  by_cases h1 : p₀ = 1
  · subst h1; simp [localRowD]
  · by_cases h2 : p₀ = 2
    · subst h2; simp [localRowD]
    · simp [localRowD, h1, h2]

private theorem localRowD_two (D l₀ p₀ l₁ p₁ s₀ s₁ : ℕ) :
    localRowD D 0 0 0 0 [(l₀, p₀), (l₁, p₁)] [s₀, s₁] = true ↔
      (p₀ = 1 ∨ p₀ = 2) ∧ (p₁ = 1 ∨ p₁ = 2) ∧ p₀ ≠ p₁ ∧ s₀ + l₀ ≤ s₁ ∧ s₁ + l₁ ≤ D := by
  by_cases h01 : p₀ = 1
  · subst h01
    by_cases h12 : p₁ = 2
    · subst h12
      by_cases hle : s₀ + l₀ ≤ s₁ <;> simp [localRowD, hle]
    · by_cases h11 : p₁ = 1
      · subst h11; simp [localRowD]
      · simp [localRowD, h11, h12]
  · by_cases h02 : p₀ = 2
    · subst h02
      by_cases h11 : p₁ = 1
      · subst h11
        by_cases hle : s₀ + l₀ ≤ s₁ <;> simp [localRowD, hle]
      · by_cases h12 : p₁ = 2
        · subst h12; simp [localRowD]
        · simp [localRowD, h11, h12]
    · simp [localRowD, h01, h02]

private theorem localRowD_three (D l₀ p₀ l₁ p₁ l₂ p₂ s₀ s₁ s₂ : ℕ) :
    localRowD D 0 0 0 0 [(l₀, p₀), (l₁, p₁), (l₂, p₂)] [s₀, s₁, s₂] = true ↔
      (p₀ = 1 ∨ p₀ = 2) ∧ (p₁ = 1 ∨ p₁ = 2) ∧ (p₂ = 1 ∨ p₂ = 2) ∧
        p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ s₀ + l₀ ≤ s₁ ∧ s₁ + l₁ ≤ s₂ ∧ s₂ + l₂ ≤ D := by
  by_cases h01 : p₀ = 1
  · subst h01
    by_cases h12 : p₁ = 2
    · subst h12
      by_cases h21 : p₂ = 1
      · subst h21
        by_cases ha : s₀ + l₀ ≤ s₁ <;> by_cases hb : s₁ + l₁ ≤ s₂ <;>
          simp [localRowD, ha, hb]
      · by_cases h22 : p₂ = 2
        · subst h22; by_cases ha : s₀ + l₀ ≤ s₁ <;> simp [localRowD, ha]
        · by_cases ha : s₀ + l₀ ≤ s₁ <;> simp [localRowD, ha, h21, h22]
    · by_cases h11 : p₁ = 1
      · subst h11; simp [localRowD]
      · simp [localRowD, h11, h12]
  · by_cases h02 : p₀ = 2
    · subst h02
      by_cases h11 : p₁ = 1
      · subst h11
        by_cases h22 : p₂ = 2
        · subst h22
          by_cases ha : s₀ + l₀ ≤ s₁ <;> by_cases hb : s₁ + l₁ ≤ s₂ <;>
            simp [localRowD, ha, hb]
        · by_cases h21 : p₂ = 1
          · subst h21; by_cases ha : s₀ + l₀ ≤ s₁ <;> simp [localRowD, ha]
          · by_cases ha : s₀ + l₀ ≤ s₁ <;> simp [localRowD, ha, h21, h22]
      · by_cases h12 : p₁ = 2
        · subst h12; simp [localRowD]
        · simp [localRowD, h11, h12]
    · simp [localRowD, h01, h02]

private theorem localRowD_iff (D : ℕ) (job : List (ℕ × ℕ)) (srow : List ℕ) :
    localRowD D 0 0 0 0 job srow = true ↔
      job ≠ [] ∧ job.length ≤ 3 ∧ srow.length = job.length ∧
      (∀ t ∈ job, 1 ≤ t.2 ∧ t.2 ≤ 2) ∧
      (job.IsChain fun t t' => t.2 ≠ t'.2) ∧
      (∀ k k' : Fin job.length, k'.1 = k.1 + 1 →
        srow.getD k.1 0 + (job.get k).1 ≤ srow.getD k'.1 0) ∧
      (∀ k : Fin job.length, k.1 + 1 = job.length →
        srow.getD k.1 0 + (job.get k).1 ≤ D) := by
  by_cases hlen : srow.length = job.length ∧ 1 ≤ job.length ∧ job.length ≤ 3
  · obtain ⟨hs, h1, h3⟩ := hlen
    match job, srow with
    | [(l₀, p₀)], [s₀] =>
      rw [localRowD_one]
      constructor
      · rintro ⟨hp, hd⟩
        refine ⟨List.cons_ne_nil _ _, by simp, rfl, ?_, List.isChain_singleton _, ?_, ?_⟩
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; omega
        · intro k k' hk; fin_cases k; fin_cases k'; simp at hk
        · intro k _; fin_cases k; simpa using hd
      · rintro ⟨-, -, -, hmem, -, -, hlast⟩
        have hp₀ := hmem (l₀, p₀) (by simp)
        have hd : s₀ + l₀ ≤ D := by simpa using hlast ⟨0, by simp⟩ rfl
        exact ⟨by omega, hd⟩
    | [(l₀, p₀), (l₁, p₁)], [s₀, s₁] =>
      rw [localRowD_two]
      constructor
      · rintro ⟨hp₀, hp₁, hne, h01, hd⟩
        refine ⟨List.cons_ne_nil _ _, by simp, rfl, ?_, ?_, ?_, ?_⟩
        · intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> omega
        · simp [hne]
        · intro k k' hk
          fin_cases k <;> fin_cases k' <;> simp [h01] at hk ⊢
        · intro k hk
          fin_cases k <;> simp [hd] at hk ⊢
      · rintro ⟨-, -, -, hmem, hch, hprec, hlast⟩
        have hp₀ := hmem (l₀, p₀) (by simp)
        have hp₁ := hmem (l₁, p₁) (by simp)
        have hne01 : p₀ ≠ p₁ := by simpa using hch
        have h01 : s₀ + l₀ ≤ s₁ := by simpa using hprec ⟨0, by simp⟩ ⟨1, by simp⟩ rfl
        have hd : s₁ + l₁ ≤ D := by simpa using hlast ⟨1, by simp⟩ rfl
        exact ⟨by omega, by omega, hne01, h01, hd⟩
    | [(l₀, p₀), (l₁, p₁), (l₂, p₂)], [s₀, s₁, s₂] =>
      rw [localRowD_three]
      constructor
      · rintro ⟨hp₀, hp₁, hp₂, hne01, hne12, h01, h12, hd⟩
        refine ⟨List.cons_ne_nil _ _, by simp, rfl, ?_, ?_, ?_, ?_⟩
        · intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> omega
        · simp [hne01, hne12]
        · intro k k' hk
          fin_cases k <;> fin_cases k' <;> simp [h01, h12] at hk ⊢
        · intro k hk
          fin_cases k <;> simp [hd] at hk ⊢
      · rintro ⟨-, -, -, hmem, hch, hprec, hlast⟩
        have hp₀ := hmem (l₀, p₀) (by simp)
        have hp₁ := hmem (l₁, p₁) (by simp)
        have hp₂ := hmem (l₂, p₂) (by simp)
        have hch' : p₀ ≠ p₁ ∧ p₁ ≠ p₂ := by simpa using hch
        have h01 : s₀ + l₀ ≤ s₁ := by simpa using hprec ⟨0, by simp⟩ ⟨1, by simp⟩ rfl
        have h12 : s₁ + l₁ ≤ s₂ := by simpa using hprec ⟨1, by simp⟩ ⟨2, by simp⟩ rfl
        have hd : s₂ + l₂ ≤ D := by simpa using hlast ⟨2, by simp⟩ rfl
        exact ⟨by omega, by omega, by omega, hch'.1, hch'.2, h01, h12, hd⟩
    | [], _ | _ :: _ :: _ :: _ :: _, _ | [_], [] | [_], _ :: _ :: _
    | [_, _], [] | [_, _], [_] | [_, _], _ :: _ :: _ :: _
    | [_, _, _], [] | [_, _, _], [_] | [_, _, _], [_, _] | [_, _, _], _ :: _ :: _ :: _ :: _ =>
      simp at hs h1 h3
  · constructor
    · intro h
      obtain ⟨hs, h3⟩ := localRowD_len_eq h
      have hne : job ≠ [] := by
        rintro rfl
        cases srow with
        | nil => simp [localRowD] at h
        | cons _ _ => simp at hs
      have h1 : 1 ≤ job.length := List.length_pos_of_ne_nil hne
      exact absurd ⟨hs, h1, by simpa using h3⟩ hlen
    · rintro ⟨hne, h3, hs, -⟩
      exact absurd ⟨hs, List.length_pos_of_ne_nil hne, h3⟩ hlen

private theorem localJobsD_iff (D : ℕ) :
    ∀ (jobs : List (List (ℕ × ℕ))) (sched : List (List ℕ)),
      localJobsD D jobs sched = true ↔
        sched.length = jobs.length ∧
        ∀ j : Fin jobs.length, localRowD D 0 0 0 0 (jobs.get j) (sched.getD j.1 []) = true := by
  intro jobs
  induction jobs with
  | nil =>
    intro sched
    cases sched <;> simp [localJobsD]
  | cons job jobs ih =>
    intro sched
    cases sched with
    | nil => simp [localJobsD]
    | cons srow sched =>
      simp only [localJobsD, Bool.and_eq_true, ih, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨h0, hlen, hrest⟩
        refine ⟨hlen, fun j => ?_⟩
        refine Fin.cases ?_ ?_ j
        · simpa using h0
        · intro j'; simpa using hrest j'
      · rintro ⟨hlen, hall⟩
        exact ⟨by simpa using hall ⟨0, by simp⟩, hlen,
          fun j => by simpa using hall ⟨j.1 + 1, by simp [j.isLt]⟩⟩

/-! #### Decoded processor extraction and pairwise separation -/

private def collectRow (p : ℕ) : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | (l, pr) :: ts, s :: ss, acc =>
    collectRow p ts ss (if pr = p then (l, s) :: acc else acc)
  | _, _, acc => acc

private def collectJobs (p : ℕ) :
    List (List (ℕ × ℕ)) → List (List ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | j :: js, s :: ss, acc => collectJobs p js ss (collectRow p j s acc)
  | _, _, acc => acc

private theorem collectRow_append (p : ℕ) :
    ∀ (job : List (ℕ × ℕ)) (srow : List ℕ) (acc : List (ℕ × ℕ)),
      collectRow p job srow acc = collectRow p job srow [] ++ acc := by
  intro job
  induction job with
  | nil => intro srow acc; cases srow <;> simp [collectRow]
  | cons tp ts ih =>
    obtain ⟨l, pr⟩ := tp
    intro srow acc
    cases srow with
    | nil => simp [collectRow]
    | cons s ss =>
      simp only [collectRow]
      split_ifs
      · rw [ih ss ((l, s) :: acc), ih ss [(l, s)], List.append_assoc]; rfl
      · exact ih ss acc

private theorem collectJobs_append (p : ℕ) :
    ∀ (jobs : List (List (ℕ × ℕ))) (sched : List (List ℕ)) (acc : List (ℕ × ℕ)),
      collectJobs p jobs sched acc = collectJobs p jobs sched [] ++ acc := by
  intro jobs
  induction jobs with
  | nil => intro sched acc; cases sched <;> simp [collectJobs]
  | cons job jobs ih =>
    intro sched acc
    cases sched with
    | nil => simp [collectJobs]
    | cons srow sched =>
      simp only [collectJobs]
      rw [ih sched (collectRow p job srow acc), ih sched (collectRow p job srow []),
        collectRow_append p job srow acc, List.append_assoc]

private theorem extractRow_of_decoded (wantTwo : Bool) :
    ∀ (job : List (ℕ × ℕ)) (srow : List ℕ) (rj rs : List Bool) (acc : List (ℕ × ℕ)),
      bitDecode (α := List (ℕ × ℕ)) rj = some job →
      bitDecode (α := List ℕ) rs = some srow →
      srow.length = job.length →
      ProcCheck.extractRow wantTwo rj rs (Pairwise.encodeTasks acc) =
        some (Pairwise.encodeTasks (collectRow (ProcCheck.procTarget wantTwo) job srow acc)) := by
  intro job
  induction job with
  | nil =>
    intro srow rj rs acc hrj hrs hlen
    cases srow with
    | nil =>
      obtain rfl := dec_eq_nil hrj
      obtain rfl := dec_eq_nil hrs
      exact ProcCheck.extractRow_nil wantTwo _
    | cons _ _ => simp at hlen
  | cons tp ts ih =>
    obtain ⟨l, pr⟩ := tp
    intro srow rj rs acc hrj hrs hlen
    cases srow with
    | nil => simp at hlen
    | cons s ss =>
      obtain ⟨t, rj', hu₁, ht, hrj'⟩ := dec_eq_cons hrj
      obtain ⟨ps, rs', hu₂, hps, hrs'⟩ := dec_eq_cons hrs
      rw [decode_nat_pair] at ht
      cases hu₃ : undelimit t with
      | none => rw [hu₃] at ht; cases ht
      | some pr₃ =>
        obtain ⟨pl, pp⟩ := pr₃
        rw [hu₃] at ht
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
        rw [decode_nat] at hps
        obtain rfl := Option.some.inj hps
        have hne : ¬(rj = [] ∧ rs = []) := by rintro ⟨rfl, -⟩; cases hrj
        rw [ProcCheck.extractRow_cons hne hu₁ hu₂ hu₃]
        simp only [collectRow]
        split_ifs
        · have henc : delimit (normalizeNat pl) ++ delimit (normalizeNat ps) ++
              Pairwise.encodeTasks acc =
              Pairwise.encodeTasks ((decodeNat pl, decodeNat ps) :: acc) := by
            simp [Pairwise.encodeTasks, normalizeNat_eq_encode_decode]
          rw [henc]
          exact ih ss rj' rs' _ hrj' hrs' (by simpa using hlen)
        · exact ih ss rj' rs' _ hrj' hrs' (by simpa using hlen)

private theorem extractJobs_of_decoded (wantTwo : Bool) :
    ∀ (jobs : List (List (ℕ × ℕ))) (sched : List (List ℕ)) (J S : List Bool)
      (acc : List (ℕ × ℕ)),
      bitDecode (α := List (List (ℕ × ℕ))) J = some jobs →
      bitDecode (α := List (List ℕ)) S = some sched →
      sched.length = jobs.length →
      (∀ j : Fin jobs.length, (sched.getD j.1 []).length = (jobs.get j).length) →
      ProcCheck.extractJobs wantTwo J S (Pairwise.encodeTasks acc) =
        some (Pairwise.encodeTasks
          (collectJobs (ProcCheck.procTarget wantTwo) jobs sched acc)) := by
  intro jobs
  induction jobs with
  | nil =>
    intro sched J S acc hJ hS hlen _
    cases sched with
    | nil =>
      obtain rfl := dec_eq_nil hJ
      obtain rfl := dec_eq_nil hS
      exact ProcCheck.extractJobs_nil wantTwo _
    | cons _ _ => simp at hlen
  | cons job jobs ih =>
    intro sched J S acc hJ hS hlen hrows
    cases sched with
    | nil => simp at hlen
    | cons srow sched =>
      obtain ⟨rj, J', hu₁, hrj, hJ'⟩ := dec_eq_cons hJ
      obtain ⟨rs, S', hu₂, hrs, hS'⟩ := dec_eq_cons hS
      have hne : ¬(J = [] ∧ S = []) := by rintro ⟨rfl, -⟩; cases hJ
      rw [ProcCheck.extractJobs_cons hne hu₁ hu₂]
      have h0 : srow.length = job.length := by simpa using hrows ⟨0, by simp⟩
      rw [extractRow_of_decoded wantTwo job srow rj rs acc hrj hrs h0]
      exact ih sched J' S' _ hJ' hS' (by simpa using hlen)
        (fun j => by simpa using hrows ⟨j.1 + 1, by simp [j.isLt]⟩)

private theorem procCheck_of_decoded (wantTwo : Bool) {x w : List Bool}
    {jobs : List (List (ℕ × ℕ))} {D : ℕ} {sched : List (List ℕ)}
    (hx : bitDecode (α := JobShopSchedulingInstance) x = some (2, jobs, D))
    (hw : bitDecode (α := List (List ℕ)) w = some sched)
    (hlen : sched.length = jobs.length)
    (hrows : ∀ j : Fin jobs.length, (sched.getD j.1 []).length = (jobs.get j).length) :
    ProcCheck.procCheck wantTwo x w = true ↔
      (collectJobs (ProcCheck.procTarget wantTwo) jobs sched []).Pairwise Pairwise.sepPair := by
  rw [decode_instance] at hx
  unfold ProcCheck.procCheck
  cases hu₁ : undelimit x with
  | none => rw [hu₁] at hx; cases hx
  | some pr₁ =>
    obtain ⟨M, R⟩ := pr₁
    rw [hu₁] at hx
    dsimp only at hx ⊢
    cases hu₂ : undelimit R with
    | none => rw [hu₂] at hx; cases hx
    | some pr₂ =>
      obtain ⟨Jp, E⟩ := pr₂
      rw [hu₂] at hx
      dsimp only at hx ⊢
      cases hJ : bitDecode (α := List (List (ℕ × ℕ))) Jp with
      | none => rw [hJ] at hx; cases hx
      | some jobs' =>
        rw [hJ] at hx
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨-, rfl, -⟩ := hx
        have he : ProcCheck.extractJobs wantTwo Jp w [] =
            some (Pairwise.encodeTasks
              (collectJobs (ProcCheck.procTarget wantTwo) jobs' sched [])) :=
          extractJobs_of_decoded wantTwo jobs' sched Jp w [] hJ hw hlen hrows
        rw [he]
        exact Pairwise.outerPairs_encodeTasks _

private theorem collectRow_reverse (p : ℕ) :
    ∀ (job : List (ℕ × ℕ)) (srow : List ℕ), srow.length = job.length →
      (collectRow p job srow []).reverse =
        ((List.ofFn fun k : Fin job.length => (job.get k, srow.getD k.1 0)).filter
          (fun x => decide (x.1.2 = p))).map (fun x => (x.1.1, x.2)) := by
  intro job
  induction job with
  | nil => intro srow _; simp [collectRow]
  | cons tp ts ih =>
    obtain ⟨l, pr⟩ := tp
    intro srow hlen
    cases srow with
    | nil => simp at hlen
    | cons s ss =>
      simp only [collectRow]
      rw [collectRow_append p ts ss, List.reverse_append, ih ss (by simpa using hlen),
        List.ofFn_succ, List.filter_cons]
      by_cases h : pr = p
      · simp [h]
      · simp [h]

private def allTasks (i : JobShopSchedulingInstance) : List (Task i) :=
  (List.ofFn fun j : Fin i.2.1.length =>
    List.ofFn fun k : Fin (i.2.1.get j).length => (⟨j, k⟩ : Task i)).flatten

private theorem mem_allTasks (i : JobShopSchedulingInstance) (t : Task i) :
    t ∈ allTasks i := by
  simp only [allTasks, List.mem_flatten, List.mem_ofFn]
  refine ⟨_, ⟨t.1, rfl⟩, ?_⟩
  exact List.mem_ofFn.mpr ⟨t.2, rfl⟩

private theorem allTasks_nodup (i : JobShopSchedulingInstance) : (allTasks i).Nodup := by
  rw [allTasks, List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    simp only [List.mem_ofFn] at hl
    obtain ⟨j, rfl⟩ := hl
    exact List.nodup_ofFn.mpr fun a b h => by cases h; rfl
  · rw [List.pairwise_ofFn]
    intro j₁ j₂ hlt x hx hy
    simp only [List.mem_ofFn] at hx hy
    obtain ⟨k₁, rfl⟩ := hx
    obtain ⟨k₂, heq⟩ := hy
    have : j₂ = j₁ := congrArg Sigma.fst heq
    exact ne_of_lt hlt this.symm

private theorem collectJobs_reverse (m D p : ℕ) :
    ∀ (jobs : List (List (ℕ × ℕ))) (sched : List (List ℕ)),
      sched.length = jobs.length →
      (∀ j : Fin jobs.length, (sched.getD j.1 []).length = (jobs.get j).length) →
      (collectJobs p jobs sched []).reverse =
        ((allTasks (m, jobs, D)).filter
          (fun t => decide (taskProcessor (m, jobs, D) t = p))).map
          (fun t => (taskLength (m, jobs, D) t, (sched.getD t.1.1 []).getD t.2.1 0)) := by
  intro jobs
  induction jobs with
  | nil => intro sched _ _; simp [collectJobs, allTasks]
  | cons job jobs ih =>
    intro sched hlen hrows
    cases sched with
    | nil => simp at hlen
    | cons srow sched =>
      simp only [collectJobs]
      rw [collectJobs_append p jobs sched, List.reverse_append]
      have h0 : srow.length = job.length := by simpa using hrows ⟨0, by simp⟩
      have hrow := collectRow_reverse p job srow h0
      have htail := ih sched (by simpa using hlen)
        (fun j => by simpa using hrows ⟨j.1 + 1, by simp [j.isLt]⟩)
      rw [hrow, htail]
      simp only [allTasks, List.ofFn_succ, List.flatten_cons, List.filter_append, List.map_append]
      congr 1
      · simp only [List.ofFn_eq_map, List.filter_map, List.map_map]
        rfl
      · have hstep : (List.ofFn fun i : Fin jobs.length =>
            List.ofFn fun k : Fin ((job :: jobs).get i.succ).length =>
              (⟨i.succ, k⟩ : Task (m, job :: jobs, D))).flatten =
            (allTasks (m, jobs, D)).map fun t => ⟨t.1.succ, t.2⟩ := by
          simp only [allTasks, List.map_flatten, List.map_ofFn]
          congr 1
          congr 1
          funext j
          simp only [Function.comp_def, List.map_ofFn]
          rfl
        rw [hstep, List.filter_map, List.map_map]
        rfl

private theorem pairwise_reverse_symm {α : Type} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) (l : List α) :
    l.reverse.Pairwise R ↔ l.Pairwise R := by
  rw [List.pairwise_reverse]
  exact ⟨fun h => h.imp fun {x y} => hsym y x, fun h => h.imp fun {x y} => hsym x y⟩

private theorem pairwise_map_filter_iff {α β : Type} {L : List α} (hnd : L.Nodup)
    (hmem : ∀ a, a ∈ L) (P : α → Bool) (f : α → β) {R : β → β → Prop}
    (hsym : ∀ x y, R x y → R y x) :
    ((L.filter P).map f).Pairwise R ↔
      ∀ a b, a ≠ b → P a = true → P b = true → R (f a) (f b) := by
  have hnd' : (L.filter P).Nodup := hnd.filter P
  rw [List.pairwise_map]
  have aux : ∀ (M : List α), M.Nodup →
      (M.Pairwise (fun a b => R (f a) (f b)) ↔
        ∀ a ∈ M, ∀ b ∈ M, a ≠ b → R (f a) (f b)) := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hndM
      obtain ⟨hx, hndxs⟩ := List.nodup_cons.mp hndM
      rw [List.pairwise_cons, ih hndxs]
      constructor
      · rintro ⟨h1, h2⟩ a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with hbx | hb'
        · exact absurd hbx.symm hab
        · exact h1 b hb'
        · subst hbx; exact hsym _ _ (h1 a ha')
        · exact h2 a ha' b hb' hab
      · intro hall
        exact ⟨fun b hb => hall x (by simp) b (by simp [hb]) (fun h => hx (h ▸ hb)),
          fun a ha b hb hab => hall a (by simp [ha]) b (by simp [hb]) hab⟩
  rw [aux _ hnd']
  simp only [List.mem_filter, hmem, true_and]
  constructor
  · intro h a b hab ha hb; exact h a ha b hb hab
  · intro h a ha b hb hab; exact h a b hab ha hb

private theorem sepPair_iff_schedule (a la b lb : ℕ) :
    Pairwise.sepPair (la, a) (lb, b) ↔
      a ≠ b ∧ (a < b → a + la ≤ b) ∧ (b < a → b + lb ≤ a) := by
  simp only [Pairwise.sepPair]
  omega

private theorem start_le_deadline (i : JobShopSchedulingInstance) (σ : Task i → ℕ)
    (hprec : ∀ j (k k' : Fin (i.2.1.get j).length), k'.1 = k.1 + 1 →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    (hdead : ∀ j (k : Fin (i.2.1.get j).length), k.1 + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2)
    (t : Task i) : σ t ≤ i.2.2 := by
  obtain ⟨j, k⟩ := t
  suffices ∀ d (k : Fin (i.2.1.get j).length), (i.2.1.get j).length - 1 - k.1 = d →
      σ ⟨j, k⟩ ≤ i.2.2 by
    exact this _ k rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    have hlast : k.1 + 1 = (i.2.1.get j).length := by have := k.isLt; omega
    have := hdead j k hlast
    omega
  | succ d ih =>
    intro k hk
    have hlt : k.1 + 1 < (i.2.1.get j).length := by have := k.isLt; omega
    let k' : Fin (i.2.1.get j).length := ⟨k.1 + 1, hlt⟩
    have h1 := hprec j k k' rfl
    have h2 := ih k' (by change (i.2.1.get j).length - 1 - (k.1 + 1) = d; omega)
    omega

private theorem deadline_size_le {x : List Bool} {m D : ℕ} {jobs : List (List (ℕ × ℕ))}
    (h : bitDecode (α := JobShopSchedulingInstance) x = some (m, jobs, D)) :
    D.size ≤ x.length := by
  obtain ⟨M, R, rfl, -, hR⟩ := decoded_pair_parts h
  obtain ⟨Jp, E, rfl, -, hE⟩ := decoded_pair_parts hR
  have hn : decodeNat E = D := Option.some.inj hE
  have hl := length_normalizeNat_le E
  rw [normalizeNat_eq_encode_decode, hn, BinaryNatEncoding.length_encodeNat] at hl
  simp only [List.length_append, length_delimit]
  omega

private theorem sched_encode_length_le (ss : List (List ℕ)) (m : ℕ)
    (h₃ : ∀ s ∈ ss, s.length ≤ 3) (hs : ∀ s ∈ ss, ∀ t ∈ s, t.size ≤ m) :
    (bitEncode ss).length ≤ ss.length * (12 * m + 7) := by
  induction ss with
  | nil => change 0 ≤ 0 * _; simp
  | cons s ss ih =>
    have hs₁ := list_nat_encode_length_le s m (hs s (by simp))
    have hlen := h₃ s (by simp)
    have hmul : s.length * (2 * m + 1) ≤ 3 * (2 * m + 1) := Nat.mul_le_mul_right _ hlen
    have hs₂ := ih (fun r hr => h₃ r (by simp [hr])) (fun r hr => hs r (by simp [hr]))
    change (delimit (bitEncode s) ++ bitEncode ss).length ≤ _
    simp only [List.length_append, List.length_cons, length_delimit, Nat.add_mul]
    omega

private def verify (q : List Bool × List Bool) : Bool :=
  (LocalCheck.localCheck q.1 q.2 && ProcCheck.procCheck false q.1 q.2) &&
    ProcCheck.procCheck true q.1 q.2

private theorem isPolyTime_verify : ComplexityTheory.IsPolyTime verify :=
  StreamScan.polyCombinePair
    (StreamScan.polyCombinePair LocalCheck.isPolyTime_localCheck
      (ProcCheck.isPolyTime_procCheck false))
    (ProcCheck.isPolyTime_procCheck true)

private theorem dec_iff_verify (x : List Bool) :
    twoProcessorJobShopThreeTasksDec x = true ↔
      ∃ w : List Bool, w.length ≤ x.length * (12 * x.length + 7) ∧ verify (x, w) = true := by
  classical
  constructor
  · intro hx
    cases hd : bitDecode (α := JobShopSchedulingInstance) x with
    | none => simp [twoProcessorJobShopThreeTasksDec, hd] at hx
    | some i =>
      simp only [twoProcessorJobShopThreeTasksDec, hd, decide_eq_true_eq] at hx
      obtain ⟨hwf, hfeas⟩ := hx
      obtain ⟨⟨hmPos, hne, hproc, hchain, hD⟩, hm2, hlen3⟩ := hwf
      obtain ⟨m, jobs, D⟩ := i
      dsimp only at hmPos hne hproc hchain hD hm2 hlen3
      subst hm2
      obtain ⟨σ, hinj, hsep, hprec, hdead⟩ := hfeas
      let sched : List (List ℕ) :=
        List.ofFn fun j : Fin jobs.length =>
          List.ofFn fun k : Fin (jobs.get j).length => σ ⟨j, k⟩
      refine ⟨bitEncode sched, ?_, ?_⟩
      · have hds := deadline_size_le hd
        have hjl : jobs.length ≤ x.length := decoded_middle_list_length_le hd
        have hschedLen : sched.length = jobs.length := by simp [sched]
        have hrow3 : ∀ r ∈ sched, r.length ≤ 3 := by
          intro r hr
          simp only [sched, List.mem_ofFn] at hr
          obtain ⟨j, rfl⟩ := hr
          simpa using hlen3 (jobs.get j) (List.get_mem _ _)
        have hsz : ∀ r ∈ sched, ∀ t ∈ r, t.size ≤ x.length := by
          intro r hr t ht
          simp only [sched, List.mem_ofFn] at hr
          obtain ⟨j, rfl⟩ := hr
          simp only [List.mem_ofFn] at ht
          obtain ⟨k, rfl⟩ := ht
          exact (Nat.size_le_size (start_le_deadline _ σ hprec hdead ⟨j, k⟩)).trans hds
        exact (sched_encode_length_le sched x.length hrow3 hsz).trans
          (by rw [hschedLen]; exact Nat.mul_le_mul_right _ hjl)
      · have hschedLen : sched.length = jobs.length := by simp [sched]
        have hgetD (j : Fin jobs.length) (k : Fin (jobs.get j).length) :
            (sched.getD j.1 []).getD k.1 0 = σ ⟨j, k⟩ := by
          simp [sched, j.isLt]
        have hrowLen (j : Fin jobs.length) : (sched.getD j.1 []).length = (jobs.get j).length := by
          simp [sched, j.isLt]
        have hlocD : localJobsD D jobs sched = true := by
          rw [localJobsD_iff]
          refine ⟨hschedLen, fun j => ?_⟩
          rw [localRowD_iff]
          have hmem := List.get_mem jobs j
          refine ⟨hne _ hmem, hlen3 _ hmem, hrowLen j, hproc _ hmem, hchain _ hmem,
            fun k k' hk => ?_, fun k hk => ?_⟩
          · rw [hgetD j k, hgetD j k']
            exact hprec j k k' hk
          · rw [hgetD j k]
            exact hdead j k hk
        have hloc : LocalCheck.localCheck x (bitEncode sched) = true :=
          (localCheck_iff x (bitEncode sched)).mpr
            ⟨jobs, D, sched, hd, bitDecode_bitEncode sched, hD, hlocD⟩
        have hprocCheck (wantTwo : Bool) :
            ProcCheck.procCheck wantTwo x (bitEncode sched) = true := by
          rw [procCheck_of_decoded wantTwo hd (bitDecode_bitEncode sched) hschedLen hrowLen]
          have hrev := collectJobs_reverse 2 D (ProcCheck.procTarget wantTwo) jobs sched
            hschedLen hrowLen
          rw [← pairwise_reverse_symm (fun _ _ => Pairwise.sepPair_symm), hrev]
          rw [pairwise_map_filter_iff (allTasks_nodup _) (mem_allTasks _) _ _
            (fun _ _ => Pairwise.sepPair_symm)]
          intro t t' hne' ht ht'
          simp only [decide_eq_true_eq] at ht ht'
          rw [hgetD t.1 t.2, hgetD t'.1 t'.2, sepPair_iff_schedule]
          have heqP : taskProcessor (2, jobs, D) t = taskProcessor (2, jobs, D) t' :=
            ht.trans ht'.symm
          exact ⟨fun he => hne' (hinj t t' heqP he),
            fun hlt => hsep t' t heqP.symm hlt,
            fun hlt => hsep t t' heqP hlt⟩
        simp only [verify, Bool.and_eq_true]
        exact ⟨⟨hloc, hprocCheck false⟩, hprocCheck true⟩
  · rintro ⟨w, -, hv⟩
    simp only [verify, Bool.and_eq_true] at hv
    obtain ⟨⟨hloc, hp1⟩, hp2⟩ := hv
    obtain ⟨jobs, D, sched, hd, hw, hD, hlocD⟩ := (localCheck_iff x w).mp hloc
    rw [localJobsD_iff] at hlocD
    obtain ⟨hschedLen, hrowsD⟩ := hlocD
    have hrowLen (j : Fin jobs.length) : (sched.getD j.1 []).length = (jobs.get j).length :=
      ((localRowD_iff D (jobs.get j) (sched.getD j.1 [])).mp (hrowsD j)).2.2.1
    rw [procCheck_of_decoded false hd hw hschedLen hrowLen] at hp1
    rw [procCheck_of_decoded true hd hw hschedLen hrowLen] at hp2
    have hpAll (wantTwo : Bool) :
        ∀ t t' : Task (2, jobs, D), t ≠ t' →
          taskProcessor (2, jobs, D) t = ProcCheck.procTarget wantTwo →
          taskProcessor (2, jobs, D) t' = ProcCheck.procTarget wantTwo →
          Pairwise.sepPair
            (taskLength (2, jobs, D) t, (sched.getD t.1.1 []).getD t.2.1 0)
            (taskLength (2, jobs, D) t', (sched.getD t'.1.1 []).getD t'.2.1 0) := by
      have hp : (collectJobs (ProcCheck.procTarget wantTwo) jobs sched []).Pairwise
          Pairwise.sepPair := by cases wantTwo <;> assumption
      rw [← pairwise_reverse_symm (fun _ _ => Pairwise.sepPair_symm),
        collectJobs_reverse 2 D (ProcCheck.procTarget wantTwo) jobs sched hschedLen hrowLen,
        pairwise_map_filter_iff (allTasks_nodup _) (mem_allTasks _) _ _
          (fun _ _ => Pairwise.sepPair_symm)] at hp
      intro t t' hne' ht ht'
      exact hp t t' hne' (by simp [ht]) (by simp [ht'])
    simp only [twoProcessorJobShopThreeTasksDec, hd, decide_eq_true_eq]
    have hwf : WellFormed (2, jobs, D) := by
      refine ⟨⟨Nat.zero_lt_two, ?_, ?_, ?_, hD⟩, rfl, ?_⟩
      · intro job hmem
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
        exact ((localRowD_iff D _ _).mp (hrowsD j)).1
      · intro job hmem t ht
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
        exact ((localRowD_iff D _ _).mp (hrowsD j)).2.2.2.1 t ht
      · intro job hmem
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
        exact ((localRowD_iff D _ _).mp (hrowsD j)).2.2.2.2.1
      · intro job hmem
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
        exact ((localRowD_iff D _ _).mp (hrowsD j)).2.1
    refine ⟨hwf, fun t => (sched.getD t.1.1 []).getD t.2.1 0, ?_, ?_, ?_, ?_⟩
    · intro t t' heqP heqS
      by_contra hne'
      have hpr := hwf.1.2.2.1 (jobs.get t.1) (List.get_mem _ _)
        ((jobs.get t.1).get t.2) (List.get_mem _ _)
      have hsep : Pairwise.sepPair
          (taskLength (2, jobs, D) t, (sched.getD t.1.1 []).getD t.2.1 0)
          (taskLength (2, jobs, D) t', (sched.getD t'.1.1 []).getD t'.2.1 0) := by
        have hp12 : taskProcessor (2, jobs, D) t = 1 ∨ taskProcessor (2, jobs, D) t = 2 := by
          change ((jobs.get t.1).get t.2).2 = 1 ∨ ((jobs.get t.1).get t.2).2 = 2
          omega
        rcases hp12 with h1 | h2
        · exact hpAll false t t' hne' h1 (heqP.symm.trans h1)
        · exact hpAll true t t' hne' h2 (heqP.symm.trans h2)
      exact ((sepPair_iff_schedule _ _ _ _).mp hsep).1 heqS
    · intro t t' heqP hlt
      have hne' : t ≠ t' := fun he => by subst he; exact lt_irrefl _ hlt
      have hpr := hwf.1.2.2.1 (jobs.get t.1) (List.get_mem _ _)
        ((jobs.get t.1).get t.2) (List.get_mem _ _)
      have hsep : Pairwise.sepPair
          (taskLength (2, jobs, D) t, (sched.getD t.1.1 []).getD t.2.1 0)
          (taskLength (2, jobs, D) t', (sched.getD t'.1.1 []).getD t'.2.1 0) := by
        have hp12 : taskProcessor (2, jobs, D) t = 1 ∨ taskProcessor (2, jobs, D) t = 2 := by
          change ((jobs.get t.1).get t.2).2 = 1 ∨ ((jobs.get t.1).get t.2).2 = 2
          omega
        rcases hp12 with h1 | h2
        · exact hpAll false t t' hne' h1 (heqP.symm.trans h1)
        · exact hpAll true t t' hne' h2 (heqP.symm.trans h2)
      exact ((sepPair_iff_schedule _ _ _ _).mp hsep).2.2 hlt
    · intro j k k' hk
      exact ((localRowD_iff D _ _).mp (hrowsD j)).2.2.2.2.2.1 k k' hk
    · intro j k hk
      exact ((localRowD_iff D _ _).mp (hrowsD j)).2.2.2.2.2.2 k hk

end Correctness

end Membership

/-- **JOB-SHOP SCHEDULING with two processors and at most three tasks per job belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorJobShopThreeTasks_mem_NP :
    twoProcessorJobShopThreeTasksDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 12 * Polynomial.X + Polynomial.C 7),
    Membership.verify, Membership.isPolyTime_verify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_C]
  exact Membership.dec_iff_verify x

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks
