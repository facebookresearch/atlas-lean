/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.KeepOrder
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Bounded binary-to-unary conversion on Bool stacks

A unary fuel stack fixes the range `[0,n)`. The machine compares a canonical binary counter
against the intact key, increments only the counter, and emits one unary bit per increment.
The scan does not depend on the decoded magnitude of an out-of-range key.
-/

namespace Cslib.Complexity.BoundedBinaryCursor

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.DensestKSubgraph.Internal
open MetaMathlibExt.BinaryNatEncoding

/- Unary fuel, unary count, and comparison workspace. -/
inductive K | fuel | count | order (k : KeepOrder.K)
  deriving DecidableEq, Fintype

/- Compare, advance counter, or clean the workspace before reporting the result. -/
inductive Lab | loop | cmp (l : KeepOrder.Lab) | bump | inc | back | clean (found : Bool)
  | done (found : Bool)
  deriving DecidableEq, Fintype

/- Binary key stack, preserved even when out of range. -/
abbrev keyStack : K := .order (.word .b)

/- Binary counter stack. -/
abbrev counterStack : K := .order (.word .a)

/- The counter increment borrows the already empty comparison temporary stack. -/
abbrev scratchStack : K := .order .temp

/- Comparison's private stacks. -/
def cmpEmb : SEmb (fun _ : KeepOrder.K => Bool) (fun _ : K => Bool) where
  e := .order
  inj _ _ h := K.order.inj h
  ι _ := Equiv.refl Bool

/- Equality exits the bounded scan; inequality advances one position. -/
def cmpLabel : KeepOrder.Lab → Lab
  | .done .eq => .clean true
  | .done .lt | .done .gt => .bump
  | l => .cmp l

/- Failure also clears the partial unary count. -/
def cleanKeys (found : Bool) : List K :=
  if found then [.fuel, counterStack] else [.fuel, counterStack, .count]

/- The bounded scan begins at `.loop` with an empty counter and unary count. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .loop => .peek .fuel (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .cmp (.copy .a)) (.goto fun _ => .clean false)
  | .cmp l => mapS cmpEmb cmpLabel (KeepOrder.prog l)
  | .bump => .pop .fuel (fun s _ => s) <| .push .count (fun _ => true) <| .goto fun _ => .inc
  | .inc => ClosestBinarySucc.carry counterStack scratchStack .inc .back
  | .back => moveB scratchStack counterStack some id .back .loop
  | .clean found => cleanS (cleanKeys found) (.clean found) (.done found)
  | .done _ => .halt

private theorem embeds_cmp : Embeds cmpEmb cmpLabel KeepOrder.prog prog := by
  intro l
  cases l with
  | done o => exact .inr rfl
  | copy | restore | cmp => exact .inl rfl

/- Exact raw workspace; all comparator auxiliaries are empty. -/
def layout (fuel counter key count : List Bool) : K → List Bool
  | .fuel => fuel
  | .count => count
  | .order k => KeepOrder.st counter key [] [] k

/- Ready layout: the key is the sole binary word, and the unary size bounds the scan. -/
def input (n key : ℕ) : K → List Bool := layout (List.replicate n true) [] (encodeNat key) []

/- Final layout: the preserved key and, on success, the resulting unary index. -/
def result (key : ℕ) (found : Bool) : K → List Bool :=
  layout [] [] (encodeNat key) (if found then List.replicate key true else [])

/- One comparison-and-increment round, in terms of the degree and key bit length. -/
def roundTime (bound keyBits : ℕ) : ℕ := 5 * bound + 3 * keyBits + 9

/- Overall time, including the final workspace cleanup. -/
def time (n keyBits : ℕ) : ℕ := n * roundTime n keyBits + n + 2

/- The size of a binary counter never exceeds the ambient unary bound. -/
theorem size_le_of_le {j n : ℕ} (h : j ≤ n) : j.size ≤ n :=
  Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)

private theorem compare_run (fuel count : List Bool) (c key : ℕ) (v : Bool) :
    ∃ w, RunLe prog (3 * (c.size + key.size) + 5)
      ⟨some (.cmp (.copy .a)), v, layout fuel (encodeNat c) (encodeNat key) count⟩
      ⟨some (cmpLabel (.done (compare c key))), w,
        layout fuel (encodeNat c) (encodeNat key) count⟩ := by
  obtain ⟨w, hr⟩ := KeepOrder.run c key v
  have h : Agree cmpEmb (KeepOrder.st (encodeNat c) (encodeNat key) [] [])
      (layout fuel (encodeNat c) (encodeNat key) count) := by
    intro k
    exact (List.map_id _).symm
  exact ⟨w, ClosestValidityTools.embed_to embeds_cmp hr h h (fun _ _ => rfl)⟩

private theorem clean_run (fuel : List Bool) (c key m : ℕ) (found v : Bool)
    (hf : fuel.length ≤ m) (hc : c ≤ m) :
    RunLe prog (m + 1)
      ⟨some (.clean found), v, layout fuel (encodeNat c) (encodeNat key) (List.replicate c true)⟩
      ⟨some (.done found), false,
        layout [] [] (encodeNat key) (if found then List.replicate c true else [])⟩ := by
  let S := layout fuel (encodeNat c) (encodeNat key) (List.replicate c true)
  have hS (k : K) (hk : k ∈ cleanKeys found) : (S k).length ≤ m := by
    have hc' := size_le_of_le hc
    cases found <;> cases k with
    | fuel => simpa [S, layout] using hf
    | count => simpa [S, layout] using hc
    | order k =>
      have he : k = .word .a := by simpa [cleanKeys] using hk
      subst k
      simpa [S, layout, KeepOrder.st] using hc'
  have hClean := MetaMathlibExt.TM2Program.clean_run (M := prog) (self := .clean found)
    (next := .done found) rfl (by cases found <;> decide) m v S hS
  have he : (fun k => if k ∈ cleanKeys found then [] else S k) =
      layout [] [] (encodeNat key) (if found then List.replicate c true else []) := by
    funext k
    cases found <;> cases k with
    | fuel | count => simp [cleanKeys, layout, S]
    | order k => cases k with
      | temp => simp [cleanKeys, layout, S, KeepOrder.st]
      | work s => cases s <;> simp [cleanKeys, layout, S, KeepOrder.st]
      | word s => cases s <;> simp [cleanKeys, layout, S, KeepOrder.st]
  rwa [he] at hClean

private theorem bump_run (n c key : ℕ) (v : Bool) :
    Run prog 1
      ⟨some .bump, v,
        layout (List.replicate (n + 1) true) (encodeNat c) (encodeNat key) (List.replicate c true)⟩
      ⟨some .inc, v,
        layout (List.replicate n true) (encodeNat c) (encodeNat key)
          (List.replicate (c + 1) true)⟩ := by
  apply Run.single
  simp only [prog, TM2.stepAux, layout, List.replicate_succ, List.tail_cons]
  congr 1
  funext k
  cases k <;> rfl

private theorem inc_run (n c key : ℕ) (v : Bool) :
    ∃ w, RunLe prog (2 * c.size + 2)
      ⟨some .inc, v,
        layout (List.replicate n true) (encodeNat c) (encodeNat key)
          (List.replicate (c + 1) true)⟩
      ⟨some .loop, w,
        layout (List.replicate n true) (encodeNat (c + 1)) (encodeNat key)
          (List.replicate (c + 1) true)⟩ := by
  let S := layout (List.replicate n true) (encodeNat c) (encodeNat key)
    (List.replicate (c + 1) true)
  obtain ⟨w, hr⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := counterStack)
    (t := scratchStack) (self := .inc) (back := .back) (next := .loop)
    rfl rfl (by decide) S v rfl c rfl
  have he : update S counterStack (encodeNat (c + 1)) =
      layout (List.replicate n true) (encodeNat (c + 1)) (encodeNat key)
        (List.replicate (c + 1) true) := by
    funext k
    cases k with
    | fuel | count => rfl
    | order k => cases k with
      | temp => rfl
      | work s => cases s <;> rfl
      | word s => cases s <;> rfl
  exact ⟨w, by simpa [he] using hr⟩

private theorem scan_run (key bound : ℕ) : ∀ (n c : ℕ) (v : Bool), c + n ≤ bound → c ≤ key →
    RunLe prog (n * roundTime bound key.size + bound + 2)
      ⟨some .loop, v,
        layout (List.replicate n true) (encodeNat c) (encodeNat key) (List.replicate c true)⟩
      ⟨some (.done (decide (key < c + n))), false, result key (decide (key < c + n))⟩ := by
  intro n
  induction n with
  | zero =>
    intro c v hb hk
    have hn : ¬ key < c := by omega
    have r₀ : Run prog 1
        ⟨some .loop, v, layout [] (encodeNat c) (encodeNat key) (List.replicate c true)⟩
        ⟨some (.clean false), false,
          layout [] (encodeNat c) (encodeNat key) (List.replicate c true)⟩ := Run.single rfl
    have rc := clean_run [] c key bound false false (by simp) (by omega)
    have hr := ((r₀.le le_rfl).trans rc).mono (show 1 + (bound + 1) ≤ bound + 2 by omega)
    simpa [hn, result] using hr
  | succ n ih =>
    intro c v hb hk
    let S := layout (List.replicate (n + 1) true) (encodeNat c) (encodeNat key)
      (List.replicate c true)
    have r₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some (.cmp (.copy .a)), true, S⟩ := Run.single rfl
    obtain ⟨w, rCmp⟩ := compare_run (List.replicate (n + 1) true) (List.replicate c true) c key true
    have hSize := size_le_of_le (show c ≤ bound by omega)
    by_cases he : c = key
    · subst c
      have hf : key < key + (n + 1) := by omega
      rw [show compare key key = .eq by simp] at rCmp
      have rc := clean_run (List.replicate (n + 1) true) key key bound true w
        (by simp; omega) (by omega)
      have hr := ((r₀.le le_rfl).trans rCmp).trans rc
      simp only [hf, decide_true]
      refine hr.mono ?_
      simp only [Nat.add_mul, Nat.one_mul, roundTime]
      omega
    · have hc : compare c key = .lt := compare_lt_iff_lt.mpr (by omega)
      rw [hc] at rCmp
      obtain ⟨w', rInc⟩ := inc_run n c key w
      have rStep := (((r₀.le le_rfl).trans rCmp).trans ((bump_run n c key w).le le_rfl)).trans rInc
      have rRest := ih (c + 1) w' (by omega) (by omega)
      have heq : c + 1 + n = c + (n + 1) := by omega
      rw [heq] at rRest
      refine (rStep.trans rRest).mono ?_
      simp only [Nat.add_mul, Nat.one_mul, roundTime]
      omega

/- Bounded binary-to-unary conversion. The key is unchanged on both exits. It need not
be less than `n`: an out-of-range canonical key is rejected using exactly the same bound,
which depends on key bit length and never on the numeric value of an out-of-range key. -/
theorem run (n key : ℕ) (v : Bool) :
    RunLe prog (time n key.size) ⟨some .loop, v, input n key⟩
      ⟨some (.done (decide (key < n))), false, result key (decide (key < n))⟩ := by
  have hz : encodeNat 0 = [] := rfl
  simpa only [time, input, hz, Nat.zero_add, List.replicate_zero] using
    scan_run key n n 0 v (by simp) (Nat.zero_le key)

end Cslib.Complexity.BoundedBinaryCursor
