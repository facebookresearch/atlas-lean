/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.KeepOrder
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Parameter clock for the closest-permutation search

Unlike a letter or an index, the threshold is the parameter in the time
bound. Here it is safe to spend time polynomial in its value. The binary
word is preserved, and no unvalidated instance data reaches this component.
-/

namespace Cslib.Complexity.ClosestBudgetClock

open Function Turing Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.DensestKSubgraph.Internal MetaMathlibExt.BinaryNatEncoding

inductive K | out | order (k : KeepOrder.K)
  deriving DecidableEq, Fintype

inductive Lab | cmp (l : KeepOrder.Lab) | bump | inc | back | clean | done
  deriving DecidableEq, Fintype

abbrev keyStack : K := .order (.word .b)
abbrev counterStack : K := .order (.word .a)
abbrev scratchStack : K := .order .temp

def cmpEmb : SEmb (fun _ : KeepOrder.K => Bool) (fun _ : K => Bool) where
  e := .order
  inj _ _ h := K.order.inj h
  ι _ := Equiv.refl Bool

def cmpLabel : KeepOrder.Lab → Lab
  | .done .lt => .bump
  | .done .eq | .done .gt => .clean
  | l => .cmp l

abbrev start : Lab := .cmp (.copy .a)

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .cmp l => mapS cmpEmb cmpLabel (KeepOrder.prog l)
  | .bump => .push .out (fun _ => true) <| .goto fun _ => .inc
  | .inc => ClosestBinarySucc.carry counterStack scratchStack .inc .back
  | .back => moveB scratchStack counterStack some id .back start
  | .clean => cleanS [counterStack] .clean .done
  | .done => .halt

private theorem embeds_cmp : Embeds cmpEmb cmpLabel KeepOrder.prog prog := by
  intro l
  cases l with
  | done o => cases o <;> exact .inr rfl
  | copy | restore | cmp => exact .inl rfl

def layout (counter key output : List Bool) : K → List Bool
  | .out => output
  | .order k => KeepOrder.st counter key [] [] k

def initial (d : ℕ) (suffix : List Bool) : K → List Bool := layout [] (encodeNat d) suffix

def output (d : ℕ) (suffix : List Bool) : K → List Bool :=
  layout [] (encodeNat d) (List.replicate d true ++ suffix)

def time (d : ℕ) : ℕ := (d+1) * (9*d+10)

private theorem compare_run (c d : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (3 * (c.size + d.size) + 5)
      ⟨some start, v, layout (encodeNat c) (encodeNat d) out⟩
      ⟨some (cmpLabel (.done (compare c d))), w, layout (encodeNat c) (encodeNat d) out⟩ := by
  obtain ⟨w, hr⟩ := KeepOrder.run c d v
  have h : Agree cmpEmb (KeepOrder.st (encodeNat c) (encodeNat d) [] [])
      (layout (encodeNat c) (encodeNat d) out) := by
    intro k
    exact (List.map_id _).symm
  exact ⟨w, ClosestValidityTools.embed_to embeds_cmp hr h h (fun _ _ => rfl)⟩

private theorem advance_run (c d : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (2*c.size+3)
      ⟨some .bump, v, layout (encodeNat c) (encodeNat d) out⟩
      ⟨some start, w, layout (encodeNat (c+1)) (encodeNat d) (true :: out)⟩ := by
  let S := layout (encodeNat c) (encodeNat d) (true :: out)
  have h : Run prog 1 ⟨some .bump, v, layout (encodeNat c) (encodeNat d) out⟩
      ⟨some .inc, v, S⟩ := by
    apply Run.single
    simp only [prog,TM2.stepAux,S]
    congr 1
    funext k
    cases k <;> rfl
  obtain ⟨w, hr⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := counterStack)
    (t := scratchStack) (self := .inc) (back := .back) (next := start)
    rfl rfl (by decide) S v rfl c rfl
  have he : update S counterStack (encodeNat (c+1)) = layout (encodeNat (c+1)) (encodeNat d) (true
    :: out) := by
    funext k
    cases k with
    | out => rfl
    | order j => cases j with
      | temp => rfl
      | work side => cases side <;> rfl
      | word side => cases side <;> rfl
  rw [he] at hr
  exact ⟨w, ((h.le le_rfl).trans hr).mono (by omega)⟩

private theorem iterate_run (d : ℕ) (suffix : List Bool) : ∀ (r c : ℕ) (v : Bool), c+r=d →
    RunLe prog ((r+1)*(9*d+10))
      ⟨some start, v, layout (encodeNat c) (encodeNat d) (List.replicate c true ++ suffix)⟩
      ⟨some .done, false, output d suffix⟩ := by
  intro r
  induction r with
  | zero =>
    intro c v hc
    have hcd : c=d := by omega
    subst c
    obtain ⟨w, hr⟩ := compare_run d d (List.replicate d true ++ suffix) v
    rw [show compare d d = .eq by simp] at hr
    let S := layout (encodeNat d) (encodeNat d) (List.replicate d true ++ suffix)
    have h := ClosestValidityTools.clear_run (M := prog) (a := counterStack)
      (self := .clean) (next := .done) rfl S w
    have he : update S counterStack [] = output d suffix := by
      funext k
      cases k with
      | out => rfl
      | order j => cases j with
        | temp => rfl
        | work side => cases side <;> rfl
        | word side => cases side <;> rfl
    rw [he] at h
    have hd : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
    have hs : (S counterStack).length ≤ d := by
      rw [show S counterStack = encodeNat d from rfl, length_encodeNat]
      exact hd
    exact (hr.trans h).mono (by
      simp only [Nat.zero_add,Nat.one_mul]
      omega)
  | succ r ih =>
    intro c v hc
    obtain ⟨w, hr⟩ := compare_run c d (List.replicate c true ++ suffix) v
    rw [show compare c d = .lt from compare_lt_iff_lt.mpr (by omega)] at hr
    obtain ⟨z, ha⟩ := advance_run c d (List.replicate c true ++ suffix) w
    have hRest := ih (c+1) z (by omega)
    simp only [List.replicate_succ,List.cons_append] at hRest
    have ht : d < 2^d := Nat.lt_two_pow_self
    have hcs : c.size ≤ d := Nat.size_le.mpr ((show c ≤ d by omega).trans_lt ht)
    have hds : d.size ≤ d := Nat.size_le.mpr ht
    exact ((hr.trans ha).trans hRest).mono (by
      simp only [Nat.add_mul,Nat.one_mul]
      omega)

/- The preserved canonical binary threshold is expanded to a unary clock. -/
theorem run (d : ℕ) (suffix : List Bool) (v : Bool) :
    RunLe prog (time d) ⟨some start, v, initial d suffix⟩
      ⟨some .done, false, output d suffix⟩ := by
  simpa only [time,initial,show encodeNat 0 = [] from rfl,List.replicate_zero,List.nil_append]
    using iterate_run d suffix d 0 v (Nat.zero_add d)

/- Embed the clock in a caller without disturbing the other tapes. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (d : ℕ) (suffix : List Bool) (v : Bool) (S : ∀ j, List (Γ j))
    (hS : Agree E (initial d suffix) S) :
    ∃ T, RunLe M (time d) ⟨some (φ start), v, S⟩ ⟨some (φ .done), false, T⟩ ∧
      Agree E (output d suffix) T ∧ Frame E S T :=
  runLe_embed φ he (run d suffix v) hS

end Cslib.Complexity.ClosestBudgetClock
