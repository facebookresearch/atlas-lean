/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Bound the permitted pattern sizes by both degree and radius -/

namespace Cslib.Complexity.PolynomialEncoding.UnaryMin

open Function _root_.Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding

inductive K | left | right | output
  deriving DecidableEq

instance : Fintype K := Fintype.ofList [.left,.right,.output] (by intro k; cases k <;> decide)

inductive Lab | loop | clear | done
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList [.loop,.clear,.done] (by intro l; cases l <;> decide)

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .loop => .peek .left (fun _ a => a.isSome) <| .branch id
      (.peek .right (fun _ b => b.isSome) <| .branch id
        (.pop .left (fun v _ => v) <| .pop .right (fun v _ => v) <|
          .push .output (fun _ => true) (.goto fun _ => .loop)) (.goto fun _ => .clear))
      (.goto fun _ => .clear)
  | .clear => cleanS [.left,.right] .clear .done
  | .done => .halt

def st (a b : ℕ) (out : List Bool) : K → List Bool
  | .left => List.replicate a true
  | .right => List.replicate b true
  | .output => out

private lemma clean_run (a b : ℕ) (out : List Bool) (v : Bool) :
    RunLe prog (a+b+1) ⟨some .clear,v,st a b out⟩ ⟨some .done,false,st 0 0 out⟩ := by
  let S := st a b out
  let ks := [K.left,K.right]
  have hS (k : K) (hk : k ∈ ks) : (S k).length ≤ a+b := by
    cases k <;> simp [ks,S,st] at hk ⊢
  have hr := MetaMathlibExt.TM2Program.clean_run (M := prog) (self := .clear) (next := .done)
    (ks := ks) rfl (by decide) (a+b) v S hS
  have he : (fun k => if k ∈ ks then [] else S k) = st 0 0 out := by
    funext k
    cases k <;> rfl
  rwa [he] at hr

/- Consume the two unary clocks and prepend their minimum to the previous output suffix.
In the size loop a one-bit suffix gives `min a b + 1` trials, including size zero. -/
theorem run (a b : ℕ) (out : List Bool) (v : Bool) :
    RunLe prog (a+b+2) ⟨some .loop,v,st a b out⟩
      ⟨some .done,false,st 0 0 (List.replicate (min a b) true ++ out)⟩ := by
  induction a generalizing b out v with
  | zero =>
    have h : Run prog 1 ⟨some .loop,v,st 0 b out⟩ ⟨some .clear,false,st 0 b out⟩ := Run.single rfl
    rw [min_eq_left (Nat.zero_le b),List.replicate_zero,List.nil_append]
    exact ((h.le le_rfl).trans (clean_run 0 b out false)).mono (by omega)
  | succ a ih =>
    cases b with
    | zero =>
      have h : Run prog 1 ⟨some .loop,v,st (a+1) 0 out⟩ ⟨some .clear,false,st (a+1) 0 out⟩ :=
        Run.single rfl
      have hr := (h.le le_rfl).trans (clean_run (a+1) 0 out false)
      exact hr.mono (by omega)
    | succ b =>
      have h : Run prog 1 ⟨some .loop,v,st (a+1) (b+1) out⟩ ⟨some .loop,true,st a b (true::out)⟩
        := by
        apply Run.single
        change (⟨some .loop,true,update (update (update (st (a+1) (b+1) out) .left
          (List.replicate a true)) .right (List.replicate b true)) .output (true::out)⟩ :
          TM2.Cfg (fun _ : K => Bool) Lab Bool) = ⟨some .loop,true,st a b (true::out)⟩
        congr 1
        funext k
        cases k <;> rfl
      have hr := (h.le le_rfl).trans (ih b (true::out) true)
      have hE : List.replicate (min a b) true ++ true::out =
          List.replicate (min (a+1) (b+1)) true ++ out := by
        rw [Nat.succ_min_succ]
        change _ = List.replicate (min a b+1) true ++ out
        rw [List.replicate_add,List.append_assoc]
        rfl
      rw [hE] at hr
      exact hr.mono (by omega)

/- Embedded form preserving all stacks outside the destructive copies and output. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (a b : ℕ) (out : List Bool) (v : Bool) (S : ∀ j, List (Γ j))
    (hS : Agree E (st a b out) S) :
    ∃ T, RunLe M (a+b+2) ⟨some (φ .loop),v,S⟩ ⟨some (φ .done),false,T⟩ ∧
      Agree E (st 0 0 (List.replicate (min a b) true ++ out)) T ∧ Frame E S T :=
  runLe_embed φ he (run a b out v) hS

end Cslib.Complexity.PolynomialEncoding.UnaryMin
