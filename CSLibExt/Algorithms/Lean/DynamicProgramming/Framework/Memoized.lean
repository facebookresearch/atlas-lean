/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Basic
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic

@[expose] public section

/-!
# Memoized dynamic programming evaluation

Memoized top-down evaluation: a cache hit is free, while a miss
computes the dependencies first, charges the transition cost, and
stores the value (the CLRS chapter 15 memoized method).

This module proves cache-validity correctness: from a valid cache,
memoized evaluation returns the solution and keeps the cache valid.
The exact reachable-set cost statement is separate and not claimed here.
-/

namespace Cslib.Algorithms.Lean.DynamicProgramming

universe u v

variable {S : Type u} {V : Type v}

namespace Problem

variable (P : Problem S V)

/-- Fold a list of subproblems through a cache-threading computation. -/
def scanDeps [DecidableEq S] :
    ((y : S) → (S → Option V) → TimeM ℕ (V × (S → Option V))) →
      List S → (S → Option V) → TimeM ℕ (S → Option V)
  | _, [], C => pure C
  | go, y :: ys, C => do
      let (_, C') ← go y C
      scanDeps go ys C'

/-- Memoized evaluation: a cache hit is free; a miss computes the
dependencies first, charges this subproblem's transition cost, and
stores the value. -/
def memo [DecidableEq S] [Inhabited V] (x : S) (C : S → Option V) :
    TimeM ℕ (V × (S → Option V)) :=
  P.wf.fix
    (fun x
      (rec : ∀ y, DependsOn P.deps y x →
        (S → Option V) → TimeM ℕ (V × (S → Option V)))
      (C : S → Option V) =>
      match C x with
      | some v => pure (v, C)
      | none => do
          let C' ←
            scanDeps
              (fun y C₀ =>
                if h : y ∈ P.deps x then rec y h C₀ else pure (default, C₀))
              (P.deps x) C
          TimeM.tick (P.cost x)
          let v := P.step x fun y _ => (C' y).getD default
          pure (v, Function.update C' x (some v)))
    x C

/-- A cache is valid when every stored value is the solution. -/
def CacheValid (C : S → Option V) : Prop :=
  ∀ x v, C x = some v → v = P.solution x

/-- Scan congruence: pointwise-equal steps give equal scans. -/
private theorem scanDeps_congr [DecidableEq S]
    {go₁ go₂ : (y : S) → (S → Option V) → TimeM ℕ (V × (S → Option V))}
    {l : List S} {C : S → Option V}
    (h : ∀ y ∈ l, ∀ C₀, go₁ y C₀ = go₂ y C₀) :
    scanDeps go₁ l C = scanDeps go₂ l C := by
  revert h C
  induction l with
  | nil =>
      intro C h
      simp only [scanDeps]
  | cons y ys ih =>
      intro C h
      have hhead : go₁ y C = go₂ y C := h y List.mem_cons_self C
      have htail : ∀ z ∈ ys, ∀ C₀, go₁ z C₀ = go₂ z C₀ :=
        fun z hz C₀ => h z (List.mem_cons_of_mem y hz) C₀
      simp only [scanDeps, hhead, ih htail]

/-- Unfolding equation for `memo`. -/
private theorem memo_eq [DecidableEq S] [Inhabited V] (x : S)
    (C : S → Option V) :
    P.memo x C = (match C x with
      | some v => pure (v, C)
      | none => do
          let C' ← scanDeps (fun y C => P.memo y C) (P.deps x) C
          TimeM.tick (P.cost x)
          let v := P.step x fun y _ => (C' y).getD default
          pure (v, Function.update C' x (some v))) := by
  unfold Problem.memo
  rw [WellFounded.fix_eq]
  dsimp only
  cases hCx : C x
  · dsimp only
    congr 1
    refine scanDeps_congr ?_
    intro y hy C₀
    simp only [dite_eq_left hy]
  · rfl

/-- Scan invariant: validity, filling, and preservation. -/
private theorem scanDeps_all [DecidableEq S]
    {go : (y : S) → (S → Option V) → TimeM ℕ (V × (S → Option V))}
    {l : List S} {C : S → Option V}
    (hgo : ∀ z ∈ l, ∀ C₀, P.CacheValid C₀ →
      P.CacheValid ((go z C₀).ret.2) ∧
        (go z C₀).ret.2 z = some (P.solution z) ∧
        (∀ w v, C₀ w = some v → (go z C₀).ret.2 w = some v))
    (hC : P.CacheValid C) :
    P.CacheValid ((scanDeps go l C).ret) ∧
      (∀ y ∈ l, (scanDeps go l C).ret y = some (P.solution y)) ∧
      (∀ w v, C w = some v → (scanDeps go l C).ret w = some v) := by
  revert hC hgo C
  induction l with
  | nil =>
      intro C hgo hC
      simp only [scanDeps, TimeM.ret_pure]
      exact ⟨hC, fun y hy => by simp at hy, fun w v hw => hw⟩
  | cons y ys ih =>
      intro C hgo hC
      obtain ⟨hC₁, hfill₁, hpres₁⟩ := hgo y List.mem_cons_self C hC
      have hgo' : ∀ z ∈ ys, ∀ C₀, P.CacheValid C₀ →
          P.CacheValid ((go z C₀).ret.2) ∧
            (go z C₀).ret.2 z = some (P.solution z) ∧
            (∀ w v, C₀ w = some v → (go z C₀).ret.2 w = some v) :=
        fun z hz C₀ hC₀ => hgo z (List.mem_cons_of_mem y hz) C₀ hC₀
      obtain ⟨hC₂, hfill₂, hpres₂⟩ := ih hgo' hC₁
      simp only [scanDeps, TimeM.ret_bind]
      refine ⟨hC₂, ?_, fun w v hw => hpres₂ w v (hpres₁ w v hw)⟩
      intro z hz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hpres₂ z _ hfill₁
      · exact hfill₂ z hz

/-- Memoized evaluation keeps validity, fills, and preserves entries. -/
private theorem memo_all [DecidableEq S] [Inhabited V] (x : S)
    {C : S → Option V} (hC : P.CacheValid C) :
    P.CacheValid (P.memo x C).ret.2 ∧
      (P.memo x C).ret.2 x = some (P.solution x) ∧
      (∀ w v, C w = some v → (P.memo x C).ret.2 w = some v) := by
  revert hC C
  induction x using P.wf.induction with
  | _ x ih =>
      intro C hC
      rw [memo_eq]
      cases hCx : C x
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        have hgo : ∀ z ∈ P.deps x, ∀ C₀, P.CacheValid C₀ →
            P.CacheValid ((P.memo z C₀).ret.2) ∧
              (P.memo z C₀).ret.2 z = some (P.solution z) ∧
              (∀ w v, C₀ w = some v → (P.memo z C₀).ret.2 w = some v) :=
          fun z hz _ hC₀ => ih z hz hC₀
        obtain ⟨hC₁, hfill, hpres⟩ := scanDeps_all P hgo hC
        have hv : P.step x (fun y _ => ((scanDeps (fun y C => P.memo y C)
            (P.deps x) C).ret y).getD default) = P.solution x := by
          rw [P.solution_eq x]
          congr 1
          funext y hy
          have hyC := hfill y hy
          simp [hyC]
        refine ⟨?_, ?_, ?_⟩
        · intro w u hw
          by_cases hwx : w = x
          · subst hwx
            rw [Function.update_self] at hw
            have huv := Option.some.inj hw
            subst huv
            exact hv
          · rw [Function.update_of_ne hwx] at hw
            exact hC₁ w u hw
        · simp only [Function.update_self]
          exact congrArg some hv
        · intro w u hw
          by_cases hwx : w = x
          · subst hwx
            simp [hCx] at hw
          · rw [Function.update_of_ne hwx]
            exact hpres w u hw
      · simp only [TimeM.ret_pure]
        refine ⟨hC, ?_, fun w v hw => hw⟩
        rw [hCx]
        exact congrArg some (hC x _ hCx)

/-- Memoized evaluation stores the value it returns. -/
private theorem memo_saved [DecidableEq S] [Inhabited V] (x : S)
    (C : S → Option V) :
    (P.memo x C).ret.2 x = some (P.memo x C).ret.1 := by
  rw [memo_eq]
  cases hCx : C x
  · simp only [TimeM.ret_bind, TimeM.ret_pure, Function.update_self]
  · simp only [TimeM.ret_pure]
    exact hCx

/-- Memoized evaluation returns the solution and keeps the cache valid. -/
theorem memo_valid [DecidableEq S] [Inhabited V] (x : S) {C : S → Option V}
    (hC : P.CacheValid C) :
    CacheValid P (P.memo x C).ret.2 ∧ (P.memo x C).ret.2 x = some (P.solution x) :=
  ⟨(P.memo_all x hC).1, (P.memo_all x hC).2.1⟩

/-- Memoized evaluation from a valid cache returns the solution. -/
theorem memo_ret [DecidableEq S] [Inhabited V] (x : S) {C : S → Option V}
    (hC : P.CacheValid C) :
    (P.memo x C).ret.1 = P.solution x := by
  have h1 := P.memo_saved x C
  have h2 := (P.memo_valid x hC).2
  rw [h1] at h2
  exact Option.some.inj h2

end Problem

end Cslib.Algorithms.Lean.DynamicProgramming
