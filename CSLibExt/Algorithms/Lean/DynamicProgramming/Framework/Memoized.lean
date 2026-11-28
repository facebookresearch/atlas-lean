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
It also characterizes the computed set as the reachable subproblems.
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

open Classical in
/-- The reachable subproblems of `q`: those that reach `q` by
dependency steps. -/
noncomputable def reach [Fintype S] (q : S) : Finset S :=
  Finset.univ.filter fun y => Relation.ReflTransGen (DependsOn P.deps) y q

/-- A cache is dependency-closed when every stored entry's
dependencies are also stored. -/
private def CacheClosed (C : S → Option V) : Prop :=
  ∀ x v, C x = some v → ∀ y ∈ P.deps x, (C y).isSome

/-- Membership in `reach` is reachability by dependency steps. -/
private theorem mem_reach [Fintype S] (q y : S) :
    y ∈ P.reach q ↔ Relation.ReflTransGen (DependsOn P.deps) y q := by
  simp [Problem.reach, Finset.mem_filter]

/-- Closed caches fill every transitive dependency of a filled entry. -/
private theorem closed_isSome_of_reflTransGen {C : S → Option V}
    (hCl : P.CacheClosed C) {a b : S} (ha : (C a).isSome)
    (h : Relation.ReflTransGen (DependsOn P.deps) b a) : (C b).isSome := by
  revert ha
  revert h
  revert b
  induction a using P.wf.induction with
  | _ a ih =>
      intro b h ha
      revert ha
      cases h with
      | refl => intro ha; exact ha
      | tail h1 h2 =>
          intro ha
          cases hCa : C a with
          | some v =>
              have hm := hCl a v hCa _ h2
              exact ih _ h2 h1 hm
          | none => simp [hCa] at ha

/-- Scan invariant: validity, closedness, and computed-set shape. -/
private theorem scanDeps_computed [DecidableEq S]
    {go : (y : S) → (S → Option V) → TimeM ℕ (V × (S → Option V))}
    {l : List S} {C : S → Option V}
    (hgo : ∀ z ∈ l, ∀ C₀, P.CacheValid C₀ → P.CacheClosed C₀ →
      P.CacheValid ((go z C₀).ret.2) ∧
        P.CacheClosed ((go z C₀).ret.2) ∧
        (∀ w, ((go z C₀).ret.2 w).isSome ↔
          (C₀ w).isSome ∨ Relation.ReflTransGen (DependsOn P.deps) w z))
    (hC : P.CacheValid C) (hCl : P.CacheClosed C) :
    P.CacheValid ((scanDeps go l C).ret) ∧
      P.CacheClosed ((scanDeps go l C).ret) ∧
      (∀ w, ((scanDeps go l C).ret w).isSome ↔
        (C w).isSome ∨ ∃ z ∈ l, Relation.ReflTransGen (DependsOn P.deps) w z) := by
  revert hCl hC hgo C
  induction l with
  | nil =>
      intro C hgo hC hCl
      simp only [scanDeps, TimeM.ret_pure]
      exact ⟨hC, hCl, fun w => by simp⟩
  | cons y ys ih =>
      intro C hgo hC hCl
      obtain ⟨hC₁, hCl₁, hiff₁⟩ := hgo y List.mem_cons_self C hC hCl
      have hgo' : ∀ z ∈ ys, ∀ C₀, P.CacheValid C₀ → P.CacheClosed C₀ →
          P.CacheValid ((go z C₀).ret.2) ∧
            P.CacheClosed ((go z C₀).ret.2) ∧
            (∀ w, ((go z C₀).ret.2 w).isSome ↔
              (C₀ w).isSome ∨ Relation.ReflTransGen (DependsOn P.deps) w z) :=
        fun z hz C₀ hC₀ hCl₀ => hgo z (List.mem_cons_of_mem y hz) C₀ hC₀ hCl₀
      obtain ⟨hC₂, hCl₂, hiff₂⟩ := ih hgo' hC₁ hCl₁
      simp only [scanDeps, TimeM.ret_bind]
      refine ⟨hC₂, hCl₂, fun w => ?_⟩
      have hmem : (∃ z ∈ y :: ys, Relation.ReflTransGen (DependsOn P.deps) w z) ↔
          Relation.ReflTransGen (DependsOn P.deps) w y ∨
            ∃ z ∈ ys, Relation.ReflTransGen (DependsOn P.deps) w z := by
        constructor
        · rintro ⟨z, hz, hrt⟩
          rw [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact Or.inl hrt
          · exact Or.inr ⟨z, hz, hrt⟩
        · rintro (hrt | ⟨z, hz, hrt⟩)
          · exact ⟨y, List.mem_cons_self, hrt⟩
          · exact ⟨z, List.mem_cons_of_mem y hz, hrt⟩
      rw [hiff₂ w, hiff₁ w, hmem]
      tauto

/-- Memoized evaluation fills exactly the reachable part outside the cache. -/
private theorem memo_computed_aux [DecidableEq S] [Inhabited V] (x : S)
    {C : S → Option V} (hC : P.CacheValid C) (hCl : P.CacheClosed C) :
    P.CacheClosed ((P.memo x C).ret.2) ∧
      (∀ w, ((P.memo x C).ret.2 w).isSome ↔
        (C w).isSome ∨ Relation.ReflTransGen (DependsOn P.deps) w x) := by
  revert hCl hC C
  induction x using P.wf.induction with
  | _ x ih =>
      intro C hC hCl
      rw [memo_eq]
      cases hCx : C x with
      | some v =>
          simp only [TimeM.ret_pure]
          refine ⟨hCl, fun w => ?_⟩
          constructor
          · intro h
            exact Or.inl h
          · intro h
            cases h with
            | inl h => exact h
            | inr h =>
                have hx : (C x).isSome := by simp [hCx]
                exact P.closed_isSome_of_reflTransGen hCl hx h
      | none =>
          simp only [TimeM.ret_bind, TimeM.ret_pure]
          have hgo : ∀ z ∈ P.deps x, ∀ C₀, P.CacheValid C₀ → P.CacheClosed C₀ →
              P.CacheValid ((P.memo z C₀).ret.2) ∧
                P.CacheClosed ((P.memo z C₀).ret.2) ∧
                (∀ w, ((P.memo z C₀).ret.2 w).isSome ↔
                  (C₀ w).isSome ∨ Relation.ReflTransGen (DependsOn P.deps) w z) := by
            intro z hz C₀ hC₀ hCl₀
            have hmem : DependsOn P.deps z x := hz
            obtain ⟨hClz, hiffz⟩ := ih z hmem hC₀ hCl₀
            exact ⟨(P.memo_all z hC₀).1, hClz, hiffz⟩
          obtain ⟨_, hCl₁, hiff₁⟩ := scanDeps_computed P hgo hC hCl
          refine ⟨?_, ?_⟩
          · intro w u hw y hy
            by_cases hwx : w = x
            · rw [hwx] at hy
              by_cases hyx : y = x
              · rw [hyx, Function.update_self]
                rfl
              · rw [Function.update_of_ne hyx, hiff₁ y]
                exact Or.inr ⟨y, hy, Relation.ReflTransGen.refl⟩
            · rw [Function.update_of_ne hwx] at hw
              have hw' := hCl₁ w u hw y hy
              by_cases hyx : y = x
              · rw [hyx, Function.update_self]
                rfl
              · rw [Function.update_of_ne hyx]
                exact hw'
          · intro w
            by_cases hwx : w = x
            · rw [hwx, Function.update_self]
              constructor
              · intro _
                exact Or.inr Relation.ReflTransGen.refl
              · intro _
                rfl
            · rw [Function.update_of_ne hwx, hiff₁ w]
              constructor
              · intro h
                cases h with
                | inl h => exact Or.inl h
                | inr h =>
                    obtain ⟨z, hz, hrt⟩ := h
                    exact Or.inr (Relation.ReflTransGen.tail hrt hz)
              · intro h
                cases h with
                | inl h => exact Or.inl h
                | inr h =>
                    cases h with
                    | refl => exact absurd rfl hwx
                    | tail h1 h2 => exact Or.inr ⟨_, h2, h1⟩

/-- Memoized evaluation only ever fills reachable subproblems, and
fills every reachable one. -/
theorem memo_computed [DecidableEq S] [Inhabited V] [Fintype S] (q y : S) :
    ((P.memo q fun _ => none).ret.2 y).isSome ↔ y ∈ P.reach q := by
  have hvalid : P.CacheValid (fun _ => none) := fun x v hx => by simp at hx
  have hclosed : P.CacheClosed (fun _ => none) := fun x v hx => by simp at hx
  have h := (P.memo_computed_aux q hvalid hclosed).2 y
  rw [P.mem_reach]
  simpa using h

/-- A reachability chain closed by a return step cycles. -/
private theorem transGen_of_reflTransGen {a b : S}
    (h : Relation.ReflTransGen (DependsOn P.deps) a b)
    (hba : Relation.TransGen (DependsOn P.deps) b a) :
    Relation.TransGen (DependsOn P.deps) a a := by
  revert hba
  induction h with
  | refl => intro hba; exact hba
  | tail _ hbc ih =>
      intro hba
      exact ih (Relation.TransGen.trans (Relation.TransGen.single hbc) hba)

/-- Well-founded dependencies have no dependency cycles. -/
private theorem not_transGen_self (a : S) :
    ¬ Relation.TransGen (DependsOn P.deps) a a := by
  induction a using P.wf.induction with
  | _ x ih =>
      intro hxx
      cases hxx with
      | single h => exact ih x h (Relation.TransGen.single h)
      | tail h1 h2 =>
          exact ih _ h2 (Relation.TransGen.trans (Relation.TransGen.single h2) h1)

/-- A subproblem never reaches itself through a dependency chain. -/
theorem not_mem_reach_of_mem_deps [Fintype S] {x y : S} (hy : y ∈ P.deps x) :
    x ∉ P.reach y := by
  intro hx
  rw [P.mem_reach] at hx
  have hstep : Relation.TransGen (DependsOn P.deps) y x :=
    Relation.TransGen.single hy
  have hcycle := P.transGen_of_reflTransGen hx hstep
  exact P.not_transGen_self x hcycle

end Problem

end Cslib.Algorithms.Lean.DynamicProgramming
