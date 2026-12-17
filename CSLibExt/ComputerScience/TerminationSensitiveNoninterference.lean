/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.InformationFlow.LowEquivalence

/-!
# Termination-sensitive noninterference

A deterministic imperative language with total expressions and guards. Security levels are
`Bool`: `false` is low and `true` is high. Expression security is specified by invariance under
`LowEquiv`; this abstracts the usual analysis of the variables read by an expression.

Well-typed commands transport termination between low-equivalent stores. High conditionals
use loop-free termination and confinement; low guards select matching branches and loop steps.

## References

* A. Sabelfeld and A. C. Myers, "Language-based information-flow security",
  *IEEE Journal on Selected Areas in Communications* 21(1):5–19, 2003, Section II
  (low-view noninterference) and Section IV, "Termination channels" (the Volpano–Smith
  restrictions on loops and high conditionals).
-/

@[expose] public section

namespace Cslib.Security.InformationFlow.TerminationSensitive

/-- Commands over stores `V → α`: `skip`, the assignment `x := e` of a total expression
`e : (V → α) → α`, sequencing `c₁; c₂`, the conditional `if b then c₁ else c₂` and the loop
`while b do body`, with Boolean guards `b : (V → α) → Bool`. -/
inductive Command (V α : Type*) where
  | skip
  | assign (x : V) (e : (V → α) → α)
  | seq (c₁ c₂ : Command V α)
  | branch (b : (V → α) → Bool) (c₁ c₂ : Command V α)
  | loop (b : (V → α) → Bool) (body : Command V α)

/-- Deterministic execution with bounded derivation depth; `none` means fuel exhaustion.
Expressions and guards are total, so there are no stuck configurations. -/
def run {V α : Type*} [DecidableEq V] :
    ℕ → Command V α → (V → α) → Option (V → α)
  | 0, _, _ => none
  | _ + 1, .skip, σ => some σ
  | _ + 1, .assign x e, σ => some (Function.update σ x (e σ))
  | n + 1, .seq c₁ c₂, σ => (run n c₁ σ).bind (run n c₂)
  | n + 1, .branch b c₁ c₂, σ => run n (if b σ then c₁ else c₂) σ
  | n + 1, .loop b body, σ =>
      if b σ then (run n body σ).bind (run n (.loop b body)) else some σ

/-- Termination is successful execution at some finite derivation depth. -/
def Terminates {V α : Type*} [DecidableEq V] (c : Command V α) (σ τ : V → α) : Prop :=
  ∃ n : ℕ, run n c σ = some τ

/-- Divergence is exhaustion of every finite bound, rather than failure at one bound. -/
def Diverges {V α : Type*} [DecidableEq V] (c : Command V α) (σ : V → α) : Prop :=
  ∀ n : ℕ, run n c σ = none

/-- A command contains no loop, including in either branch of any conditional. -/
def LoopFree {V α : Type*} : Command V α → Prop
  | .skip => True
  | .assign _ _ => True
  | .seq c₁ c₂ => LoopFree c₁ ∧ LoopFree c₂
  | .branch _ c₁ c₂ => LoopFree c₁ ∧ LoopFree c₂
  | .loop _ _ => False

/-- An expression at level `ℓ` depends only on variables observable at that level. -/
def ReadsAt {V α β : Type*} (Γ : V → Bool) (ℓ : Bool) (e : (V → α) → β) : Prop :=
  ∀ σ₁ σ₂ : V → α, LowEquiv Γ ℓ σ₁ σ₂ → e σ₁ = e σ₂

/-- Security typing with program-counter level `pc`. Assignments prevent explicit and implicit
flows to low variables; loops have low guards; high conditionals have loop-free branches. -/
def WellTyped {V α : Type*} (Γ : V → Bool) (pc : Bool) : Command V α → Prop
  | .skip => True
  | .assign x e => pc ≤ Γ x ∧ ReadsAt Γ (Γ x) e
  | .seq c₁ c₂ => WellTyped Γ pc c₁ ∧ WellTyped Γ pc c₂
  | .branch b c₁ c₂ => ∃ ℓ : Bool,
      ReadsAt Γ ℓ b ∧ (ℓ = true → LoopFree c₁ ∧ LoopFree c₂) ∧
        WellTyped Γ (pc || ℓ) c₁ ∧ WellTyped Γ (pc || ℓ) c₂
  | .loop b body => ReadsAt Γ false b ∧ WellTyped Γ pc body

/-- For every low-equivalent input pair, both runs diverge or both terminate with low-equivalent
final stores. In particular, termination cannot distinguish their high inputs. -/
def TerminationSensitiveNoninterference {V α : Type*} [DecidableEq V]
    (Γ : V → Bool) (c : Command V α) : Prop :=
  ∀ σ₁ σ₂ : V → α, LowEquiv Γ false σ₁ σ₂ →
    (Diverges c σ₁ ∧ Diverges c σ₂) ∨
      ∃ τ₁ τ₂ : V → α, Terminates c σ₁ τ₁ ∧ Terminates c σ₂ τ₂ ∧
        LowEquiv Γ false τ₁ τ₂

private theorem run_mono {V α : Type*} [DecidableEq V] {n m : ℕ}
    {c : Command V α} {σ τ : V → α} (hnm : n ≤ m) (h : run n c σ = some τ) :
    run m c σ = some τ := by
  induction n generalizing m c σ τ with
  | zero => simp [run] at h
  | succ n ih =>
    cases m with
    | zero => simp at hnm
    | succ m =>
      have hle := Nat.le_of_succ_le_succ hnm
      cases c with
      | skip => simpa [run] using h
      | assign x e => simpa [run] using h
      | seq c₁ c₂ =>
        obtain ⟨ρ, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
        exact Option.bind_eq_some_iff.mpr ⟨ρ, ih hle h₁, ih hle h₂⟩
      | branch b c₁ c₂ =>
        change run m (if b σ then c₁ else c₂) σ = some τ
        exact ih hle h
      | loop b body =>
        cases hb : b σ with
        | false => simpa [run, hb] using h
        | true =>
          obtain ⟨ρ, h₁, h₂⟩ := Option.bind_eq_some_iff.mp (by simpa [run, hb] using h)
          simpa [run, hb] using
            Option.bind_eq_some_iff.mpr ⟨ρ, ih hle h₁, ih hle h₂⟩

private theorem terminates_seq {V α : Type*} [DecidableEq V]
    {c₁ c₂ : Command V α} {σ ρ τ : V → α}
    (h₁ : Terminates c₁ σ ρ) (h₂ : Terminates c₂ ρ τ) :
    Terminates (.seq c₁ c₂) σ τ := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨max n m + 1, Option.bind_eq_some_iff.mpr
    ⟨ρ, run_mono (Nat.le_max_left n m) hn, run_mono (Nat.le_max_right n m) hm⟩⟩

private theorem terminates_loop_step {V α : Type*} [DecidableEq V]
    {b : (V → α) → Bool} {body : Command V α} {σ ρ τ : V → α}
    (hb : b σ = true) (h₁ : Terminates body σ ρ)
    (h₂ : Terminates (.loop b body) ρ τ) : Terminates (.loop b body) σ τ := by
  obtain ⟨n, hn⟩ := terminates_seq h₁ h₂
  refine ⟨n, ?_⟩
  cases n with
  | zero => simp [run] at hn
  | succ n => simpa [run, hb] using hn

private theorem loopFree_terminates {V α : Type*} [DecidableEq V]
    {c : Command V α} (hc : LoopFree c) (σ : V → α) : ∃ τ, Terminates c σ τ := by
  induction c generalizing σ with
  | skip => exact ⟨σ, 1, rfl⟩
  | assign x e => exact ⟨Function.update σ x (e σ), 1, rfl⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    obtain ⟨ρ, hρ⟩ := ih₁ hc.1 σ
    obtain ⟨τ, hτ⟩ := ih₂ hc.2 ρ
    exact ⟨τ, terminates_seq hρ hτ⟩
  | branch b c₁ c₂ ih₁ ih₂ =>
    cases hb : b σ with
    | false =>
      obtain ⟨τ, n, hn⟩ := ih₂ hc.2 σ
      exact ⟨τ, n + 1, by simpa [run, hb] using hn⟩
    | true =>
      obtain ⟨τ, n, hn⟩ := ih₁ hc.1 σ
      exact ⟨τ, n + 1, by simpa [run, hb] using hn⟩
  | loop b body ih => exact False.elim hc

private theorem confinement {V α : Type*} [DecidableEq V]
    {Γ : V → Bool} {c : Command V α} {n : ℕ} {σ τ : V → α}
    (hc : WellTyped Γ true c) (h : run n c σ = some τ) : LowEquiv Γ false σ τ := by
  induction n generalizing c σ τ with
  | zero => simp [run] at h
  | succ n ih =>
    cases c with
    | skip =>
      have hτ : σ = τ := Option.some.inj h
      exact hτ ▸ LowEquiv.refl Γ false σ
    | assign x e =>
      have hτ : Function.update σ x (e σ) = τ := Option.some.inj h
      rw [← hτ]
      intro y hy
      have hxy : y ≠ x := by
        rintro rfl
        exact Bool.noConfusion ((le_trans hc.1 hy) rfl)
      simp [Function.update_of_ne hxy]
    | seq c₁ c₂ =>
      obtain ⟨ρ, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact (ih hc.1 h₁).trans (ih hc.2 h₂)
    | branch b c₁ c₂ =>
      obtain ⟨ℓ, _, _, h₁, h₂⟩ := hc
      cases hb : b σ with
      | false => exact ih (by simpa using h₂) (by simpa [run, hb] using h)
      | true => exact ih (by simpa using h₁) (by simpa [run, hb] using h)
    | loop b body =>
      cases hb : b σ with
      | false =>
        have hτ : σ = τ := Option.some.inj (by simpa [run, hb] using h)
        exact hτ ▸ LowEquiv.refl Γ false σ
      | true =>
        obtain ⟨ρ, h₁, h₂⟩ := Option.bind_eq_some_iff.mp (by simpa [run, hb] using h)
        exact (ih hc.2 h₁).trans (ih hc h₂)

private theorem termination_transport {V α : Type*} [DecidableEq V]
    {Γ : V → Bool} {pc : Bool} {c : Command V α} {n : ℕ} {σ₁ σ₂ τ₁ : V → α}
    (hc : WellTyped Γ pc c) (hσ : LowEquiv Γ false σ₁ σ₂)
    (h : run n c σ₁ = some τ₁) :
    ∃ τ₂, Terminates c σ₂ τ₂ ∧ LowEquiv Γ false τ₁ τ₂ := by
  induction n generalizing pc c σ₁ σ₂ τ₁ with
  | zero => simp [run] at h
  | succ n ih =>
    cases c with
    | skip =>
      have hτ : σ₁ = τ₁ := Option.some.inj h
      exact ⟨σ₂, ⟨1, rfl⟩, hτ ▸ hσ⟩
    | assign x e =>
      have hτ : Function.update σ₁ x (e σ₁) = τ₁ := Option.some.inj h
      refine ⟨Function.update σ₂ x (e σ₂), ⟨1, rfl⟩, hτ ▸ hσ.update ?_⟩
      intro hx
      have hxfalse : Γ x = false := Bool.eq_false_of_le_false hx
      exact hc.2 σ₁ σ₂ (by simpa [hxfalse] using hσ)
    | seq c₁ c₂ =>
      obtain ⟨ρ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ρ₂, ht₁, hρ⟩ := ih hc.1 hσ h₁
      obtain ⟨τ₂, ht₂, hτ⟩ := ih hc.2 hρ h₂
      exact ⟨τ₂, terminates_seq ht₁ ht₂, hτ⟩
    | branch b c₁ c₂ =>
      obtain ⟨ℓ, hb, hf, h₁, h₂⟩ := hc
      cases ℓ with
      | false =>
        have heq := hb σ₁ σ₂ hσ
        cases hb₁ : b σ₁ with
        | false =>
          obtain ⟨τ₂, ⟨m, hm⟩, hτ⟩ := ih h₂ hσ (by simpa [run, hb₁] using h)
          exact ⟨τ₂, ⟨m + 1, by simpa [run, ← heq, hb₁] using hm⟩, hτ⟩
        | true =>
          obtain ⟨τ₂, ⟨m, hm⟩, hτ⟩ := ih h₁ hσ (by simpa [run, hb₁] using h)
          exact ⟨τ₂, ⟨m + 1, by simpa [run, ← heq, hb₁] using hm⟩, hτ⟩
      | true =>
        have ht : WellTyped Γ true (.branch b c₁ c₂) := by
          exact ⟨true, hb, hf, by simpa using h₁, by simpa using h₂⟩
        have hl : LoopFree (.branch b c₁ c₂) := hf rfl
        obtain ⟨τ₂, ht₂⟩ := loopFree_terminates hl σ₂
        obtain ⟨m, hm⟩ := ht₂
        exact ⟨τ₂, ⟨m, hm⟩, (confinement ht h).symm.trans
          (hσ.trans (confinement ht hm))⟩
    | loop b body =>
      have heq := hc.1 σ₁ σ₂ hσ
      cases hb : b σ₁ with
      | false =>
        have hτ : σ₁ = τ₁ := Option.some.inj (by simpa [run, hb] using h)
        exact ⟨σ₂, ⟨1, by simp [run, ← heq, hb]⟩, hτ ▸ hσ⟩
      | true =>
        obtain ⟨ρ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp (by simpa [run, hb] using h)
        obtain ⟨ρ₂, ht₁, hρ⟩ := ih hc.2 hσ h₁
        obtain ⟨τ₂, ht₂, hτ⟩ := ih hc hρ h₂
        exact ⟨τ₂, terminates_loop_step (heq ▸ hb) ht₁ ht₂, hτ⟩

/-- **Termination-sensitive noninterference of well-typed programs.** In the deterministic
imperative language `Command`, expressions and guards are total, so execution either terminates
in a final store or diverges. With low/high policy `Γ`, the Volpano–Smith restrictions embodied
by `WellTyped Γ false` imply that every pair of low-equivalent inputs either both diverges or
both terminates in low-equivalent final stores. Thus termination is independent of high inputs;
termination for all low inputs is not required. Expression levels use the semantic dependency
condition `ReadsAt`, abstracting a sound expression typing judgment.

Source: A. Sabelfeld and A. C. Myers, "Language-based information-flow security",
*IEEE Journal on Selected Areas in Communications* 21(1):5–19, 2003, Section II
(low-view noninterference) and Section IV, "Termination channels" (the Volpano–Smith
restrictions on loops and high conditionals). -/
public theorem termination_sensitive_noninterference {V α : Type*} [DecidableEq V]
    (Γ : V → Bool) (c : Command V α) (hTyped : WellTyped Γ false c) :
    TerminationSensitiveNoninterference Γ c
    := by
  classical
  intro σ₁ σ₂ hσ
  by_cases ht : ∃ τ₁, Terminates c σ₁ τ₁
  · obtain ⟨τ₁, n, hn⟩ := ht
    obtain ⟨τ₂, ht₂, hτ⟩ := termination_transport hTyped hσ hn
    exact Or.inr ⟨τ₁, τ₂, ⟨n, hn⟩, ht₂, hτ⟩
  · left
    have hd : Diverges c σ₁ := by
      intro n
      cases hn : run n c σ₁ with
      | none => rfl
      | some τ => exact False.elim (ht ⟨τ, n, hn⟩)
    refine ⟨hd, fun n => ?_⟩
    cases hn : run n c σ₂ with
    | none => rfl
    | some τ₂ =>
      obtain ⟨τ₁, ht₁, _⟩ := termination_transport hTyped hσ.symm hn
      exact False.elim (ht ⟨τ₁, ht₁⟩)

end Cslib.Security.InformationFlow.TerminationSensitive
