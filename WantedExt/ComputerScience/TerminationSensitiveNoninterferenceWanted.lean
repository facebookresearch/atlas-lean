/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.InformationFlow.LowEquivalence

/-!
# Termination-sensitive noninterference

A deterministic imperative language with total expressions and guards. Security levels are
`Bool`: `false` is low and `true` is high. Expression security is specified by invariance under
`LowEquiv`; this abstracts the usual analysis of the variables read by an expression.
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
public theorem_wanted termination_sensitive_noninterference {V α : Type*} [DecidableEq V]
    (Γ : V → Bool) (c : Command V α) (hTyped : WellTyped Γ false c) :
    TerminationSensitiveNoninterference Γ c

end Cslib.Security.InformationFlow.TerminationSensitive
