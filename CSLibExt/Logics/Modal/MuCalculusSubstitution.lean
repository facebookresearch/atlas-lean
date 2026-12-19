/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.MuCalculus

/-!
# Capture-avoiding substitution in the modal μ-calculus

A substitution replaces each free de Bruijn variable by a formula. Under either fixed-point
binder, index zero is left bound and the free indices of each replacement are raised by one.
The substituted formula denotes the original formula under the environment obtained by
interpreting all replacements in the ambient environment.
-/

@[expose] public section

namespace Cslib.Modal.MuCalculus

universe u v
variable {Atom : Type u} {World : Type v}

namespace MuFormula

/-- Insert a new variable slot at `cutoff`, moving that position one level out at each binder. -/
def shiftFreeFrom (cutoff : ℕ) : MuFormula Atom → MuFormula Atom
  | .atom a => .atom a
  | .natom a => .natom a
  | .var n => .var (if n < cutoff then n else n + 1)
  | .bot => .bot
  | .top => .top
  | .and φ ψ => .and (shiftFreeFrom cutoff φ) (shiftFreeFrom cutoff ψ)
  | .or φ ψ => .or (shiftFreeFrom cutoff φ) (shiftFreeFrom cutoff ψ)
  | .box φ => .box (shiftFreeFrom cutoff φ)
  | .dia φ => .dia (shiftFreeFrom cutoff φ)
  | .mu φ => .mu (shiftFreeFrom (cutoff + 1) φ)
  | .nu φ => .nu (shiftFreeFrom (cutoff + 1) φ)

/-- Move a substitution under a binder, fixing its new index zero. -/
def liftSubstitution (σ : ℕ → MuFormula Atom) : ℕ → MuFormula Atom
  | 0 => .var 0
  | n + 1 => shiftFreeFrom 0 (σ n)

/-- Replace the free variables simultaneously, without substituting into the replacements. -/
def substituteVars (σ : ℕ → MuFormula Atom) : MuFormula Atom → MuFormula Atom
  | .atom a => .atom a
  | .natom a => .natom a
  | .var n => σ n
  | .bot => .bot
  | .top => .top
  | .and φ ψ => .and (substituteVars σ φ) (substituteVars σ ψ)
  | .or φ ψ => .or (substituteVars σ φ) (substituteVars σ ψ)
  | .box φ => .box (substituteVars σ φ)
  | .dia φ => .dia (substituteVars σ φ)
  | .mu φ => .mu (substituteVars (liftSubstitution σ) φ)
  | .nu φ => .nu (substituteVars (liftSubstitution σ) φ)

end MuFormula

/-- Read an environment with one slot skipped: the entries before that slot are unchanged. -/
def skipEnvIndex (cutoff : ℕ) (env : ℕ → World → Prop) (n : ℕ) : World → Prop :=
  env (if n < cutoff then n else n + 1)

private theorem skipEnvIndex_succ_extend (cutoff : ℕ) (env : ℕ → World → Prop)
    (S : World → Prop) :
    skipEnvIndex (cutoff + 1) (extendEnv env S) = extendEnv (skipEnvIndex cutoff env) S := by
  funext n
  cases n with
  | zero => simp [skipEnvIndex, extendEnv_zero]
  | succ n =>
    by_cases h : n < cutoff
    · simp only [skipEnvIndex, extendEnv_succ, Nat.succ_lt_succ_iff, ite_eq_left h]
    · simp only [skipEnvIndex, extendEnv_succ, Nat.succ_lt_succ_iff, ite_eq_right h]

/-- The inserted slot is ignored when evaluating a shifted formula. -/
theorem sat_shiftFreeFrom (M : KripkeModel World Atom) (φ : MuFormula Atom) (cutoff : ℕ)
    (env : ℕ → World → Prop) :
    sat M env (φ.shiftFreeFrom cutoff) = sat M (skipEnvIndex cutoff env) φ := by
  induction φ generalizing cutoff env with
  | atom _ => rfl
  | natom _ => rfl
  | var _ => rfl
  | bot => rfl
  | top => rfl
  | and _ _ ihφ ihψ => funext w; simp only [MuFormula.shiftFreeFrom, sat_and, ihφ, ihψ]
  | or _ _ ihφ ihψ => funext w; simp only [MuFormula.shiftFreeFrom, sat_or, ihφ, ihψ]
  | box _ ih => funext w; simp only [MuFormula.shiftFreeFrom, sat_box, ih]
  | dia _ ih => funext w; simp only [MuFormula.shiftFreeFrom, sat_dia, ih]
  | mu _ ih => funext w; simp only [MuFormula.shiftFreeFrom, sat_mu, ih, skipEnvIndex_succ_extend]
  | nu _ ih => funext w; simp only [MuFormula.shiftFreeFrom, sat_nu, ih, skipEnvIndex_succ_extend]

private theorem sat_liftSubstitution (M : KripkeModel World Atom) (σ : ℕ → MuFormula Atom)
    (env : ℕ → World → Prop) (S : World → Prop) :
    (fun n => sat M (extendEnv env S) (MuFormula.liftSubstitution σ n)) =
      extendEnv (fun n => sat M env (σ n)) S := by
  have skipZero : skipEnvIndex 0 (extendEnv env S) = env := by
    funext n
    simp [skipEnvIndex, extendEnv_succ]
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change sat M (extendEnv env S) ((σ n).shiftFreeFrom 0) = sat M env (σ n)
    rw [sat_shiftFreeFrom, skipZero]

/-- To evaluate a simultaneously substituted formula, interpret the original variable `n` by
satisfaction of its replacement `σ n` in `env`. This holds under both fixed-point binders. -/
theorem sat_substituteVars (M : KripkeModel World Atom) (φ : MuFormula Atom)
    (σ : ℕ → MuFormula Atom) (env : ℕ → World → Prop) :
    sat M env (φ.substituteVars σ) = sat M (fun n => sat M env (σ n)) φ := by
  induction φ generalizing σ env with
  | atom _ => rfl
  | natom _ => rfl
  | var _ => rfl
  | bot => rfl
  | top => rfl
  | and _ _ ihφ ihψ => funext w; simp only [MuFormula.substituteVars, sat_and, ihφ, ihψ]
  | or _ _ ihφ ihψ => funext w; simp only [MuFormula.substituteVars, sat_or, ihφ, ihψ]
  | box _ ih => funext w; simp only [MuFormula.substituteVars, sat_box, ih]
  | dia _ ih => funext w; simp only [MuFormula.substituteVars, sat_dia, ih]
  | mu _ ih =>
    funext w
    simp only [MuFormula.substituteVars, sat_mu, ih, sat_liftSubstitution]
  | nu _ ih =>
    funext w
    simp only [MuFormula.substituteVars, sat_nu, ih, sat_liftSubstitution]

end Cslib.Modal.MuCalculus
