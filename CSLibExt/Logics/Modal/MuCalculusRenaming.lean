/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.MuCalculus

/-!
# Capture-avoiding renaming for modal fixed-point formulas

A renaming maps the free de Bruijn indices. Under a fixed-point binder it fixes index zero
and applies the original renaming one level out. Renamings compose, and satisfaction of a
renamed formula uses the original formula with the renamed environment entries. The map of
indices need not be injective.
-/

@[expose] public section

namespace Cslib.Modal.MuCalculus

/-- Lift a renaming under one binder, leaving the newly bound index fixed. -/
def liftRenaming (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + 1

/-- Lifting the identity renaming gives the identity. -/
theorem liftRenaming_id : liftRenaming id = id := by
  funext n
  cases n <;> rfl

/-- Lifting commutes with composition of renamings. -/
theorem liftRenaming_comp (f g : ℕ → ℕ) :
    liftRenaming (f ∘ g) = liftRenaming f ∘ liftRenaming g := by
  funext n
  cases n <;> rfl

/-- Renumber the free variables of a formula without changing any bound occurrence. -/
def MuFormula.renameVars {Atom : Type*} (f : ℕ → ℕ) : MuFormula Atom → MuFormula Atom
  | .atom a => .atom a
  | .natom a => .natom a
  | .var n => .var (f n)
  | .bot => .bot
  | .top => .top
  | .and φ ψ => .and (φ.renameVars f) (ψ.renameVars f)
  | .or φ ψ => .or (φ.renameVars f) (ψ.renameVars f)
  | .box φ => .box (φ.renameVars f)
  | .dia φ => .dia (φ.renameVars f)
  | .mu φ => .mu (φ.renameVars (liftRenaming f))
  | .nu φ => .nu (φ.renameVars (liftRenaming f))

/-- Identity renaming leaves the formula unchanged. -/
theorem MuFormula.renameVars_id {Atom : Type*} (φ : MuFormula Atom) : φ.renameVars id = φ := by
  induction φ <;> simp only [renameVars, liftRenaming_id, id_eq, *]

/-- Renaming by `g` and then by `f` renames by their composite `f ∘ g`. -/
theorem MuFormula.renameVars_comp {Atom : Type*} (φ : MuFormula Atom) (f g : ℕ → ℕ) :
    (φ.renameVars g).renameVars f = φ.renameVars (f ∘ g) := by
  induction φ generalizing f g <;>
    simp only [renameVars, liftRenaming_comp, Function.comp_apply, *]

/-- Pullback along a lifted renaming commutes with extension by the same bound predicate. -/
theorem extendEnv_comp_liftRenaming {W : Type*} (env : ℕ → W → Prop) (S : W → Prop)
    (f : ℕ → ℕ) : extendEnv env S ∘ liftRenaming f = extendEnv (env ∘ f) S := by
  funext n
  cases n <;> rfl

/-- Interpreting a renamed formula is the same as precomposing its original environment
with the index map. In particular, a renaming may identify different free indices. -/
theorem sat_renameVars {W Atom : Type*} (M : KripkeModel W Atom) (φ : MuFormula Atom)
    (f : ℕ → ℕ) (env : ℕ → W → Prop) :
    sat M env (φ.renameVars f) = sat M (env ∘ f) φ := by
  induction φ generalizing f env <;>
    simp only [MuFormula.renameVars, sat, extendEnv_comp_liftRenaming, Function.comp_apply, *]

end Cslib.Modal.MuCalculus
