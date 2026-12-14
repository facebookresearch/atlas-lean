/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Simultaneous substitution in basic modal logic

Replace each atom by a formula, possibly over a different atom type. The replacements are
inserted simultaneously; they are not traversed by the same substitution. Semantically, keep
the accessibility relation and assign each old atom the truth predicate of its replacement.
Consequently, validity for every valuation on a fixed frame is preserved by substitution.
-/

@[expose] public section

namespace Cslib.Modal

universe u v x y

variable {A : Type u} {B : Type v} {C : Type x} {W : Type y}

namespace Formula

/-- Replace each atom by its assigned formula, without recursively substituting into the
inserted formula. -/
def substituteAtoms (σ : A → Formula B) : Formula A → Formula B
  | .atom a => σ a
  | .bot => .bot
  | .imp φ ψ => .imp (substituteAtoms σ φ) (substituteAtoms σ ψ)
  | .box φ => .box (substituteAtoms σ φ)

/-- Replacing each atom by itself leaves the formula unchanged. -/
theorem substituteAtoms_id (φ : Formula A) : φ.substituteAtoms Formula.atom = φ := by
  induction φ <;> simp [substituteAtoms, *]

/-- Two successive substitutions amount to substituting into each first replacement. -/
theorem substituteAtoms_comp (φ : Formula A) (σ : A → Formula B) (τ : B → Formula C) :
    (φ.substituteAtoms σ).substituteAtoms τ =
      φ.substituteAtoms (fun a => (σ a).substituteAtoms τ) := by
  induction φ <;> simp [substituteAtoms, *]

end Formula

namespace KripkeModel

/-- Keep the worlds and edges of `M`, but interpret an old atom by the truth of its replacement
formula in `M`. -/
def valuationOfSubstitution (M : KripkeModel W B) (σ : A → Formula B) : KripkeModel W A where
  nonempty_world := M.nonempty_world
  rel := M.rel
  valuation w a := M.Satisfies w (σ a)

/-- Truth of a substituted formula equals truth of the original with the induced valuation. -/
theorem satisfies_substituteAtoms (M : KripkeModel W B) (σ : A → Formula B)
    (φ : Formula A) (w : W) :
    M.Satisfies w (φ.substituteAtoms σ) ↔ (M.valuationOfSubstitution σ).Satisfies w φ := by
  induction φ generalizing w with
  | atom _ | bot => rfl
  | imp _ _ ihφ ihψ => exact imp_congr (ihφ w) (ihψ w)
  | box _ ih =>
    exact forall_congr' fun t => imp_congr_right fun _ => ih t

/-- Global validity of the substitution instance is equivalent to global validity of the
original under the induced valuation, not under every original valuation. -/
theorem valid_substituteAtoms_iff (M : KripkeModel W B) (σ : A → Formula B) (φ : Formula A) :
    M.Valid (φ.substituteAtoms σ) ↔ (M.valuationOfSubstitution σ).Valid φ :=
  forall_congr' fun w => M.satisfies_substituteAtoms σ φ w

/-- Validity under all valuations on a fixed frame implies validity of any substitution
instance under the given valuation on that frame. -/
theorem valid_substituteAtoms_of_forall (M : KripkeModel W B) (σ : A → Formula B) (φ : Formula A)
    (h : ∀ val : W → A → Prop, (⟨M.nonempty_world, M.rel, val⟩ : KripkeModel W A).Valid φ) :
    M.Valid (φ.substituteAtoms σ) :=
  (M.valid_substituteAtoms_iff σ φ).mpr (h fun w a => M.Satisfies w (σ a))

end KripkeModel

end Cslib.Modal
