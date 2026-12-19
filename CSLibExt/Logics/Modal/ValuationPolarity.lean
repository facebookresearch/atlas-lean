/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Signed valuation changes in modal logic

An atom in a positive position can grow without destroying truth, while an atom in a negative
position can shrink. Across an implication antecedent the roles reverse; a box leaves them
unchanged when the accessibility relation is fixed. Separate predicates for the two signs
permit opposite changes to different atoms in one theorem.
-/

@[expose] public section

namespace Cslib.Modal.Formula

universe u v

variable {Atom : Type u} {W : Type v}

/-- `UsesSigns pos neg φ` allows positive occurrences only at `pos` atoms and negative
occurrences only at `neg` atoms. The predicates need not be disjoint. -/
def UsesSigns (pos neg : Atom → Prop) : Formula Atom → Prop
  | .atom a => pos a
  | .bot => True
  | .imp φ ψ => UsesSigns neg pos φ ∧ UsesSigns pos neg ψ
  | .box φ => UsesSigns pos neg φ

variable {pos neg : Atom → Prop} {φ ψ : Formula Atom}

/-- Negation exchanges positive and negative positions. -/
theorem UsesSigns.neg_of_swap (h : φ.UsesSigns neg pos) : φ.neg.UsesSigns pos neg :=
  ⟨h, trivial⟩

/-- Both conjuncts retain their signs. -/
theorem UsesSigns.and (hφ : φ.UsesSigns pos neg) (hψ : ψ.UsesSigns pos neg) :
    (φ.and ψ).UsesSigns pos neg :=
  ⟨⟨hφ, ⟨hψ, trivial⟩⟩, trivial⟩

/-- Both disjuncts retain their signs. -/
theorem UsesSigns.or (hφ : φ.UsesSigns pos neg) (hψ : ψ.UsesSigns pos neg) :
    (φ.or ψ).UsesSigns pos neg :=
  ⟨⟨hφ, trivial⟩, hψ⟩

/-- A diamond preserves the signs of its body. -/
theorem UsesSigns.dia (h : φ.UsesSigns pos neg) : φ.dia.UsesSigns pos neg :=
  ⟨⟨h, trivial⟩, trivial⟩

/-- On the same frame, truth transfers when valuations grow on atoms allowed positively
and shrink on atoms allowed negatively. Atoms allowed with both signs must agree. -/
theorem UsesSigns.satisfies_transfer (hs : φ.UsesSigns pos neg)
    {M N : KripkeModel W Atom} (edges : ∀ x y, M.rel x y ↔ N.rel x y)
    (grow : ∀ a, pos a → ∀ w, M.valuation w a → N.valuation w a)
    (shrink : ∀ a, neg a → ∀ w, N.valuation w a → M.valuation w a)
    (w : W) : M.Satisfies w φ → N.Satisfies w φ := by
  induction φ generalizing pos neg M N w with
  | atom a => exact grow a hs w
  | bot => exact id
  | imp p q ihp ihq =>
    intro h hAnte
    have oldAnte := ihp hs.1 (M := N) (N := M) (fun x y => (edges x y).symm) shrink grow w hAnte
    exact ihq hs.2 edges grow shrink w (h oldAnte)
  | box p ih =>
    intro h y hy
    exact ih hs edges grow shrink y (h y ((edges w y).mpr hy))

/-- Global validity in a model also transfers under the same signed valuation change. -/
theorem UsesSigns.valid_transfer (hs : φ.UsesSigns pos neg)
    {M N : KripkeModel W Atom} (edges : ∀ x y, M.rel x y ↔ N.rel x y)
    (grow : ∀ a, pos a → ∀ w, M.valuation w a → N.valuation w a)
    (shrink : ∀ a, neg a → ∀ w, N.valuation w a → M.valuation w a)
    (h : M.Valid φ) : N.Valid φ :=
  fun w => hs.satisfies_transfer edges grow shrink w (h w)

end Cslib.Modal.Formula
