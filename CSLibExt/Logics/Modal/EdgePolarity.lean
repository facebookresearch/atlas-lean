/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Modal truth under changes to accessibility

On the same worlds with the same atom valuations, a box checks more successors when edges are
added. A syntactic polarity test tracks which way truth is preserved: implication reverses the
direction on its antecedent, and a box preserves truth under edge deletion when its body does
too. This is a sufficient syntactic condition, not a characterization of monotone formulas.
-/

@[expose] public section

namespace Cslib.Modal.Formula

universe u v

variable {Atom : Type u} {W : Type v}

/-- A formula is syntactically monotone with respect to adding accessibility edges when the
polarity is `true`, and with respect to removing edges when it is `false`. -/
def EdgePolarity : Formula Atom → Bool → Prop
  | .atom _, _ => True
  | .bot, _ => True
  | .imp φ ψ, positive => φ.EdgePolarity (!positive) ∧ ψ.EdgePolarity positive
  | .box φ, positive => positive = false ∧ φ.EdgePolarity false

/-- Diamond takes a formula of positive edge polarity to one of positive edge polarity. -/
theorem edgePolarity_dia (φ : Formula Atom) (hφ : φ.EdgePolarity true) :
    φ.dia.EdgePolarity true := by
  simp [dia, neg, EdgePolarity, hφ]

private def Direction (positive : Bool) (P Q : Prop) : Prop :=
  if positive then P → Q else Q → P

variable {M N : KripkeModel W Atom}

private theorem satisfies_direction (φ : Formula Atom)
    (hedge : ∀ ⦃w v⦄, M.rel w v → N.rel w v)
    (hatom : ∀ w a, M.valuation w a ↔ N.valuation w a) :
    ∀ (positive : Bool), φ.EdgePolarity positive → ∀ w : W,
      Direction positive (M.Satisfies w φ) (N.Satisfies w φ) := by
  induction φ with
  | atom a =>
    intro positive _ w
    cases positive
    · exact (hatom w a).mpr
    · exact (hatom w a).mp
  | bot =>
    intro positive _ w
    cases positive <;> exact id
  | imp φ ψ ihφ ihψ =>
    intro positive h w
    cases positive
    · exact fun hImp hAnte => ihψ false h.2 w (hImp (ihφ true h.1 w hAnte))
    · exact fun hImp hAnte => ihψ true h.2 w (hImp (ihφ false h.1 w hAnte))
  | box φ ih =>
    intro positive h w
    have hp : positive = false := h.1
    subst positive
    intro hbox v hv
    exact ih false h.2 v (hbox v (hedge hv))

/-- For a formula with positive edge polarity, adding edges while keeping atom valuations
fixed preserves satisfaction. -/
theorem satisfies_mono_edges (φ : Formula Atom) (hφ : φ.EdgePolarity true)
    (hedge : ∀ ⦃w v⦄, M.rel w v → N.rel w v)
    (hatom : ∀ w a, M.valuation w a ↔ N.valuation w a) (w : W) :
    M.Satisfies w φ → N.Satisfies w φ :=
  satisfies_direction φ hedge hatom true hφ w

/-- For a formula with negative edge polarity, removing edges while keeping atom valuations
fixed preserves satisfaction. -/
theorem satisfies_antitone_edges (φ : Formula Atom) (hφ : φ.EdgePolarity false)
    (hedge : ∀ ⦃w v⦄, M.rel w v → N.rel w v)
    (hatom : ∀ w a, M.valuation w a ↔ N.valuation w a) (w : W) :
    N.Satisfies w φ → M.Satisfies w φ :=
  satisfies_direction φ hedge hatom false hφ w

end Cslib.Modal.Formula
