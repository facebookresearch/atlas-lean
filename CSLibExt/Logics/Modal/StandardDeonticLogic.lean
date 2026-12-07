/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Hilbert
public import CSLibExt.Logics.Modal.Substitution

@[expose] public section

/-!
# Standard deontic logic (KD)

Read `□φ` as obligation, `◇φ = ¬□¬φ` as permission, and `□¬φ` as prohibition.
The no-conflict axiom `□φ → ¬□¬φ` is exactly `Formula.axiomD φ`. Adding all its
instances to K gives KD. Necessitation applies to theorems, not to local hypotheses.

Seriality makes every KD theorem valid. It does not validate `□(□φ → φ)`:
in a two-world cycle an atom may be true at a world's sole successor but false at
that world. If every successor sees itself, the boxed implication is valid.

## Reference

* P. McNamara and F. Van De Putte, “Deontic Logic”, *Stanford Encyclopedia of Philosophy*,
  [Fall 2024 edition](https://plato.stanford.edu/archives/fall2024/entries/logic-deontic/),
  §§2.1 and 2.3 (SDL, its derived rules, and secondary seriality).
-/

namespace Cslib.Modal

universe u v

variable {Atom : Type u} {World : Type v} {Λ Γ : Set (Formula Atom)} {φ ψ : Formula Atom}

/-- The extra axioms of KD are exactly the instances of the D scheme `□φ → ◇φ`. -/
def Axioms.KD : Set (Formula Atom) := Set.range Formula.axiomD

/-- **Standard deontic logic.** Its formulas are the theorems of K extended by all instances of
`□φ → ¬□¬φ`, using modus ponens and necessitation. The axiom set alone is not the logic. -/
def standardDeonticLogic : Set (Formula Atom) := {φ | Derivable Axioms.KD φ}

/-- Among sets closed under modus ponens and necessitation, a set contains SDL precisely when
it contains all K-theorems and all instances of D. -/
theorem standardDeonticLogic_subset_iff (S : Set (Formula Atom))
    (mp : ∀ {p q}, Formula.imp p q ∈ S → p ∈ S → q ∈ S)
    (nec : ∀ {p : Formula Atom}, p ∈ S → p.box ∈ S) :
    standardDeonticLogic ⊆ S ↔ (∀ p, Derivable Axioms.K p → p ∈ S) ∧ ∀ p, Formula.axiomD p ∈ S := by
  constructor
  · intro h
    exact ⟨fun _ hp ↦ h (hp.mono (Set.empty_subset _)), fun p ↦ h (.extra ⟨p, rfl⟩)⟩
  · rintro ⟨hK, hD⟩ p (hp : Derivable Axioms.KD p)
    induction hp with
    | ax1 p q => exact hK _ (.ax1 p q)
    | ax2 p q r => exact hK _ (.ax2 p q r)
    | dne p => exact hK _ (.dne p)
    | distrib p q => exact hK _ (.distrib p q)
    | extra h => obtain ⟨p, rfl⟩ := h; exact hD p
    | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
    | nec _ ih => exact nec ih

/-- A conjunction $\varphi \wedge \psi$ is deducible in $\mathbf{K} \oplus \Lambda$ from $\Gamma$
exactly when both $\varphi$ and $\psi$ are. -/
theorem deduces_and_iff : Deduces Λ Γ (φ.and ψ) ↔ Deduces Λ Γ φ ∧ Deduces Λ Γ ψ := by
  constructor
  · intro h
    constructor <;> apply Deduces.of_insert_neg
    · have hbot : Deduces Λ (insert φ (insert φ.neg Γ)) .bot :=
        .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _))
      exact .mp (h.mono (Set.subset_insert _ _)) (Deduces.imp_of_insert hbot.of_bot)
    · exact .mp (h.mono (Set.subset_insert _ _))
        (.mp (.thm (.ax1 ψ.neg φ)) (.hyp (Set.mem_insert _ _)))
  · rintro ⟨hp, hq⟩
    apply Deduces.neg_of_insert
    exact .mp (.mp (.hyp (Set.mem_insert _ _)) (hp.mono (Set.subset_insert _ _)))
      (hq.mono (Set.subset_insert _ _))

/-- Necessitation of truth (`O-N`) already holds in K and every extension. -/
theorem Derivable.box_top : Derivable Λ (.box (.top : Formula Atom)) := .nec (.imp_self _)

/-- Replacement of equivalents under the box (`O-RE`), using the existing monotonicity
rule in each direction of the object-language biconditional. -/
theorem Derivable.box_iff_box (h : Derivable Λ (φ.iff ψ)) : Derivable Λ (φ.box.iff ψ.box) := by
  obtain ⟨h₁, h₂⟩ := deduces_and_iff.mp (Deduces.thm (Γ := ∅) h)
  exact deduces_empty_iff.mp <| deduces_and_iff.mpr
    ⟨.thm (deduces_empty_iff.mp h₁).box_imp_box, .thm (deduces_empty_iff.mp h₂).box_imp_box⟩

/-- Falsity is not obligatory in KD (`O-OD`): D at `⊥` and the theorem `□¬⊥` rule out `□⊥`. -/
theorem Derivable.neg_box_bot_KD : Derivable Axioms.KD (.neg (.box (.bot : Formula Atom))) := by
  apply deduces_empty_iff.mp <| Deduces.neg_of_insert ?_
  have hD : Derivable Axioms.KD (Formula.axiomD (.bot : Formula Atom)) := .extra ⟨_, rfl⟩
  exact .mp (.mp (.thm hD) (.hyp (Set.mem_insert _ _))) (.thm Derivable.box_top)

/-- `□(φ ∧ ψ) → (□φ ∧ □ψ)` (`O-M`) is already a theorem of K and every extension.
Both projections lift under the box by the monotonicity rule `Derivable.box_imp_box`. -/
theorem Derivable.box_and_imp (φ ψ : Formula Atom) :
    Derivable Λ (.imp (.box (φ.and ψ)) (φ.box.and ψ.box)) := by
  have h := deduces_and_iff.mp (Deduces.hyp (Λ := Λ) (Set.mem_insert (φ.and ψ) ∅))
  have hleft := (deduces_empty_iff.mp (Deduces.imp_of_insert h.1)).box_imp_box
  have hright := (deduces_empty_iff.mp (Deduces.imp_of_insert h.2)).box_imp_box
  apply deduces_empty_iff.mp <| Deduces.imp_of_insert <| deduces_and_iff.mpr ?_
  exact ⟨.mp (.thm hleft) (.hyp (Set.mem_insert _ _)),
    .mp (.thm hright) (.hyp (Set.mem_insert _ _))⟩

/-- Every KD theorem holds at every world of a serial Kripke model. -/
theorem Derivable.valid_KD {M : KripkeModel World Atom} (serial : ∀ w, ∃ v, M.rel w v)
    (h : Derivable Axioms.KD φ) : M.Valid φ := by
  apply h.valid
  rintro _ ⟨p, rfl⟩
  exact M.valid_axiomD serial p

/-- `□(□φ → φ)` is valid if every successor sees itself (secondary seriality).
This needs neither reflexivity at worlds with no predecessor nor a seriality assumption. -/
theorem KripkeModel.valid_box_axiomT_of_secondarySerial (M : KripkeModel World Atom)
    (secondary : ∀ {w v}, M.rel w v → M.rel v v) (φ : Formula Atom) :
    M.Valid (.box (Formula.axiomT φ)) :=
  fun _ v hwv hbox ↦ hbox v (secondary hwv)

/-- The boxed T scheme is not derivable in KD: for any atom `p`, a serial two-cycle refutes
`□(□p → p)`. This is a counterinstance to a scheme, not a claim about every substitution. -/
theorem not_derivable_box_axiomT_atom_KD (p : Atom) :
    ¬Derivable Axioms.KD (.box (Formula.axiomT (.atom p))) := by
  let M : KripkeModel Bool Atom :=
    { nonempty_world := ⟨true⟩, rel := fun w v ↦ v = !w, valuation := fun w _ ↦ w = true }
  have serial : ∀ w, ∃ v, M.rel w v := fun w ↦ ⟨!w, rfl⟩
  -- At `false`, the atom is false but its only successor `true` satisfies it.
  have hbox : M.Satisfies false (.box (.atom p)) := fun _ hv ↦ hv
  intro h
  exact Bool.noConfusion (h.valid_KD serial true false rfl hbox)

end Cslib.Modal
