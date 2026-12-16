/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Range

/-!
# The empirical content of rationalization theory

Cherepanov, Feddersen and Sandroni model a decision maker who chooses, among the options she can
rationalize, the one she prefers. An option is rationalized in an issue when one of her
rationales, arbitrary binary relations, ranks it above every other option of the issue. This file
defines psychological constraint functions, the models that underlie a choice function, rationales
and the constraint function they define, the basic and order rationalization theories, Weak WARP,
anomalous choices and the relation `Rev`, and No Binary Chain Cycles, and proves the source's
Proposition 1: a choice function is consistent with basic rationalization theory if and only if
it satisfies Weak WARP, and with order rationalization theory if and only if it satisfies No
Binary Chain Cycles.

Issues are the nonempty sets of alternatives, and a choice function is written `C : Set A → A`
with `C B ∈ B` for every nonempty `B`; its value at `∅` plays no role. A preference is an
asymmetric relation, and an order is a `MathlibExt.Order.StrictTotalOrder`, which is the source's
transitive, complete preference.

## References

[V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 3, pp. 778–779, and
Section 4, pp. 779–780, Proposition 1; Appendix)][cherepanov2013rationalization]
-/

@[expose] public section

namespace MathlibExt.Economics.Preference.Rationalization

variable {A : Type*}

/-- **Psychological constraint function.** A map `ψ` from sets of alternatives to sets of
alternatives is a psychological constraint function if `∅ ≠ ψ(B) ⊆ B` for every issue, that is,
every nonempty set of alternatives `B`. The options in `ψ(B)` are the psychologically permissible
ones in `B`.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 3, p. 778, the
definition of a psychological constraint function)][cherepanov2013rationalization]. -/
def IsPsychConstraint (ψ : Set A → Set A) : Prop :=
  ∀ B : Set A, B.Nonempty → (ψ B).Nonempty ∧ ψ B ⊆ B

/-- **A model underlying a choice function.** A model `(P, ψ)` of a relation `P` and a map `ψ`
underlies the choice function `C` if, for every issue `B`, `C(B) ∈ ψ(B)` and `C(B) P y` for every
`y ∈ ψ(B)` with `y ≠ C(B)`: the decision maker chooses the option she prefers among the
psychologically permissible ones.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 3, p. 779, the
definition of a model of behavior underlying a choice function)][cherepanov2013rationalization]. -/
def Underlies (C : Set A → A) (P : A → A → Prop) (ψ : Set A → Set A) : Prop :=
  ∀ B : Set A, B.Nonempty → C B ∈ ψ B ∧ ∀ y ∈ ψ B, y ≠ C B → P (C B) y

/-- **Rationalized by a rationale.** A rationale is any binary relation `R` on the alternatives,
not necessarily complete, transitive or asymmetric. An alternative `x ∈ B` is rationalized in `B`
by `R` if `x R y` for every `y ∈ B` with `y ≠ x`.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 3, p. 779, the
definition of a rationale and of an alternative rationalized by it)][cherepanov2013rationalization].
-/
def IsRationalizedBy (R : A → A → Prop) (B : Set A) (x : A) : Prop :=
  x ∈ B ∧ ∀ y ∈ B, y ≠ x → R x y

/-- **Constraint function of a set of rationales.** For a set `ℛ` of rationales, `ψ_ℛ(B)` is the
set of options of `B` that are rationalized in `B` by some rationale in `ℛ`.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 3, p. 779, the
constraint function ψ_R defined by a set of rationales R)][cherepanov2013rationalization]. -/
def psiOf (ℛ : Set (A → A → Prop)) (B : Set A) : Set A :=
  {x | ∃ R ∈ ℛ, IsRationalizedBy R B x}

/-- **Consistency with basic rationalization theory.** A choice function `C` is consistent with
basic rationalization theory if some model `(P, ψ_ℛ)` underlies it, where `P` is a preference (an
asymmetric relation), `ℛ` a finite set of rationales, and `ψ_ℛ` a psychological constraint
function.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 3, p. 779, the
basic theory of rationalization and consistency with a theory)][cherepanov2013rationalization]. -/
def ConsistentWithBasic (C : Set A → A) : Prop :=
  ∃ P : A → A → Prop, (∀ x y, P x y → ¬ P y x) ∧ ∃ ℛ : Set (A → A → Prop), ℛ.Finite ∧
    IsPsychConstraint (psiOf ℛ) ∧ Underlies C P (psiOf ℛ)

/-- **Consistency with order rationalization theory.** A choice function `C` is consistent with
order rationalization theory if some model `(P, ψ_ℛ)` underlies it, where `P` is an order (a
strict total order), `ℛ` a finite set of rationales, and `ψ_ℛ` a psychological constraint
function.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 3, p. 779, the
theory of order rationalization)][cherepanov2013rationalization]. -/
def ConsistentWithOrder (C : Set A → A) : Prop :=
  ∃ P : Order.StrictTotalOrder A, ∃ ℛ : Set (A → A → Prop), ℛ.Finite ∧
    IsPsychConstraint (psiOf ℛ) ∧ Underlies C P.lt (psiOf ℛ)

/-- **Weak WARP.** A choice function `C` satisfies Weak WARP if, for all `x ≠ y` and
`{x, y} ⊆ B₁ ⊆ B₂`, `C({x, y}) = C(B₂) = x` implies `C(B₁) ≠ y`.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 4, p. 779, the
Weak WARP condition)][cherepanov2013rationalization]. -/
def WeakWARP (C : Set A → A) : Prop :=
  ∀ (x y : A) (B₁ B₂ : Set A), x ≠ y → {x, y} ⊆ B₁ → B₁ ⊆ B₂ → C {x, y} = x → C B₂ = x →
    C B₁ ≠ y

/-- **Anomalous choices.** For issues `B ⊆ B*`, the choices `C(B)` and `C(B*)` are anomalous if
`C(B) ≠ C(B*)` and `C(B*) ∈ B`.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 4, p. 779, the
definition of anomalous choices)][cherepanov2013rationalization]. -/
def IsAnomalous (C : Set A → A) (B B' : Set A) : Prop :=
  B.Nonempty ∧ B ⊆ B' ∧ C B ≠ C B' ∧ C B' ∈ B

/-- **The relation `Rev`.** `x Rev y` if there are anomalous choices `C(B)` and `C(B*)`, with
`B ⊆ B*`, such that `x = C(B)` and `y = C(B*)`.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 4, p. 780, the
relation Rev)][cherepanov2013rationalization]. -/
def Rev (C : Set A → A) (x y : A) : Prop :=
  ∃ B B' : Set A, IsAnomalous C B B' ∧ x = C B ∧ y = C B'

/-- **No Binary Chain Cycles.** A choice function `C` satisfies No Binary Chain Cycles if there is
no chain of alternatives `x₀, …, xₙ` with `n ≥ 1`, `x₀ = xₙ` and `xᵢ Rev xᵢ₊₁` for
`i = 0, …, n − 1`, that is, if the transitive closure of `Rev` is irreflexive. The source writes
the chain without the bound `n ≥ 1`, which the condition needs, since the one-element chain
`x₀ = x₀` has no `Rev` steps; that bound is the reading here.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 4, p. 780, the
No Binary Chain Cycles condition)][cherepanov2013rationalization]. -/
def NoBinaryChainCycles (C : Set A → A) : Prop :=
  ∀ x : A, ¬ Relation.TransGen (Rev C) x x

/-! ### Proof of Proposition 1 -/

/-- Every preference of a model `(P, ψ_ℛ)` underlying `C` contains `Rev`.

Source: derived here, following [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization*
(Section 4.1, p. 780, the intuition behind Proposition 1)][cherepanov2013rationalization]. -/
theorem rev_le_of_underlies {C : Set A → A} {P : A → A → Prop} {ℛ : Set (A → A → Prop)}
    (h : Underlies C P (psiOf ℛ)) {x y : A} (hxy : Rev C x y) : P x y := by
  obtain ⟨B, B', ⟨hB, hBB', hne, hmem⟩, rfl, rfl⟩ := hxy
  have hB' : B'.Nonempty := hB.mono hBB'
  obtain ⟨R, hR, -, hRy⟩ := (h B' hB').1
  have hy : C B' ∈ psiOf ℛ B := ⟨R, hR, hmem, fun z hz hzy => hRy z (hBB' hz) hzy⟩
  exact (h B hB).2 _ hy (Ne.symm hne)

/-- **The rationale of an issue.** For an issue `B'`, the rationale ranks `C(B')` above every option
of `B'` and compares nothing else.

Source: derived here, following [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization*
(Appendix, the rationales built from a choice function)][cherepanov2013rationalization]. -/
def issueRationale (C : Set A → A) (B' : Set A) (x y : A) : Prop :=
  x = C B' ∧ y ∈ B'

/-- The rationales of all issues define a constraint function under which `C` picks the
`Rev`-best permissible option.

Source: derived here, following [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization*
(Appendix, the rationales built from a choice function)][cherepanov2013rationalization]. -/
theorem underlies_rev_issueRationales {C : Set A → A} (hC : ∀ B : Set A, B.Nonempty → C B ∈ B) :
    IsPsychConstraint (psiOf (Set.range (issueRationale C))) ∧
      Underlies C (Rev C) (psiOf (Set.range (issueRationale C))) := by
  have hself : ∀ B : Set A, B.Nonempty → C B ∈ psiOf (Set.range (issueRationale C)) B :=
    fun B hB => ⟨issueRationale C B, ⟨B, rfl⟩, hC B hB, fun y hy _ => ⟨rfl, hy⟩⟩
  refine ⟨fun B hB => ⟨⟨C B, hself B hB⟩, fun x hx => ?_⟩, fun B hB => ⟨hself B hB, ?_⟩⟩
  · obtain ⟨_, ⟨B', rfl⟩, hxB, -⟩ := hx
    exact hxB
  · rintro y ⟨_, ⟨B', rfl⟩, hyB, hR⟩ hy
    obtain ⟨hyC, hCB'⟩ := hR (C B) (hC B hB) (Ne.symm hy)
    have hB' : B'.Nonempty := ⟨C B, hCB'⟩
    have hsub : B ⊆ B' := by
      intro z hz
      by_cases hzy : z = y
      · rw [hzy, hyC]
        exact hC B' hB'
      · exact (hR z hz hzy).2
    exact ⟨B, B', ⟨hB, hsub, hyC ▸ Ne.symm hy, hyC ▸ hyB⟩, rfl, hyC⟩

/-- Under Weak WARP, `Rev` is asymmetric.

Source: derived here, following [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization*
(Appendix, the asymmetry of the revealed preference under Weak
WARP)][cherepanov2013rationalization]. -/
theorem rev_asymm_of_weakWARP {C : Set A → A} (hC : ∀ B : Set A, B.Nonempty → C B ∈ B)
    (hW : WeakWARP C) {x y : A} (hxy : Rev C x y) (hyx : Rev C y x) : False := by
  obtain ⟨B₁, B₁', ⟨hB₁, hB₁s, hne₁, hmem₁⟩, hx₁, hy₁⟩ := hxy
  obtain ⟨B₂, B₂', ⟨hB₂, hB₂s, -, hmem₂⟩, hy₂, hx₂⟩ := hyx
  have hxy' : x ≠ y := by rw [hx₁, hy₁]; exact hne₁
  have hpair : C {x, y} ∈ ({x, y} : Set A) := hC _ ⟨x, Set.mem_insert _ _⟩
  rcases hpair with hc | hc
  · refine hW x y B₂ B₂' hxy' ?_ hB₂s hc hx₂.symm hy₂.symm
    rintro z (rfl | rfl)
    · exact hx₂ ▸ hmem₂
    · exact hy₂ ▸ hC B₂ hB₂
  · have hc' : C {y, x} = y := by rw [Set.pair_comm]; exact hc
    refine hW y x B₁ B₁' (Ne.symm hxy') ?_ hB₁s hc' hy₁.symm hx₁.symm
    rintro z (rfl | rfl)
    · exact hy₁ ▸ hmem₁
    · exact hx₁ ▸ hC B₁ hB₁

/-- **Proposition 1, basic rationalization theory.** For a finite set of alternatives `A`, a
choice function `C` is consistent with basic rationalization theory if and only if it satisfies
Weak WARP.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 4, p. 780,
Proposition 1, first sentence; Appendix)][cherepanov2013rationalization]. -/
theorem consistentWithBasic_iff_weakWARP [Finite A] {C : Set A → A}
    (hC : ∀ B : Set A, B.Nonempty → C B ∈ B) : ConsistentWithBasic C ↔ WeakWARP C := by
  constructor
  · rintro ⟨P, hP, ℛ, -, -, hU⟩ x y B₁ B₂ hxy hB₁ hB₁₂ hc hc₂ hc₁
    have hpair : ({x, y} : Set A).Nonempty := ⟨x, Set.mem_insert _ _⟩
    have h₁ : Rev C x y := by
      refine ⟨{x, y}, B₁, ⟨hpair, hB₁, ?_, ?_⟩, hc.symm, hc₁.symm⟩
      · rw [hc, hc₁]; exact hxy
      · rw [hc₁]; exact Set.mem_insert_of_mem _ rfl
    have h₂ : Rev C y x := by
      refine ⟨B₁, B₂, ⟨hpair.mono hB₁, hB₁₂, ?_, ?_⟩, hc₁.symm, hc₂.symm⟩
      · rw [hc₁, hc₂]; exact Ne.symm hxy
      · rw [hc₂]; exact hB₁ (Set.mem_insert _ _)
    exact hP x y (rev_le_of_underlies hU h₁) (rev_le_of_underlies hU h₂)
  · intro hW
    obtain ⟨hψ, hU⟩ := underlies_rev_issueRationales hC
    exact ⟨Rev C, fun x y hxy hyx => rev_asymm_of_weakWARP hC hW hxy hyx, _,
      Set.finite_range _, hψ, hU⟩

/-- **Proposition 1, order rationalization theory.** For a finite set of alternatives `A`, a
choice function `C` is consistent with order rationalization theory if and only if it satisfies
No Binary Chain Cycles.

Source: [V. Cherepanov, T. Feddersen and A. Sandroni, *Rationalization* (Section 4, p. 780,
Proposition 1, second sentence; Appendix)][cherepanov2013rationalization]; the order is obtained
here from a linear extension of the transitive closure of `Rev` (Mathlib's
`extend_partialOrder`). -/
theorem consistentWithOrder_iff_noBinaryChainCycles [Finite A] {C : Set A → A}
    (hC : ∀ B : Set A, B.Nonempty → C B ∈ B) :
    ConsistentWithOrder C ↔ NoBinaryChainCycles C := by
  constructor
  · rintro ⟨P, ℛ, -, -, hU⟩ x hx
    have key : ∀ {a b : A}, Relation.TransGen (Rev C) a b → P.lt a b := by
      intro a b hab
      induction hab with
      | single h => exact rev_le_of_underlies hU h
      | tail _ h ih => exact P.trans ih (rev_le_of_underlies hU h)
    exact P.irrefl x (key hx)
  · intro hN
    let r : A → A → Prop := fun x y => x = y ∨ Relation.TransGen (Rev C) x y
    have hpo : IsPartialOrder A r :=
      { refl := fun x => Or.inl rfl
        trans := fun x y z hxy hyz => by
          rcases hxy with rfl | hxy
          · exact hyz
          rcases hyz with rfl | hyz
          · exact Or.inr hxy
          exact Or.inr (hxy.trans hyz)
        antisymm := fun x y hxy hyx => by
          rcases hxy with h | hxy
          · exact h
          rcases hyx with h | hyx
          · exact h.symm
          exact absurd (hxy.trans hyx) (hN x) }
    obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
    let P : Order.StrictTotalOrder A :=
      { lt := fun x y => s x y ∧ x ≠ y
        irrefl := fun a h => h.2 rfl
        trans := fun {a b c} hab hbc =>
          ⟨hs.trans _ _ _ hab.1 hbc.1, fun hac => hab.2 (hs.antisymm _ _ hab.1 (hac ▸ hbc.1))⟩
        total := fun {a b} hab => by
          rcases hs.total a b with h | h
          · exact Or.inl ⟨h, hab⟩
          · exact Or.inr ⟨h, Ne.symm hab⟩ }
    obtain ⟨hψ, hU⟩ := underlies_rev_issueRationales hC
    refine ⟨P, _, Set.finite_range _, hψ, fun B hB => ⟨(hU B hB).1, fun y hy hne => ?_⟩⟩
    have hrev := (hU B hB).2 y hy hne
    exact ⟨hrs _ _ (Or.inr (Relation.TransGen.single hrev)), Ne.symm hne⟩

end MathlibExt.Economics.Preference.Rationalization
