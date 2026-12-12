/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Logics.Propositional.NaturalDeduction.Basic

/-!
# Intuitionistic propositional natural deduction

The definitions `WantedExt.Logic.IntuitionisticNaturalDeductionWanted.ConnectiveRules`,
`WantedExt.Logic.IntuitionisticNaturalDeductionWanted.Derives` and
`WantedExt.Logic.IntuitionisticNaturalDeductionWanted.SetDerives` describe connective closure and
finite and arbitrary-context derivability. The definitions
`WantedExt.Logic.IntuitionisticNaturalDeductionWanted.encode`,
`WantedExt.Logic.IntuitionisticNaturalDeductionWanted.encodeCtx`,
`WantedExt.Logic.IntuitionisticNaturalDeductionWanted.MinimalDerives` and
`WantedExt.Logic.IntuitionisticNaturalDeductionWanted.MinimalSetDerives` describe the
presentation with a distinguished falsum atom and ex-falso axioms.
`WantedExt.Logic.IntuitionisticNaturalDeductionWanted.substCtx` substitutes formulas in a context.

## Main results

`WantedExt.Logic.IntuitionisticNaturalDeductionWanted.naturalDeduction_holds` establishes the
natural deduction rules, leastness, finite support, equivalence with the distinguished-atom
presentation, weakening and substitution between arbitrary atom types.

Source: M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
lecture notes (1998), published by Elsevier (2006), Studies in Logic and the Foundations of
Mathematics 149, §2.2, Definition 2.2.4, Figure 2.1 and Lemma 2.2.7.
-/

@[expose] public section

namespace WantedExt.Logic.IntuitionisticNaturalDeductionWanted

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

universe u v

/-- Closure under assumption and the introduction and elimination rules for the three
binary connectives; no rule for falsum is included. -/
def ConnectiveRules {Atom : Type u} (R : Ctx Atom → Proposition Atom → Prop) : Prop := by
  classical
  exact
    (∀ (Γ : Ctx Atom) (A : Proposition Atom), A ∈ Γ → R Γ A) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ A → R Γ B → R Γ (.and A B)) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ (.and A B) → R Γ A) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ (.and A B) → R Γ B) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ A → R Γ (.or A B)) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ B → R Γ (.or A B)) ∧
    (∀ (Γ : Ctx Atom) (A B C : Proposition Atom),
      R (insert A Γ) C → R (insert B Γ) C → R Γ (.or A B) → R Γ C) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R (insert A Γ) B → R Γ (.imp A B)) ∧
    (∀ (Γ : Ctx Atom) (A B : Proposition Atom), R Γ (.imp A B) → R Γ A → R Γ B)

/-- IPC derivability in CSLib's finite-context natural deduction system, with no extra axioms.
Classical equality is used only to represent finite sets, without restricting the atom type. -/
def Derives {Atom : Type u} (Γ : Ctx Atom) (A : Proposition Atom) : Prop := by
  classical
  exact Nonempty (Derivation (IPL Atom) Γ A)

/-- Derivability from an arbitrary set through a finite supporting subset. -/
def SetDerives {Atom : Type u} (Γ : Set (Proposition Atom)) (A : Proposition Atom) : Prop :=
  ∃ Δ : Ctx Atom, (Δ : Set (Proposition Atom)) ⊆ Γ ∧ Derives Δ A

/-- Encode falsum as the distinguished atom `none`, and variables as atoms `some a`. -/
def encode {Atom : Type u} : Proposition Atom → Proposition (Option Atom)
  | .atom a => .atom (some a)
  | .falsum => .atom none
  | .and A B => .and (encode A) (encode B)
  | .or A B => .or (encode A) (encode B)
  | .imp A B => .imp (encode A) (encode B)

/-- Encode a finite context in the distinguished-atom presentation. -/
noncomputable def encodeCtx {Atom : Type u} (Γ : Ctx Atom) : Ctx (Option Atom) := by
  classical
  exact Γ.image encode

/-- The least relation satisfying the connective rules and every ex-falso axiom, with
`none` the distinguished falsum atom. The separate falsum constructor has no elimination rule. -/
def MinimalDerives {Atom : Type u} (Γ : Ctx (Option Atom))
    (A : Proposition (Option Atom)) : Prop :=
  ∀ R : Ctx (Option Atom) → Proposition (Option Atom) → Prop,
    ConnectiveRules R →
    (∀ (Δ : Ctx (Option Atom)) (B : Proposition (Option Atom)),
      R Δ (.imp (.atom none) B)) → R Γ A

/-- Extend the distinguished-atom presentation to arbitrary sets by finite support. -/
def MinimalSetDerives {Atom : Type u} (Γ : Set (Proposition (Option Atom)))
    (A : Proposition (Option Atom)) : Prop :=
  ∃ Δ : Ctx (Option Atom), (Δ : Set (Proposition (Option Atom))) ⊆ Γ ∧ MinimalDerives Δ A

/-- Apply CSLib's formula substitution to a finite context. -/
noncomputable def substCtx {Atom : Type u} {Atom' : Type v}
    (σ : Atom → Proposition Atom') (Γ : Ctx Atom) : Ctx Atom' := by
  classical
  exact Γ.subst σ

private theorem derives_weaken {Atom : Type u} {Γ Δ : Ctx Atom}
    {A : Proposition Atom} (h : Γ ⊆ Δ) (hd : Derives Γ A) : Derives Δ A := by
  classical
  obtain ⟨d⟩ := hd
  exact ⟨d.weakenCtx h⟩

private theorem derives_subst {Atom : Type u} {Atom' : Type v}
    (σ : Atom → Proposition Atom') (Γ : Ctx Atom) (A : Proposition Atom)
    (hd : Derives Γ A) : Derives (substCtx σ Γ) (A.subst σ) := by
  classical
  obtain ⟨d⟩ := hd
  exact ⟨by simpa only [IPL, Set.image_empty, substCtx] using d.substAtom σ⟩

private theorem connectiveRules_derives {Atom : Type u} :
    ConnectiveRules (Derives (Atom := Atom)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ A h
    exact ⟨Derivation.ass h⟩
  · intro Γ A B ⟨d⟩ ⟨e⟩
    exact ⟨Derivation.andI d e⟩
  · intro Γ A B ⟨d⟩
    exact ⟨Derivation.andE₁ d⟩
  · intro Γ A B ⟨d⟩
    exact ⟨Derivation.andE₂ d⟩
  · intro Γ A B ⟨d⟩
    exact ⟨Derivation.orI₁ d⟩
  · intro Γ A B ⟨d⟩
    exact ⟨Derivation.orI₂ d⟩
  · intro Γ A B C ⟨d⟩ ⟨e⟩ ⟨f⟩
    exact ⟨Derivation.orE f d e⟩
  · intro Γ A B ⟨d⟩
    exact ⟨Derivation.impI Γ d⟩
  · intro Γ A B ⟨d⟩ ⟨e⟩
    exact ⟨Derivation.impE d e⟩

private theorem derives_efq {Atom : Type u} (Γ : Ctx Atom) (A : Proposition Atom)
    (h : Derives Γ .falsum) : Derives Γ A := by
  classical
  obtain ⟨d⟩ := h
  exact ⟨Derivation.efq A d⟩

private theorem derives_least {Atom : Type u}
    (R : Ctx Atom → Proposition Atom → Prop) (hConn : ConnectiveRules R)
    (hEfq : ∀ (Γ : Ctx Atom) (A : Proposition Atom), R Γ .falsum → R Γ A)
    (Γ : Ctx Atom) (A : Proposition Atom) (hd : Derives Γ A) : R Γ A := by
  classical
  obtain ⟨d⟩ := hd
  rcases hConn with ⟨hAss, hAnd, hLeft, hRight, hOrLeft, hOrRight, hOr, hImp, hApp⟩
  induction d with
  | ax h => exact False.elim h
  | ass h => exact hAss _ _ h
  | efq A _ ih => exact hEfq _ A ih
  | andI _ _ ih₁ ih₂ => exact hAnd _ _ _ ih₁ ih₂
  | andE₁ _ ih => exact hLeft _ _ _ ih
  | andE₂ _ ih => exact hRight _ _ _ ih
  | orI₁ _ ih => exact hOrLeft _ _ _ ih
  | orI₂ _ ih => exact hOrRight _ _ _ ih
  | orE _ _ _ ih₁ ih₂ ih₃ => exact hOr _ _ _ _ ih₂ ih₃ ih₁
  | impI Γ _ ih => exact hImp Γ _ _ ih
  | impE _ _ ih₁ ih₂ => exact hApp _ _ _ ih₁ ih₂

private theorem connectiveRules_image {Atom : Type u} {Atom' : Type v}
    (f : Proposition Atom → Proposition Atom')
    (hAnd : ∀ A B, f (.and A B) = .and (f A) (f B))
    (hOr : ∀ A B, f (.or A B) = .or (f A) (f B))
    (hImp : ∀ A B, f (.imp A B) = .imp (f A) (f B))
    (R : Ctx Atom' → Proposition Atom' → Prop) (h : ConnectiveRules R) :
    ConnectiveRules (fun Γ A => R (by classical exact Γ.image f) (f A)) := by
  classical
  rcases h with ⟨hAss, hAndI, hAndL, hAndR, hOrL, hOrR, hOrE, hImpI, hImpE⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ A hA
    exact hAss _ _ (Finset.mem_image_of_mem f hA)
  · intro Γ A B hA hB
    simpa only [hAnd] using hAndI _ _ _ hA hB
  · intro Γ A B hAB
    exact hAndL _ _ _ (by simpa only [hAnd] using hAB)
  · intro Γ A B hAB
    exact hAndR _ _ _ (by simpa only [hAnd] using hAB)
  · intro Γ A B hA
    simpa only [hOr] using hOrL _ _ _ hA
  · intro Γ A B hB
    simpa only [hOr] using hOrR _ _ _ hB
  · intro Γ A B C hA hB hAB
    exact hOrE _ _ _ _ (by simpa only [Finset.image_insert] using hA)
      (by simpa only [Finset.image_insert] using hB) (by simpa only [hOr] using hAB)
  · intro Γ A B hB
    simpa only [hImp] using hImpI _ _ _ (by simpa only [Finset.image_insert] using hB)
  · intro Γ A B hAB hA
    exact hImpE _ _ _ (by simpa only [hImp] using hAB) hA

private def decode {Atom : Type u} (B : Proposition (Option Atom)) : Proposition Atom :=
  B.subst (fun a => a.elim .falsum .atom)

private theorem decode_encode {Atom : Type u} (A : Proposition Atom) :
    decode (encode A) = A := by
  induction A <;> simp_all [decode, encode, Proposition.subst] <;> rfl

private theorem decode_encodeCtx {Atom : Type u} (Γ : Ctx Atom) :
    (by classical exact (encodeCtx Γ).image decode) = Γ := by
  classical
  simp only [encodeCtx, Finset.image_image, Function.comp_def, decode_encode, Finset.image_id']

private theorem minimalDerives_decode {Atom : Type u}
    {Δ : Ctx (Option Atom)} {B : Proposition (Option Atom)} (h : MinimalDerives Δ B) :
    Derives (by classical exact Δ.image decode) (decode B) := by
  classical
  apply h (fun Γ A => Derives (Γ.image decode) (decode A))
  · exact connectiveRules_image decode (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) _ connectiveRules_derives
  · intro Γ A
    exact ⟨Derivation.impI _ (Derivation.efq _ (Derivation.ass (Finset.mem_insert_self _ _)))⟩

private theorem derives_encode {Atom : Type u} (Γ : Ctx Atom) (A : Proposition Atom) :
    Derives Γ A ↔ MinimalDerives (encodeCtx Γ) (encode A) := by
  classical
  constructor
  · intro h R hConn hEfq
    apply derives_least (fun Δ B => R (encodeCtx Δ) (encode B))
      (by
        convert connectiveRules_image encode (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) R hConn using 1
        funext Δ B
        congr 1
        ext C
        simp [encodeCtx]) _ Γ A h
    intro Δ B hBot
    exact hConn.2.2.2.2.2.2.2.2 _ _ _ (hEfq _ _) hBot
  · intro h
    simpa only [decode_encodeCtx, decode_encode] using minimalDerives_decode h

private theorem setDerives_encode {Atom : Type u} (Γ : Set (Proposition Atom))
    (A : Proposition Atom) :
    SetDerives Γ A ↔ MinimalSetDerives (encode '' Γ) (encode A) := by
  classical
  constructor
  · rintro ⟨Δ, hΔ, hA⟩
    refine ⟨encodeCtx Δ, ?_, (derives_encode Δ A).mp hA⟩
    simpa only [encodeCtx, Finset.coe_image] using Set.image_mono hΔ
  · rintro ⟨Δ, hΔ, hA⟩
    refine ⟨Δ.image decode, ?_, ?_⟩
    · intro B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨D, hD, rfl⟩ := hΔ hC
      simpa only [decode_encode] using hD
    · simpa only [decode_encode] using minimalDerives_decode hA

/-- Natural deduction for intuitionistic propositional logic: CSLib formulas have variables,
falsum, conjunction, disjunction and implication, with negation defined as implication to falsum.
Finite-context derivability is the least relation closed under assumption, all connective rules
and falsum elimination. Arbitrary contexts use finite support and agree with finite derivability.
Replacing falsum by a distinguished atom and adding all ex-falso axioms to the connective rules
gives the same sequents. Derivability is closed under weakening and substitution of formulas for
variables, including substitutions between arbitrary atom types; falsum itself is not substituted.
No finiteness or decidable-equality assumption is imposed on the atom types.

Source: M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
lecture notes (1998), published by Elsevier (2006), Studies in Logic and the Foundations of
Mathematics 149, §2.2, Definition 2.2.4, Figure 2.1 and Lemma 2.2.7. -/
public theorem naturalDeduction_holds (Atom : Type u) (Atom' : Type v) :
    (∀ A : Proposition Atom, A.neg = .imp A .falsum) ∧
    ConnectiveRules (Derives (Atom := Atom)) ∧
    (∀ (Γ : Ctx Atom) (A : Proposition Atom), Derives Γ .falsum → Derives Γ A) ∧
    (∀ R : Ctx Atom → Proposition Atom → Prop, ConnectiveRules R →
      (∀ (Γ : Ctx Atom) (A : Proposition Atom), R Γ .falsum → R Γ A) →
      ∀ (Γ : Ctx Atom) (A : Proposition Atom), Derives Γ A → R Γ A) ∧
    (∀ (Γ : Set (Proposition Atom)) (A : Proposition Atom),
      SetDerives Γ A ↔ ∃ Δ : Ctx Atom, (Δ : Set (Proposition Atom)) ⊆ Γ ∧ Derives Δ A) ∧
    (∀ (Γ : Ctx Atom) (A : Proposition Atom),
      SetDerives (Γ : Set (Proposition Atom)) A ↔ Derives Γ A) ∧
    (∀ (Γ : Ctx Atom) (A : Proposition Atom),
      Derives Γ A ↔ MinimalDerives (encodeCtx Γ) (encode A)) ∧
    (∀ (Γ : Set (Proposition Atom)) (A : Proposition Atom),
      SetDerives Γ A ↔ MinimalSetDerives (encode '' Γ) (encode A)) ∧
    (∀ (Γ Δ : Ctx Atom) (A : Proposition Atom), Γ ⊆ Δ → Derives Γ A → Derives Δ A) ∧
    (∀ (Γ Δ : Set (Proposition Atom)) (A : Proposition Atom),
      Γ ⊆ Δ → SetDerives Γ A → SetDerives Δ A) ∧
    (∀ (σ : Atom → Proposition Atom') (Γ : Ctx Atom) (A : Proposition Atom),
      Derives Γ A → Derives (substCtx σ Γ) (A.subst σ)) ∧
    (∀ (σ : Atom → Proposition Atom') (Γ : Set (Proposition Atom)) (A : Proposition Atom),
      SetDerives Γ A → SetDerives ((fun B => B.subst σ) '' Γ) (A.subst σ))
 := by
  classical
  refine ⟨fun _ => rfl, connectiveRules_derives, derives_efq, derives_least,
    fun _ _ => Iff.rfl, ?_, derives_encode, setDerives_encode, ?_, ?_, derives_subst, ?_⟩
  · intro Γ A
    constructor
    · rintro ⟨Δ, hΔ, hA⟩
      exact derives_weaken hΔ hA
    · intro hA
      exact ⟨Γ, Set.Subset.rfl, hA⟩
  · intro Γ Δ A h hA
    exact derives_weaken h hA
  · intro Γ Δ A h ⟨Θ, hΘ, hA⟩
    exact ⟨Θ, hΘ.trans h, hA⟩
  · intro σ Γ A ⟨Δ, hΔ, hA⟩
    refine ⟨substCtx σ Δ, ?_, derives_subst σ Δ A hA⟩
    simpa only [substCtx, Ctx.subst, Finset.coe_image] using Set.image_mono hΔ

end WantedExt.Logic.IntuitionisticNaturalDeductionWanted
