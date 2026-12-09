/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.SupportedSynthesis
public import Mathlib.Data.Fin.VecNotation

public section

namespace Cslib.Automata.Register.SupportedSynthesisTests

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Renaming register variables -/

-- `x = x₀` renamed along `0 ↦ 2` reads register `2` of a three-register valuation.
example : QFFormula.evalTotal (eqStructure ℕ) ![4, 7, 5] 5
    ((QFFormula.eq none (some 0) : QFFormula eqSig 1).rename ![2]) := by
  rw [QFFormula.evalTotal_rename]
  rfl

example : ¬QFFormula.evalTotal (eqStructure ℕ) ![4, 7, 5] 5
    ((QFFormula.eq none (some 0) : QFFormula eqSig 1).rename ![1]) := by
  rw [QFFormula.evalTotal_rename]
  change ¬(5 : ℕ) = 7
  decide

-- A renamed guard only reads registers in the image of the renaming.
example :
    ((QFFormula.eq none (some 0) : QFFormula eqSig 1).rename (![2] : Fin 1 → Fin 3)).usedRegs ⊆
      {2} := by
  intro i hi
  have h := QFFormula.usedRegs_rename_subset (![2] : Fin 1 → Fin 3) _ hi
  simpa using h

/-! ### One-point orbits over an oligomorphic structure -/

-- Over equality atoms, pairs `(tuple, atom)` have finitely many orbits.
example : Finite (MulAction.orbitRel.Quotient (RelAut (eqStructure ℕ)) ((Fin 3 → ℕ) × ℕ)) :=
  (oligomorphic_eqStructure ℕ).finite_orbitRel_prod 3

/-! ### Least supports from the support intersection property -/

-- Under the support intersection property, finite supports are closed under intersection, and
-- every element admitting a finite support has a least finite support commuting with the action.
example {G A X : Type*} [Group G] [MulAction G A] [MulAction G X] [DecidableEq A]
    (h : SupportIntersection G A) {x : X} {S T : Finset A}
    (hS : MulAction.Supports G (S : Set A) x) (hT : MulAction.Supports G (T : Set A) x) :
    ∃ U : Finset A, MulAction.Supports G (U : Set A) x ∧ U ⊆ S ∩ T := by
  obtain ⟨U, hU, hleast⟩ := h.exists_least_support x ⟨S, hS⟩
  exact ⟨U, hU, hleast _ (h.supports_inter hS hT)⟩

example {G A X : Type*} [Group G] [MulAction G A] [MulAction G X] [DecidableEq A]
    (h : SupportIntersection G A)
    (hfin : ∀ x : X, ∃ S : Finset A, MulAction.Supports G (S : Set A) x) (g : G) (x : X) :
    (LeastSupportFun.ofSupportIntersection h hfin).supp (g • x) =
      ((LeastSupportFun.ofSupportIntersection h hfin).supp x).image (g • ·) :=
  LeastSupportFun.supp_smul _ g x

-- Nerode classes are finitely supported: the class of `u` is supported by the atoms of `u`.
example {L : Language (Unit × ℕ)} {hL : IsEquivariantLang (RelAut (eqStructure ℕ)) L} :
    MulAction.Supports (RelAut (eqStructure ℕ)) (({3, 5} : Finset ℕ) : Set ℕ)
      (DataNerodeClass.mkClass (hL := hL) [((), 3), ((), 5), ((), 3)]) := by
  have h := DataNerodeClass.supports_wordAtoms (hL := hL) [((), 3), ((), 5), ((), 3)]
  have hEq : wordAtoms [((), (3 : ℕ)), ((), 5), ((), 3)] = {3, 5} := by decide
  rwa [hEq] at h

/-! ### The synthesis theorem and Theorem 2 under the structural conditions -/

example {Sig : ℕ → Type*} {Atom S : Type*} [Finite S] {M : RelStructure Sig Atom}
    (holigo : Oligomorphic M) (hguards : QFOrbitGuards M)
    (hsupp : SupportIntersection (RelAut M) Atom)
    {L : Language (S × Atom)} (hL : IsEquivariantLang (RelAut M) L)
    (hOF : OrbitFinite (RelAut M) Atom (Set.univ : Set (DataNerodeClass L hL))) :
    IsDRARecognizable M L ∧ IsDRARecognizable M Lᶜ :=
  have h := draRecognizable_of_orbitFinite_nerodeClass_of_supportIntersection holigo hguards
    hsupp hL hOF
  ⟨h, h.compl⟩

example {Sig : ℕ → Type*} {Atom S : Type*} [Finite S] {M : RelStructure Sig Atom}
    (hwqo : AdmitsWQO M) (holigo : Oligomorphic M) (hguards : QFOrbitGuards M)
    (hsupp : SupportIntersection (RelAut M) Atom) {L : Language (S × Atom)}
    (h₁ : IsOneNRARecognizable M L) (h₂ : IsOneNRARecognizable M Lᶜ) :
    IsDRARecognizable M L ∧ IsDRARecognizable M Lᶜ :=
  oneNra_and_coOneNra_imp_dra_of_supportIntersection hwqo holigo hguards hsupp h₁ h₂

end Cslib.Automata.Register.SupportedSynthesisTests

end
