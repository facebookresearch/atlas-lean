/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.OrderedAtoms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section

namespace Cslib.Automata.Register.OrderedAtomsTests

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Structural conditions for `(ℚ, ≤)` -/

example : Oligomorphic (orderStructure ℚ) := oligomorphic_orderStructure

example : AdmitsWQO (orderStructure ℚ) := admitsWQO_orderStructure

example : QFOrbitGuards (orderStructure ℚ) := qfOrbitGuards_orderStructure

example : SupportIntersection (RelAut (orderStructure ℚ)) ℚ := supportIntersection_orderStructure

/-! ### Homogeneity and quantifier-free order types -/

-- Tuples with the same order type are related by an automorphism: `(1, 3) ↦ (0, 10)`.
example : ∃ π : RelAut (orderStructure ℚ), π • (1 : ℚ) = 0 ∧ π • (3 : ℚ) = 10 := by
  obtain ⟨π, hπ⟩ := exists_relAut_of_cmp ![(1 : ℚ), 3] ![(0 : ℚ), 10] (by decide)
  exact ⟨π, hπ 0, hπ 1⟩

-- No automorphism reverses the order of two atoms.
example : ¬∃ π : RelAut (orderStructure ℚ), π • (1 : ℚ) = 3 ∧ π • (3 : ℚ) = 1 := by
  rintro ⟨π, h1, h3⟩
  have h := RelAut.cmp_smul π (1 : ℚ) 3
  rw [h1, h3] at h
  exact absurd h (by decide)

-- The order type of `((1, 3), 2)` holds of `((0, 10), 5)` but not of `((0, 10), 11)`.
example : QFFormula.evalTotal (orderStructure ℚ) ![(0 : ℚ), 10] 5
    (orderTypeFormula ![(1 : ℚ), 3] 2) := by
  rw [evalTotal_orderTypeFormula]
  decide

example : ¬QFFormula.evalTotal (orderStructure ℚ) ![(0 : ℚ), 10] 11
    (orderTypeFormula ![(1 : ℚ), 3] 2) := by
  rw [evalTotal_orderTypeFormula]
  decide

-- Renaming registers: the guard read through registers `1` and `2` of a three-register valuation.
example : QFFormula.evalTotal (orderStructure ℚ) ![(7 : ℚ), 0, 10] 5
    ((orderTypeFormula ![(1 : ℚ), 3] 2).rename ![1, 2]) := by
  rw [QFFormula.evalTotal_rename, evalTotal_orderTypeFormula]
  decide

/-! ### Least supports over `(ℚ, ≤)` -/

-- Two supports of the same element intersect to a support: a pair `(1, 3)` is supported by
-- `{1, 3, 5}` and by `{0, 1, 3}`, hence by `{1, 3}`.
example : MulAction.Supports (RelAut (orderStructure ℚ)) (({1, 3} : Finset ℚ) : Set ℚ)
    ((1 : ℚ), (3 : ℚ)) := by
  have hS : MulAction.Supports (RelAut (orderStructure ℚ)) (({1, 3, 5} : Finset ℚ) : Set ℚ)
      ((1 : ℚ), (3 : ℚ)) := fun π hπ => Prod.ext (hπ (by simp)) (hπ (by simp))
  have hT : MulAction.Supports (RelAut (orderStructure ℚ)) (({0, 1, 3} : Finset ℚ) : Set ℚ)
      ((1 : ℚ), (3 : ℚ)) := fun π hπ => Prod.ext (hπ (by simp)) (hπ (by simp))
  have h := supports_inter_orderStructure hS hT
  have hEq : ({1, 3, 5} : Finset ℚ) ∩ {0, 1, 3} = {1, 3} := by decide
  rwa [hEq] at h

/-! ### End-to-end: a 1-NRA language over `(ℚ, ≤)` and its complement -/

/-- A one-register automaton over `(ℚ, ≤)` with states `0` (start), `1` (first atom stored) and
`2` (first atom seen again), parametrized by its accepting states. With accepting states `{2}` it
recognizes the words whose first atom occurs again later; with `{0, 1}` the complement. -/
def firstAgain (acc : Set (Fin 3)) :
    RegisterAutomaton (orderStructure ℚ) Unit (Fin 3) 1 where
  init := {0}
  accept := acc
  rules :=
    { ⟨0, (), .top, some 0, 1⟩,
      ⟨1, (), .neg (.eq none (some 0)), none, 1⟩,
      ⟨1, (), .eq none (some 0), none, 2⟩,
      ⟨2, (), .top, none, 2⟩ }
  rules_finite := by
    refine (Set.finite_singleton _).union ((Set.finite_singleton _).union
      ((Set.finite_singleton _).union (Set.finite_singleton _)))

private theorem firstAgain_isDeterministic (acc : Set (Fin 3)) :
    (firstAgain acc).IsDeterministic := by
  refine ⟨⟨0, rfl, fun _ h => h⟩, ?_⟩
  intro t₁ ht₁ t₂ ht₂ hsrc _ hsat
  rcases ht₁ with rfl | rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (cases hsrc; done)
    | (obtain ⟨reg, x, h⟩ := hsat; simp [QFFormula.evalTotal] at h)

/-- Runs do not depend on the accepting states. -/
private theorem firstAgain_run_iff (acc acc' : Set (Fin 3)) {c c' : Config (Fin 3) ℚ 1}
    {w : List (Unit × ℚ)} : (firstAgain acc).Run c w c' ↔ (firstAgain acc').Run c w c' := by
  constructor
  · intro h
    induction h with
    | nil c => exact .nil c
    | cons hs _ ih => exact .cons hs ih
  · intro h
    induction h with
    | nil c => exact .nil c
    | cons hs _ ih => exact .cons hs ih

/-- From state `0` or with register `0` defined, each input has a successor with register `0`
defined. -/
private theorem firstAgain_exists_step (acc : Set (Fin 3)) (c : Config (Fin 3) ℚ 1)
    (hc : c.state = 0 ∨ (c.regs 0).isSome) (p : Unit × ℚ) :
    ∃ c', (firstAgain acc).Step c p c' ∧ (c'.regs 0).isSome := by
  have hlab : ∀ u : Unit, u = p.1 := fun _ => Subsingleton.elim _ _
  have hstart : c.state = 0 → ∃ c', (firstAgain acc).Step c p c' ∧ (c'.regs 0).isSome :=
    fun h0 => ⟨⟨1, Config.update c.regs (some 0) p.2⟩,
      ⟨⟨0, (), .top, some 0, 1⟩, Or.inl rfl, h0.symm, hlab _, rfl,
        ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩, rfl⟩,
      by simp [Config.update]⟩
  rcases hc with h0 | hsome
  · exact hstart h0
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
  have hdef : ∀ i ∈ (QFFormula.eq none (some 0) : QFFormula OrderSig 1).usedRegs,
      (c.regs i).isSome := fun i _ => by rw [Fin.eq_zero i]; exact hsome
  generalize hs : c.state = s
  fin_cases s
  · exact hstart hs
  · by_cases hpr : p.2 = r
    · refine ⟨⟨2, c.regs⟩, ⟨⟨1, (), .eq none (some 0), none, 2⟩, Or.inr (Or.inr (Or.inl rfl)),
        hs.symm, hlab _, rfl, ⟨hdef, ?_⟩, rfl⟩, hsome⟩
      change p.2 = (c.regs 0).getD p.2
      rw [hr, hpr]
      rfl
    · refine ⟨⟨1, c.regs⟩, ⟨⟨1, (), .neg (.eq none (some 0)), none, 1⟩, Or.inr (Or.inl rfl),
        hs.symm, hlab _, rfl, ⟨hdef, ?_⟩, rfl⟩, hsome⟩
      change p.2 ≠ (c.regs 0).getD p.2
      rw [hr]
      exact hpr
  · exact ⟨⟨2, c.regs⟩, ⟨⟨2, (), .top, none, 2⟩, Or.inr (Or.inr (Or.inr rfl)), hs.symm,
      hlab _, rfl, ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩, rfl⟩, hsome⟩

private theorem firstAgain_reachable_nonempty (acc : Set (Fin 3)) (w : List (Unit × ℚ)) :
    ∃ c ∈ (firstAgain acc).reachable w, c.state = 0 ∨ (c.regs 0).isSome := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨Config.init 0, ⟨0, rfl, .nil _⟩, Or.inl rfl⟩
  | append_singleton w p ih =>
    obtain ⟨c, ⟨q₀, hq₀, hr⟩, hc⟩ := ih
    obtain ⟨c', hs, hc'⟩ := firstAgain_exists_step acc c hc p
    exact ⟨c', ⟨q₀, hq₀, hr.append (.cons hs (.nil _))⟩, Or.inr hc'⟩

/-- Flipping the accepting states of the deterministic automaton, which is complete on reachable
configurations, complements its language. -/
private theorem firstAgain_language_compl :
    (firstAgain {0, 1}).language = (firstAgain {2}).languageᶜ := by
  ext w
  obtain ⟨c, hc, -⟩ := firstAgain_reachable_nonempty {2} w
  have huniq : ∀ c' ∈ (firstAgain {2}).reachable w, c' = c := fun c' hc' =>
    RegisterAutomaton.reachable_subsingleton_of_isDeterministic
      (firstAgain_isDeterministic {2}) w hc' hc
  have hreach : ∀ c' : Config (Fin 3) ℚ 1,
      c' ∈ (firstAgain {0, 1}).reachable w ↔ c' ∈ (firstAgain {2}).reachable w := by
    intro c'
    exact ⟨fun ⟨q, hq, hr⟩ => ⟨q, hq, (firstAgain_run_iff _ _).mp hr⟩,
      fun ⟨q, hq, hr⟩ => ⟨q, hq, (firstAgain_run_iff _ _).mp hr⟩⟩
  have hstate : c.state ∈ ({0, 1} : Set (Fin 3)) ↔ c.state ∉ ({2} : Set (Fin 3)) := by
    generalize c.state = s
    fin_cases s <;> simp
  constructor
  · rintro ⟨c', hc', hacc⟩ ⟨c'', hc'', hacc'⟩
    rw [huniq c' ((hreach c').mp hc')] at hacc
    rw [huniq c'' hc''] at hacc'
    exact hstate.mp hacc hacc'
  · intro hw
    refine ⟨c, (hreach c).mpr hc, hstate.mpr fun h => hw ⟨c, hc, h⟩⟩

-- A word whose first atom occurs again: `1/2, 3, 1/2`.
example : [((), (1 / 2 : ℚ)), ((), 3), ((), 1 / 2)] ∈ (firstAgain {2}).language := by
  let c1 : Config (Fin 3) ℚ 1 := ⟨1, fun _ => some (1 / 2)⟩
  let c2 : Config (Fin 3) ℚ 1 := ⟨2, fun _ => some (1 / 2)⟩
  have h1 : (firstAgain {2}).Step (Config.init 0) ((), 1 / 2) c1 :=
    ⟨⟨0, (), .top, some 0, 1⟩, Or.inl rfl, rfl, rfl, rfl,
      ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩,
      funext fun i => by rw [Fin.eq_zero i]; rfl⟩
  have h2 : (firstAgain {2}).Step c1 ((), 3) c1 :=
    ⟨⟨1, (), .neg (.eq none (some 0)), none, 1⟩, Or.inr (Or.inl rfl), rfl, rfl, rfl,
      ⟨fun i _ => by rw [Fin.eq_zero i]; rfl, by change (3 : ℚ) ≠ 1 / 2; norm_num⟩, rfl⟩
  have h3 : (firstAgain {2}).Step c1 ((), 1 / 2) c2 :=
    ⟨⟨1, (), .eq none (some 0), none, 2⟩, Or.inr (Or.inr (Or.inl rfl)),
      rfl, rfl, rfl, ⟨fun i _ => by rw [Fin.eq_zero i]; rfl, rfl⟩, rfl⟩
  exact ⟨c2, ⟨0, rfl, .cons h1 (.cons h2 (.cons h3 (.nil c2)))⟩, rfl⟩

-- **Theorem 2 over `(ℚ, ≤)`**, end to end: the language and its complement are both 1-NRA
-- languages, so both are recognized by syntactic deterministic register automata obtained from the
-- WQO collapse and the support-based synthesis.
example : IsDRARecognizable (orderStructure ℚ) (firstAgain {2}).language ∧
    IsDRARecognizable (orderStructure ℚ) (firstAgain {2}).languageᶜ :=
  oneNra_and_coOneNra_imp_dra_rat ⟨Fin 3, inferInstance, firstAgain {2}, rfl⟩
    ⟨Fin 3, inferInstance, firstAgain {0, 1}, firstAgain_language_compl⟩

-- **Theorem 3 over `(ℚ, ≤)`**: its Myhill–Nerode quotient is orbit-finite.
example : OrbitFinite (RelAut (orderStructure ℚ)) ℚ
    (Set.univ : Set (DataNerodeClass (firstAgain {2}).language
      (firstAgain {2}).language_equivariant)) :=
  (draRecognizable_iff_orbitFinite_nerodeClass_rat _).mp
    (isDRARecognizable_of_finite Nat.zero_lt_one _ (firstAgain_isDeterministic {2}))

/-! ### Generic statements over any countable dense linear order without endpoints -/

example {α S : Type*} [LinearOrder α] [Countable α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] [Nonempty α] [Finite S] {L : Language (S × α)}
    (h₁ : IsOneNRARecognizable (orderStructure α) L)
    (h₂ : IsOneNRARecognizable (orderStructure α) Lᶜ) :
    IsDRARecognizable (orderStructure α) L ∧ IsDRARecognizable (orderStructure α) Lᶜ :=
  oneNra_and_coOneNra_imp_dra_orderStructure h₁ h₂

end Cslib.Automata.Register.OrderedAtomsTests

end
