/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.UniversalBounds

/-!
# Tests for the Section 9 bounds on the deterministic automaton behind Theorem 4
-/

namespace Cslib.Automata.Register.UniversalBoundsTests

open Cslib.Automata.Register Cslib.Nominal

/-! ### Concrete values of the explicit bounds -/

example : uraDimension 1 1 = 3 := rfl

-- The truncation bound of Corollary 1 for one control state and one register.
example : truncBound 1 1 = 844 := by decide

-- With no registers, the truncation bound is twice the number of control states.
example : truncBound 3 0 = 6 := by decide

example : truncExponent 3 = 2088 := by decide

example : truncRegisterExponent 3 = 2091 := by decide

example : truncBound 1 1 ≤ 2 ^ truncExponent (uraDimension 1 1) := truncBound_le 1 1

example : truncBound 2 1 * 1 ≤ 2 ^ truncRegisterExponent (uraDimension 2 1) :=
  truncBound_mul_le 2 1

/-! ### The bounds on an arbitrary automaton -/

-- The truncated powerset states of any automaton with two control states and two registers have
-- doubly exponentially many orbits and exponential supports.
example :
    letI := instMulActionTruncState Bool ℕ 2 (truncBound (Nat.card Bool) 2)
    HasAtMostOrbits (Equiv.Perm ℕ)
      (Set.univ : Set (TruncState Bool ℕ 2 (truncBound (Nat.card Bool) 2)))
      (2 ^ (2 ^ truncOrbitExponent (uraDimension (Nat.card Bool) 2))) :=
  (truncState_elementary_bounds Bool ℕ 2).1

example (A : RegisterAutomaton (eqStructure ℕ) Unit Bool 2) :
    ∃ (r' : ℕ) (_ : 0 < r') (_ : r' ≤ 2 ^ truncRegisterExponent (uraDimension (Nat.card Bool) 2))
      (q' : ℕ) (D : RegisterAutomaton (eqStructure ℕ) Unit (Fin q') r'),
      D.IsDeterministic ∧
        D.language = (truncatedPowersetDA A (truncBound (Nat.card Bool) 2)).accepts ∧
        HasAtMostOrbits (Equiv.Perm ℕ) (Set.univ : Set (Config (Fin q') ℕ r'))
          (2 ^ (2 ^ truncDRAConfigExponent (uraDimension (Nat.card Bool) 2))) :=
  exists_dra_truncatedPowerset_elementary A

/-! ### A universal URA yields a universal DRA within the bounds -/

/-- A universal one-register URA over `(ℕ, =)` accepting all words. -/
private def univURA : RegisterAutomaton (eqStructure ℕ) Unit Unit 1 where
  init := {()}
  accept := {()}
  rules := {⟨(), (), .top, none, ()⟩}
  rules_finite := Set.finite_singleton _

private theorem univURA_isUnambiguous : univURA.IsUnambiguous := by
  intro w cs₁ cs₂ h₁ h₂
  have hlen : cs₁.length = cs₂.length := h₁.1.1.trans h₂.1.1.symm
  have hall : ∀ (cs : List (Config Unit ℕ 1)), univURA.IsRunTrace w cs →
      ∀ (i : ℕ) (hi : i < cs.length), cs[i]'hi = Config.init () := by
    intro cs htr i hi
    induction i with
    | zero =>
      obtain ⟨_, _, h0⟩ := htr.2.1
      exact h0
    | succ i ih =>
      have hi' : i < w.length := by have := htr.1; omega
      have hprev := ih (by omega)
      obtain ⟨t, ht, -, -, -, -, hregs⟩ := htr.2.2 i hi'
      change t = ⟨(), (), .top, none, ()⟩ at ht
      subst ht
      refine Config.ext rfl ?_
      rw [hregs, hprev]
      rfl
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  rw [hall cs₁ h₁.1 i hi₁, hall cs₂ h₂.1 i hi₂]

private theorem univURA_language : univURA.language = Set.univ := by
  ext w
  constructor
  · intro _; exact Set.mem_univ w
  · intro _
    refine ⟨Config.init (), ⟨(), rfl, ?_⟩, rfl⟩
    induction w with
    | nil => exact .nil _
    | cons p w ih =>
      exact .cons ⟨⟨(), (), .top, none, ()⟩, rfl, rfl, rfl, rfl,
        ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩, rfl⟩ (ih (Set.mem_univ w))

-- The Theorem 4 automaton of `univURA` is a universal DRA with at most
-- `2 ^ truncRegisterExponent 3` registers.
example :
    ∃ (r' : ℕ) (_ : 0 < r') (_ : r' ≤ 2 ^ truncRegisterExponent (uraDimension 1 1)) (q' : ℕ)
      (D : RegisterAutomaton (eqStructure ℕ) Unit (Fin q') r'),
      D.IsDeterministic ∧ D.language = Set.univ := by
  have hne : ∀ w, ∀ c ∈ univURA.reachable w,
      (univURA.configLang c : Set (List (Unit × ℕ))).Nonempty :=
    fun _ c _ => ⟨[], c, .nil c, rfl⟩
  obtain ⟨r', hr', hrE, q', D, hD, -, hiff, -⟩ :=
    exists_dra_universal_iff_elementary univURA univURA_isUnambiguous hne
  rw [Nat.card_unique] at hrE
  exact ⟨r', hr', hrE, q', D, hD, hiff.mpr univURA_language⟩

end Cslib.Automata.Register.UniversalBoundsTests
