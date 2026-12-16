/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.EffectiveSynthesis
public import CSLibExt.Computability.Automata.Register.ElementaryBounds

/-!
# Effective synthesis with the numerical bounds of Section 9

Section 9 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) states that the DRA of Theorem 1 has an
exponential number of registers and a doubly exponential number of orbits of states. This module
puts the quantitative determinization `exists_dra_of_complementary_nras` into the search of
`EffectiveSynthesis`: a candidate is admissible only if its register count is at most the
register budget `detRegisterBound l d` and its number of control states is at most the control
budget `splitOrbitBound l d * R ^ R`, where `l` and `d` are computed from the sizes of the two
input automata. The search `synthesizeBounded` returns the first admissible candidate passing
the exact test; it terminates because the bounded witness of `exists_dra_of_complementary_nras`
is admissible and passes the test.

The bounds are properties of the returned machine, proved from the filter. Nothing here bounds
the running time of the search. The control budget is compared lazily (`leControlBudget`), so
small candidates never force the doubly exponential number to be computed.

## Main definitions

* `Cslib.Automata.Register.EffectiveSynthesis.registerBudget`: the register budget
  `detRegisterBound l d` of a pair of descriptions.
* `leControlBudget`: lazy comparison with the control budget `splitOrbitBound l d * R ^ R`.
* `withinBudget`, `boundedTest`: the size filter and the bounded test.
* `synthesizeBounded`: the bounded synthesis from a complementary pair.

## Main results

* `synthesizeBounded_isDeterministic`, `synthesizeBounded_language`: the output is a DRA
  recognizing `L(A)`.
* `synthesizeBounded_r_pos`, `synthesizeBounded_r_le`, `synthesizeBounded_n_le`: it has between
  `1` and `detRegisterBound l d` registers and at most `splitOrbitBound l d * R ^ R` states.
* `synthesizeBounded_r_le_elementary`, `synthesizeBounded_hasAtMostOrbits`: hence at most
  `2 ^ registerExponent n` registers and at most `2 ^ (2 ^ configExponent n)` orbits of
  configurations, for the size parameter `n = pairDimension …` of the two inputs.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Theorem 1 and Section 9.
-/

@[expose] public section

namespace Cslib.Automata.Register.EffectiveSynthesis

open Cslib.Nominal

/-! ### Lazy comparison with the control budget -/

/-- Decides `n ≤ splitOrbitBound l d * R ^ R` (for `0 < R`) without computing the doubly
exponential factor `splitOrbitBound l d = 2 ^ E` unless `E < n` and `R < n`. -/
def leControlBudget (l d R n : ℕ) : Bool :=
  let E := l * (splitSupportBound (2 * d) l d + 1) ^ d
  decide (n ≤ E) || decide (n ≤ R) || decide (n ≤ 2 ^ E * R ^ R)

theorem leControlBudget_iff {l d R n : ℕ} (hR : 0 < R) :
    leControlBudget l d R n = true ↔ n ≤ splitOrbitBound l d * R ^ R := by
  have hRR : 1 ≤ R ^ R := Nat.one_le_pow _ _ hR
  have hsplit : splitOrbitBound l d = 2 ^ (l * (splitSupportBound (2 * d) l d + 1) ^ d) := rfl
  simp only [leControlBudget, Bool.or_eq_true, decide_eq_true_eq, hsplit]
  constructor
  · rintro ((h | h) | h)
    · calc n ≤ 2 ^ (l * (splitSupportBound (2 * d) l d + 1) ^ d) := h.trans Nat.lt_two_pow_self.le
        _ ≤ _ := Nat.le_mul_of_pos_right _ hRR
    · calc n ≤ R ^ R := h.trans (Nat.le_self_pow hR.ne' R)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    · exact h
  · exact fun h => Or.inr h

/-! ### Budgets of a pair of descriptions -/

variable {S : Type*} [FinEnum S]
variable {Q Q' : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] {r r' : ℕ}

/-- The orbit parameter `l = pairOrbitBound …` of a pair of descriptions. -/
def orbitParam (_A : RADesc S Q r) (_B : RADesc S Q' r') : ℕ :=
  pairOrbitBound (Fintype.card Q) r (Fintype.card Q') r'

/-- The register budget `detRegisterBound l d` of a pair of descriptions, with `d = max r r'`. -/
def registerBudget (A : RADesc S Q r) (B : RADesc S Q' r') : ℕ :=
  detRegisterBound (orbitParam A B) (max r r')

theorem detRegisterBound_pos (l d : ℕ) : 0 < detRegisterBound l d :=
  Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)

omit [FinEnum S] [DecidableEq Q] [DecidableEq Q'] in
theorem registerBudget_pos (A : RADesc S Q r) (B : RADesc S Q' r') : 0 < registerBudget A B :=
  detRegisterBound_pos _ _

/-- The control budget `splitOrbitBound l d * R ^ R` of a pair of descriptions (a specification;
the search compares with it through `leControlBudget`). -/
def controlBudget (A : RADesc S Q r) (B : RADesc S Q' r') : ℕ :=
  splitOrbitBound (orbitParam A B) (max r r') * registerBudget A B ^ registerBudget A B

/-- A candidate is within budget if it has at most `registerBudget A B` registers and at most
`controlBudget A B` control states. -/
def withinBudget (A : RADesc S Q r) (B : RADesc S Q' r') (D : Candidate S) : Bool :=
  let R := registerBudget A B
  decide (D.r ≤ R) && leControlBudget (orbitParam A B) (max r r') R D.n

omit [FinEnum S] [DecidableEq Q] [DecidableEq Q'] in
theorem withinBudget_iff (A : RADesc S Q r) (B : RADesc S Q' r') (D : Candidate S) :
    withinBudget A B D = true ↔ D.r ≤ registerBudget A B ∧ D.n ≤ controlBudget A B := by
  simp only [withinBudget, Bool.and_eq_true, decide_eq_true_eq,
    leControlBudget_iff (registerBudget_pos A B), controlBudget]

/-- The bounded test: within budget and passing the exact `test`. -/
def boundedTest (A : RADesc S Q r) (B : RADesc S Q' r') (D : Candidate S) : Bool :=
  withinBudget A B D && test A B D

/-- **Termination of the bounded search.** For a complementary pair, some candidate within budget
passes the test: the bounded witness of `exists_dra_of_complementary_nras`. -/
theorem exists_boundedTest_eq_true (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    ∃ m, (candidates S m).any (boundedTest A B) = true := by
  obtain ⟨n, hn, Dra, hdet, hL⟩ :=
    exists_dra_of_complementary_nras (Atom := ℕ) (A.toRA ℕ) (B.toRA ℕ) rfl hc
  obtain ⟨m, c, hcm, hcr, hcn, hcdet, hcL⟩ :=
    exists_mem_candidates (Atom := ℕ) Dra (detRegisterBound_pos _ _) hdet
  refine ⟨m, List.any_eq_true.mpr ⟨c, hcm, ?_⟩⟩
  rw [Nat.card_fin] at hcn
  simp only [boundedTest, Bool.and_eq_true]
  refine ⟨(withinBudget_iff A B _).mpr ⟨?_, ?_⟩, (test_eq_true_iff_separates A B _).mpr ?_⟩
  · rw [hcr]
    simp only [registerBudget, orbitParam, Fintype.card_eq_nat_card, le_refl]
  · rw [hcn]
    simpa only [controlBudget, registerBudget, orbitParam, Fintype.card_eq_nat_card] using hn
  · rw [hcL, hL]
    refine ⟨hcdet, fun w hw => hw, fun w hwB hwA => ?_⟩
    rw [hc] at hwB
    exact hwB hwA

/-- **Effective Theorem 1 with the bounds of Section 9.** Given equality-atom NRA descriptions
`A` and `B` with complementary languages over the atoms `ℕ`, returns the first candidate within
the register and control budgets that is a DRA recognizing `L(A)`. -/
def synthesizeBounded (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) : Candidate S :=
  have h := exists_boundedTest_eq_true A B hc
  ((candidates S (Nat.find h)).find? (boundedTest A B)).get
    (List.find?_isSome.mpr (List.any_eq_true.mp (Nat.find_spec h)))

theorem mem_candidates_synthesizeBounded (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    synthesizeBounded A B hc ∈ candidates S (Nat.find (exists_boundedTest_eq_true A B hc)) :=
  List.mem_of_find?_eq_some (Option.some_get _).symm

theorem boundedTest_synthesizeBounded (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    boundedTest A B (synthesizeBounded A B hc) = true :=
  List.find?_some (Option.some_get _).symm

theorem test_synthesizeBounded (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    test A B (synthesizeBounded A B hc) = true := by
  have h := boundedTest_synthesizeBounded A B hc
  simp only [boundedTest, Bool.and_eq_true] at h
  exact h.2

theorem withinBudget_synthesizeBounded (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    withinBudget A B (synthesizeBounded A B hc) = true := by
  have h := boundedTest_synthesizeBounded A B hc
  simp only [boundedTest, Bool.and_eq_true] at h
  exact h.1

/-- The output of `synthesizeBounded` is deterministic. -/
theorem synthesizeBounded_isDeterministic (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    ((synthesizeBounded A B hc).desc.toRA ℕ).IsDeterministic :=
  ((test_eq_true_iff_separates A B _).mp (test_synthesizeBounded A B hc)).1

/-- The output of `synthesizeBounded` recognizes `L(A)`. -/
theorem synthesizeBounded_language (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    ((synthesizeBounded A B hc).desc.toRA ℕ).language = (A.toRA ℕ).language :=
  language_eq_of_test A B hc (test_synthesizeBounded A B hc)

/-- The output of `synthesizeBounded` has at least one register. -/
theorem synthesizeBounded_r_pos (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    0 < (synthesizeBounded A B hc).r :=
  r_pos_of_mem_candidates (mem_candidates_synthesizeBounded A B hc)

/-- The output of `synthesizeBounded` has at most `detRegisterBound l d` registers. -/
theorem synthesizeBounded_r_le (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    (synthesizeBounded A B hc).r ≤ registerBudget A B :=
  ((withinBudget_iff A B _).mp (withinBudget_synthesizeBounded A B hc)).1

/-- The output of `synthesizeBounded` has at most `splitOrbitBound l d * R ^ R` control states. -/
theorem synthesizeBounded_n_le (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    (synthesizeBounded A B hc).n ≤ controlBudget A B :=
  ((withinBudget_iff A B _).mp (withinBudget_synthesizeBounded A B hc)).2

/-- The size parameter `n = pairDimension …` of a pair of descriptions. -/
def sizeParam (_A : RADesc S Q r) (_B : RADesc S Q' r') : ℕ :=
  pairDimension (Fintype.card Q) r (Fintype.card Q') r'

/-- **Exponentially many registers.** The output of `synthesizeBounded` has at most
`2 ^ registerExponent n` registers. -/
theorem synthesizeBounded_r_le_elementary (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    (synthesizeBounded A B hc).r ≤ 2 ^ registerExponent (sizeParam A B) :=
  (synthesizeBounded_r_le A B hc).trans
    (state_budgets (Fintype.card Q) r (Fintype.card Q') r').1

/-- **Doubly exponentially many orbits of configurations.** The configurations of the output of
`synthesizeBounded` form at most `2 ^ (2 ^ configExponent n)` orbits. -/
theorem synthesizeBounded_hasAtMostOrbits (A : RADesc S Q r) (B : RADesc S Q' r')
    (hc : (B.toRA ℕ).language = (A.toRA ℕ).languageᶜ) :
    HasAtMostOrbits (Equiv.Perm ℕ)
      (Set.univ : Set (Config (Fin (synthesizeBounded A B hc).n) ℕ (synthesizeBounded A B hc).r))
      (2 ^ (2 ^ configExponent (sizeParam A B))) := by
  set c := synthesizeBounded A B hc
  have hr := synthesizeBounded_r_le A B hc
  have hn := synthesizeBounded_n_le A B hc
  have hbud := (state_budgets (Fintype.card Q) r (Fintype.card Q') r').2
  apply (Config.hasAtMostOrbits_config (Fin c.n) ℕ c.r).mono
  rw [Nat.card_fin]
  have hval : (c.r + 1) ^ c.r ≤ (registerBudget A B + 1) ^ registerBudget A B :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ hr) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
  exact (Nat.mul_le_mul hn hval).trans hbud

end Cslib.Automata.Register.EffectiveSynthesis
