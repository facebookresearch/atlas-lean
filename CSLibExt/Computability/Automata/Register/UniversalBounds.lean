/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.ElementaryBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Elementary bounds for the deterministic automaton behind Theorem 4

Section 9 of Klin, Lasota and Toruńczyk (FoSSaCS 2021) states that the deterministic automaton
constructed in their proof of Theorem 4 has an exponential number of registers and a doubly
exponential number of orbits of states. This module proves these bounds for the truncated
powerset automaton `truncatedPowersetDA A M` of Section 7, with the truncation bound
`M = truncBound |Q| r` of Corollary 1, in terms of the size `n = |Q| + r + 1` of the input
automaton:

* its states have supports of at most `M * r ≤ 2 ^ truncRegisterExponent n` atoms, and it has at
  most `2 ^ (2 ^ truncOrbitExponent n)` orbits of states (`truncState_elementary_bounds`);
* the syntactic deterministic register automaton obtained from it through the Nerode construction
  `exists_dra_of_nerode_bounds` has at most `2 ^ truncRegisterExponent n` registers and at most
  `2 ^ (2 ^ truncDRAConfigExponent n)` orbits of configurations, and recognizes the language of
  the truncated powerset automaton (`exists_dra_truncatedPowerset_elementary`); for an unambiguous
  automaton whose reachable configurations are nonempty, it is universal iff the input automaton
  is (`exists_dra_universal_iff_elementary`).

All exponents are explicit polynomials in `n`. The deterministic register automaton is an existence
witness; this module does not claim that it has been computed from the input automaton.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Lemma 4, Corollary 1, Section 7, and
  Section 9.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language

/-! ### Explicit exponents -/

/-- Size parameter of a single automaton: control states plus registers, plus one. -/
def uraDimension (q r : ℕ) : ℕ := q + r + 1

/-- The truncation bound `M` of Corollary 1 for `q` control states and `r` registers. -/
def truncBound (q r : ℕ) : ℕ := partitionSizeBound (q * (r + 1) ^ r) r

/-- A polynomial exponent bounding the truncation bound in terms of `uraDimension`. -/
def truncExponent (n : ℕ) : ℕ :=
  n + n * n + registerExponent n * n + 2 * registerExponent n + n + 3

/-- A polynomial exponent bounding the supports of truncated powerset states, and the number of
registers of the derived deterministic register automaton. -/
def truncRegisterExponent (n : ℕ) : ℕ := truncExponent n + n

/-- A polynomial bounding the second exponent for orbits of truncated powerset states. -/
def truncOrbitExponent (n : ℕ) : ℕ := 2 * truncRegisterExponent n + 3

/-- A polynomial bounding the second exponent for configuration orbits of the derived
deterministic register automaton. -/
def truncDRAConfigExponent (n : ℕ) : ℕ := 2 * truncRegisterExponent n + 4

/-! ### Numerical estimates -/

private theorem le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem succ_pow_self_le {x E : ℕ} (hx : x ≤ 2 ^ E) :
    (x + 1) ^ x ≤ 2 ^ (2 ^ (2 * E + 1)) := calc
  (x + 1) ^ x ≤ (2 ^ (E + 1)) ^ x := by
      apply Nat.pow_le_pow_left
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := E)
      omega
  _ = 2 ^ ((E + 1) * x) := (pow_mul _ _ _).symm
  _ ≤ 2 ^ (2 ^ (2 * E + 1)) := by
      apply Nat.pow_le_pow_right (by decide)
      calc (E + 1) * x ≤ 2 ^ (E + 1) * 2 ^ E := Nat.mul_le_mul (le_two_pow_self _) hx
        _ = 2 ^ (2 * E + 1) := by rw [← pow_add]; ring_nf

/-- **Singly exponential truncation bound.** The bound `M` of Corollary 1, computed from the
tightened bound of Lemma 4, is at most `2 ^ truncExponent n` for `n = q + r + 1`. -/
theorem truncBound_le (q r : ℕ) : truncBound q r ≤ 2 ^ truncExponent (uraDimension q r) := by
  let n := uraDimension q r
  let l := q * (r + 1) ^ r
  let k := splitSupportBound (2 * r) l r
  let R := registerExponent n
  let a := n + n * n
  have hrn : r ≤ n := by dsimp [n, uraDimension]; omega
  have hn : n = pairDimension q r 0 0 := by simp [n, uraDimension, pairDimension]
  have hl : l + 1 ≤ 2 ^ a := by
    have h := inputOrbit_le q r 0 0
    simp only [pairOrbitBound, zero_mul, add_zero, ← hn] at h
    exact h
  have hr1 : r + 1 ≤ 2 ^ n := (Nat.succ_le_succ hrn).trans Nat.lt_two_pow_self
  have hk : k + 1 ≤ 2 ^ R := by
    apply (support_le_pow (2 * r) l r a n hl hr1).trans
    apply Nat.pow_le_pow_right (by decide)
    dsimp only [R, a, registerExponent]
    gcongr
  let W := a + R * n + 2 * R + n + 1
  have hX : l * (k + 1) ^ r ≤ 2 ^ W := calc
    l * (k + 1) ^ r ≤ 2 ^ a * (2 ^ R) ^ n :=
        Nat.mul_le_mul (by omega)
          ((Nat.pow_le_pow_left hk r).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hrn))
    _ = 2 ^ (a + R * n) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by dsimp only [W]; omega)
  have hY : 2 * k * (r + 1) * k ≤ 2 ^ W := calc
    2 * k * (r + 1) * k ≤ 2 * 2 ^ R * 2 ^ n * 2 ^ R :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hr1) (by omega)
    _ = 2 ^ (1 + R + n + R) := by rw [pow_add, pow_add, pow_add, pow_one]
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by dsimp only [W]; omega)
  change 2 * (l * (k + 1) ^ r + 2 * k * (r + 1) * k) ≤ 2 ^ truncExponent n
  calc 2 * (l * (k + 1) ^ r + 2 * k * (r + 1) * k) ≤ 2 * (2 ^ W + 2 ^ W) := by omega
    _ = 2 ^ (W + 2) := by rw [pow_add]; ring
    _ = 2 ^ truncExponent n := by
      congr 1

/-- **Exponential storage.** The truncation bound times the number of registers is at most
`2 ^ truncRegisterExponent n`. -/
theorem truncBound_mul_le (q r : ℕ) :
    truncBound q r * r ≤ 2 ^ truncRegisterExponent (uraDimension q r) := by
  have hrn : r ≤ uraDimension q r := by dsimp [uraDimension]; omega
  calc truncBound q r * r ≤ 2 ^ truncExponent (uraDimension q r) * 2 ^ uraDimension q r :=
        Nat.mul_le_mul (truncBound_le q r) (hrn.trans (le_two_pow_self _))
    _ = _ := (pow_add _ _ _).symm

/-- **Doubly exponential orbit count.** The orbit bound of `hasAtMostOrbits_truncState` at the
truncation bound is at most `2 ^ (2 ^ truncOrbitExponent n)`. -/
theorem truncOrbitBound_le (q r : ℕ) :
    1 + (q + 1) ^ truncBound q r * (truncBound q r * r + 1) ^ (truncBound q r * r) ≤
      2 ^ (2 ^ truncOrbitExponent (uraDimension q r)) := by
  let n := uraDimension q r
  let M := truncBound q r
  let E := truncRegisterExponent n
  have hq : q + 1 ≤ 2 ^ n := by
    have : q + 1 ≤ n := by dsimp [n, uraDimension]; omega
    exact this.trans (le_two_pow_self _)
  have hnM : n * M ≤ 2 ^ E := calc
    n * M ≤ 2 ^ n * 2 ^ truncExponent n := Nat.mul_le_mul (le_two_pow_self _) (truncBound_le q r)
    _ = 2 ^ E := by rw [← pow_add]; dsimp only [E, truncRegisterExponent]; ring_nf
  have h₁ : (q + 1) ^ M ≤ 2 ^ (2 ^ E) := calc
    (q + 1) ^ M ≤ (2 ^ n) ^ M := Nat.pow_le_pow_left hq _
    _ = 2 ^ (n * M) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (2 ^ E) := Nat.pow_le_pow_right (by decide) hnM
  have h₂ : (M * r + 1) ^ (M * r) ≤ 2 ^ (2 ^ (2 * E + 1)) :=
    succ_pow_self_le (truncBound_mul_le q r)
  have hE : 2 ^ E ≤ 2 ^ (2 * E + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hP : (q + 1) ^ M * (M * r + 1) ^ (M * r) ≤ 2 ^ (2 ^ (2 * E + 2)) := calc
    _ ≤ 2 ^ (2 ^ E) * 2 ^ (2 ^ (2 * E + 1)) := Nat.mul_le_mul h₁ h₂
    _ = 2 ^ (2 ^ E + 2 ^ (2 * E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (2 ^ (2 * E + 2)) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [pow_succ 2 (2 * E + 1)]
      omega
  have hpos := Nat.one_le_two_pow (n := 2 ^ (2 * E + 2))
  calc 1 + (q + 1) ^ M * (M * r + 1) ^ (M * r) ≤ 2 ^ (2 ^ (2 * E + 2)) + 2 ^ (2 ^ (2 * E + 2)) :=
        by omega
    _ = 2 ^ (2 ^ (2 * E + 2) + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (2 ^ truncOrbitExponent n) := by
      apply Nat.pow_le_pow_right (by decide)
      change 2 ^ (2 * E + 2) + 1 ≤ 2 ^ (2 * E + 3)
      rw [pow_succ 2 (2 * E + 2)]
      have := Nat.one_le_two_pow (n := 2 * E + 2)
      omega

/-! ### Supports and orbits of truncated powerset states -/

/-- Every truncated powerset state is supported by the at most `M * r` atoms stored in its
configurations. -/
theorem exists_supports_truncState (Q Atom : Type*) (r M : ℕ) (s : TruncState Q Atom r M) :
    letI := instMulActionTruncState Q Atom r M
    ∃ T : Finset Atom, T.card ≤ M * r ∧ MulAction.Supports (Equiv.Perm Atom) (T : Set Atom) s := by
  classical
  let _ := instMulActionTruncState Q Atom r M
  cases s with
  | none => exact ⟨∅, Nat.zero_le _, fun _ _ => rfl⟩
  | some X =>
    refine ⟨X.1.biUnion Config.atoms, ?_, ?_⟩
    · calc (X.1.biUnion Config.atoms).card ≤ X.1.card * r :=
            Finset.card_biUnion_le.trans
              (Finset.sum_le_card_nsmul _ _ _ fun c _ => c.card_atoms_le)
        _ ≤ M * r := Nat.mul_le_mul_right r X.2
    · intro π hπ
      have hfix : ∀ c ∈ X.1, π • c = c := by
        intro c hc
        refine Config.ext rfl (funext fun i => ?_)
        change Option.map π (c.regs i) = c.regs i
        cases hci : c.regs i with
        | none => rfl
        | some a =>
          have ha : a ∈ X.1.biUnion Config.atoms :=
            Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              by simp [hci]⟩⟩
          exact congrArg some (hπ (Finset.mem_coe.mpr ha))
      apply congrArg some
      apply Subtype.ext
      ext c
      rw [Finset.mem_image]
      constructor
      · rintro ⟨c', hc', rfl⟩
        rwa [hfix c' hc']
      · intro hc
        exact ⟨c, hc, hfix c hc⟩

/-- **Section 9 bounds for the orbit-finite truncated powerset automaton.** With the truncation
bound of Corollary 1, its state space has at most `2 ^ (2 ^ truncOrbitExponent n)` orbits, and each
state is supported by at most `2 ^ truncRegisterExponent n` atoms, where `n = |Q| + r + 1`. -/
theorem truncState_elementary_bounds (Q Atom : Type*) [Finite Q] [Infinite Atom] (r : ℕ) :
    letI := instMulActionTruncState Q Atom r (truncBound (Nat.card Q) r)
    HasAtMostOrbits (Equiv.Perm Atom)
        (Set.univ : Set (TruncState Q Atom r (truncBound (Nat.card Q) r)))
        (2 ^ (2 ^ truncOrbitExponent (uraDimension (Nat.card Q) r))) ∧
      ∀ s : TruncState Q Atom r (truncBound (Nat.card Q) r),
        ∃ T : Finset Atom, T.card ≤ 2 ^ truncRegisterExponent (uraDimension (Nat.card Q) r) ∧
          MulAction.Supports (Equiv.Perm Atom) (T : Set Atom) s := by
  let _ := instMulActionTruncState Q Atom r (truncBound (Nat.card Q) r)
  refine ⟨(hasAtMostOrbits_truncState Q Atom r _).mono (truncOrbitBound_le _ r), fun s => ?_⟩
  obtain ⟨T, hT, hs⟩ := exists_supports_truncState Q Atom r _ s
  exact ⟨T, hT.trans (truncBound_mul_le _ r), hs⟩

/-! ### Nerode bounds from an orbit-finite deterministic automaton -/

section Nerode

variable {Atom S Q : Type*} [MulAction (Equiv.Perm Atom) Q]

/-- The language of an equivariant deterministic automaton is equivariant. -/
theorem OrbitFiniteDA.accepts_equivariant (D : OrbitFiniteDA (Equiv.Perm Atom) Atom S Q) :
    IsEquivariantLang (Equiv.Perm Atom) D.accepts := by
  rw [isEquivariantLang_iff]
  intro g w
  change D.eval (actWord g w) ∈ D.accept ↔ D.eval w ∈ D.accept
  rw [D.eval_actWord]
  conv_lhs => rw [← D.accept_equivariant g]
  exact Set.smul_mem_smul_set_iff

theorem OrbitFiniteDA.mkClass_eq_of_eval_eq (D : OrbitFiniteDA (Equiv.Perm Atom) Atom S Q)
    {u v : List (S × Atom)} (h : D.eval u = D.eval v) :
    DataNerodeClass.mkClass (hL := D.accepts_equivariant) u = DataNerodeClass.mkClass v := by
  apply DataNerodeClass.mkClass_eq_iff.mpr
  rw [nerodeRel_iff]
  intro z
  change D.eval (u ++ z) ∈ D.accept ↔ D.eval (v ++ z) ∈ D.accept
  simp only [DFA.eval, DFA.evalFrom_of_append]
  change D.evalFrom (D.eval u) z ∈ D.accept ↔ D.evalFrom (D.eval v) z ∈ D.accept
  rw [h]

/-- The Nerode quotient of the language of an equivariant deterministic automaton has at most as
many orbits as the automaton has orbits of states. -/
theorem OrbitFiniteDA.hasAtMostOrbits_nerodeClass (D : OrbitFiniteDA (Equiv.Perm Atom) Atom S Q)
    {l : ℕ} (horb : HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set Q) l) :
    HasAtMostOrbits (Equiv.Perm Atom)
      (Set.univ : Set (DataNerodeClass D.accepts D.accepts_equivariant)) l := by
  classical
  obtain ⟨reps, hcard, hsub, hcov⟩ := horb.subset (Set.subset_univ (Set.range D.eval))
  let wordOf : Q → List (S × Atom) := fun q =>
    if h : ∃ u, D.eval u = q then Classical.choose h else []
  have hwordOf : ∀ q ∈ reps, D.eval (wordOf q) = q := by
    intro q hq
    have hex : ∃ u, D.eval u = q := hsub hq
    simp only [wordOf, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  refine ⟨reps.image fun q => DataNerodeClass.mkClass (wordOf q),
    Finset.card_image_le.trans hcard, Set.subset_univ _, ?_⟩
  intro c _
  rcases c with ⟨c⟩
  induction c using Quotient.inductionOn with
  | _ u =>
    obtain ⟨q, hq, g, hg⟩ := hcov (D.eval u) ⟨u, rfl⟩
    refine ⟨DataNerodeClass.mkClass (wordOf q), Finset.mem_image_of_mem _ hq, g, ?_⟩
    change g • DataNerodeClass.mkClass (wordOf q) = DataNerodeClass.mkClass u
    rw [DataNerodeClass.smul_mkClass]
    apply D.mkClass_eq_of_eval_eq
    rw [D.eval_actWord, hwordOf q hq]
    exact hg

/-- Nerode classes of the language of an equivariant deterministic automaton over equality atoms
have least supports no larger than a uniform bound on supports of states. -/
theorem OrbitFiniteDA.card_permSupp_nerodeClass_le [Infinite Atom] [DecidableEq Atom]
    (D : OrbitFiniteDA (Equiv.Perm Atom) Atom S Q) {k : ℕ}
    (hsupp : ∀ q : Q, ∃ T : Finset Atom, T.card ≤ k ∧
      MulAction.Supports (Equiv.Perm Atom) (T : Set Atom) q)
    (c : DataNerodeClass D.accepts D.accepts_equivariant) :
    (permSupp (Atom := Atom) c).card ≤ k := by
  rcases c with ⟨c⟩
  induction c using Quotient.inductionOn with
  | _ u =>
    obtain ⟨T, hT, hs⟩ := hsupp (D.eval u)
    have hsc : MulAction.Supports (Equiv.Perm Atom) (T : Set Atom)
        (DataNerodeClass.mkClass (hL := D.accepts_equivariant) u) := by
      intro π hπ
      rw [DataNerodeClass.smul_mkClass]
      apply D.mkClass_eq_of_eval_eq
      rw [D.eval_actWord]
      exact hs π hπ
    exact (Finset.card_le_card (permSupp_subset hsc)).trans hT

end Nerode

/-! ### A syntactic deterministic register automaton for Theorem 4 -/

/-- **Section 9 bounds for the deterministic register automaton of Theorem 4.** For every
equality-register automaton `A` of size `n = |Q| + r + 1`, the language of its truncated powerset
automaton (with the truncation bound of Corollary 1) is recognized by a syntactic deterministic
register automaton with a positive number of registers at most `2 ^ truncRegisterExponent n` and
at most `2 ^ (2 ^ truncDRAConfigExponent n)` orbits of configurations. -/
theorem exists_dra_truncatedPowerset_elementary {Atom S Q : Type*} [Infinite Atom] [Finite S]
    [Finite Q] {r : ℕ} (A : RegisterAutomaton (eqStructure Atom) S Q r) :
    let n := uraDimension (Nat.card Q) r
    ∃ (r' : ℕ) (_ : 0 < r') (_ : r' ≤ 2 ^ truncRegisterExponent n) (q' : ℕ)
      (D : RegisterAutomaton (eqStructure Atom) S (Fin q') r'),
      D.IsDeterministic ∧ D.language = (truncatedPowersetDA A (truncBound (Nat.card Q) r)).accepts ∧
        HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set (Config (Fin q') Atom r'))
          (2 ^ (2 ^ truncDRAConfigExponent n)) := by
  classical
  intro n
  let M := truncBound (Nat.card Q) r
  let _ := instMulActionTruncState Q Atom r M
  let P := truncatedPowersetDA A M
  let E := truncRegisterExponent n
  let r' := max 1 (M * r)
  have hr' : 0 < r' := Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
  have hr'E : r' ≤ 2 ^ E := max_le Nat.one_le_two_pow (truncBound_mul_le _ r)
  have horb := P.hasAtMostOrbits_nerodeClass (hasAtMostOrbits_truncState Q Atom r M)
  have hdim (c : DataNerodeClass P.accepts P.accepts_equivariant) :
      (permSupp (Atom := Atom) c).card ≤ r' :=
    (P.card_permSupp_nerodeClass_le (exists_supports_truncState Q Atom r M) c).trans
      (Nat.le_max_right _ _)
  obtain ⟨q', hq', D, hD, hDL⟩ := exists_dra_of_nerode_bounds P.accepts_equivariant hr' horb hdim
  refine ⟨r', hr', hr'E, q', D, hD, hDL, ?_⟩
  apply (Config.hasAtMostOrbits_config (Fin q') Atom r').mono
  rw [Nat.card_fin]
  have hl := truncOrbitBound_le (Nat.card Q) r
  have hv : (r' + 1) ^ r' ≤ 2 ^ (2 ^ (2 * E + 1)) := succ_pow_self_le hr'E
  have hu : r' ^ r' ≤ 2 ^ (2 ^ (2 * E + 1)) :=
    (Nat.pow_le_pow_left (Nat.le_succ r') _).trans hv
  have hE : 2 ^ (2 * E + 1) + 2 ^ (2 * E + 1) ≤ 2 ^ (2 * E + 3) := by
    rw [show 2 * E + 3 = 2 * E + 1 + 2 by ring, pow_add 2 (2 * E + 1) 2]
    omega
  calc q' * (r' + 1) ^ r'
      ≤ (1 + (Nat.card Q + 1) ^ M * (M * r + 1) ^ (M * r)) * r' ^ r' * (r' + 1) ^ r' :=
        Nat.mul_le_mul_right _ hq'
    _ ≤ 2 ^ (2 ^ (2 * E + 3)) * 2 ^ (2 ^ (2 * E + 1)) * 2 ^ (2 ^ (2 * E + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hl hu) hv
    _ = 2 ^ (2 ^ (2 * E + 3) + (2 ^ (2 * E + 1) + 2 ^ (2 * E + 1))) := by
        rw [mul_assoc, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (2 ^ truncDRAConfigExponent n) := by
        apply Nat.pow_le_pow_right (by decide)
        change _ ≤ 2 ^ (2 * E + 4)
        rw [pow_succ 2 (2 * E + 3)]
        omega

/-- **Theorem 4 automaton with Section 9 bounds.** For an unambiguous equality-register automaton
`A` of size `n = |Q| + r + 1` whose reachable configurations all have nonempty languages, there is
a syntactic deterministic register automaton with at most `2 ^ truncRegisterExponent n` registers
and at most `2 ^ (2 ^ truncDRAConfigExponent n)` orbits of configurations, recognizing a
sublanguage of `L(A)`, which is universal iff `A` is universal. -/
theorem exists_dra_universal_iff_elementary {Atom S Q : Type*} [Infinite Atom] [Finite S]
    [Finite Q] {r : ℕ} (A : RegisterAutomaton (eqStructure Atom) S Q r)
    (hURA : A.IsUnambiguous)
    (hNonempty : ∀ w, ∀ c ∈ A.reachable w, (A.configLang c : Set (List (S × Atom))).Nonempty) :
    let n := uraDimension (Nat.card Q) r
    ∃ (r' : ℕ) (_ : 0 < r') (_ : r' ≤ 2 ^ truncRegisterExponent n) (q' : ℕ)
      (D : RegisterAutomaton (eqStructure Atom) S (Fin q') r'),
      D.IsDeterministic ∧ D.language ≤ A.language ∧
        (D.language = Set.univ ↔ A.language = Set.univ) ∧
        HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set (Config (Fin q') Atom r'))
          (2 ^ (2 ^ truncDRAConfigExponent n)) := by
  intro n
  obtain ⟨r', hr', hr'E, q', D, hD, hDL, horb⟩ := exists_dra_truncatedPowerset_elementary A
  refine ⟨r', hr', hr'E, q', D, hD, ?_, ?_, horb⟩
  · rw [hDL]
    exact truncatedPowersetDA_accepts_subset A _
  · rw [hDL]
    exact (truncatedPowersetDA_universal_iff A hURA hNonempty).symm

end Cslib.Automata.Register
