/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Determinization

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Elementary size bounds for equality-register determinization

The recursive split bound gives a singly exponential number of registers. Counting finite control
and equality orbits of register valuations gives a doubly exponential bound on configuration orbits
of the *same* syntactic automaton. The size parameter counts control states and registers of the two
input automata. No bound on the finite label set or on formula lengths is needed for these counts.

These are bounds on the existence witnesses of Klin, Lasota and Toruńczyk, *Nondeterministic
and co-Nondeterministic Implies Deterministic, for Data Languages*, FoSSaCS 2021, §9. This
module does not claim that a witness has been computed from the two descriptions.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal

/-- Size parameter for a pair of automata: total control states and registers, plus one. -/
def pairDimension (q₁ r₁ q₂ r₂ : ℕ) : ℕ := q₁ + r₁ + q₂ + r₂ + 1

/-- Polynomial exponent `2 * n * (n + n * n + 2 * n * (n * n) + n)` bounding the number of
registers (`r ≤ 2 ^ registerExponent n`) in terms of `pairDimension` `n`. -/
def registerExponent (n : ℕ) : ℕ := 2 * n * (n + n * n + 2 * n * (n * n) + n)

/-- Polynomial `n + n * n + registerExponent n * n + 2 * (registerExponent n + 1) + 2` bounding the
second exponent for configuration orbits (`≤ 2 ^ (2 ^ configExponent n)`). -/
def configExponent (n : ℕ) : ℕ :=
  n + n * n + registerExponent n * n + 2 * (registerExponent n + 1) + 2

/-- If `l + 1 ≤ 2 ^ a` and `d + 1 ≤ 2 ^ b`, then
`splitSupportBound k l d + 1 ≤ 2 ^ (k * (a + k * (b * d) + b))`. -/
theorem support_le_pow (k l d a b : ℕ) (hl : l + 1 ≤ 2 ^ a) (hd : d + 1 ≤ 2 ^ b) :
    splitSupportBound k l d + 1 ≤ 2 ^ (k * (a + k * (b * d) + b)) := by
  induction k generalizing l a with
  | zero => simp [splitSupportBound]
  | succ k ih =>
    let c := (d + 1) ^ d
    have hc : 1 ≤ c := Nat.one_le_pow _ _ (by omega)
    have hca : l * c + 1 ≤ 2 ^ (a + b * d) := calc
      l * c + 1 ≤ (l + 1) * c := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ 2 ^ a * (2 ^ b) ^ d := Nat.mul_le_mul hl (Nat.pow_le_pow_left hd d)
      _ = _ := by rw [← pow_mul, ← pow_add]
    let e := k * (a + b * d + k * (b * d) + b)
    let z := splitSupportBound k (l * c) d
    have hz : z + 1 ≤ 2 ^ e := ih (l * c) (a + b * d) hca
    have hstep : l * (d + z) + 1 ≤ (l + 1) * (d + 1) * (z + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    change l * (d + z) + 1 ≤ _
    calc l * (d + z) + 1 ≤ (l + 1) * (d + 1) * (z + 1) := hstep
      _ ≤ 2 ^ a * 2 ^ b * 2 ^ e := Nat.mul_le_mul (Nat.mul_le_mul hl hd) hz
      _ = 2 ^ (a + b + e) := by rw [pow_add, pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [e]
        have heq : (k + 1) * (a + (k + 1) * (b * d) + b) =
            a + b + k * (a + b * d + k * (b * d) + b) + (k + 1) * (b * d) := by ring
        rw [heq]
        exact Nat.le_add_right _ _

/-- `pairOrbitBound q₁ r₁ q₂ r₂ + 1 ≤ 2 ^ (n + n * n)` for `n = pairDimension q₁ r₁ q₂ r₂`. -/
theorem inputOrbit_le (q₁ r₁ q₂ r₂ : ℕ) :
    let n := pairDimension q₁ r₁ q₂ r₂
    pairOrbitBound q₁ r₁ q₂ r₂ + 1 ≤ 2 ^ (n + n * n) := by
  let n := pairDimension q₁ r₁ q₂ r₂
  have hq : q₁ + q₂ + 1 ≤ 2 ^ n := by
    apply le_trans _ (Nat.lt_two_pow_self (n := n)).le
    dsimp [n, pairDimension]
    omega
  have h1 : r₁ + 1 ≤ n := by dsimp [n, pairDimension]; omega
  have h2 : r₂ + 1 ≤ n := by dsimp [n, pairDimension]; omega
  have hb (t : ℕ) (ht : t + 1 ≤ n) : (t + 1) ^ t ≤ 2 ^ (n * n) := calc
    (t + 1) ^ t ≤ (2 ^ n) ^ t := Nat.pow_le_pow_left (ht.trans Nat.lt_two_pow_self.le) _
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
    _ = _ := (pow_mul _ _ _).symm
  let v := 2 ^ (n * n)
  change q₁ * (r₁ + 1) ^ r₁ + q₂ * (r₂ + 1) ^ r₂ + 1 ≤ 2 ^ (n + n * n)
  calc _ ≤ q₁ * v + q₂ * v + v := Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left _ (hb _ h1)) (Nat.mul_le_mul_left _ (hb _ h2)))
          (Nat.one_le_two_pow (n := n * n))
    _ = (q₁ + q₂ + 1) * v := by ring
    _ ≤ 2 ^ n * v := Nat.mul_le_mul_right _ hq
    _ = _ := (pow_add _ _ _).symm

/-- Elementary majorants of the numerical budgets of `exists_dra_of_complementary_nras`: the
register budget `detRegisterBound l d` is at most `2 ^ registerExponent n`, and the control budget
times the number of register-valuation orbits is at most `2 ^ (2 ^ configExponent n)`. -/
theorem state_budgets (q₁ r₁ q₂ r₂ : ℕ) :
    let n := pairDimension q₁ r₁ q₂ r₂
    let l := pairOrbitBound q₁ r₁ q₂ r₂
    let d := max r₁ r₂
    let r := detRegisterBound l d
    r ≤ 2 ^ registerExponent n ∧
      splitOrbitBound l d * r ^ r * (r + 1) ^ r ≤ 2 ^ (2 ^ configExponent n) := by
  let n := pairDimension q₁ r₁ q₂ r₂
  let l := pairOrbitBound q₁ r₁ q₂ r₂
  let d := max r₁ r₂
  let r := detRegisterBound l d
  let R := registerExponent n
  let a := n + n * n
  let c := a + R * n + 2 * (R + 1)
  have hdn : d + 1 ≤ n := by dsimp [n, d, pairDimension]; omega
  have hd : d ≤ n := by omega
  have hl : l + 1 ≤ 2 ^ a := inputOrbit_le q₁ r₁ q₂ r₂
  have hS : splitSupportBound (2 * d) l d + 1 ≤ 2 ^ R := by
    apply (support_le_pow _ _ _ a n hl (hdn.trans Nat.lt_two_pow_self.le)).trans
    apply Nat.pow_le_pow_right (by decide)
    dsimp only [R, a, registerExponent]
    gcongr
  have hr : r ≤ 2 ^ R := max_le (Nat.one_le_two_pow) (by omega)
  refine ⟨hr, ?_⟩
  have hsplit : splitOrbitBound l d ≤ 2 ^ (2 ^ c) := by
    apply Nat.pow_le_pow_right (by decide)
    calc l * (splitSupportBound (2 * d) l d + 1) ^ d ≤ 2 ^ a * (2 ^ R) ^ d :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hS d)
      _ = 2 ^ (a + R * d) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ c := by
        apply Nat.pow_le_pow_right (by decide)
        exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) a).trans (Nat.le_add_right _ _)
  have hr1 : r + 1 ≤ 2 ^ (R + 1) := by
    rw [pow_succ]
    have hp := Nat.one_le_two_pow (n := R)
    omega
  have hval : (r + 1) ^ r ≤ 2 ^ (2 ^ c) := calc
    _ ≤ (2 ^ (R + 1)) ^ r := Nat.pow_le_pow_left hr1 _
    _ = 2 ^ ((R + 1) * r) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (2 ^ c) := by
      apply Nat.pow_le_pow_right (by decide)
      calc (R + 1) * r ≤ 2 ^ (R + 1) * 2 ^ R := Nat.mul_le_mul Nat.lt_two_pow_self.le hr
        _ = 2 ^ (R + 1 + R) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [c]; omega)
  have halloc : r ^ r ≤ 2 ^ (2 ^ c) := (Nat.pow_le_pow_left (Nat.le_succ r) _).trans hval
  calc _ ≤ 2 ^ (2 ^ c) * 2 ^ (2 ^ c) * 2 ^ (2 ^ c) :=
            Nat.mul_le_mul (Nat.mul_le_mul hsplit halloc) hval
    _ = 2 ^ (2 ^ c + 2 ^ c + 2 ^ c) := by
      rw [pow_add (2 : ℕ) (2 ^ c + 2 ^ c) (2 ^ c), pow_add (2 : ℕ) (2 ^ c) (2 ^ c)]
    _ ≤ 2 ^ (2 ^ (c + 2)) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [pow_add (2 : ℕ) c 2]
      change 2 ^ c + 2 ^ c + 2 ^ c ≤ 2 ^ c * 4
      omega

/-- **Elementary bounds for Theorem 1** (Klin, Lasota and Toruńczyk, §9). From complementing
nondeterministic equality-register automata of combined state/register size `n` one obtains a
single deterministic machine recognizing the first language with at most `2 ^ registerExponent n`
registers and at most `2 ^ (2 ^ configExponent n)` orbits of configurations. The same result
applies to the second language by exchanging the input automata. -/
theorem exists_dra_with_elementary_bounds {Atom S Q₁ Q₂ : Type*} [Infinite Atom] [Finite S]
    [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q₁ r₁)
    (B : RegisterAutomaton (eqStructure Atom) S Q₂ r₂) (hB : B.language = A.languageᶜ) :
    let n := pairDimension (Nat.card Q₁) r₁ (Nat.card Q₂) r₂
    ∃ (r : ℕ) (_ : 0 < r) (_ : r ≤ 2 ^ registerExponent n) (q : ℕ)
      (D : RegisterAutomaton (eqStructure Atom) S (Fin q) r),
      D.IsDeterministic ∧ D.language = A.language ∧ HasAtMostOrbits (Equiv.Perm Atom)
        (Set.univ : Set (Config (Fin q) Atom r)) (2 ^ (2 ^ configExponent n)) := by
  let l := pairOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂
  let d := max r₁ r₂
  let r := detRegisterBound l d
  obtain ⟨q, hq, D, hd, he⟩ := exists_dra_of_complementary_nras A B rfl hB
  obtain ⟨hr, ho⟩ := state_budgets (Nat.card Q₁) r₁ (Nat.card Q₂) r₂
  refine ⟨r, Nat.zero_lt_one.trans_le (Nat.le_max_left _ _), hr, q, D, hd, he, ?_⟩
  apply (Config.hasAtMostOrbits_config (Fin q) Atom r).mono
  rw [Nat.card_fin]
  exact (Nat.mul_le_mul_right _ hq).trans ho

end Cslib.Automata.Register
