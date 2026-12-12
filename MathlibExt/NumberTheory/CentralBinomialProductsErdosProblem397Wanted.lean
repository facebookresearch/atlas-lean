/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Equal products of central binomial coefficients (Erdős Problem 397)

Erdős Problem 397: are there only finitely many solutions of `∏ᵢ C(2mᵢ, mᵢ) = ∏ⱼ C(2nⱼ, nⱼ)` with
the `mᵢ, nⱼ` distinct?
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.NumberTheory.CentralBinomialProductsErdosProblem397Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #397, https://www.erdosproblems.com/397 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006852 (`EP-397`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A solution is a pair of disjoint finite sets `M, N` (all indices distinct). Both sets are nonempty
and consist of positive integers, which only removes degenerate solutions (`C(0, 0) = 1`, empty
products), so the refutation is stronger than for the unrestricted count. Compared with the
formal-conjectures statement `ErdosProblems/397.lean` (stronger, since that statement has no
positivity or nonemptiness; no code imported).
-/

/-- Erdős Problem 397: only finitely many pairs of disjoint nonempty finite sets `M, N` of positive
integers satisfy `∏_{m ∈ M} C(2m, m) = ∏_{n ∈ N} C(2n, n)`. -/
def finitelyManyCentralBinomialProductEqualities : Prop :=
  {p : Finset ℕ × Finset ℕ | p.1.Nonempty ∧ p.2.Nonempty ∧ (∀ m ∈ p.1 ∪ p.2, 0 < m) ∧
    Disjoint p.1 p.2 ∧ ∏ m ∈ p.1, m.centralBinom = ∏ m ∈ p.2, m.centralBinom}.Finite

/-- Somani's identity, with `c = 8a² + 8a + 1`:
`C(2a, a) C(4a + 4, 2a + 2) C(2c, c) = C(2a + 2, a + 1) C(4a, 2a) C(2c + 2, c + 1)`.

It follows from the four ratio relations `(n + 1) C(2n + 2, n + 1) = 2 (2n + 1) C(2n, n)` at
`n = a`, `2a`, `2a + 1` and `c`: they turn both sides into rational multiples of
`C(2a, a) C(4a, 2a) C(2c, c)`, and the multiples agree because `2c + 1 = (4a + 1) (4a + 3)` and
`c + 1 = 2 (2a + 1)²`. -/
theorem centralBinom_identity (a : ℕ) :
    a.centralBinom * (2 * a + 2).centralBinom * (8 * a ^ 2 + 8 * a + 1).centralBinom =
      (a + 1).centralBinom * (2 * a).centralBinom *
        (8 * a ^ 2 + 8 * a + 1 + 1).centralBinom := by
  have h1 := Nat.succ_mul_centralBinom_succ a
  have h2 := Nat.succ_mul_centralBinom_succ (2 * a)
  have h3 := Nat.succ_mul_centralBinom_succ (2 * a + 1)
  have h4 := Nat.succ_mul_centralBinom_succ (8 * a ^ 2 + 8 * a + 1)
  have e : 2 * a + 1 + 1 = 2 * a + 2 := by ring
  rw [e] at h3
  have h1' : ((a : ℚ) + 1) * ((a + 1).centralBinom : ℚ) =
      2 * (2 * a + 1) * (a.centralBinom : ℚ) := by exact_mod_cast h1
  have h2' : (2 * (a : ℚ) + 1) * ((2 * a + 1).centralBinom : ℚ) =
      2 * (2 * (2 * a) + 1) * ((2 * a).centralBinom : ℚ) := by exact_mod_cast h2
  have h3' : (2 * (a : ℚ) + 2) * ((2 * a + 2).centralBinom : ℚ) =
      2 * (2 * (2 * a + 1) + 1) * ((2 * a + 1).centralBinom : ℚ) := by exact_mod_cast h3
  have h4' : (8 * (a : ℚ) ^ 2 + 8 * a + 1 + 1) *
        ((8 * a ^ 2 + 8 * a + 1 + 1).centralBinom : ℚ) =
      2 * (2 * (8 * (a : ℚ) ^ 2 + 8 * a + 1) + 1) *
        ((8 * a ^ 2 + 8 * a + 1).centralBinom : ℚ) := by exact_mod_cast h4
  have ha1 : ((a : ℚ) + 1) ≠ 0 := by positivity
  have ha2 : (2 * (a : ℚ) + 1) ≠ 0 := by positivity
  have ha3 : (2 * (a : ℚ) + 2) ≠ 0 := by positivity
  have ha4 : (8 * (a : ℚ) ^ 2 + 8 * a + 1 + 1) ≠ 0 := by positivity
  have hu : ((a + 1).centralBinom : ℚ) = 2 * (2 * a + 1) / (a + 1) * (a.centralBinom : ℚ) := by
    field_simp; linarith
  have hv : ((2 * a + 1).centralBinom : ℚ) =
      2 * (2 * (2 * a) + 1) / (2 * a + 1) * ((2 * a).centralBinom : ℚ) := by
    field_simp; linarith
  have hw : ((2 * a + 2).centralBinom : ℚ) =
      2 * (2 * (2 * a + 1) + 1) / (2 * a + 2) * ((2 * a + 1).centralBinom : ℚ) := by
    field_simp; linarith
  have hz : ((8 * a ^ 2 + 8 * a + 1 + 1).centralBinom : ℚ) =
      2 * (2 * (8 * (a : ℚ) ^ 2 + 8 * a + 1) + 1) / (8 * a ^ 2 + 8 * a + 1 + 1) *
        ((8 * a ^ 2 + 8 * a + 1).centralBinom : ℚ) := by
    field_simp; linarith
  have key : (a.centralBinom : ℚ) * ((2 * a + 2).centralBinom : ℚ) *
      ((8 * a ^ 2 + 8 * a + 1).centralBinom : ℚ) =
      ((a + 1).centralBinom : ℚ) * ((2 * a).centralBinom : ℚ) *
        ((8 * a ^ 2 + 8 * a + 1 + 1).centralBinom : ℚ) := by
    rw [hu, hz, hw, hv]
    field_simp
    ring
  exact_mod_cast key

/-- The set `{a, 2a + 2, 8a² + 8a + 1}` of indices on the left of Somani's identity. -/
def solutionLeft (a : ℕ) : Finset ℕ := {a, 2 * a + 2, 8 * a ^ 2 + 8 * a + 1}

/-- The set `{a + 1, 2a, 8a² + 8a + 2}` of indices on the right of Somani's identity. -/
def solutionRight (a : ℕ) : Finset ℕ := {a + 1, 2 * a, 8 * a ^ 2 + 8 * a + 1 + 1}

theorem solutionLeft_prod (a : ℕ) (ha : 2 ≤ a) :
    ∏ m ∈ solutionLeft a, m.centralBinom =
      a.centralBinom * (2 * a + 2).centralBinom * (8 * a ^ 2 + 8 * a + 1).centralBinom := by
  have h1 : a ∉ ({2 * a + 2, 8 * a ^ 2 + 8 * a + 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> nlinarith
  have h2 : 2 * a + 2 ∉ ({8 * a ^ 2 + 8 * a + 1} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    nlinarith
  rw [solutionLeft, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton,
    mul_assoc]

theorem solutionRight_prod (a : ℕ) (ha : 2 ≤ a) :
    ∏ m ∈ solutionRight a, m.centralBinom =
      (a + 1).centralBinom * (2 * a).centralBinom *
        (8 * a ^ 2 + 8 * a + 1 + 1).centralBinom := by
  have h1 : a + 1 ∉ ({2 * a, 8 * a ^ 2 + 8 * a + 1 + 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> nlinarith
  have h2 : 2 * a ∉ ({8 * a ^ 2 + 8 * a + 1 + 1} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    nlinarith
  rw [solutionRight, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton,
    mul_assoc]

theorem solutionLeft_sum (a : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ solutionLeft a, m = a + (2 * a + 2) + (8 * a ^ 2 + 8 * a + 1) := by
  have h1 : a ∉ ({2 * a + 2, 8 * a ^ 2 + 8 * a + 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> nlinarith
  have h2 : 2 * a + 2 ∉ ({8 * a ^ 2 + 8 * a + 1} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    nlinarith
  rw [solutionLeft, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

theorem disjoint_solutionLeft_solutionRight (a : ℕ) (ha : 2 ≤ a) :
    Disjoint (solutionLeft a) (solutionRight a) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [solutionLeft, solutionRight, Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl | rfl <;> rcases hx' with h | h | h <;> nlinarith

/--
Resolved false: Somani (using ChatGPT) found the identity `C(2a, a) C(4a + 4, 2a + 2) C(2c, c) =
C(2a + 2, a + 1) C(4a, 2a) C(2c + 2, c + 1)` with `c = 8a² + 8a + 1`; for every `a ≥ 2` the six
indices are distinct, which gives infinitely many solutions. erdosproblems.com/397 lists the problem
as disproved, with a Lean proof. Source: T. F. Bloom, Erdős Problems, Problem #397,
https://www.erdosproblems.com/397 (status DISPROVED (LEAN)); resolution: R. Somani (using ChatGPT),
erdosproblems.com/397; formal proof gist.github.com/llllvvuu/40d68cfa9de9f43eece07ff4fdc3b0ef
(397.lean), C(2a, a) C(4a + 4, 2a + 2) C(2c, c) = C(2a + 2, a + 1) C(4a, 2a) C(2c + 2, c + 1) for c
= 8a² + 8a + 1, a ≥ 2, https://www.erdosproblems.com/397.

Proof: `centralBinom_identity` is the identity; for `a ≥ 2` the sets `{a, 2a + 2, c}` and
`{a + 1, 2a, c + 1}` are disjoint, positive and have equal products, and `a ↦ ({a, 2a + 2, c},
{a + 1, 2a, c + 1})` is injective (the left set sums to `8a² + 11a + 3`), so the set of solutions
is infinite. Moved from `WantedExt`; the Lean proof is new and was written from the identity above,
not imported from the cited formalization.
-/
theorem finitelyManyCentralBinomialProductEqualities_refuted :
    ¬ finitelyManyCentralBinomialProductEqualities := by
  intro hfin
  let f : ℕ → Finset ℕ × Finset ℕ := fun k => (solutionLeft (k + 2), solutionRight (k + 2))
  have hmem : ∀ k, f k ∈ {p : Finset ℕ × Finset ℕ | p.1.Nonempty ∧ p.2.Nonempty ∧
      (∀ m ∈ p.1 ∪ p.2, 0 < m) ∧ Disjoint p.1 p.2 ∧
      ∏ m ∈ p.1, m.centralBinom = ∏ m ∈ p.2, m.centralBinom} := by
    intro k
    have hk : 2 ≤ k + 2 := by omega
    refine ⟨⟨k + 2, by simp [f, solutionLeft]⟩, ⟨k + 2 + 1, by simp [f, solutionRight]⟩, ?_,
      disjoint_solutionLeft_solutionRight _ hk, ?_⟩
    · intro m hm
      simp only [f, solutionLeft, solutionRight, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hm
      rcases hm with (h | h | h) | (h | h | h) <;> subst h <;> positivity
    · simp only [f]
      rw [solutionLeft_prod _ hk, solutionRight_prod _ hk]
      exact centralBinom_identity _
  have hinj : Function.Injective f := by
    intro k l hkl
    have h1 : solutionLeft (k + 2) = solutionLeft (l + 2) := congrArg Prod.fst hkl
    have h2 := solutionLeft_sum (k + 2) (by omega)
    have h3 := solutionLeft_sum (l + 2) (by omega)
    rw [h1, h3] at h2
    nlinarith
  exact Set.infinite_of_injective_forall_mem hinj hmem hfin

end MathlibExt.NumberTheory.CentralBinomialProductsErdosProblem397Wanted
