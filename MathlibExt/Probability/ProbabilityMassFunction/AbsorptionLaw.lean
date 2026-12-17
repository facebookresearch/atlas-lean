/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Absorption laws of graded Markov kernels

For a Markov kernel `K : S → PMF S`, `iterLaw K k s` is the law of the state after `k` steps
from `s`. A kernel is graded by `m : S → ℕ` when every state is either absorbing (`K s` is the
point mass at `s`) or moves only to states of strictly smaller grade. Then the law after `k`
steps does not change once `k ≥ m s`, and this common value, the absorption law, satisfies the
first-step recursion.
-/

@[expose] public section

namespace MathlibExt.Probability.AbsorptionLaw

variable {S : Type*}

/-- **Law after `k` steps.** For a Markov kernel `K : S → PMF S`, `k ∈ ℕ` and a state `s`, the
law of the state after `k` steps of the Markov chain with transition law `K` started at `s`: the
point mass at `s` for `k = 0`, and the law of the first step `K s` followed by `k - 1` further
steps for `k ≥ 1`.

Source: introduced here. -/
noncomputable def iterLaw (K : S → PMF S) : ℕ → S → PMF S
  | 0, s => PMF.pure s
  | k + 1, s => (K s).bind (iterLaw K k)

/-- **Graded kernel.** A Markov kernel `K : S → PMF S` is graded by `m : S → ℕ` when every state
`s` is either absorbing (`K s` is the point mass at `s`) or moves only to states of smaller grade:
`m s' < m s` for every state `s'` charged by `K s`.

Source: introduced here. -/
def IsGraded (K : S → PMF S) (m : S → ℕ) : Prop :=
  ∀ s, K s = PMF.pure s ∨ ∀ s' ∈ (K s).support, m s' < m s

-- Binding two kernels that agree on the support gives the same law.
theorem bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private theorem iterLaw_of_pure {K : S → PMF S} {s : S} (h : K s = PMF.pure s) (k : ℕ) :
    iterLaw K k s = PMF.pure s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterLaw, h, PMF.pure_bind, ih]

private theorem iterLaw_succ_eq {K : S → PMF S} {m : S → ℕ} (hK : IsGraded K m) :
    ∀ k s, m s ≤ k → iterLaw K k s = iterLaw K (k + 1) s := by
  intro k
  induction k with
  | zero =>
    intro s hs
    rcases hK s with h | h
    · rw [iterLaw_of_pure h, iterLaw_of_pure h]
    · obtain ⟨s', hs'⟩ := (K s).support_nonempty
      exact absurd (h s' hs') (by omega)
  | succ k ih =>
    intro s hs
    rcases hK s with h | h
    · rw [iterLaw_of_pure h, iterLaw_of_pure h]
    · change (K s).bind (iterLaw K k) = (K s).bind (iterLaw K (k + 1))
      exact bind_congr_support _ fun s' hs' => ih s' (by have := h s' hs'; omega)

-- The law after `k ≥ m s` steps is the law after `m s` steps.
theorem iterLaw_eq_of_le {K : S → PMF S} {m : S → ℕ} (hK : IsGraded K m) {s : S} {k : ℕ}
    (hk : m s ≤ k) : iterLaw K k s = iterLaw K (m s) s := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [← iterLaw_succ_eq hK k s hk, ih]

/-- **Absorption law.** For a Markov kernel `K : S → PMF S`, a grade `m : S → ℕ` and a state `s`,
the law of the state after `m s` steps of `K` from `s` (`iterLaw K (m s) s`). When `K` is graded
by `m`, this is also the law after any number `k ≥ m s` of steps (`iterLaw_eq_of_le`).

Source: introduced here. -/
noncomputable def absorbLaw (K : S → PMF S) (m : S → ℕ) (s : S) : PMF S := iterLaw K (m s) s

theorem absorbLaw_of_pure {K : S → PMF S} {m : S → ℕ} {s : S} (h : K s = PMF.pure s) :
    absorbLaw K m s = PMF.pure s :=
  iterLaw_of_pure h _

/-- **First-step recursion of the absorption law of a graded kernel.** Let $K$ be a Markov kernel
on a type $S$, a probability mass function $K(s)$ on $S$ for each state $s$, and let
$m : S \to \mathbb N$ be a grade for $K$: every state $s$ either is absorbing ($K(s)$ is the point
mass at $s$) or moves only to states of smaller grade ($m(s') < m(s)$ whenever $K(s)(s') > 0$).
Let $A(s)$ be the law of the state after $m(s)$ steps of $K$ from $s$ (`absorbLaw`). If
$m(s') < m(s)$ for every $s'$ with $K(s)(s') > 0$, then $A(s)(t) = \sum_{s'} K(s)(s')\, A(s')(t)$
for every state $t$.

Source: derived here, by induction on the number of steps. -/
theorem absorbLaw_of_lt {K : S → PMF S} {m : S → ℕ} (hK : IsGraded K m) {s : S}
    (h : ∀ s' ∈ (K s).support, m s' < m s) :
    absorbLaw K m s = (K s).bind (absorbLaw K m) := by
  obtain ⟨s₀, hs₀⟩ := (K s).support_nonempty
  obtain ⟨k, hk⟩ : ∃ k, m s = k + 1 := ⟨m s - 1, by have := h s₀ hs₀; omega⟩
  rw [absorbLaw, hk, iterLaw]
  exact bind_congr_support _ fun s' hs' => iterLaw_eq_of_le hK (by have := h s' hs'; omega)

end MathlibExt.Probability.AbsorptionLaw
