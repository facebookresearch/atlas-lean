/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Conditional donor census on neutral questions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret question model, p. 163. Vadhan allows answers from either of two
secrets. The fixed donor-quota and exact-lie counting experiment is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.NeutralDonorQuotaCensus
open Finset

/-- **Donor schedules consistent with the two aggregate readings and a neutral count.**
Separate labeled questions into $n$ neutral, $a$ answered correctly only by the first
parent, and $b$ answered correctly only by the second. A neutral question has the
same predicted bit for both; $c$ of them require a lie either way. A schedule chooses
the first parent on the three indicated subsets; the remaining sites use the second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret question model, p. 163. Vadhan allows either of two hidden secrets
to answer a question. The quota- and neutral-count fiber of schedules is defined here. -/
def schedules (n a b c r l z : ℕ) : Finset (Finset (Fin n) × Finset (Fin a) × Finset (Fin b)) :=
  univ.filter (fun u ↦ u.1.card=z ∧ u.1.card+u.2.1.card+u.2.2.card=r ∧
    c+(a-u.2.1.card)+u.2.2.card=l)

/-- **Exact conditional neutral-count census with a donor quota and lie total.**
For a fixed transcript let $c$ count neutral sites where both parents predict the
wrong answer. Given total first-parent use $r$ and total lies $l$, the proposed neutral
first-parent count $z$ fixes both directional counts by two doubled integer equations.
When the capacity and parity tests pass, the number of labeled schedules is a product
of three binomial coefficients. Otherwise the fiber is empty. Thus one cannot infer
a free interval of neutral uses by ignoring the parity of the two aggregates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret question model, p. 163. Vadhan poses two-secret list
identification. The labeled donor census conditional on exact quota and exact lies is derived
here. -/
theorem census (n a b c r l z : ℕ) :
    let f := (r+c+a-(z+l))/2; let s := (r+l-(z+c+a))/2
    let ok := z≤n ∧ f≤a ∧ s≤b ∧ 2*f+z+l=r+c+a ∧ 2*s+z+c+a=r+l
    (schedules n a b c r l z).card=
      (if ok then n.choose z*(a.choose f*b.choose s) else 0) := by
  classical
  intro f s ok
  let U : Finset (Finset (Fin n)) := univ.powersetCard z
  let A : Finset (Finset (Fin a)) := univ.powersetCard f
  let B : Finset (Finset (Fin b)) := univ.powersetCard s
  have cap {d : ℕ} (v : Finset (Fin d)) : v.card≤d := by simpa using v.card_le_univ
  have counts (u : Finset (Fin n) × Finset (Fin a) × Finset (Fin b))
      (fit : u∈schedules n a b c r l z) : ok ∧ u.1.card=z ∧ u.2.1.card=f ∧ u.2.2.card=s := by
    obtain ⟨uz,q,v⟩ := (mem_filter.mp fit).2
    have i := cap u.1; have j := cap u.2.1; have k := cap u.2.2
    dsimp only [ok,f,s]; omega
  by_cases h : ok
  · have eq : schedules n a b c r l z=U ×ˢ (A ×ˢ B) := by
      ext u; constructor
      · intro fit; obtain ⟨_,hz,hf,hs⟩ := counts u fit; simp [U,A,B,hz,hf,hs]
      · intro mem; obtain ⟨hz,hf,hs⟩ : u.1.card=z ∧ u.2.1.card=f ∧ u.2.2.card=s := by
          simpa [U,A,B] using mem
        apply mem_filter.mpr; refine ⟨mem_univ _,hz,?_,?_⟩ <;> dsimp only [ok] at h <;> omega
    simp [h,eq,U,A,B]
  · have em : schedules n a b c r l z=∅ := eq_empty_iff_forall_notMem.mpr
      (fun u fit ↦ h (counts u fit).1)
    simp [h,em]

end MathlibExt.InformationTheory.NeutralDonorQuotaCensus
