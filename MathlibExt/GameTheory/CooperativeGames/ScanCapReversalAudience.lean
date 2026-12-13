/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Smallest audiences supporting alternating cap settlements -/

@[expose] public section
namespace MathlibExt.GameTheory.ScanCapReversalAudience

/-- **Credited admissions at one museum under a per-pass scan cap.** The five
counts give the numbers of annual passholders visiting that museum exactly one
through five times. Each holder visits just one museum. At a nonnegative integer
cap $k$, at most $k$ scans per holder count towards dividing pass revenue in
proportion to credited scans. Cap one counts people and cap five counts all visits.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns splitting
a shared amount. The two-museum scan rule is specified here. -/
def scans (a : Fin 5 → ℤ) (k : ℤ) := min 1 k * a 0 + min 2 k * a 1 + min 3 k * a 2+
  min 4 k * a 3 + min 5 k * a 4

/-- **Three alternating settlement leads require four passholders per unit of requested lead.**
Let $u,v,w$ be positive whole numbers. The museums must tie on unique visitors and
on total visits. At caps two and four the first museum must lead by at least $u$
and $w$ scans; at cap three the second must lead by at least $v$. Among all pairs
of nonnegative integral visit histograms the least combined turnout is $4(u+v+w)$.
At this turnout the histograms are unique: the first consists only of two- and
four-visit holders and the second only of one-, three- and five-visit holders.
Their counts and thus all three actual margins are pinned, even though only lower
bounds on the margins were requested.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares allocations.
The minimum audience supporting these cap reversals is derived here. -/
theorem audience (u v w : ℤ) (leads : 0 < u ∧ 0 < v ∧ 0 < w) :
    let A : Fin 5 → ℤ := ![0, 2 * u + v, 0, v + 2 * w, 0]
    let B : Fin 5 → ℤ := ![u, 0, u + 2 * v + w, 0, w]
    let ok := fun a b : Fin 5 → ℤ => (∀ i, 0≤a i ∧ 0≤b i) ∧
      scans a 1=scans b 1 ∧ scans a 5=scans b 5 ∧ u≤scans a 2 - scans b 2 ∧
      v≤scans b 3 - scans a 3 ∧ w≤scans a 4 - scans b 4
    ok A B ∧ scans A 1 + scans B 1=4 * (u + v + w) ∧ ∀ a b, ok a b →
      4 * (u + v + w)≤scans a 1 + scans b 1 ∧
        (scans a 1 + scans b 1=4 * (u + v + w) ↔ a=A ∧ b=B) := by
  intro A B ok; obtain ⟨pu, pv, pw⟩ := leads
  have feasible : ok A B := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [A, B] <;> omega
    all_goals norm_num [A, B, scans]; omega
  have size : scans A 1 + scans B 1=4 * (u + v + w) := by norm_num [A, B, scans]; ring
  refine ⟨feasible, size, ?_⟩; intro a b obs; obtain ⟨pos, cap1, cap5, h2, h3, h4⟩ := obs
  have n0 := pos 0; have n1 := pos 1; have n2 := pos 2; have n3 := pos 3; have n4 := pos 4
  norm_num [scans] at cap1 cap5 h2 h3 h4 ⊢
  constructor
  · omega
  · constructor
    · intro eq; constructor <;> funext i <;> fin_cases i <;> dsimp [A, B] <;> omega
    · rintro ⟨rfl, rfl⟩; simpa [scans] using size

end MathlibExt.GameTheory.ScanCapReversalAudience
