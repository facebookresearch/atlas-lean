/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.DLCoalQuartetGap

/-! # Conditional quartet gaps for the DLCoal law -/

@[expose] public section

open Biology.Phylogenetics.DLCoal

namespace Biology.Phylogenetics.DLCoal

/-- **Balanced quartet.** Start with one locus, unequal nonnegative duplication and loss
rates and positive species branches. The four distinct leaves `A,B,C,D` lie in the balanced
topology `((A,B),(C,D))`: the two pair ancestors are strictly below their common ancestor
`R`. Fix a positive-mass atom given every leaf count (each at least one) and the number
`I ≥ 1` of loci at `R`. For independent uniform copy choices, the conditional sharing
probabilities `x` for `a,b` and `y` for `c,d` have minimum at least `1/I`. The conditional
split probability of `ab|cd` exceeds that of `ac|bd` by strictly more than
`min (x - 1/I) (y - 1/I) / 12`. Positive-mass atoms express the almost-sure qualification
for these discrete counts.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §3.1, Proposition 1 and Lemma 1. -/
theorem_wanted balanced_quartet_gap (m : Model) (q : Fin 4 → List Bool)
    (I : ℕ) (X : Fin 4 → ℕ) :
    let ab := ancestor (q 0) (q 1)
    let cd := ancestor (q 2) (q 3)
    let r := ancestor ab cd
    let s := some (⟨r, I, X⟩ : Stratum)
    let P := m.conditional q s
    let x := P (.same r 0 1)
    let y := P (.same r 2 3)
    m.birth ≠ m.loss → m.IsQuartet q → r ≠ ab → r ≠ cd → 1 ≤ I → (∀ j, 1 ≤ X j) →
      0 < m.mass q s .any →
      1 / (I : ℝ) ≤ min x y ∧ min (x - 1 / I) (y - 1 / I) / 12 < P (.split 0 1) - P (.split 0 2)

/-- **Caterpillar quartet.** Start with one locus, unequal nonnegative duplication and loss
rates and positive species branches. The four distinct leaves have topology `(((A,B),C),D)`:
`R`, the ancestor of `A,B,C`, is strictly above the ancestor of `A,B` and strictly below
the quartet root. On each positive-mass atom fixing all four leaf counts (each at least one)
and `I ≥ 1` outgoing loci at `R`, the conditional probability `x` that the uniform `a,b`
share a locus at `R` is at least `1/I`. The conditional `ab|cd` minus `ac|bd` probability
is strictly greater than `(x - 1/I) / 3`.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §3.2, Proposition 2 and Lemma 7. -/
theorem_wanted caterpillar_quartet_gap (m : Model) (q : Fin 4 → List Bool)
    (I : ℕ) (X : Fin 4 → ℕ) :
    let ab := ancestor (q 0) (q 1)
    let r := ancestor ab (q 2)
    let s := some (⟨r, I, X⟩ : Stratum)
    let P := m.conditional q s
    let x := P (.same r 0 1)
    m.birth ≠ m.loss → m.IsQuartet q → r ≠ ab → ancestor r (q 3) ≠ r → 1 ≤ I →
      (∀ j, 1 ≤ X j) → 0 < m.mass q s .any →
      1 / (I : ℝ) ≤ x ∧ (x - 1 / I) / 3 < P (.split 0 1) - P (.split 0 2)

/-- **Joint survival.** On a species tree admitting a quartet, started from one locus and
with nonnegative duplication and loss rates `λ, μ`, write `Δ` for its depth and `σ` for the
least probability that all four species of a quartet have a surviving copy. For `λ < μ`,
`σ ≥ [exp (-(μ - λ) Δ) (1 - λ/μ)]⁴`; for `μ < λ`, `σ ≥ (1 - μ/λ)⁴`.
The four species need not have independent copy counts.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §4.1, Lemma 13. -/
theorem_wanted quartet_survival_lower (m : Model) : (∃ q, m.IsQuartet q) →
    (m.birth < m.loss →
      (Real.exp (-((m.loss : ℝ) - m.birth) * m.depth) * (1 - (m.birth : ℝ) / m.loss)) ^ 4 ≤
        m.survival) ∧
    (m.loss < m.birth → (1 - (m.loss : ℝ) / m.birth) ^ 4 ≤ m.survival)

/-- **Survival-conditioned quartet gap.** With one founder, unequal nonnegative birth and
loss rates and positive species branches, take any four distinct species with unrooted
split `AB|CD`: at least one of its pair ancestors is strictly below the quartet root, so an
edge separates the two pairs. This includes every position of the root on the quartet.
Condition *only* on survival in all four species. The conditional probability of concordance
minus `1/3` is at least `(2/3) min (1 - exp (-f)) (1/8) σ³/α³`, where `f` is the shortest
branch, `σ` the worst quartet survival probability and `α` the largest vertex mean.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §4.3, Lemmas 16–17. -/
theorem_wanted survival_conditioned_quartet_gap (m : Model) (q : Fin 4 → List Bool) :
    let ab := ancestor (q 0) (q 1)
    let cd := ancestor (q 2) (q 3)
    let root := ancestor ab cd
    m.birth ≠ m.loss → m.IsQuartet q → (root ≠ ab ∨ root ≠ cd) →
      (2 / 3) * min (1 - Real.exp (-m.minBranch)) (1 / 8) * m.survival ^ 3 /
        m.maxExpectedCopies ^ 3 ≤ m.conditional q none (.split 0 1) - 1 / 3

end Biology.Phylogenetics.DLCoal
