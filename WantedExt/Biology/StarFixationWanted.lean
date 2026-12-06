/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Moran

@[expose] public section

open Filter
open scoped Topology

namespace WantedExt.Biology.PopulationGenetics.Star

/-- Birth–death transition probabilities on a Star with `N = n + 2` vertices.
State `k < N` has a resident centre and `k` mutant leaves; state `N + k` has a
mutant centre and `k` mutant leaves. Reproduction is proportional to fitness
(mutants `r`, residents `1`), followed by replacement of a uniformly chosen
neighbour. The only changes are a centre flip or a leaf-count change. -/
noncomputable def starProb (r : ℝ) (n : ℕ) (i j : Fin (2 * n + 4)) : ℝ :=
  let k := (i : ℕ) % (n + 2)
  let c := n + 2 ≤ (i : ℕ)
  let total : ℝ := if c then r * (k + 1) + (n + 1 - k) else r * k + (n + 2 - k)
  let flip : ℝ := if c then (n + 1 - k) / total else r * k / total
  let leaf : ℝ := if c then r / total * ((n + 1 - k) / (n + 1))
    else 1 / total * (k / (n + 1))
  flip * (if (j : ℕ) = (if c then k else n + 2 + k) then 1 else 0)
    + leaf * (if (if c then (j : ℕ) = (i : ℕ) + 1 else (j : ℕ) + 1 = (i : ℕ))
        then 1 else 0)
    + (1 - flip - leaf) * (if i = j then 1 else 0)

/-- Probability of fixation by step `t` for a uniformly placed single mutant.
The initial mutant is on a leaf with probability `(n + 1) / (n + 2)` and on
the centre with probability `1 / (n + 2)`; the last state is absorbing fixation. -/
noncomputable def starFixationByTime (n : ℕ) (P : StochasticMatrix (2 * n + 3))
    (t : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) / (n + 2) * P.matPow t 1 (Fin.last (2 * n + 3))
    + 1 / (n + 2) * P.matPow t ⟨n + 2, by omega⟩ (Fin.last (2 * n + 3))

/-- Eventual fixation probability, the supremum of the probabilities of fixation
by each finite time, for the absorbing Star chain. -/
noncomputable def starFixation (n : ℕ) (P : StochasticMatrix (2 * n + 3)) : ℝ :=
  sSup (Set.range (starFixationByTime n P))

/-- The nonneutral Star formula. At `r = 1` its quotients have zero denominators;
the intended neutral value is the continuous extension, stated separately below. -/
noncomputable def starFixationFormula (r : ℝ) (n : ℕ) : ℝ :=
  let hc := (r * (n + 1) + 1) / (r * (n + 1) + r ^ 2)
  let hl := (n + 1 + r) / (r ^ 2 * (n + 1) + r)
  ((n + 1 : ℕ) : ℝ) / (n + 2) * ((hl - 1) / (hc * hl ^ (n + 1) - 1))
    + 1 / (n + 2) * ((hc - 1) / (hc * hl ^ (n + 1) - 1))

/-- **Fixation probability on the Star.** For the connected undirected Star of
size `N = n + 2 ≥ 2`, birth–death updating with mutant fitness `r > 0` and
resident fitness `1`, and uniform initial placement, the fixation probability
is the displayed Star formula when `r ≠ 1`. At neutrality it is `1 / N`, also
the limit of that formula as `r → 1`. For each fixed advantageous fitness
`r > 1`, its ratio to the Clique fixation probability at fitness `r²` tends to
`1` as `N → ∞`. The Star limit `1 - r⁻²` exceeds the Clique limit `1 - r⁻¹`.

The hypothesis `hP` specifies the reduced Star chain; `StochasticMatrix`
supplies nonnegative transition probabilities and row sums of one. Writing
`N = n + 2` enforces the source's nondegenerate population-size condition.

Sources: A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak,
“Amplification on undirected population structures: Comets beat stars”,
Scientific Reports (2017), https://doi.org/10.1038/s41598-017-00107-w;
M. Broom and J. Rychtář, “An analysis of the fixation probability of a mutant
on special classes of non-directed graphs”, Proceedings of the Royal Society A
464 (2008), 2609–2627. -/
theorem_wanted star_fixation
    (P : ℝ → (n : ℕ) → StochasticMatrix (2 * n + 3))
    (hP : ∀ (r : ℝ), 0 < r → ∀ (n : ℕ) (i j : Fin (2 * n + 4)),
      (P r n).prob i j = starProb r n i j) :
    (∀ (r : ℝ), 0 < r → ∀ (n : ℕ),
      Tendsto (starFixationByTime n (P r n)) atTop (𝓝 (starFixation n (P r n))) ∧
      (r ≠ 1 → starFixation n (P r n) = starFixationFormula r n)) ∧
    (∀ (n : ℕ), starFixation n (P 1 n) = 1 / (n + 2)) ∧
    (∀ (n : ℕ), Tendsto (fun r : ℝ => starFixationFormula r n)
      (𝓝[≠] (1 : ℝ)) (𝓝 (1 / (n + 2)))) ∧
    (∀ (r : ℝ), 1 < r →
      Tendsto (fun n : ℕ => starFixation n (P r n) /
        MathlibExt.Biology.PopulationGenetics.Moran.moranFixation (r ^ 2) (n + 2) 1)
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => starFixation n (P r n)) atTop (𝓝 (1 - (r ^ 2)⁻¹)) ∧
      Tendsto (fun n : ℕ =>
        MathlibExt.Biology.PopulationGenetics.Moran.moranFixation r (n + 2) 1)
        atTop (𝓝 (1 - r⁻¹)) ∧
      1 - r⁻¹ < 1 - (r ^ 2)⁻¹)

end WantedExt.Biology.PopulationGenetics.Star
