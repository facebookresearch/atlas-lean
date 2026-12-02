/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Sprime maximum-scoring segment statistic

On one chromosome, Sprime scores increasing subsequences of alleles retained at outgroup
frequency at most $0.01$. The score of a subsequence is the sum of the scores of consecutive
selected pairs, not necessarily consecutive alleles in the input. A table built in index order
stores the maximum score ending at each allele; a singleton can always start with score zero.
The statistic is the largest endpoint score, with zero as the convention for no retained alleles.

The input is already filtered and ordered. Target genotypes, phased or unphased, enter only via
diploid allele copy counts; outgroup genotypes enter only via frequencies. The choice of outgroup,
estimation of local rates from a genetic map, reconstruction of a maximizing segment, repeated
removal and rescoring at a threshold, and validation against an archaic genome are not modelled.

## References

* Sharon R. Browning, Brian L. Browning, Ying Zhou, Serena Tucci, and Joshua M. Akey,
  *Analysis of Human Sequence Data Reveals Two Pulses of Archaic Denisovan Admixture*,
  Cell 173(1) (2018), 53–61.e9, STAR Methods, “Details of the Sprime algorithm”,
  especially “S*-type scoring” and “The scoring function”,
  <https://doi.org/10.1016/j.cell.2018.02.031>.
* Vincent Plagnol and Jeffrey D. Wall, *Possible Ancestral Structure in Human Populations*,
  PLoS Genetics 2(7) (2006), e105, Materials and Methods, “Definition of S*”
  (the original endpoint recurrence), <https://doi.org/10.1371/journal.pgen.0020105>.
-/

@[expose] public section

open scoped BigOperators

namespace Domains.Biology.PopulationGenetics.Sprime

/-- **Sprime maximum-scoring segment statistic.** Let `V` be the number of retained alleles on one
chromosome and `N` the number of diploid target individuals. The positions in base pairs are
nondecreasing in allele index. Equal positions are allowed, but such a pair has distance zero.
`dose i a` is the copy count in `{0, 1, 2}` (regardless of phase), `outgroupFreq a` lies in
`[0, 0.01]` after filtering, and `mutationRate a b` is a supplied positive local mutation rate per
centimorgan per meiosis for `a < b`.

For `a < b`, the pair score `T(a, b)` is `⊥` (minus infinity) if the distance is outside the closed
range `[10, 20000]` base pairs or the sum of products of target doses is zero. Otherwise, with
$D = \sum_i |X_{ia} - X_{ib}|$ and $n = \min(\sum_i X_{ia}, \sum_i X_{ib})$, it is
$6000w(1 - e^{-0.01/m})/(1 - e^{-1}) - 25000D/n$ for $m =$ `mutationRate a b`.
Here $w = 1$ if the **second** allele's outgroup frequency is zero, and $w = 4/5$ otherwise.
Shared carriers ensure $n > 0$; when `N = 0` all pairs are forbidden.

The score of a selected increasing subsequence sums `T` over consecutive selected pairs. The
recurrence considers each earlier index `a` at endpoint `b`, taking the maximum of zero (a
singleton) and the earlier endpoint score plus `T(a, b)`. Forbidden extensions stay at `⊥`. Return
the maximum over endpoints, or zero if `V = 0`, extending the nonempty recurrence of Browning
et al. (2018), STAR Methods, “Details of the Sprime algorithm” (“S*-type scoring” and
“The scoring function”, <https://doi.org/10.1016/j.cell.2018.02.031>). No maximizing indices are
returned, so ties require no choice. -/
noncomputable def maxSegmentScore {V N : ℕ} (position : Fin V → ℕ)
    (dose : Fin N → Fin V → Fin 3) (outgroupFreq : Fin V → ℝ)
    (mutationRate : Fin V → Fin V → ℝ) (_hpos : Monotone position)
    (_hfreq : ∀ a, outgroupFreq a ∈ Set.Icc 0 (1 / 100))
    (_hm : ∀ a b, a < b → 0 < mutationRate a b) : ℝ := by
  classical
  let pairScore (a b : Fin V) : WithBot ℝ :=
    let distance := position b - position a
    if 10 ≤ distance ∧ distance ≤ 20000 ∧ 0 < ∑ i, (dose i a).val * (dose i b).val then
      let D : ℝ := ∑ i, |((dose i a).val : ℝ) - (dose i b).val|
      let n : ℝ := min (∑ i, ((dose i a).val : ℝ)) (∑ i, ((dose i b).val : ℝ))
      let w : ℝ := if outgroupFreq b = 0 then 1 else 4 / 5
      let m := mutationRate a b
      ↑(6000 * w * ((1 - Real.exp (-(1 / 100) / m)) / (1 - Real.exp (-1))) - 25000 * (D / n))
    else ⊥
  let table := Fin.foldl V (fun (table : Vector (WithBot ℝ) V) b =>
    let endpoint := Fin.foldl b.val (fun best a =>
      let a := a.castLE (Nat.le_of_lt b.isLt)
      max best (table[a.val] + pairScore a b)) 0
    table.set b.val endpoint) (Vector.replicate V 0)
  exact (Fin.foldl V (fun best b => max best (table[b.val])) 0).unbotD 0

end Domains.Biology.PopulationGenetics.Sprime
