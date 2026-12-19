/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# Partitioned D-statistics for five taxa

With an ancestral outgroup, the first four alleles suffice to count each pattern. On each
nonempty partition, the statistic is twice the fraction of ABBA sites minus one. We show
that these three values have the specified five-taxon count ratios. This construction does
not assert a probabilistic interpretation of the ratios.
-/

@[expose] public section

namespace WantedExt.Biology.PartitionedDStatisticWanted

/-- The number of sites i in a finite set s whose allele states x_i at the five taxa
(P₁, P₂, P₃₁, P₃₂, O), with false the ancestral allele A and true the derived allele B, equal a
given pattern. -/
def sitePatternCount {ι : Type*} (s : Finset ι) (x : ι → Fin 5 → Bool)
    (pattern : Fin 5 → Bool) : ℕ :=
  (s.filter fun i => x i = pattern).card

/-- **Partitioned D-statistics** (Eaton and Ree 2013). For finitely many biallelic
sites ordered `(P₁, P₂, P₃₁, P₃₂, O)`, with ancestral outgroup (`hO`), return
`(D₁, D₂, D₁₂)` as coordinates `0, 1, 2`. Their ABBA-minus-BABA ratios respectively
use derived alleles present only in `P₃₁`, only in `P₃₂`, and in both lineages.
The hypotheses `h1`, `h2`, `h12` restrict each ratio to its statistical domain:
its pair has a positive total count. Counts are cast to reals before subtraction.
The species-tree and gene-flow assumptions govern interpretation, not computation.

Source: D. A. R. Eaton and R. H. Ree, "Inferring phylogeny and introgression using
RADseq data: an example from flowering plants (Pedicularis: Orobanchaceae)",
Systematic Biology 62 (2013), 689–706, Materials and Methods, "Partitioned
D-statistic test", and Figure 3, https://doi.org/10.1093/sysbio/syt032.
For the four-taxon convention: Durand, Patterson, Reich and Slatkin (2011),
https://doi.org/10.1093/molbev/msr048. -/
noncomputable def partitionedD {ι : Type*} (s : Finset ι) (x : ι → Fin 5 → Bool)
    (hO : ∀ i ∈ s, x i 4 = false)
    (h1 : 0 < sitePatternCount s x ![false, true, true, false, false] +
      sitePatternCount s x ![true, false, true, false, false])
    (h2 : 0 < sitePatternCount s x ![false, true, false, true, false] +
      sitePatternCount s x ![true, false, false, true, false])
    (h12 : 0 < sitePatternCount s x ![false, true, true, true, false] +
      sitePatternCount s x ![true, false, true, true, false]) :
    let n := fun pattern => (sitePatternCount s x pattern : ℝ)
    {D : Fin 3 → ℝ //
      D 0 = (n ![false, true, true, false, false] - n ![true, false, true, false, false]) /
        (n ![false, true, true, false, false] + n ![true, false, true, false, false]) ∧
      D 1 = (n ![false, true, false, true, false] - n ![true, false, false, true, false]) /
        (n ![false, true, false, true, false] + n ![true, false, false, true, false]) ∧
      D 2 = (n ![false, true, true, true, false] - n ![true, false, true, true, false]) /
        (n ![false, true, true, true, false] + n ![true, false, true, true, false])} := by
  let ingroup (p : Fin 5 → Bool) := (s.filter fun i => Fin.init (x i) = Fin.init p).card
  have count_eq (p : Fin 5 → Bool) (hp : p 4 = false) : ingroup p = sitePatternCount s x p := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i hi
    constructor
    · intro h
      funext j
      exact Fin.lastCases (motive := fun j => x i j = p j) ((hO i hi).trans hp.symm) (congrFun h) j
    · intro h
      rw [h]
  let n (p : Fin 5 → Bool) : ℝ := sitePatternCount s x p
  have centered (a b : ℝ) (h : a + b ≠ 0) : 2 * a / (a + b) - 1 = (a - b) / (a + b) := by
    rw [show a - b = 2 * a - (a + b) by ring, sub_div, div_self h]
  let contrast (p q : Fin 5 → Bool) (ht : 0 < sitePatternCount s x p + sitePatternCount s x q)
      (hp : p 4 = false) (hq : q 4 = false) :
      {z : ℝ // z = (n p - n q) / (n p + n q)} := by
    refine ⟨2 * (ingroup p : ℝ) / ((ingroup p : ℝ) + ingroup q) - 1, ?_⟩
    rw [count_eq p hp, count_eq q hq]
    apply centered
    have hpos : 0 < n p + n q := by
      dsimp only [n]
      exact_mod_cast ht
    exact hpos.ne'
  let d₁ := contrast _ _ h1 rfl rfl
  let d₂ := contrast _ _ h2 rfl rfl
  let d₁₂ := contrast _ _ h12 rfl rfl
  exact ⟨![d₁.val, d₂.val, d₁₂.val], d₁.property, d₂.property, d₁₂.property⟩

end WantedExt.Biology.PartitionedDStatisticWanted
