/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.MarkovChain.InhomogeneousPathSums

/-!
# Look-ahead gamete distribution under recurrent paired mating

The founder-origin Markov chain of the look-ahead simulation for genomic
selection: its uniform initial distribution, its four-case transition
probabilities at the corrected pair-change probability `R_l`, the sampling
process they induce, and the exact founder-origin law at `T - t = 2` with its
non-Markovity counterexample.
-/

@[expose] public section

namespace WantedExt.Biology.LookaheadGameteWanted

open MathlibExt.Probability.InhomogeneousPathSums
open scoped BigOperators

/-- The pair-change probability `R_l = (S - 2) / S * (1 - (1 - r_l)^(k - 2))`: the look-ahead
model's probability that the founder pair changes between adjacent loci over the `k - 2`
meioses after the first two, where `k = T - t` is the number of generations from
the founder generation `t` to the gamete-production generation `T - 1`. For
`k = 2` the exponent is zero, so `R_l = 0`. -/
noncomputable def lookaheadR (S : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  ((S : ℝ) - 2) / S * (1 - (1 - r) ^ (k - 2))

/-- The look-ahead transition kernel between adjacent loci. Founder origins are
pairs `(i, m) : Fin S × Fin 2` (founder `i`, haplotype `m`); founders are
zero-indexed, so the source's pair test (Eq. (12)) `⌈i₀ / 2⌉ = ⌈i₁ / 2⌉` on one-indexed
founders is `i₀.val / 2 = i₁.val / 2` here, and the source's mated pairs
`{2j - 1, 2j}` are `{2j - 2, 2j - 1}`. Given the recombination fraction `r`
at the gap and the pair-change probability `R`, the values are `(1 - r)^2 (1 - R)`
for staying on the same founder haplotype, `r (1 - r) (1 - R)` for switching
haplotype within the founder, `(1 / 2) r (1 - R)` for switching to the paired
founder, and `R / (2 (S - 2))` for moving to any founder haplotype outside the
pair. -/
noncomputable def lookaheadTrans (S : ℕ) (r R : ℝ) (o₀ o₁ : Fin S × Fin 2) : ℝ :=
  let (i₀, m₀) := o₀
  let (i₁, m₁) := o₁
  if i₀.val / 2 = i₁.val / 2 then
    if i₀ = i₁ then
      if m₀ = m₁ then (1 - r) ^ 2 * (1 - R) else r * (1 - r) * (1 - R)
    else 1 / 2 * r * (1 - R)
  else R / (2 * ((S : ℝ) - 2))

/-- The look-ahead initial distribution: the founder origin at the first locus is
uniform over the `2 * S` founder haplotypes, each with probability `1 / (2 * S)`. -/
noncomputable def lookaheadInit (S : ℕ) : Fin S × Fin 2 → ℝ := fun _ => 1 / (2 * S)

/-- The appendix recursion for the pair-change probability: `R^(2) = 0` after the
first two meioses, and `1 - R^(i) = (1 - R^(i - 1)) (1 - r) + 2r / S` for
`i ≥ 3`. Values below generation `2` are set to `0`. -/
noncomputable def appendixR (S : ℕ) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | i + 3 => 1 - ((1 - appendixR S r (i + 2)) * (1 - r) + 2 * r / S)

/-- The weight of one meiosis outcome along `n + 1` loci: the transmitted haplotype is
uniform at the first locus and then switches between the parent's two haplotypes
independently at each gap `l` with probability `r l` (Haldane-type independent
recombination between adjacent loci). It is the path weight `pathWeight` with initial weight
`1 / 2` and step weight `1 - r l` for staying and `r l` for switching at gap `l`. -/
noncomputable def meiosisWeight (n : ℕ) (r : ℕ → ℝ) (c : Fin (n + 1) → Fin 2) : ℝ :=
  pathWeight (fun _ => 1 / 2) (fun l x y => if y = x then 1 - r l else r l) n c

/-- The founder-origin sampling process of the look-ahead simulation on `n + 1` loci, with
`k = T - t` generations: the path weight `pathWeight` on founder-origin sequences of the
uniform initial distribution `lookaheadInit` at the first locus and the Markov transition
kernel `lookaheadTrans` at the corrected pair-change probability `lookaheadR` at each
gap. This is the approximating chain of the simulation, explicitly separate from
the exact biological founder-origin process `exactOriginPMF`. -/
noncomputable def lookaheadPathPMF (S n : ℕ) (r : ℕ → ℝ) (k : ℕ)
    (o : Fin (n + 1) → Fin S × Fin 2) : ℝ :=
  pathWeight (lookaheadInit S)
    (fun l => lookaheadTrans S (r l) (lookaheadR S (r l) k)) n o

/-- The exact founder-origin law of a gamete produced in meiosis of generation `T - 1` when
`T - t = 2`, as an explicit finite pmf on founder-origin sequences `Fin (n + 1) → Fin S × Fin 2`
over `n + 1` loci: choose an ordered parental pair uniformly among the `S` same-pair ordered founder
pairs (equivalently: choose a mated pair uniformly, then random parental roles), then run the
progeny's two parental meioses and the gamete's own meiosis, each switching between the two
available haplotypes independently with probability `r l` per gap (the `meiosisWeight` chain). The
gamete then comes straight from the single progeny of the mated pair. This is the exact biological
founder-origin process, explicitly separate from the approximating sampling process
`lookaheadPathPMF`. -/
noncomputable def exactOriginPMF (S n : ℕ) (r : ℕ → ℝ)
    (o : Fin (n + 1) → Fin S × Fin 2) : ℝ :=
  1 / (S : ℝ) * ∑ iA : Fin S, ∑ iB : Fin S,
    ∑ a : Fin (n + 1) → Fin 2, ∑ b : Fin (n + 1) → Fin 2, ∑ c : Fin (n + 1) → Fin 2,
    (if iA.val / 2 = iB.val / 2 ∧ iA ≠ iB ∧
        ∀ l, o l = (if c l = 0 then (iA, a l) else (iB, b l))
     then meiosisWeight n r a * meiosisWeight n r b * meiosisWeight n r c else 0)

/-- **Look-ahead gamete distribution under recurrent paired mating.** For `n + 1` ordered biallelic
loci with adjacent recombination frequencies `r_l ∈ [0, 1 / 2]`, a diploid founder generation of
even size `S ≥ 2` mated in consecutive pairs, and `T - t ≥ 2` generations to the gamete-production
generation, the look-ahead simulation samples founder origins along the loci from the Markov chain
with uniform initial distribution `lookaheadInit` and transition kernel `lookaheadTrans` at the
corrected pair-change probability `lookaheadR`: the sampling process `lookaheadPathPMF` has uniform
locus-1 marginals `1 / (2 * S)`, its gap-`l` conditionals are the kernel at
`lookaheadR S (r l) (T - t)`, the kernel is nonnegative and normalized, and the closed form
`lookaheadR` solves the appendix recursion `appendixR`. When `T - t = 2`, `R_l = 0`, and the kernel
at `R = 0` gives the exact two-locus conditional probabilities of the exact founder-origin law
`exactOriginPMF`, whose locus-1 marginal is also `lookaheadInit`.

This chain is a modelling approximation, not the exact law of the founder origin: at `T - t = 2` its
transitions are the exact two-locus conditional probabilities but the founder-origin sequence is not
Markov (at `r_1 = r_2 = 1 / 5`, `P(g_3 = G_{3,1,2} ∣ g_2 = G_{2,1,1}, g_1 = G_{1,1,2}) = 17 / 125`
while `P(g_3 = G_{3,1,2} ∣ g_2 = G_{2,1,1}) = 1 / 10`, with founders zero-indexed in the formal
statement), and for `T - t ≥ 3` the closed form for `R_l` treats each later recombination as landing
on a uniformly random founder pair. The exponent `T - t - 2` is the corrected one: the source prints
`T - t`, but its own recursion starts from `R^(2) = 0`. The look-ahead objective is approximated by
sampling gametes from this chain, pairing them into individuals, scoring each by additive marker
effects, and taking the largest.

Source: S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, "Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework", G3:
Genes|Genomes|Genetics 9 (2019), Methods ("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its
appendix proof, https://doi.org/10.1534/g3.118.200842. -/
theorem_wanted lookahead_gamete_model {n S t T : ℕ} (hS : Even S)
    (hS2 : 2 ≤ S) (hT : 2 ≤ T - t) (r : ℕ → ℝ)
    (hr : ∀ l, l < n → 0 ≤ r l ∧ r l ≤ 1 / 2) :
    (∀ (i : Fin S) (m : Fin 2),
      (∑ o : Fin (n + 1) → Fin S × Fin 2,
        if o 0 = (i, m) then lookaheadPathPMF S n r (T - t) o else 0)
        = 1 / (2 * S)) ∧
    (∀ (i : Fin S) (m : Fin 2),
      (∑ o : Fin (n + 1) → Fin S × Fin 2,
        if o 0 = (i, m) then exactOriginPMF S n r o else 0)
        = lookaheadInit S (i, m) ∧
      lookaheadInit S (i, m) = 1 / (2 * S)) ∧
    (∀ l (h : l + 1 < n + 1),
      (∀ (o₀ o₁ : Fin S × Fin 2),
        (∑ o : Fin (n + 1) → Fin S × Fin 2,
          if o ⟨l, Nat.lt_of_succ_lt h⟩ = o₀ ∧ o ⟨l + 1, h⟩ = o₁ then
            lookaheadPathPMF S n r (T - t) o else 0)
        = lookaheadTrans S (r l) (lookaheadR S (r l) (T - t)) o₀ o₁ *
          (∑ o : Fin (n + 1) → Fin S × Fin 2,
            if o ⟨l, Nat.lt_of_succ_lt h⟩ = o₀ then
              lookaheadPathPMF S n r (T - t) o else 0)) ∧
      (∀ o₀ o₁, 0 ≤ lookaheadTrans S (r l) (lookaheadR S (r l) (T - t)) o₀ o₁) ∧
      (∀ o₀, (∑ o₁ : Fin S × Fin 2,
        lookaheadTrans S (r l) (lookaheadR S (r l) (T - t)) o₀ o₁) = 1) ∧
      appendixR S (r l) (T - t) = lookaheadR S (r l) (T - t)) ∧
    (T - t = 2 → ∀ l, l + 1 < n + 1 → lookaheadR S (r l) (T - t) = 0) ∧
    (T - t = 2 → ∀ l (h : l + 1 < n + 1), ∀ (o₀ o₁ : Fin S × Fin 2),
      (∑ o : Fin (n + 1) → Fin S × Fin 2,
        if o ⟨l, Nat.lt_of_succ_lt h⟩ = o₀ ∧ o ⟨l + 1, h⟩ = o₁ then
          exactOriginPMF S n r o else 0)
      = lookaheadTrans S (r l) 0 o₀ o₁ *
        (∑ o : Fin (n + 1) → Fin S × Fin 2,
          if o ⟨l, Nat.lt_of_succ_lt h⟩ = o₀ then exactOriginPMF S n r o else 0)) ∧
    ((∑ o : Fin 3 → Fin S × Fin 2,
      if o ⟨2, by decide⟩ = (⟨1, lt_of_lt_of_le (by decide) hS2⟩, (0 : Fin 2)) ∧
         o ⟨1, by decide⟩ = (⟨0, lt_of_lt_of_le (by decide) hS2⟩, (0 : Fin 2)) ∧
         o ⟨0, by decide⟩ = (⟨1, lt_of_lt_of_le (by decide) hS2⟩, (0 : Fin 2)) then
        exactOriginPMF S 2 (fun _ => 1 / 5) o else 0)
      = 17 / 125 * (∑ o : Fin 3 → Fin S × Fin 2,
        if o ⟨1, by decide⟩ = (⟨0, lt_of_lt_of_le (by decide) hS2⟩, (0 : Fin 2)) ∧
           o ⟨0, by decide⟩ = (⟨1, lt_of_lt_of_le (by decide) hS2⟩, (0 : Fin 2)) then
          exactOriginPMF S 2 (fun _ => 1 / 5) o else 0) ∧
     (∑ o : Fin 3 → Fin S × Fin 2,
      if o ⟨2, by decide⟩ = (⟨1, lt_of_lt_of_le (by decide) hS2⟩, (0 : Fin 2)) ∧
         o ⟨1, by decide⟩ = (⟨0, lt_of_lt_of_le (by decide) hS2⟩, (0 : Fin 2)) then
        exactOriginPMF S 2 (fun _ => 1 / 5) o else 0)
      = 1 / 10 * (∑ o : Fin 3 → Fin S × Fin 2,
        if o ⟨1, by decide⟩ = (⟨0, lt_of_lt_of_le (by decide) hS2⟩, (0 : Fin 2)) then
          exactOriginPMF S 2 (fun _ => 1 / 5) o else 0))

end WantedExt.Biology.LookaheadGameteWanted
