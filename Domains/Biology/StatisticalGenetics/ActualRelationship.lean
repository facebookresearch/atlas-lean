/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.Kinship
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.Covariance
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Single-locus variance of actual relationship

At one locus, gene dropping on a pedigree (`Domains.Biology.StatisticalGenetics.Kinship`) makes two
gene copies identical by descent (IBD) when they descend from the same founder copy. For individuals
`i` and `j`, let `k̆_m` indicate that exactly `m` of the four pairs of a copy of `i` and a copy of
`j` are IBD, and `k_m = E(k̆_m)` under the uniform law of the Mendelian coins. Then
`Var(k̆_m) = k_m (1 - k_m)` and `Cov(k̆_m, k̆_m') = -k_m k_m'` for `m ≠ m'`. When `j` is not inbred,
exactly one `k̆_m` equals `1`, the kinship coefficient is `θ = k₂ / 2 + k₁ / 4`, and the actual
relationship `R̆ = k̆₂ + k̆₁ / 2` has mean `R = 2 θ` and variance `k₂ + k₁ / 4 - R²`, as does its
average over one or more completely linked loci. Four small pedigrees give the values for full sibs,
parent and offspring, half sibs, grandparent and grandchild, and uncle and nephew.

## Main definitions

* `Pedigree.coinLaw`: the uniform law of the Mendelian coins.
* `Pedigree.ibdPairs`, `Pedigree.ibdIndicator`, `Pedigree.ibdCoeff`: the number of IBD pairs
  of gene copies, the indicators `k̆_m` and the probabilities `k_m`.
* `Pedigree.actualRelationship`: the actual relationship `R̆ = k̆₂ + k̆₁ / 2`.

## Main results

* `Pedigree.variance_actualRelationship`: for `j` not inbred, the moments of the `k̆_m`, the
  identity `θ = k₂ / 2 + k₁ / 4` for the kinship coefficient `Pedigree.kinship`, the mean and
  variance of `R̆` at one locus and averaged over completely linked loci, and the examples.

## Implementation notes

* The kinship identity goes through `Pedigree.geneDropKinship_eq_kinship`: the gene-dropping
  kinship averages the four cross-pair IBD probabilities, whose sum is the expected number of IBD
  pairs, `k₁ + 2 k₂` when there are at most two.
* Only `j` needs to be non-inbred. As every coin outcome has positive weight in its inbreeding
  coefficient, `F_j = 0` makes the two copies of `j` descend from distinct founder copies at every
  outcome, so each copy of `i` is IBD to at most one copy of `j`.
* At `r` completely linked loci every gene copy is inherited through the same Mendelian coin at
  all loci: the coin outcomes at the loci have the law of `ω ↦ (ω, …, ω)` under the coin law.
* `Pedigree.coinLaw` is the law of the Mendelian coins alone. `Pedigree.geneDropMeasure`
  (`Domains.Biology.StatisticalGenetics.KinshipIBD`) draws the same uniform coins together with a
  reference allele for every founder copy; the IBD indicators here depend on the coins only.
* The examples live on the undocumented pedigrees `Pedigree.fullSibs`, `Pedigree.halfSibs`,
  `Pedigree.grandparentGrandchild` and `Pedigree.uncleNephew`, in which the individuals not named
  as children are founders. They count coin outcomes with `decide +kernel`, after rewriting
  `Pedigree.origin`, a well-founded recursion, to an explicit formula for pedigrees whose
  grandparents are founders. Pedigrees of at most six individuals keep each count at no more than
  `4 ^ 6` outcomes.

## References

* W. G. Hill and B. S. Weir, *Variation in actual relationship as a consequence of Mendelian
  sampling and linkage*, Genet. Res. 93 (2011) 47–64, Section 2(i), Equation (1) and Table 1
  (author manuscript on PubMed Central, PMC3070763).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Biology.StatisticalGenetics.Kinship

namespace Pedigree

variable {n : ℕ}

/-- **Gene-dropping law of the Mendelian coins.** For a pedigree on $n$ individuals, the uniform
probability measure on the $4^n$ coin outcomes, which gives every outcome the mass $4^{-n}$.

Source: introduced here, for gene dropping, in which all coin outcomes are equally likely. -/
noncomputable def coinLaw (n : ℕ) : Measure (Coins n) := (PMF.uniformFintype (Coins n)).toMeasure

instance (n : ℕ) : IsProbabilityMeasure (coinLaw n) := by
  unfold coinLaw; infer_instance

variable (P : Pedigree n)

/-- **Number of IBD pairs of gene copies.** For individuals $i$ and $j$ of a pedigree and a coin
outcome $\omega$, the number of pairs $(a, b)$ of a gene copy $a$ of $i$ and a gene copy $b$ of $j$
that descend from the same founder copy under $\omega$, that is, are identical by descent.

The source's version: Hill and Weir consider two non-inbred individuals, which share zero, one or
two pairs of alleles identical by descent at a locus.

Source: introduced here; W. G. Hill and B. S. Weir, *Variation in actual relationship as a
consequence of Mendelian sampling and linkage*, Genet. Res. 93 (2011) 47–64, numbering of the author
manuscript on PubMed Central, PMC3070763 (the version read): Section 2(i). -/
def ibdPairs (i j : Fin n) (ω : Coins n) : ℕ :=
  (Finset.univ.filter fun ab : Fin 2 × Fin 2 => P.origin ω (i, ab.1) = P.origin ω (j, ab.2)).card

/-- **IBD-sharing indicator.** For individuals $i$ and $j$, $m \in \{0, 1, 2\}$ and a coin outcome
$\omega$, the indicator $\breve k_m(\omega)$, equal to $1$ if exactly $m$ of the four pairs of a
gene copy of $i$ and a gene copy of $j$ are identical by descent under $\omega$, and to $0$
otherwise.

The source's version: Hill and Weir define the indicators $\breve k_m$ of sharing exactly $m$ pairs
of alleles identical by descent for two non-inbred individuals.

Source: W. G. Hill and B. S. Weir, *Variation in actual relationship as a consequence of Mendelian
sampling and linkage*, Genet. Res. 93 (2011) 47–64, numbering of the author manuscript on PubMed
Central, PMC3070763 (the version read): Section 2(i). -/
noncomputable def ibdIndicator (i j : Fin n) (m : Fin 3) (ω : Coins n) : ℝ :=
  if P.ibdPairs i j ω = m then 1 else 0

/-- **IBD-sharing probability.** For individuals $i$ and $j$ and $m \in \{0, 1, 2\}$, the
expectation $k_m = E(\breve k_m)$ of the IBD-sharing indicator under the gene-dropping law of the
coins: the probability that exactly $m$ of the four pairs of a gene copy of $i$ and a gene copy of
$j$ are identical by descent.

The source's version: Hill and Weir define the probabilities $k_m$, the expected values of the
$\breve k_m$, for two non-inbred individuals; they depend on the pedigree.

Source: W. G. Hill and B. S. Weir, *Variation in actual relationship as a consequence of Mendelian
sampling and linkage*, Genet. Res. 93 (2011) 47–64, numbering of the author manuscript on PubMed
Central, PMC3070763 (the version read): Section 2(i). -/
noncomputable def ibdCoeff (i j : Fin n) (m : Fin 3) : ℝ :=
  ∫ ω, P.ibdIndicator i j m ω ∂coinLaw n

/-- **Actual relationship at one locus.** For individuals $i$ and $j$ and a coin outcome $\omega$,
the actual relationship $\breve R(\omega) = \breve k_2(\omega) + \tfrac12 \breve k_1(\omega)$, in
terms of the IBD-sharing indicators.

The source's version: Hill and Weir define the actual relationship $\breve R$ for two non-inbred
individuals.

Source: W. G. Hill and B. S. Weir, *Variation in actual relationship as a consequence of Mendelian
sampling and linkage*, Genet. Res. 93 (2011) 47–64, numbering of the author manuscript on PubMed
Central, PMC3070763 (the version read): Section 2(i). -/
noncomputable def actualRelationship (i j : Fin n) (ω : Coins n) : ℝ :=
  P.ibdIndicator i j 2 ω + P.ibdIndicator i j 1 ω / 2

-- Integrals under the coin law are averages over the `4 ^ n` coin outcomes.
private theorem integral_coinLaw (f : Coins n → ℝ) :
    ∫ ω, f ω ∂coinLaw n = (∑ ω, f ω) / 4 ^ n := by
  rw [coinLaw, PMF.integral_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [PMF.uniformFintype_apply, card_coins, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  ring

private theorem memLp_coinLaw (f : Coins n → ℝ) : MemLp f 2 (coinLaw n) := MemLp.of_discrete

-- `k_m` is the fraction of coin outcomes with exactly `m` IBD pairs.
private theorem ibdCoeff_eq_card (i j : Fin n) (m : Fin 3) :
    P.ibdCoeff i j m =
      ((Finset.univ.filter fun ω => P.ibdPairs i j ω = m).card : ℝ) / 4 ^ n := by
  rw [ibdCoeff, integral_coinLaw]
  congr 1
  simp only [ibdIndicator, Finset.sum_boole]

-- A non-inbred individual has two copies of distinct origin at every coin outcome: each outcome
-- has positive weight in the inbreeding coefficient.
private theorem origin_ne_of_inbreeding_eq_zero {i : Fin n} (h : P.inbreeding i = 0)
    (ω : Coins n) : P.origin ω (i, 0) ≠ P.origin ω (i, 1) := by
  intro hω
  have hpos : (0 : ℝ) < ((Finset.univ.filter fun ω : Coins n =>
      P.origin ω (i, 0) = P.origin ω (i, 1)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨ω, by simpa using hω⟩
  have : 0 < P.inbreeding i := by
    unfold inbreeding ibd
    positivity
  linarith

-- Between two non-inbred individuals there are at most two IBD pairs: as the two copies of `j`
-- have distinct origins, each copy of `i` is IBD to at most one of them.
private theorem ibdPairs_le_two {i j : Fin n} (hj : P.inbreeding j = 0) (ω : Coins n) :
    P.ibdPairs i j ω ≤ 2 := by
  have hj' := P.origin_ne_of_inbreeding_eq_zero hj ω
  unfold ibdPairs
  calc _ ≤ (Finset.univ : Finset (Fin 2)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
        rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' (h : a = a')
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hab hab'
        subst h
        have hb : P.origin ω (j, b) = P.origin ω (j, b') := hab.symm.trans hab'
        have hbb : b = b' := by
          fin_cases b <;> fin_cases b'
          · rfl
          · exact absurd hb hj'
          · exact absurd hb.symm hj'
          · rfl
        rw [hbb]
    _ = 2 := by simp

-- Exactly one of the three indicators equals `1`.
private theorem existsUnique_ibdIndicator_eq_one {i j : Fin n} (hj : P.inbreeding j = 0)
    (ω : Coins n) : ∃! m : Fin 3, P.ibdIndicator i j m ω = 1 := by
  have h2 := P.ibdPairs_le_two (i := i) hj ω
  refine ⟨⟨P.ibdPairs i j ω, by omega⟩, by simp [ibdIndicator], fun m hm => ?_⟩
  dsimp only [ibdIndicator] at hm
  split_ifs at hm with h
  · exact Fin.ext h.symm
  · norm_num at hm

-- An indicator is its own square.
private theorem ibdIndicator_mul_self (i j : Fin n) (m : Fin 3) (ω : Coins n) :
    P.ibdIndicator i j m ω * P.ibdIndicator i j m ω = P.ibdIndicator i j m ω := by
  unfold ibdIndicator
  split_ifs <;> norm_num

-- Indicators of different counts have product zero.
private theorem ibdIndicator_mul_of_ne (i j : Fin n) {m m' : Fin 3} (h : m ≠ m') (ω : Coins n) :
    P.ibdIndicator i j m ω * P.ibdIndicator i j m' ω = 0 := by
  unfold ibdIndicator
  by_cases h1 : P.ibdPairs i j ω = m
  · have h2 : P.ibdPairs i j ω ≠ m' := fun h2 => h (Fin.ext (h1.symm.trans h2))
    rw [ite_eq_right h2, mul_zero]
  · rw [ite_eq_right h1, zero_mul]

private theorem variance_ibdIndicator (i j : Fin n) (m : Fin 3) :
    Var[P.ibdIndicator i j m; coinLaw n] = P.ibdCoeff i j m * (1 - P.ibdCoeff i j m) := by
  rw [variance_eq_sub (memLp_coinLaw _)]
  have hsq : P.ibdIndicator i j m ^ 2 = P.ibdIndicator i j m := by
    funext ω
    rw [Pi.pow_apply, sq, ibdIndicator_mul_self]
  rw [hsq, ibdCoeff]
  ring

private theorem covariance_ibdIndicator (i j : Fin n) {m m' : Fin 3} (h : m ≠ m') :
    cov[P.ibdIndicator i j m, P.ibdIndicator i j m'; coinLaw n] =
      -(P.ibdCoeff i j m * P.ibdCoeff i j m') := by
  rw [covariance_eq_sub (memLp_coinLaw _) (memLp_coinLaw _)]
  have hprod : P.ibdIndicator i j m * P.ibdIndicator i j m' = 0 := by
    funext ω
    rw [Pi.mul_apply, P.ibdIndicator_mul_of_ne i j h, Pi.zero_apply]
  rw [hprod, ibdCoeff, ibdCoeff]
  simp

-- The coancestry is `θ = k₂ / 2 + k₁ / 4`: the gene-dropping kinship averages the four
-- cross-pair IBD probabilities, whose sum is the expected number of IBD pairs `k₁ + 2 k₂`.
private theorem kinship_eq_ibdCoeff {i j : Fin n} (hj : P.inbreeding j = 0) :
    P.kinship i j = P.ibdCoeff i j 2 / 2 + P.ibdCoeff i j 1 / 4 := by
  have hsum : ∑ a : Fin 2, ∑ b : Fin 2, P.ibd (i, a) (j, b) =
      (∑ ω, (P.ibdPairs i j ω : ℝ)) / 4 ^ n := by
    simp only [ibd, ← Finset.sum_div]
    congr 1
    simp only [ibdPairs, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_comm
  have hpairs (ω : Coins n) : (P.ibdPairs i j ω : ℝ) =
      P.ibdIndicator i j 1 ω + 2 * P.ibdIndicator i j 2 ω := by
    have h2 := P.ibdPairs_le_two (i := i) hj ω
    unfold ibdIndicator
    interval_cases h : P.ibdPairs i j ω <;> norm_num
  rw [← P.geneDropKinship_eq_kinship, geneDropKinship, hsum, ibdCoeff, ibdCoeff,
    integral_coinLaw, integral_coinLaw]
  simp_rw [hpairs]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem integral_actualRelationship (i j : Fin n) :
    ∫ ω, P.actualRelationship i j ω ∂coinLaw n = P.ibdCoeff i j 2 + P.ibdCoeff i j 1 / 2 := by
  simp only [actualRelationship, ibdCoeff, integral_coinLaw, Finset.sum_add_distrib,
    ← Finset.sum_div]
  ring

private theorem variance_actualRelationship_eq (i j : Fin n) :
    Var[P.actualRelationship i j; coinLaw n] =
      P.ibdCoeff i j 2 + P.ibdCoeff i j 1 / 4 - (P.ibdCoeff i j 2 + P.ibdCoeff i j 1 / 2) ^ 2 := by
  rw [variance_eq_sub (memLp_coinLaw _), integral_actualRelationship]
  have hsq : P.actualRelationship i j ^ 2 =
      fun ω => P.ibdIndicator i j 2 ω + P.ibdIndicator i j 1 ω / 4 := by
    funext ω
    have h1 := P.ibdIndicator_mul_self i j 1 ω
    have h2 := P.ibdIndicator_mul_self i j 2 ω
    have h12 := P.ibdIndicator_mul_of_ne i j (show (2 : Fin 3) ≠ 1 by decide) ω
    simp only [Pi.pow_apply, actualRelationship]
    linear_combination h2 + h12 + h1 / 4
  rw [hsq]
  simp only [ibdCoeff, integral_coinLaw, Finset.sum_add_distrib, ← Finset.sum_div]
  ring

-- The three probabilities `k₀, k₁, k₂` sum to `1`.
private theorem ibdCoeff_sum {i j : Fin n} (hj : P.inbreeding j = 0) :
    P.ibdCoeff i j 0 + P.ibdCoeff i j 1 + P.ibdCoeff i j 2 = 1 := by
  have hone (ω : Coins n) :
      P.ibdIndicator i j 0 ω + P.ibdIndicator i j 1 ω + P.ibdIndicator i j 2 ω = 1 := by
    have h2 := P.ibdPairs_le_two (i := i) hj ω
    unfold ibdIndicator
    interval_cases h : P.ibdPairs i j ω <;> norm_num
  simp only [ibdCoeff, integral_coinLaw, ← add_div, ← Finset.sum_add_distrib, hone,
    Finset.sum_const, Finset.card_univ, card_coins, nsmul_eq_mul, mul_one]
  push_cast
  exact div_self (by positivity)

/-! ### Four small pedigrees -/

-- Full sibs `2` and `3`, the children of the founders `0` (father) and `1` (mother).
def fullSibs : Pedigree 4 where
  parents := ![none, none, some ![0, 1], some ![0, 1]]
  parents_lt i g h k := by
    fin_cases i <;> cases h <;> fin_cases k <;> decide

-- Half sibs `3` and `4`: `3` is the child of the founders `0` and `1`, `4` of `0` and `2`.
def halfSibs : Pedigree 5 where
  parents := ![none, none, none, some ![0, 1], some ![0, 2]]
  parents_lt i g h k := by
    fin_cases i <;> cases h <;> fin_cases k <;> decide

-- Grandparent `0` and grandchild `4`: `2` is the child of the founders `0` and `1`, and `4` the
-- child of `2` and the founder `3`.
def grandparentGrandchild : Pedigree 5 where
  parents := ![none, none, some ![0, 1], none, some ![2, 3]]
  parents_lt i g h k := by
    fin_cases i <;> cases h <;> fin_cases k <;> decide

-- Uncle `2` and nephew `5`: `2` and `3` are the children of the founders `0` and `1`, and `5` is
-- the child of `3` and the founder `4`.
def uncleNephew : Pedigree 6 where
  parents := ![none, none, some ![0, 1], some ![0, 1], none, some ![3, 4]]
  parents_lt i g h k := by
    fin_cases i <;> cases h <;> fin_cases k <;> decide

-- Origins in a pedigree whose grandparents are all founders: a copy of a child of founders is the
-- chosen copy of its parent, and a copy of a grandchild is the copy its parent chose in turn.
private def originOfDepthTwo (P : Pedigree n) (ω : Coins n) (c : Fin n × Fin 2) :
    Fin n × Fin 2 :=
  match P.parents c.1 with
  | none => c
  | some g =>
    match P.parents (g c.2) with
    | none => (g c.2, ω c.1 c.2)
    | some g' => (g' (ω c.1 c.2), ω (g c.2) (ω c.1 c.2))

private theorem origin_eq_originOfDepthTwo {P : Pedigree n}
    (hP : ∀ i, ∀ g ∈ P.parents i, ∀ k, ∀ g' ∈ P.parents (g k), ∀ k', P.parents (g' k') = none)
    (ω : Coins n) (c : Fin n × Fin 2) : P.origin ω c = originOfDepthTwo P ω c := by
  rcases h : P.parents c.1 with _ | g
  · simp only [P.origin_of_parents_eq_none h, originOfDepthTwo, h]
  · rcases h' : P.parents (g c.2) with _ | g'
    · simp only [P.origin_of_parents_eq_some h,
        P.origin_of_parents_eq_none (c := (g c.2, ω c.1 c.2)) h', originOfDepthTwo, h, h']
    · simp only [P.origin_of_parents_eq_some h,
        P.origin_of_parents_eq_some (c := (g c.2, ω c.1 c.2)) h',
        P.origin_of_parents_eq_none (c := (g' (ω c.1 c.2), ω (g c.2) (ω c.1 c.2)))
          (hP _ _ h _ _ h' _), originOfDepthTwo, h, h']

-- The numbers of coin outcomes with exactly one and exactly two IBD pairs.
private theorem fullSibs_card :
    (Finset.univ.filter fun ω => fullSibs.ibdPairs 2 3 ω = ((1 : Fin 3) : ℕ)).card = 128 ∧
      (Finset.univ.filter fun ω => fullSibs.ibdPairs 2 3 ω = ((2 : Fin 3) : ℕ)).card = 64 := by
  simp only [ibdPairs, origin_eq_originOfDepthTwo (P := fullSibs) (by decide)]
  decide +kernel

private theorem parentOffspring_card :
    (Finset.univ.filter fun ω => fullSibs.ibdPairs 0 2 ω = ((1 : Fin 3) : ℕ)).card = 256 ∧
      (Finset.univ.filter fun ω => fullSibs.ibdPairs 0 2 ω = ((2 : Fin 3) : ℕ)).card = 0 := by
  simp only [ibdPairs, origin_eq_originOfDepthTwo (P := fullSibs) (by decide)]
  decide +kernel

private theorem halfSibs_card :
    (Finset.univ.filter fun ω => halfSibs.ibdPairs 3 4 ω = ((1 : Fin 3) : ℕ)).card = 512 ∧
      (Finset.univ.filter fun ω => halfSibs.ibdPairs 3 4 ω = ((2 : Fin 3) : ℕ)).card = 0 := by
  simp only [ibdPairs, origin_eq_originOfDepthTwo (P := halfSibs) (by decide)]
  decide +kernel

private theorem grandparentGrandchild_card :
    (Finset.univ.filter fun ω => grandparentGrandchild.ibdPairs 0 4 ω =
      ((1 : Fin 3) : ℕ)).card = 512 ∧
      (Finset.univ.filter fun ω => grandparentGrandchild.ibdPairs 0 4 ω =
        ((2 : Fin 3) : ℕ)).card = 0 := by
  simp only [ibdPairs, origin_eq_originOfDepthTwo (P := grandparentGrandchild) (by decide)]
  decide +kernel

private theorem uncleNephew_card :
    (Finset.univ.filter fun ω => uncleNephew.ibdPairs 2 5 ω = ((1 : Fin 3) : ℕ)).card = 2048 ∧
      (Finset.univ.filter fun ω => uncleNephew.ibdPairs 2 5 ω = ((2 : Fin 3) : ℕ)).card = 0 := by
  simp only [ibdPairs, origin_eq_originOfDepthTwo (P := uncleNephew) (by decide)]
  decide +kernel

-- A child of two parents, the second a founder with the larger number, is not inbred.
private theorem inbreeding_eq_zero_of_parents {P : Pedigree n} {i : Fin n} {g : Fin 2 → Fin n}
    (h : P.parents i = some g) (hlt : g 0 < g 1) (h1 : P.parents (g 1) = none) :
    P.inbreeding i = 0 := by
  rw [P.inbreeding_of_parents_eq_some h, P.geneDropKinship_eq_kinship,
    P.kinship_of_lt_of_parents_eq_none hlt h1]

private theorem fullSibs_example :
    fullSibs.ibdCoeff 2 3 0 = 1 / 4 ∧ fullSibs.ibdCoeff 2 3 1 = 1 / 2 ∧
      fullSibs.ibdCoeff 2 3 2 = 1 / 4 ∧ 2 * fullSibs.kinship 2 3 = 1 / 2 ∧
      √Var[fullSibs.actualRelationship 2 3; coinLaw 4] = √(1 / 8) := by
  have hj : fullSibs.inbreeding 3 = 0 :=
    inbreeding_eq_zero_of_parents (g := ![0, 1]) rfl (by decide) rfl
  have h1 : fullSibs.ibdCoeff 2 3 1 = 1 / 2 := by
    rw [ibdCoeff_eq_card, fullSibs_card.1]
    norm_num
  have h2 : fullSibs.ibdCoeff 2 3 2 = 1 / 4 := by
    rw [ibdCoeff_eq_card, fullSibs_card.2]
    norm_num
  have h0 := fullSibs.ibdCoeff_sum (i := 2) hj
  refine ⟨by linarith, h1, h2, ?_, ?_⟩
  · rw [fullSibs.kinship_eq_ibdCoeff hj, h1, h2]
    norm_num
  · rw [fullSibs.variance_actualRelationship_eq, h1, h2]
    norm_num

private theorem parentOffspring_example :
    fullSibs.ibdCoeff 0 2 1 = 1 ∧ Var[fullSibs.actualRelationship 0 2; coinLaw 4] = 0 := by
  have h1 : fullSibs.ibdCoeff 0 2 1 = 1 := by
    rw [ibdCoeff_eq_card, parentOffspring_card.1]
    norm_num
  have h2 : fullSibs.ibdCoeff 0 2 2 = 0 := by
    rw [ibdCoeff_eq_card, parentOffspring_card.2]
    norm_num
  refine ⟨h1, ?_⟩
  rw [fullSibs.variance_actualRelationship_eq, h1, h2]
  norm_num

-- With `j` not inbred, `k₁ = 1/2` and `k₂ = 0` give `k₀ = 1/2` and `SD(R̆) = 1/4`.
private theorem example_of_half {P : Pedigree n} {i j : Fin n} (hj : P.inbreeding j = 0)
    (h1 : P.ibdCoeff i j 1 = 1 / 2) (h2 : P.ibdCoeff i j 2 = 0) :
    P.ibdCoeff i j 1 = 1 / 2 ∧ P.ibdCoeff i j 0 = 1 / 2 ∧
      √Var[P.actualRelationship i j; coinLaw n] = 1 / 4 := by
  have h0 := P.ibdCoeff_sum (i := i) hj
  refine ⟨h1, by linarith, ?_⟩
  rw [P.variance_actualRelationship_eq, h1, h2,
    show (0 : ℝ) + 1 / 2 / 4 - (0 + 1 / 2 / 2) ^ 2 = (1 / 4) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private theorem halfSibs_example :
    halfSibs.ibdCoeff 3 4 1 = 1 / 2 ∧ halfSibs.ibdCoeff 3 4 0 = 1 / 2 ∧
      √Var[halfSibs.actualRelationship 3 4; coinLaw 5] = 1 / 4 :=
  example_of_half (inbreeding_eq_zero_of_parents (g := ![0, 2]) rfl (by decide) rfl)
    (by rw [ibdCoeff_eq_card, halfSibs_card.1]; norm_num)
    (by rw [ibdCoeff_eq_card, halfSibs_card.2]; norm_num)

private theorem grandparentGrandchild_example :
    grandparentGrandchild.ibdCoeff 0 4 1 = 1 / 2 ∧ grandparentGrandchild.ibdCoeff 0 4 0 = 1 / 2 ∧
      √Var[grandparentGrandchild.actualRelationship 0 4; coinLaw 5] = 1 / 4 :=
  example_of_half (inbreeding_eq_zero_of_parents (g := ![2, 3]) rfl (by decide) rfl)
    (by rw [ibdCoeff_eq_card, grandparentGrandchild_card.1]; norm_num)
    (by rw [ibdCoeff_eq_card, grandparentGrandchild_card.2]; norm_num)

private theorem uncleNephew_example :
    uncleNephew.ibdCoeff 2 5 1 = 1 / 2 ∧ uncleNephew.ibdCoeff 2 5 0 = 1 / 2 ∧
      √Var[uncleNephew.actualRelationship 2 5; coinLaw 6] = 1 / 4 :=
  example_of_half (inbreeding_eq_zero_of_parents (g := ![3, 4]) rfl (by decide) rfl)
    (by rw [ibdCoeff_eq_card, uncleNephew_card.1]; norm_num)
    (by rw [ibdCoeff_eq_card, uncleNephew_card.2]; norm_num)

-- At completely linked loci every locus inherits through the same coins, so the average actual
-- relationship over the loci is the single-locus one at every outcome.
private theorem linked_moments (i j : Fin n) {r : ℕ} (hr : r ≠ 0) :
    ∫ ω, (∑ l, P.actualRelationship i j (ω l)) / r ∂(coinLaw n).map (fun ω (_ : Fin r) => ω) =
        ∫ ω, P.actualRelationship i j ω ∂coinLaw n ∧
      Var[fun ω : Fin r → Coins n => (∑ l, P.actualRelationship i j (ω l)) / r;
        (coinLaw n).map (fun ω (_ : Fin r) => ω)] = Var[P.actualRelationship i j; coinLaw n] := by
  have hdiag : (fun ω : Fin r → Coins n => (∑ l, P.actualRelationship i j (ω l)) / r) ∘
      (fun ω (_ : Fin r) => ω) = P.actualRelationship i j := by
    funext ω
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    simp only [Function.comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  constructor
  · rw [integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    exact congrArg (fun f => ∫ ω, f ω ∂coinLaw n) hdiag
  · rw [variance_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      hdiag]

/-- **Mean and variance of the actual relationship at one locus.** Let $P$ be a pedigree, with the
gene-dropping law of its Mendelian coins, and let $i$ and $j$ be individuals of $P$ with $j$ not
inbred ($F_j = 0$). For $m \in \{0, 1, 2\}$ let $\breve k_m$ be the indicator that exactly $m$ of
the four pairs of a gene copy of $i$ and a gene copy of $j$ are identical by descent, and let
$k_m = E(\breve k_m)$. Then exactly one $\breve k_m$ equals $1$ at every coin outcome, and

$$
\operatorname{Var}(\breve k_m) = k_m (1 - k_m), \qquad
\operatorname{Cov}(\breve k_m, \breve k_{m'}) = -k_m k_{m'} \quad (m \ne m').
$$

The kinship coefficient (coancestry) of $i$ and $j$, by Malécot's recursion, is
$\theta = \tfrac12 k_2 + \tfrac14 k_1$, so the relationship is $R = 2\theta = k_2 + \tfrac12 k_1$,
and the actual relationship $\breve R = \breve k_2 + \tfrac12 \breve k_1$ has $E(\breve R) = R$ and

$$
\operatorname{Var}(\breve R) = k_2 + \tfrac14 k_1 - R^2 .
$$

At $r \ge 1$ completely linked loci, at which every gene copy is inherited through the same
Mendelian coin at all loci, the average $\frac1r \sum_l \breve R_l$ of the actual relationships at
the loci also has mean $R$ and variance $k_2 + \tfrac14 k_1 - R^2$. In the following pedigrees,
where the individuals not named as children are founders:

- full sibs, the two children of two founders, have $k_0, k_1, k_2 = \tfrac14, \tfrac12, \tfrac14$,
  $R = \tfrac12$ and $\operatorname{SD}(\breve R) = \sqrt{1/8}$, which lies between $0.3535$ and
  $0.3545$;
- a parent and its offspring, a founder and one of these children, have $k_1 = 1$ and
  $\operatorname{Var}(\breve R) = 0$;
- half sibs, the children of one founder with two other founders; a grandparent and grandchild, a
  founder and the child of its child with a further founder; and an uncle and nephew, one of two
  full sibs, children of two founders, and the child of the other with a further founder, have
  $k_1 = k_0 = \tfrac12$ and $\operatorname{SD}(\breve R) = \tfrac14$.

The source's version: Hill and Weir state these results for two non-inbred individuals, with
$k_0, k_1, k_2$ the probabilities, which depend on the pedigree, of sharing zero, one or two pairs
of alleles identical by descent, and list the values of the examples in Table 1; they note that the
single-locus results also apply if the loci are completely linked.

Source: W. G. Hill and B. S. Weir, *Variation in actual relationship as a consequence of Mendelian
sampling and linkage*, Genet. Res. 93 (2011) 47–64, numbering of the author manuscript on PubMed
Central, PMC3070763 (the version read): Section 2(i), Equation (1) and Table 1. -/
theorem variance_actualRelationship (P : Pedigree n) {i j : Fin n} (hj : P.inbreeding j = 0) :
    (∀ ω, ∃! m : Fin 3, P.ibdIndicator i j m ω = 1) ∧
    (∀ m, Var[P.ibdIndicator i j m; coinLaw n] = P.ibdCoeff i j m * (1 - P.ibdCoeff i j m)) ∧
    (∀ m m', m ≠ m' → cov[P.ibdIndicator i j m, P.ibdIndicator i j m'; coinLaw n] =
      -(P.ibdCoeff i j m * P.ibdCoeff i j m')) ∧
    P.kinship i j = P.ibdCoeff i j 2 / 2 + P.ibdCoeff i j 1 / 4 ∧
    2 * P.kinship i j = P.ibdCoeff i j 2 + P.ibdCoeff i j 1 / 2 ∧
    ∫ ω, P.actualRelationship i j ω ∂coinLaw n = 2 * P.kinship i j ∧
    Var[P.actualRelationship i j; coinLaw n] =
      P.ibdCoeff i j 2 + P.ibdCoeff i j 1 / 4 - (2 * P.kinship i j) ^ 2 ∧
    (∀ r : ℕ, r ≠ 0 →
      ∫ ω, (∑ l, P.actualRelationship i j (ω l)) / r ∂(coinLaw n).map (fun ω (_ : Fin r) => ω) =
        2 * P.kinship i j ∧
      Var[fun ω : Fin r → Coins n => (∑ l, P.actualRelationship i j (ω l)) / r;
        (coinLaw n).map (fun ω (_ : Fin r) => ω)] =
        P.ibdCoeff i j 2 + P.ibdCoeff i j 1 / 4 - (2 * P.kinship i j) ^ 2) ∧
    (fullSibs.ibdCoeff 2 3 0 = 1 / 4 ∧ fullSibs.ibdCoeff 2 3 1 = 1 / 2 ∧
      fullSibs.ibdCoeff 2 3 2 = 1 / 4 ∧ 2 * fullSibs.kinship 2 3 = 1 / 2 ∧
      √Var[fullSibs.actualRelationship 2 3; coinLaw 4] = √(1 / 8) ∧
      0.3535 < √(1 / 8) ∧ √(1 / 8) < 0.3545) ∧
    (fullSibs.ibdCoeff 0 2 1 = 1 ∧ Var[fullSibs.actualRelationship 0 2; coinLaw 4] = 0) ∧
    (halfSibs.ibdCoeff 3 4 1 = 1 / 2 ∧ halfSibs.ibdCoeff 3 4 0 = 1 / 2 ∧
      √Var[halfSibs.actualRelationship 3 4; coinLaw 5] = 1 / 4) ∧
    (grandparentGrandchild.ibdCoeff 0 4 1 = 1 / 2 ∧ grandparentGrandchild.ibdCoeff 0 4 0 = 1 / 2 ∧
      √Var[grandparentGrandchild.actualRelationship 0 4; coinLaw 5] = 1 / 4) ∧
    (uncleNephew.ibdCoeff 2 5 1 = 1 / 2 ∧ uncleNephew.ibdCoeff 2 5 0 = 1 / 2 ∧
      √Var[uncleNephew.actualRelationship 2 5; coinLaw 6] = 1 / 4) := by
  have hR : 2 * P.kinship i j = P.ibdCoeff i j 2 + P.ibdCoeff i j 1 / 2 := by
    rw [P.kinship_eq_ibdCoeff hj]
    ring
  have hE : ∫ ω, P.actualRelationship i j ω ∂coinLaw n = 2 * P.kinship i j := by
    rw [P.integral_actualRelationship, hR]
  have hV : Var[P.actualRelationship i j; coinLaw n] =
      P.ibdCoeff i j 2 + P.ibdCoeff i j 1 / 4 - (2 * P.kinship i j) ^ 2 := by
    rw [P.variance_actualRelationship_eq, hR]
  obtain ⟨f0, f1, f2, fR, fV⟩ := fullSibs_example
  refine ⟨P.existsUnique_ibdIndicator_eq_one hj, P.variance_ibdIndicator i j,
    fun m m' h => P.covariance_ibdIndicator i j h, P.kinship_eq_ibdCoeff hj, hR, hE, hV,
    fun r hr => ?_, ⟨f0, f1, f2, fR, fV, ?_, ?_⟩, parentOffspring_example, halfSibs_example,
    grandparentGrandchild_example, uncleNephew_example⟩
  · obtain ⟨h1, h2⟩ := P.linked_moments i j hr
    exact ⟨h1.trans hE, h2.trans hV⟩
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end Pedigree

end MathlibExt.Biology.StatisticalGenetics.Kinship
