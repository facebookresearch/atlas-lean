/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.FiniteMarkovChain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pair ancestry in an autotetraploid Wright–Fisher population

At one locus an individual has four physical chromosome copies. Without double reduction a
transmitted gamete contains two distinct copies, uniformly chosen without replacement. Gametes
forming offspring are independent draws **with** replacement from the parental generation.
We follow one pair one generation backwards. States `0, 1, 2` are respectively distinct copies
within one individual, copies in different individuals, and coalesced. Copy identity does not
mean equality of allelic values.

Reference: B. Arnold, K. Bomblies and J. Wakeley, *Extending coalescent theory to
autotetraploids*, Genetics **192** (2012), 195–204, doi:10.1534/genetics.112.140582.
See Theory, “Sample size of two chromosomes”, Figure 1 and the matrix preceding equation (1).
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Coalescent.AutotetraploidPair

open scoped ENNReal

/-- All six unordered gamete types, represented by their two homolog labels in increasing order.
The same enumeration indexes the six pairs of distinct slots in an offspring. -/
def gameteCopies (g : Fin 6) : Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] g

/-- A gamete contains two different physical copies. -/
theorem gameteCopies_lt (g : Fin 6) : (gameteCopies g).1 < (gameteCopies g).2 := by
  revert g
  decide

/-- Each two-subset is represented exactly once: sort its labels as `a < b`. -/
theorem existsUnique_gameteCopies (a b : Fin 4) (h : a < b) :
    ∃! g, gameteCopies g = (a, b) := by
  simp only [ExistsUnique]
  revert h b a
  decide

private theorem uniform_bind_real {α β : Type*} [Fintype α] [Nonempty α]
    (f : α → PMF β) (b : β) :
    (((PMF.uniformFintype α).bind f) b).toReal =
      (∑ a, (f a b).toReal) / Fintype.card α := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp [Finset.mul_sum, PMF.uniformFintype_apply, div_eq_inv_mul]
  · intro a _
    exact ENNReal.mul_ne_top ((PMF.uniformFintype α).apply_ne_top a) ((f a).apply_ne_top b)

/-- A randomly marked copy of a gamete: pick its type uniformly, then pick one of its two
members uniformly. Fixing the smaller member instead would bias the marginal. -/
noncomputable def markedCopy : PMF (Fin 4) :=
  (PMF.uniformFintype (Fin 6)).bind fun g ↦
    (PMF.uniformFintype Bool).bind fun side ↦
      PMF.pure (if side then (gameteCopies g).1 else (gameteCopies g).2)

/-- Each homolog occurs in three of six gametes, and is selected once in each. -/
theorem markedCopy_eq_uniform : markedCopy = PMF.uniformFintype (Fin 4) := by
  ext c
  apply (ENNReal.toReal_eq_toReal_iff' (markedCopy.apply_ne_top c)
    ((PMF.uniformFintype (Fin 4)).apply_ne_top c)).mp
  simp only [markedCopy, uniform_bind_real, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true, PMF.pure_apply, PMF.uniformFintype_apply, Fintype.card_fin,
    Fintype.card_bool, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  fin_cases c <;> norm_num [gameteCopies]

/-- Classify two labeled ancestral copies by parent identity first, homolog identity second. -/
def pairState {N : ℕ} (p q : Fin N) (a b : Fin 4) : Fin 3 :=
  if p = q then (if a = b then 2 else 0) else 1

/-- Both members of one gamete traced to their shared parent. -/
noncomputable def oneGamete (N : ℕ) [NeZero N] : PMF (Fin 3) :=
  (PMF.uniformFintype (Fin N)).bind fun p ↦
    (PMF.uniformFintype (Fin 6)).bind fun g ↦
      PMF.pure (pairState p p (gameteCopies g).1 (gameteCopies g).2)

/-- Two distinct slots from one gamete cannot coalesce in the immediately preceding generation. -/
@[simp] theorem oneGamete_eq (N : ℕ) [NeZero N] : oneGamete N = PMF.pure 0 := by
  simp [oneGamete, pairState, fun g ↦ (gameteCopies_lt g).ne, PMF.bind_const]

/-- Next-state law for two independent marked gametes conditional on their parent labels. -/
noncomputable def independentCopies {N : ℕ} (p q : Fin N) : PMF (Fin 3) :=
  markedCopy.bind fun a ↦ markedCopy.bind fun b ↦ PMF.pure (pairState p q a b)

/-- The next state for lineages from two independently drawn gametes. Their parents are drawn
with replacement, even when the offspring carrying the two sampled copies are distinct. -/
noncomputable def separateGametes (N : ℕ) [NeZero N] : PMF (Fin 3) :=
  (PMF.uniformFintype (Fin N)).bind fun p ↦
    (PMF.uniformFintype (Fin N)).bind fun q ↦ independentCopies p q

/-- The single-generation pair sampler. Within one offspring choose two distinct slots uniformly
from its four slots. Slots `0,1` belong to one gamete and `2,3` to the other. Across gamete draws
only the marked copies are needed. The formal between row exists even at `N = 1`, when it is not
an attainable initial configuration. -/
noncomputable def step (N : ℕ) [NeZero N] (i : Fin 3) : PMF (Fin 3) :=
  ![(PMF.uniformFintype (Fin 6)).bind (fun s ↦
      if (gameteCopies s).1.val / 2 = (gameteCopies s).2.val / 2 then oneGamete N
      else separateGametes N),
    separateGametes N, PMF.pure 2] i

/-- Real transition matrix obtained by taking the point masses of the pair sampler. -/
noncomputable def transitionMatrix (N : ℕ) [NeZero N] : StochasticMatrix 2 where
  prob i j := (step N i j).toReal
  nonneg _ _ := ENNReal.toReal_nonneg
  row_sum i := by
    have h := (step N i).tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun j _ ↦ (step N i).apply_ne_top j), h, ENNReal.toReal_one]

private theorem independentCopies_real {N : ℕ} (p q : Fin N) (j : Fin 3) :
    (independentCopies p q j).toReal =
      if p = q then ![(3 / 4 : ℝ), 0, 1 / 4] j else ![(0 : ℝ), 1, 0] j := by
  simp only [independentCopies, markedCopy_eq_uniform, uniform_bind_real, Fintype.card_fin,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, PMF.pure_apply]
  by_cases h : p = q <;> fin_cases j <;> norm_num [pairState, h]

private theorem sum_parent_choice {N : ℕ} (p : Fin N) (x y : ℝ) :
    (∑ q : Fin N, if p = q then x else y) = x + (N - 1 : ℝ) * y := by
  have h (q : Fin N) : (if p = q then x else y) = y + (if p = q then x - y else 0) := by
    by_cases he : p = q <;> simp [he]
  simp_rw [h]
  simp [Finset.sum_add_distrib]
  ring

/-- Two independent gamete draws: the same parent has chance `1/N`. Within that parent,
three of four copies differ from the first marked copy, and one coincides. -/
theorem separateGametes_real (N : ℕ) [NeZero N] (j : Fin 3) :
    (separateGametes N j).toReal = ![3 / (4 * N : ℝ), 1 - 1 / N, 1 / (4 * N)] j := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [separateGametes, uniform_bind_real, independentCopies_real, sum_parent_choice,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  fin_cases j <;> simp <;> field_simp

/-- Two of the six slot pairs are internal to a gamete, and four connect separate draws. -/
theorem within_mixture (N : ℕ) [NeZero N] (j : Fin 3) :
    (step N 0 j).toReal = (PMF.pure (0 : Fin 3) j).toReal / 3 +
      (2 / 3) * (separateGametes N j).toReal := by
  simp only [step, Matrix.cons_val_zero, uniform_bind_real, Fintype.card_fin, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty]
  norm_num [gameteCopies]
  ring

/-- The complete one-generation matrix, in the order within, between, coalesced. In particular
its last row is absorbing. The first two rows count ancestry, not merely equality of alleles. -/
theorem transitionMatrix_prob (N : ℕ) [NeZero N] :
    (transitionMatrix N).prob =
      ![![1 / 3 + 1 / (2 * N : ℝ), (2 / 3) * (1 - 1 / N), 1 / (6 * N)],
        ![3 / (4 * N), 1 - 1 / N, 1 / (4 * N)], ![0, 0, 1]] := by
  funext i j
  change (step N i j).toReal = _
  fin_cases i
  · change (step N 0 j).toReal = _
    rw [within_mixture, separateGametes_real]
    fin_cases j <;> norm_num [PMF.pure_apply] <;> ring
  · exact separateGametes_real N j
  · fin_cases j <;> simp [step, PMF.pure_apply]

/-- Two distinct individuals can supply a between-individual sample exactly when `N ≥ 2`.
This realizability condition is stronger than positivity for the row calculation. -/
theorem exists_distinct_individuals_iff (N : ℕ) : (∃ p q : Fin N, p ≠ q) ↔ 2 ≤ N := by
  rw [← nontrivial_iff, ← Fintype.one_lt_card_iff_nontrivial, Fintype.card_fin]
  omega

/-- Exchanging the order of the two sampled lineages does not change their state. -/
theorem pairState_swap {N : ℕ} (p q : Fin N) (a b : Fin 4) :
    pairState q p b a = pairState p q a b := by
  simp only [pairState, eq_comm (a := q) (b := p), eq_comm (a := b) (b := a)]

/-- Regrouping the second lineage into a different individual increases the one-generation
collision probability. The names of the individuals and the order of the lineages do not matter.
The distinct individual labels witness that both sample configurations are attainable. -/
theorem coalescence_lt_of_regroup {N : ℕ} [NeZero N] {p q : Fin N} (hp : p ≠ q)
    {a b : Fin 4} (ha : a ≠ b) :
    (transitionMatrix N).prob (pairState p p a b) 2 <
      (transitionMatrix N).prob (pairState p q a b) 2 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  simp only [pairState, ite_eq_right ha, ite_eq_right hp, transitionMatrix_prob]
  change 1 / (6 * (N : ℝ)) < 1 / (4 * N)
  apply one_div_lt_one_div_of_lt (by positivity)
  exact mul_lt_mul_of_pos_right (by norm_num) hN

open MathlibExt.Probability.FiniteMarkovChain in
/-- The canonical finite-chain kernel has exactly the sampled ancestry law, as measures
(and hence on every event, not just the coalesced state). -/
theorem finiteChainKernel_eq_step (N : ℕ) [NeZero N] (i : Fin 3) :
    finiteChainKernel (transitionMatrix N) i = (step N i).toMeasure := by
  apply MeasureTheory.Measure.ext_of_singleton
  intro j
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
  have h := finiteChainKernel_apply (transitionMatrix N) i ({j} : Finset (Fin 3))
  simpa [transitionMatrix, ENNReal.ofReal_toReal ((step N i).apply_ne_top j)] using h

end Domains.Biology.PopulationGenetics.Coalescent.AutotetraploidPair
