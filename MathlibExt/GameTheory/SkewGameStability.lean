/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.IndirectInvasion
public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# Evolutionary stability for skew payoffs

The row payoff is positive for a win. We use the symmetric game's existing ESS predicate on
probability vectors; it compares a resident with every distinct mixed mutant. The source tests
pure mutants. For skew payoffs the two tests agree, as shown below. No population dynamics or
convergence assumption enters the criterion.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §7.1.2, Definition 7.1.1 and Example 7.1.3, p. 139. The general
skew-matrix criterion and unequal-stakes cycle are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SkewGameStability

open Convexity EvolutionaryGame LemkeHowsonWanted Finset Matrix

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

private theorem swap_payoff (hA : Aᵀ = -A) (x y : StdSimplex ℝ ι) :
    bilinPayoff A x y = -bilinPayoff A y x := by
  have h i j : A i j = -A j i := congrFun (congrFun hA j) i
  rw [bilinPayoff_eq_left A x y, bilinPayoff_eq_right A y x]
  simp only [← Finset.sum_neg_distrib, ← mul_neg]
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro j _
  rw [h i j]; ring

private theorem self_zero (hA : Aᵀ = -A) (x : StdSimplex ℝ ι) : bilinPayoff A x x = 0 := by
  linarith [swap_payoff hA x x]

/-- **Strict wins characterize stability.** For a finite real skew payoff matrix, a probability
vector $x$ is evolutionarily stable exactly when $x$ earns a positive expected payoff against
each other probability vector.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §7.1.2, Definition 7.1.1 and Example 7.1.3, p. 139. The criterion for
arbitrary skew matrices and mixed mutants is proved here. -/
theorem isEvolutionarilyStable_iff_positive (hA : Aᵀ = -A) (x : StdSimplex ℝ ι) :
    IsEvolutionarilyStable (bilinPayoff A) x ↔ ∀ y ≠ x, 0 < bilinPayoff A x y := by
  constructor
  · intro hs y hy
    rcases hs y hy with h | ⟨h, h'⟩
    · linarith [self_zero hA x, swap_payoff hA x y]
    · linarith [self_zero hA y]
  · intro h y hy
    exact Or.inl (by linarith [h y hy, self_zero hA x, swap_payoff hA x y])

private theorem pure_row (i : ι) (x : StdSimplex ℝ ι) :
    bilinPayoff A (StdSimplex.single i) x = ∑ j, A i j * x.weights j := by
  classical
  rw [bilinPayoff_eq_left A _ x]
  simp [StdSimplex.weights_single, Finsupp.single_apply]

private theorem pure_col (i : ι) (x : StdSimplex ℝ ι) :
    bilinPayoff A x (StdSimplex.single i) = ∑ j, x.weights j * A j i := by
  classical
  rw [bilinPayoff_eq_right A x _]
  simp [StdSimplex.weights_single, Finsupp.single_apply]

/-- **Testing only pure mutants.** With skew payoffs on a finite action set, it suffices to
test $x$ against each pure action different from $x$: all those contests must give $x$ a
strictly positive payoff. This also covers a resident concentrated on one action.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §7.1.2, Definition 7.1.1, p. 139. The equivalence to the mixed-mutant
criterion under skew symmetry is proved here. -/
theorem isEvolutionarilyStable_iff_positive_pure (hA : Aᵀ = -A) (x : StdSimplex ℝ ι) :
    IsEvolutionarilyStable (bilinPayoff A) x ↔
      ∀ i, StdSimplex.single i ≠ x → 0 < bilinPayoff A x (StdSimplex.single i) := by
  classical
  rw [isEvolutionarilyStable_iff_positive hA]
  refine ⟨fun h i => h _, fun h y hy => ?_⟩
  have hex : ∃ i ∈ y.weights.support, StdSimplex.single i ≠ x := by
    by_contra! he
    obtain ⟨j, hj⟩ := y.support_weights_nonempty
    apply hy
    rw [← he j hj, ← StdSimplex.support_weights_eq_singleton]
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun i hi =>
      StdSimplex.single_injective ((he i hi).trans (he j hj).symm)⟩
  obtain ⟨i, hi, hix⟩ := hex
  rw [bilinPayoff_eq_right A x y]
  simp_rw [← pure_col (A := A)]
  apply sum_pos'
  · intro j _
    apply mul_nonneg (y.weights_nonneg _)
    rcases eq_or_ne (StdSimplex.single j) x with he | hn
    · rw [he, self_zero hA]
    · exact (h j hn).le
  · exact ⟨i, mem_univ _, mul_pos ((y.weights_nonneg i).lt_of_ne'
      (Finsupp.mem_support_iff.mp hi)) (h i hix)⟩

/-- **Cyclic contests with pair-dependent prizes.** Number the moves modulo three. For positive
stakes, move $j+1$ beats $j$; the stake is indexed by the unused move. Swapping the players
reverses the transfer, and a repeated move pays zero.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §7.1.2, Example 7.1.3, p. 139, for unit stakes. The weighted family
whose equilibrium is proved here generalizes that example. -/
noncomputable def cycle (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  if i = j + 1 then w (i + 1) else if j = i + 1 then -w (j + 1) else 0

private theorem cycle_skew (w : Fin 3 → ℝ) : (cycle w)ᵀ = -cycle w := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cycle, Matrix.transpose_apply]

private theorem cycle_row (w z : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j, cycle w i j * z j) = w (i + 1) * z (i + 2) - w (i + 2) * z (i + 1) := by
  fin_cases i <;> norm_num [cycle, Fin.sum_univ_three] <;> ring

/-- **A cyclic equilibrium without evolutionary stability.** If all three stakes are positive,
the only symmetric Nash profile uses weights proportional to the three stakes. No probability
vector is evolutionarily stable in this game.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §7.1.2, Example 7.1.3, p. 139, for equal unit stakes. The unequal-stakes
characterization and the exclusion of every resident are proved here. -/
theorem cycle_nash_iff_and_not_ess (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (x : StdSimplex ℝ (Fin 3)) :
    ((symmetricGame (bilinPayoff (cycle w))).IsNash (fun _ => x) ↔
      x = StdSimplex.normalize w (fun i => (hw i).le)) ∧
      ¬ IsEvolutionarilyStable (bilinPayoff (cycle w)) x := by
  let p := StdSimplex.normalize w (fun i => (hw i).le)
  have hs : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hp i : p.weights i = w i / ∑ j, w j := by
    simp only [p, StdSimplex.normalize_weights, StdSimplex.normalizeWeights_of_pos hs]
  have flat (y : StdSimplex ℝ (Fin 3)) : bilinPayoff (cycle w) y p = 0 := by
    rw [bilinPayoff_eq_left (cycle w) y p]
    simp_rw [cycle_row, hp]
    simp only [← mul_div_assoc, mul_comm (w (_ + 1)) (w (_ + 2)), sub_self, mul_zero,
      sum_const_zero]
  have iffN : (symmetricGame (bilinPayoff (cycle w))).IsNash (fun _ => x) ↔ x = p := by
    rw [symmetricGame_isNash_iff]
    refine ⟨fun h => ?_, fun he y => by rw [he, flat, flat]⟩
    have row (i : Fin 3) := h (StdSimplex.single i)
    simp only [pure_row, cycle_row, self_zero (cycle_skew w)] at row
    have h0 := row 0
    have h1 := row 1
    have h2 := row 2
    norm_num at h0 h1 h2
    have ratio₀ : x.weights 1 / w 1 ≤ x.weights 0 / w 0 := by
      apply (div_le_div_iff₀ (hw 1) (hw 0)).2
      linarith
    have ratio₁ : x.weights 2 / w 2 ≤ x.weights 1 / w 1 := by
      apply (div_le_div_iff₀ (hw 2) (hw 1)).2
      linarith
    have ratio₂ : x.weights 0 / w 0 ≤ x.weights 2 / w 2 := by
      apply (div_le_div_iff₀ (hw 0) (hw 2)).2
      linarith
    let r := x.weights 0 / w 0
    have he (i : Fin 3) : x.weights i = r * w i := by
      apply (div_eq_iff (hw i).ne').1
      fin_cases i
      · rfl
      · exact le_antisymm ratio₀ (ratio₂.trans ratio₁)
      · exact le_antisymm (ratio₁.trans ratio₀) ratio₂
    have ht := x.total_of_fintype
    simp only [he, ← Finset.mul_sum] at ht
    ext i
    rw [he, hp, eq_div_iff hs.ne']
    linear_combination w i * ht
  refine ⟨iffN, fun hess => ?_⟩
  have hn := hess.isRobustAgainstIndirectInvasions.isNeutrallyStable.isNash
  have he := iffN.mp hn
  have hne : StdSimplex.single (0 : Fin 3) ≠ p := by
    intro hh
    have e : (0 : ℝ) = w 1 / ∑ j, w j := by
      simpa [StdSimplex.weights_single, hp] using
        congrArg (fun z : StdSimplex ℝ (Fin 3) => z.weights 1) hh
    exact (div_pos (hw 1) hs).ne e
  have hpos := (isEvolutionarilyStable_iff_positive (cycle_skew w) x).1 hess
    (StdSimplex.single 0) (he ▸ hne)
  have hz := swap_payoff (cycle_skew w) x (StdSimplex.single 0)
  rw [he, flat] at hz
  linarith [he ▸ hpos]

/-- **Equal stakes force equal frequencies.** In the three-move cycle with a common positive
prize, symmetric Nash play assigns $1/3$ to each move. Conversely those weights give a Nash
profile, but no resident distribution passes the ESS test.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §7.1.2, Example 7.1.3, p. 139, for the unit prize. The statement for
any common positive prize is proved here. -/
theorem equalStake_nash_iff_uniform_and_not_ess (a : ℝ) (ha : 0 < a)
    (x : StdSimplex ℝ (Fin 3)) :
    ((symmetricGame (bilinPayoff (cycle fun _ => a))).IsNash (fun _ => x) ↔
      ∀ i, x.weights i = 1 / 3) ∧
      ¬ IsEvolutionarilyStable (bilinPayoff (cycle fun _ => a)) x := by
  obtain ⟨hn, hess⟩ := cycle_nash_iff_and_not_ess (fun _ => a) (fun _ => ha) x
  have hp (i : Fin 3) : (StdSimplex.normalize (fun _ : Fin 3 => a) (fun _ => ha.le)).weights i =
      1 / 3 := by
    have hs : 0 < ∑ _ : Fin 3, a := sum_pos (fun _ _ => ha) univ_nonempty
    rw [StdSimplex.normalize_weights, StdSimplex.normalizeWeights_of_pos hs, Fin.sum_univ_three]
    field_simp
    linarith
  refine ⟨hn.trans ⟨fun he i => he ▸ hp i, fun h => ?_⟩, hess⟩
  ext i
  exact (h i).trans (hp i).symm

end MathlibExt.GameTheory.SkewGameStability
