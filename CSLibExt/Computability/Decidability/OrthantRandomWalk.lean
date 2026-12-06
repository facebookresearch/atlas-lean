/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Int.Interval
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Constrained homogeneous random walks in the orthant

Rational probability rows indexed by the set of positive coordinates give a countable
Markov chain on `Fin d → ℕ`, with independent choice of the initial state. The boundary
condition excludes negative destinations rather than redirecting their mass to the boundary.

## References

* David Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation
  Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2), 2007, 257–265,
  doi:10.1287/moor.1060.0247; model and deterministic case in §3 of arXiv:math/0204268v1.
-/

public section

namespace Cslib.Decidability

open scoped BigOperators ENNReal

local notation "Step[" d "]" => (Fin d → Set.Icc (-1 : ℤ) 1)

/-- **Constrained homogeneous random walk in dimension `d`.** For each face `Λ` (the coordinates
that are positive, with every other coordinate zero), the walk assigns nonnegative rational
probabilities to increments in $\{-1,0,1\}^d$. Each row sums to one and an increment that is `-1`
in any coordinate outside `Λ` has probability zero. Dimension zero has one face and one increment.
The transition adds the sampled increment to the current state; see `toDTMC`.

Source: Gamarnik, §3 of arXiv:math/0204268v1. -/
structure OrthantRandomWalk (d : ℕ) where
  /-- The rational mass of an increment on a face. -/
  p : Finset (Fin d) → Step[d] → ℚ
  /-- Each mass is nonnegative. -/
  nonneg : ∀ Λ δ, 0 ≤ p Λ δ
  /-- The increment masses on each face sum to one. -/
  sum_eq_one : ∀ Λ, ∑ δ, p Λ δ = 1
  /-- An increment cannot decrease a coordinate that is zero. -/
  zero_of_boundary : ∀ Λ δ, (∃ i, i ∉ Λ ∧ (δ i : ℤ) = -1) → p Λ δ = 0

namespace OrthantRandomWalk

variable {d : ℕ} (W : OrthantRandomWalk d)

/-- **Deterministic constrained walk.** A constrained homogeneous random walk is deterministic
when all its face-and-increment probabilities are either zero or one (Gamarnik, §3 of
arXiv:math/0204268v1). -/
def Deterministic : Prop := ∀ Λ δ, W.p Λ δ = 0 ∨ W.p Λ δ = 1

/-- **Point-mass rows.** A constrained walk is deterministic exactly when each face has an
increment with probability one and all other increments have probability zero. -/
theorem deterministic_iff_point_mass : W.Deterministic ↔ ∀ Λ, ∃ δ₀, ∀ δ,
    W.p Λ δ = if δ = δ₀ then 1 else 0 := by
  constructor
  · intro h Λ
    have hex : ∃ δ, W.p Λ δ = 1 := by
      by_contra! hn
      have hzero : ∀ δ, W.p Λ δ = 0 := fun δ ↦ (h Λ δ).resolve_right (hn δ)
      simpa only [hzero, Finset.sum_const_zero, zero_ne_one] using W.sum_eq_one Λ
    obtain ⟨δ₀, hδ₀⟩ := hex
    refine ⟨δ₀, fun δ ↦ ?_⟩
    split_ifs with heq
    · exact heq ▸ hδ₀
    · refine (h Λ δ).resolve_right fun hδ ↦ ?_
      have hle : W.p Λ δ + W.p Λ δ₀ ≤ ∑ e, W.p Λ e := by
        simpa [Finset.sum_pair heq] using
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({δ, δ₀} : Finset Step[d])) (fun e _ _ ↦ W.nonneg Λ e)
      rw [hδ, hδ₀, W.sum_eq_one] at hle
      norm_num at hle
  · intro h Λ δ
    obtain ⟨δ₀, hδ₀⟩ := h Λ
    rw [hδ₀]
    split_ifs <;> simp

private noncomputable def stepPMF (Λ : Finset (Fin d)) : PMF Step[d] :=
  PMF.ofFintype (fun δ ↦ ENNReal.ofReal (W.p Λ δ : ℝ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun δ _ ↦ Rat.cast_nonneg.mpr (W.nonneg Λ δ)),
      ← Rat.cast_sum, W.sum_eq_one, Rat.cast_one, ENNReal.ofReal_one])

/-- **Markov chain of a constrained walk.** From `z : Fin d → ℕ`, sample the rational row for
`{i | z i > 0}` and add the sampled increment coordinatewise. The initial state is arbitrary
and the chain has no atomic propositions. The implementation converts the integer sum to a
natural number; any increment for which that conversion would truncate has probability zero. -/
noncomputable def toDTMC (initial : Fin d → ℕ) : Probabilistic.DTMC (Fin d → ℕ) Empty where
  initial := initial
  transition z := (W.stepPMF (Finset.univ.filter fun i ↦ 0 < z i)).map
    (fun δ i ↦ ((z i : ℤ) + (δ i : ℤ)).toNat)
  label _ := ∅

/-- **Transition probabilities by signed addition.** From `z` the probability of reaching `y`
is the sum of the masses at the face of `z` of exactly those increments with `z + δ = y` in
integer coordinates. In particular, a move outside the orthant never contributes to a move
inside it. -/
theorem transition_apply (initial z y : Fin d → ℕ) : (W.toDTMC initial).transition z y =
    ∑ δ : Step[d], if ∀ i, (y i : ℤ) = (z i : ℤ) + (δ i : ℤ) then
      ENNReal.ofReal (W.p (Finset.univ.filter fun i ↦ 0 < z i) δ : ℝ) else 0 := by
  classical
  change ((W.stepPMF _).map (fun (δ : Step[d]) i ↦ ((z i : ℤ) + (δ i : ℤ)).toNat)) y = _
  rw [PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro δ _
  by_cases h : ∀ i, 0 ≤ (z i : ℤ) + (δ i : ℤ)
  · have heq : y = (fun i ↦ ((z i : ℤ) + (δ i : ℤ)).toNat) ↔
        ∀ i, (y i : ℤ) = (z i : ℤ) + (δ i : ℤ) := by
      constructor
      · intro hfun i
        rw [hfun]
        exact Int.toNat_of_nonneg (h i)
      · intro hsum
        funext i
        exact_mod_cast (hsum i).trans (Int.toNat_of_nonneg (h i)).symm
    simp only [heq, stepPMF, PMF.ofFintype_apply]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hlo : -1 ≤ (δ i : ℤ) := (δ i).property.1
    have hz : z i = 0 := by omega
    have hd : (δ i : ℤ) = -1 := by omega
    have hp := W.zero_of_boundary (Finset.univ.filter fun j ↦ 0 < z j) δ
      ⟨i, by simp [hz], hd⟩
    simp [stepPMF, hp]

/-- **Mass of a prescribed increment.** If the integer sum of `z` and the increment `δ` equals
`y`, the transition mass from `z` to `y` is the rational mass of `δ` on the face of `z`,
converted to an extended nonnegative real. Two distinct increments cannot give the same `y`. -/
theorem transition_apply_of_step (initial z y : Fin d → ℕ) (δ : Step[d])
    (h : ∀ i, (y i : ℤ) = (z i : ℤ) + (δ i : ℤ)) : (W.toDTMC initial).transition z y =
      ENNReal.ofReal (W.p (Finset.univ.filter fun i ↦ 0 < z i) δ : ℝ) := by
  rw [transition_apply, Finset.sum_eq_single δ]
  · simp [h]
  · intro ε _ hεδ
    have hne : ¬ ∀ i, (y i : ℤ) = (z i : ℤ) + (ε i : ℤ) := by
      intro he
      apply hεδ
      funext i
      exact Subtype.ext (add_left_cancel ((he i).symm.trans (h i)))
    simp [hne]
  · simp

end OrthantRandomWalk

end Cslib.Decidability
