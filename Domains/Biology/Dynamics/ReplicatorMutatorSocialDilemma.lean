/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Replicator
public import MathlibExt.Probability.Distributions.GaussianErfIntervals
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Equilibria of replicator–mutator social dilemmas with a Gaussian payoff

Two strategies, cooperate (frequency `x`) and defect (frequency `1 - x`), play a pairwise social
dilemma with payoffs `R = 1` for mutual cooperation, `P = 0` for mutual defection, the sucker's
payoff `S` and the temptation `T` (`payoff`). With the symmetric mutation matrix of mutation
probability `q` (`mutation`), the equilibria of the replicator–mutator equation
`ẋ_i = ∑_j x_j f_j(x) q_{ji} - x_i f̄(x)` (`replicatorMutatorField`, `equilibria`) are, for all
real `T`, `S` and `q`, the roots in `[0, 1]` of
`(T + S - 1) x³ + (1 - T - 2S + q (S - 1 - T)) x² + (S + q (T - S)) x` (`mem_equilibria_iff`):
`x = 0` is one of them, and the others are the roots in `[0, 1]` of the quadratic
`h x = a x² + b x + c` with `a = T + S - 1`, `b = 1 - T - 2S + q (S - 1 - T)` and
`c = S + q (T - S)`.

For `q > 0`, `h 1 = -q < 0`, and `t = x / (1 - x)` maps the roots of `h` in `(0, 1)` onto the
positive roots of `-q t² - X t + c`, where `X = (1 - q) (T - 1) + q S`. Counting them by the
signs of `c`, `X` and `Δ = X² + 4 q c` gives the number of equilibria `numEquilibria T S q`, which
is `1`, `2` or `3` (`numEquilibria_eq`, `numEquilibria_mem`). For `0 < q < 1/2` and fixed `S`, it
is constant on each open interval of temptations that avoids `T₁ ≤ T₂` (the roots of `Δ = 0`
when `S ≤ s₂`) and `T₃ = (q - 1) S / q` (where `c = 0`); its value on each interval and at the
endpoints depends on the position of `S` relative to `s₁ = -q (1 - q) / (1 - 2q) < s₂ = q / (q - 1)`
(`numEquilibria_of_s₂_lt`, `numEquilibria_of_eq_s₂`, `numEquilibria_of_s₁_lt_of_lt_s₂`,
`numEquilibria_of_le_s₁`).

For a Gaussian temptation `T ~ N(T₀, σ²)` with `σ > 0` and `S` fixed (`probRandomTemptation`),
the probability of each number of equilibria is the Gaussian probability of a union of
intervals, which the error function `erf` expresses; the same holds for a Gaussian sucker's
payoff `S ~ N(S₀, σ²)` with `T = T₀` fixed (`probRandomSucker`), with the thresholds
`S₁ ≤ S₂ ≤ S₃ = -q T₀ / (1 - q)` for `T₀ ≥ 0`.

## Main results

* `numEquilibria_gaussian_laws`: the equilibria of the model, and the probabilities of one, two
  and three equilibria for a Gaussian temptation and for a Gaussian sucker's payoff in the four
  social dilemmas (`SocialDilemma`), with the monotonicity in `q` of the probability of two
  equilibria and, for a Gaussian temptation, its limits as `q → 0`.

## Implementation notes

The exact counts of equilibria for every `T` and `S` (`numEquilibria_eq` and the four lemmas
above) and the Gaussian probabilities for every `T₀`, `S₀`, `S` and `σ > 0`
(`probRandomTemptation_two`, `probRandomTemptation_three_of_s₂_le`,
`probRandomTemptation_three_of_s₁_lt_of_lt_s₂`, `probRandomTemptation_three_of_le_s₁`,
`probRandomSucker_two`, `probRandomSucker_three_of_le_T₀`, `probRandomSucker_three_of_T₀_le`)
are stated with their hypotheses where they are proved; `numEquilibria_gaussian_laws` collects
them for the four social dilemmas. The thresholds `s₁`, `s₂`, `T₁`, `T₂`, `T₃`, `S₁`, `S₂` and
`S₃` are plain definitions; `T₁`, `T₂`, `S₁` and `S₂` take `Real.sqrt` of a radicand that is
nonnegative in the cases where the counts and the probabilities use them (`S ≤ s₂`,
respectively `T₀ ≥ 0`).

## References

* L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
  replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
  114565 (preprint arXiv:2303.16558).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma

open MathlibExt.Biology.Dynamics.Replicator (meanFitness)

/-! ### The model -/

section Model

variable {ι : Type*} [Fintype ι]

/-- **Replicator–mutator vector field.** For a finite set of strategies `ι`, a fitness function
`f`, a real matrix `Q` and a population state `x : ι → ℝ`, the component
`∑ j, x j * f x j * Q j i - x i * f̄(x)` of the replicator–mutator equation
`ẋ_i = ∑_j x_j f_j(x) q_{ji} - x_i f̄(x)`, where `f̄(x) = ∑ j, x j * f x j` is the mean fitness
(`MathlibExt.Biology.Dynamics.Replicator.meanFitness`). In the model, `Q j i` is the probability
that an offspring of a `j`-strategist plays `i`.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 2.1 (the replicator–mutator equation). -/
def replicatorMutatorField (f : (ι → ℝ) → ι → ℝ) (Q : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, x j * f x j * Q j i - x i * meanFitness f x

end Model

/-- **Payoff matrix of a replicator–mutator social dilemma.** For a temptation `T` and a sucker's
payoff `S`, the matrix `!![1, S; T, 0]`: a cooperator (strategy `0`) earns `R = 1` against a
cooperator and `S` against a defector (strategy `1`), and a defector earns `T` against a
cooperator and `P = 0` against a defector. In state `x`, strategy `i` has fitness
`(payoff T S *ᵥ x) i`.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 2.2 (`a₁₁ = R = 1`, `a₁₂ = S`, `a₂₁ = T` and
`a₂₂ = P = 0`). -/
def payoff (T S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, S; T, 0]

/-- **Mutation matrix of a replicator–mutator social dilemma.** For a real `q`, the symmetric
matrix `!![1 - q, q; q, 1 - q]`; for `0 ≤ q ≤ 1`, `q` is the probability that an offspring plays
the other strategy.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 2.2 (`q₁₁ = q₂₂ = 1 - q` and `q₁₂ = q₂₁ = q`). -/
def mutation (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - q, q; q, 1 - q]

/-- **Equilibria of a replicator–mutator social dilemma.** For a temptation `T`, a sucker's payoff
`S` and a real `q`, the cooperator frequencies `x ∈ [0, 1]` at which both components of the
replicator–mutator field vanish in the state `(x, 1 - x)`, for the fitness
`x ↦ payoff T S *ᵥ x` and the matrix `mutation q`.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Sections 2.1 and 2.2 (equilibria are the zeros in `[0, 1]`
of the right-hand side of the replicator–mutator equation). -/
def equilibria (T S q : ℝ) : Set ℝ :=
  {x | x ∈ Icc 0 1 ∧
    ∀ i, replicatorMutatorField (payoff T S).mulVec (mutation q) ![x, 1 - x] i = 0}

/-- **Number of equilibria of a replicator–mutator social dilemma.** For a temptation `T`, a
sucker's payoff `S` and a real `q`, the number `Set.ncard (equilibria T S q)` of distinct
equilibria, where `Set.ncard` is `0` on an infinite set.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 3.1 (the number of equilibria, counted as distinct
roots in `[0, 1]`). -/
noncomputable def numEquilibria (T S q : ℝ) : ℕ := (equilibria T S q).ncard

/-- **The four replicator–mutator social dilemmas.** The Prisoner's Dilemma, the Snow-Drift game,
the Stag Hunt and the Harmony game; `SocialDilemma.Ordering` gives their payoff orderings.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 2.2, items (i)–(iv). -/
inductive SocialDilemma where
  | prisonersDilemma
  | snowDrift
  | stagHunt
  | harmony
  deriving DecidableEq

/-- **Payoff ordering of a replicator–mutator social dilemma.** With `R = 1`, `P = 0`, a
temptation `0 ≤ T ≤ 2` and a sucker's payoff `-1 ≤ S ≤ 1`: the Prisoner's Dilemma has
`2 ≥ T > 1 > 0 > S ≥ -1`, the Snow-Drift game `2 ≥ T > 1 > S > 0`, the Stag Hunt
`1 > T > 0 > S ≥ -1`, and the Harmony game `1 > T ≥ 0` and `1 ≥ S > 0`.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 2.2, items (i)–(iv). -/
def SocialDilemma.Ordering : SocialDilemma → ℝ → ℝ → Prop
  | prisonersDilemma, T, S => 1 < T ∧ T ≤ 2 ∧ -1 ≤ S ∧ S < 0
  | snowDrift, T, S => 1 < T ∧ T ≤ 2 ∧ 0 < S ∧ S < 1
  | stagHunt, T, S => 0 < T ∧ T < 1 ∧ -1 ≤ S ∧ S < 0
  | harmony, T, S => 0 ≤ T ∧ T < 1 ∧ 0 < S ∧ S ≤ 1

/-! ### The cubic and the quadratic in `t = x / (1 - x)` -/

-- The coefficient `c = S + q (T - S)` of the quadratic `h`, so that `h 0 = c`.
def cTerm (T S q : ℝ) : ℝ := S + q * (T - S)

-- `X = (1 - q) (T - 1) + q S`, so that `h (t / (1 + t)) (1 + t) ^ 2 = -q t ^ 2 - X t + c` for
-- `t ≠ -1`.
def xTerm (T S q : ℝ) : ℝ := (1 - q) * (T - 1) + q * S

-- The discriminant `Δ = X ^ 2 + 4 q c` of `-q t ^ 2 - X t + c`.
def delta (T S q : ℝ) : ℝ := xTerm T S q ^ 2 + 4 * q * cTerm T S q

theorem replicatorMutatorField_zero (T S q x : ℝ) :
    replicatorMutatorField (payoff T S).mulVec (mutation q) ![x, 1 - x] 0 =
      (T + S - 1) * x ^ 3 + (1 - T - 2 * S + q * (S - 1 - T)) * x ^ 2 +
        (S + q * (T - S)) * x := by
  simp [replicatorMutatorField, meanFitness, payoff, mutation, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

theorem replicatorMutatorField_one (T S q x : ℝ) :
    replicatorMutatorField (payoff T S).mulVec (mutation q) ![x, 1 - x] 1 =
      -((T + S - 1) * x ^ 3 + (1 - T - 2 * S + q * (S - 1 - T)) * x ^ 2 +
        (S + q * (T - S)) * x) := by
  simp [replicatorMutatorField, meanFitness, payoff, mutation, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

theorem mem_equilibria_iff {T S q x : ℝ} :
    x ∈ equilibria T S q ↔ x ∈ Icc 0 1 ∧
      (T + S - 1) * x ^ 3 + (1 - T - 2 * S + q * (S - 1 - T)) * x ^ 2 +
        (S + q * (T - S)) * x = 0 := by
  simp only [equilibria, mem_ofPred_eq, Fin.forall_fin_two, replicatorMutatorField_zero,
    replicatorMutatorField_one, neg_eq_zero, and_self]

theorem equilibria_eq_insert {T S q : ℝ} (hq : 0 < q) :
    equilibria T S q = insert 0 ((fun t => t / (1 + t)) ''
      {t | 0 < t ∧ q * t ^ 2 + xTerm T S q * t - cTerm T S q = 0}) := by
  ext x
  simp only [mem_insert_iff, mem_image, mem_ofPred_eq, mem_equilibria_iff, xTerm, cTerm]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hcubic⟩
    by_cases h0 : x = 0
    · exact Or.inl h0
    right
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    have hh : (T + S - 1) * x ^ 2 + (1 - T - 2 * S + q * (S - 1 - T)) * x +
        (S + q * (T - S)) = 0 := by
      have hmul : x * ((T + S - 1) * x ^ 2 + (1 - T - 2 * S + q * (S - 1 - T)) * x +
          (S + q * (T - S))) = 0 := by linear_combination hcubic
      exact (mul_eq_zero.mp hmul).resolve_left h0
    have hx1' : x < 1 := by
      refine lt_of_le_of_ne hx1 fun h => ?_
      subst h
      linarith
    have h1x : (1 - x) ≠ 0 := by linarith
    refine ⟨x / (1 - x), ⟨div_pos hxpos (by linarith), ?_⟩, ?_⟩
    · field_simp
      linear_combination (-1 : ℝ) * hh
    · field_simp
      ring
  · rintro (rfl | ⟨t, ⟨ht, hg⟩, rfl⟩)
    · simp
    · have h1t : (1 + t) ≠ 0 := by linarith
      refine ⟨⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]
        linarith
      · field_simp
        linear_combination (-t) * hg

/-! ### Counting positive roots of the quadratic in `t` -/

private theorem quad_eq_zero_iff {q X c t : ℝ} (hq : 0 < q) (hΔ : 0 ≤ X ^ 2 + 4 * q * c) :
    q * t ^ 2 + X * t - c = 0 ↔
      t = (-X + √(X ^ 2 + 4 * q * c)) / (2 * q) ∨ t = (-X - √(X ^ 2 + 4 * q * c)) / (2 * q) := by
  have hd : discrim q X (-c) = √(X ^ 2 + 4 * q * c) * √(X ^ 2 + 4 * q * c) := by
    rw [Real.mul_self_sqrt hΔ, discrim]
    ring
  rw [← quadratic_eq_zero_iff hq.ne' hd t]
  constructor <;> intro h <;> linear_combination h

private theorem quad_ne_zero {q X c t : ℝ} (hΔ : X ^ 2 + 4 * q * c < 0) :
    q * t ^ 2 + X * t - c ≠ 0 := by
  intro h
  have : (2 * q * t + X) ^ 2 = X ^ 2 + 4 * q * c := by linear_combination (4 * q) * h
  nlinarith [sq_nonneg (2 * q * t + X)]

private theorem ncard_pos_pair (u v : ℝ) :
    {t : ℝ | 0 < t ∧ (t = u ∨ t = v)}.ncard =
      if 0 < u ∧ 0 < v ∧ u ≠ v then 2 else if 0 < u ∨ 0 < v then 1 else 0 := by
  by_cases hu : 0 < u <;> by_cases hv : 0 < v
  · by_cases huv : u = v
    · subst huv
      have h : {t : ℝ | 0 < t ∧ (t = u ∨ t = u)} = {u} := by
        ext t
        simp only [or_self, mem_singleton_iff, mem_ofPred_eq]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hu, h⟩⟩
      rw [h, ncard_singleton, ite_eq_right (fun h => h.2.2 rfl), ite_eq_left (Or.inl hu)]
    · have h : {t : ℝ | 0 < t ∧ (t = u ∨ t = v)} = {u, v} := by
        ext t
        simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rcases h with rfl | rfl <;> assumption
      rw [h, ncard_pair huv, ite_eq_left ⟨hu, hv, huv⟩]
  · have h : {t : ℝ | 0 < t ∧ (t = u ∨ t = v)} = {u} := by
      ext t
      simp only [mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨ht, rfl | rfl⟩
        · rfl
        · exact absurd ht hv
      · rintro rfl
        exact ⟨hu, Or.inl rfl⟩
    rw [h, ncard_singleton, ite_eq_right (fun h => hv h.2.1), ite_eq_left (Or.inl hu)]
  · have h : {t : ℝ | 0 < t ∧ (t = u ∨ t = v)} = {v} := by
      ext t
      simp only [mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨ht, rfl | rfl⟩
        · exact absurd ht hu
        · rfl
      · rintro rfl
        exact ⟨hv, Or.inr rfl⟩
    rw [h, ncard_singleton, ite_eq_right (fun h => hu h.1), ite_eq_left (Or.inr hv)]
  · have h : {t : ℝ | 0 < t ∧ (t = u ∨ t = v)} = ∅ := by
      ext t
      simp only [mem_empty_iff_false, iff_false, not_and, mem_ofPred_eq]
      rintro ht (rfl | rfl)
      · exact hu ht
      · exact hv ht
    rw [h, ncard_empty, ite_eq_right (fun h => hu h.1), ite_eq_right (fun h => h.elim hu hv)]

private theorem finite_posRoots {q : ℝ} (hq : 0 < q) (X c : ℝ) :
    {t : ℝ | 0 < t ∧ q * t ^ 2 + X * t - c = 0}.Finite := by
  rcases lt_or_ge (X ^ 2 + 4 * q * c) 0 with hΔ | hΔ
  · exact Set.finite_empty.subset fun t ht => (quad_ne_zero hΔ ht.2).elim
  · refine (Set.toFinite ({(-X + √(X ^ 2 + 4 * q * c)) / (2 * q),
      (-X - √(X ^ 2 + 4 * q * c)) / (2 * q)} : Set ℝ)).subset fun t ht => ?_
    simpa only [mem_insert_iff, mem_singleton_iff] using (quad_eq_zero_iff hq hΔ).mp ht.2

-- The number of positive roots of `q t ^ 2 + X t - c`, for `q > 0`, by the signs of `c`, `X`
-- and the discriminant `X ^ 2 + 4 q c`.
theorem ncard_posRoots {q : ℝ} (hq : 0 < q) (X c : ℝ) :
    {t : ℝ | 0 < t ∧ q * t ^ 2 + X * t - c = 0}.ncard =
      if 0 < c then 1 else if c = 0 then (if X < 0 then 1 else 0)
      else if X < 0 ∧ 0 < X ^ 2 + 4 * q * c then 2
      else if X < 0 ∧ X ^ 2 + 4 * q * c = 0 then 1 else 0 := by
  rcases lt_or_ge (X ^ 2 + 4 * q * c) 0 with hΔ | hΔ
  · have hc : c < 0 := by nlinarith [sq_nonneg X]
    have hP : {t : ℝ | 0 < t ∧ q * t ^ 2 + X * t - c = 0} = ∅ := by
      ext t
      simp only [mem_empty_iff_false, iff_false, not_and, mem_ofPred_eq]
      exact fun _ => quad_ne_zero hΔ
    rw [hP, ncard_empty, ite_eq_right hc.not_gt, ite_eq_right hc.ne,
      ite_eq_right (fun h => by linarith [h.2]),
      ite_eq_right (fun h => by linarith [h.2])]
  · set s := √(X ^ 2 + 4 * q * c) with hs_def
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = X ^ 2 + 4 * q * c := Real.sq_sqrt hΔ
    have hP : {t : ℝ | 0 < t ∧ q * t ^ 2 + X * t - c = 0} =
        {t : ℝ | 0 < t ∧ (t = (-X + s) / (2 * q) ∨ t = (-X - s) / (2 * q))} := by
      ext t
      simp only [mem_ofPred_eq, quad_eq_zero_iff hq hΔ, hs_def]
    rw [hP, ncard_pos_pair]
    have h2q : 0 < 2 * q := by linarith
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have hsX : s ^ 2 < X ^ 2 := by nlinarith
      rw [ite_eq_right hc.not_gt, ite_eq_right hc.ne]
      rcases lt_or_ge X 0 with hX | hX
      · have hlt : s < -X := by nlinarith
        have hu : 0 < (-X + s) / (2 * q) := div_pos (by linarith) h2q
        have hv : 0 < (-X - s) / (2 * q) := div_pos (by linarith) h2q
        rcases hΔ.lt_or_eq with hΔ' | hΔ'
        · have hs : 0 < s := Real.sqrt_pos.mpr hΔ'
          have huv : (-X + s) / (2 * q) ≠ (-X - s) / (2 * q) := by
            intro h
            rw [div_left_inj₀ h2q.ne'] at h
            linarith
          rw [ite_eq_left ⟨hu, hv, huv⟩, ite_eq_left ⟨hX, hΔ'⟩]
        · have hs : s = 0 := by rw [hs_def, ← hΔ', Real.sqrt_zero]
          rw [ite_eq_right (fun h => h.2.2 (by rw [hs, add_zero, sub_zero])),
            ite_eq_left (Or.inl hu),
            ite_eq_right (fun h => by linarith [h.2]), ite_eq_left ⟨hX, hΔ'.symm⟩]
      · have hlt : s < X := by nlinarith
        have hu : ¬ 0 < (-X + s) / (2 * q) :=
          not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2q.le)
        have hv : ¬ 0 < (-X - s) / (2 * q) :=
          not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2q.le)
        rw [ite_eq_right (fun h => hu h.1), ite_eq_right (fun h => h.elim hu hv),
          ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1])]
    · subst hc
      have hsabs : s = |X| := by rw [hs_def, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
      rw [ite_eq_right (lt_irrefl 0), ite_eq_left rfl]
      rcases lt_or_ge X 0 with hX | hX
      · rw [abs_of_neg hX] at hsabs
        have hu : 0 < (-X + s) / (2 * q) := div_pos (by linarith) h2q
        have hv : ¬ 0 < (-X - s) / (2 * q) := by rw [hsabs]; simp
        rw [ite_eq_right (fun h => hv h.2.1), ite_eq_left (Or.inl hu), ite_eq_left hX]
      · rw [abs_of_nonneg hX] at hsabs
        have hu : ¬ 0 < (-X + s) / (2 * q) := by rw [hsabs]; simp
        have hv : ¬ 0 < (-X - s) / (2 * q) :=
          not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2q.le)
        rw [ite_eq_right (fun h => hu h.1), ite_eq_right (fun h => h.elim hu hv),
          ite_eq_right (not_lt.mpr hX)]
    · have h1 : X < s := by nlinarith
      have h2 : -X < s := by nlinarith
      have hu : 0 < (-X + s) / (2 * q) := div_pos (by linarith) h2q
      have hv : ¬ 0 < (-X - s) / (2 * q) :=
        not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2q.le)
      rw [ite_eq_right (fun h => hv h.2.1), ite_eq_left (Or.inl hu), ite_eq_left hc]

/-! ### The number of equilibria -/

-- The number of equilibria for every `T`, `S` and `q > 0`, by the signs of `c`, `X` and `Δ`.
theorem numEquilibria_eq {q : ℝ} (hq : 0 < q) (T S : ℝ) :
    numEquilibria T S q =
      if 0 < cTerm T S q then 2
      else if cTerm T S q = 0 then (if xTerm T S q < 0 then 2 else 1)
      else if xTerm T S q < 0 ∧ 0 < delta T S q then 3
      else if xTerm T S q < 0 ∧ delta T S q = 0 then 2 else 1 := by
  have hfin := finite_posRoots hq (xTerm T S q) (cTerm T S q)
  have hinj : InjOn (fun t : ℝ => t / (1 + t))
      {t | 0 < t ∧ q * t ^ 2 + xTerm T S q * t - cTerm T S q = 0} := by
    intro t₁ ht₁ t₂ ht₂ h
    have h1 : (1 + t₁) ≠ 0 := by linarith [ht₁.1]
    have h2 : (1 + t₂) ≠ 0 := by linarith [ht₂.1]
    simp only at h
    field_simp at h
    linear_combination h
  have h0 : (0 : ℝ) ∉ (fun t : ℝ => t / (1 + t)) ''
      {t | 0 < t ∧ q * t ^ 2 + xTerm T S q * t - cTerm T S q = 0} := by
    rintro ⟨t, ht, h⟩
    have : 0 < t / (1 + t) := div_pos ht.1 (by linarith [ht.1])
    simp only at h
    linarith
  rw [numEquilibria, equilibria_eq_insert hq, ncard_insert_of_notMem h0 (hfin.image _),
    hinj.ncard_image, ncard_posRoots hq, delta]
  split_ifs <;> rfl

theorem numEquilibria_mem {q : ℝ} (hq : 0 < q) (T S : ℝ) :
    numEquilibria T S q = 1 ∨ numEquilibria T S q = 2 ∨ numEquilibria T S q = 3 := by
  rw [numEquilibria_eq hq]
  split_ifs <;> simp

/-! ### Thresholds of the temptation -/

-- `T₃ = (q - 1) S / q`; for `q ≠ 0`, the temptation at which `c = S + q (T - S)` vanishes.
noncomputable def T₃ (q S : ℝ) : ℝ := (q - 1) * S / q

-- `s₁ = -q (1 - q) / (1 - 2 q)`.
noncomputable def s₁ (q : ℝ) : ℝ := -q * (1 - q) / (1 - 2 * q)

-- `s₂ = q / (q - 1)`.
noncomputable def s₂ (q : ℝ) : ℝ := q / (q - 1)

-- `T₁ = (-((1 - q) q S + q² + 2 q - 1) - 2 √(2 q³ - q² - (2 q³ - 3 q² + q) S)) / (1 - q)²`.
noncomputable def T₁ (q S : ℝ) : ℝ :=
  (-((1 - q) * q * S + q ^ 2 + 2 * q - 1) -
    2 * √(2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S)) / (1 - q) ^ 2

-- `T₂ = (-((1 - q) q S + q² + 2 q - 1) + 2 √(2 q³ - q² - (2 q³ - 3 q² + q) S)) / (1 - q)²`.
noncomputable def T₂ (q S : ℝ) : ℝ :=
  (-((1 - q) * q * S + q ^ 2 + 2 * q - 1) +
    2 * √(2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S)) / (1 - q) ^ 2

section TemptationThresholds

variable {q S T : ℝ}

-- `B = (1 - q) q S + q² + 2 q - 1`, so that `T_{1,2} = (-B ∓ 2 √D) / (1 - q)²`.
private def bT (q S : ℝ) : ℝ := (1 - q) * q * S + q ^ 2 + 2 * q - 1

-- The radicand `D = 2 q³ - q² - (2 q³ - 3 q² + q) S` of `T_{1,2}`.
private def dT (q S : ℝ) : ℝ := 2 * q ^ 3 - q ^ 2 - (2 * q ^ 3 - 3 * q ^ 2 + q) * S

private theorem one_sub_sq_pos (hq : q < 1 / 2) : 0 < (1 - q) ^ 2 := by
  have : 0 < 1 - q := by linarith
  positivity

private theorem one_sub_sq_mul_T₁ (hq : q < 1 / 2) :
    (1 - q) ^ 2 * T₁ q S = -bT q S - 2 * √(dT q S) := by
  have h : 1 - q ≠ 0 := (by linarith : (0 : ℝ) < 1 - q).ne'
  rw [T₁, bT, dT]
  field_simp

private theorem one_sub_sq_mul_T₂ (hq : q < 1 / 2) :
    (1 - q) ^ 2 * T₂ q S = -bT q S + 2 * √(dT q S) := by
  have h : 1 - q ≠ 0 := (by linarith : (0 : ℝ) < 1 - q).ne'
  rw [T₂, bT, dT]
  field_simp

private theorem q_mul_T₃ (hq : 0 < q) : q * T₃ q S = (q - 1) * S := by
  rw [T₃]
  field_simp

private theorem cTerm_eq (hq : 0 < q) : cTerm T S q = q * (T - T₃ q S) := by
  have h := q_mul_T₃ (S := S) hq
  rw [cTerm]
  linear_combination h

private theorem xTerm_eq : (1 - q) * xTerm T S q = (1 - q) ^ 2 * T + bT q S - 2 * q ^ 2 := by
  rw [xTerm, bT]
  ring

private theorem delta_eq :
    (1 - q) ^ 2 * delta T S q = ((1 - q) ^ 2 * T + bT q S) ^ 2 - 4 * dT q S := by
  rw [delta, xTerm, cTerm, bT, dT]
  ring

private theorem dT_eq (hq : 0 < q) :
    dT q S = q ^ 2 * ((1 - q) ^ 2 * T₃ q S + bT q S - q ^ 2) := by
  have h := q_mul_T₃ (S := S) hq
  rw [dT, bT]
  linear_combination (-(q * (1 - q) ^ 2)) * h

private theorem dT_eq_mul : dT q S = q * (1 - 2 * q) * (S * (q - 1) - q) := by
  rw [dT]
  ring

private theorem dT_pos_iff (hq0 : 0 < q) (hq1 : q < 1 / 2) : 0 < dT q S ↔ S < s₂ q := by
  have hk : 0 < q * (1 - 2 * q) := mul_pos hq0 (by linarith)
  rw [dT_eq_mul, mul_pos_iff_of_pos_left hk, sub_pos, s₂, lt_div_iff_of_neg (by linarith)]

private theorem dT_eq_zero_iff (hq0 : 0 < q) (hq1 : q < 1 / 2) : dT q S = 0 ↔ S = s₂ q := by
  have hk : q * (1 - 2 * q) ≠ 0 := (mul_pos hq0 (by linarith)).ne'
  rw [dT_eq_mul, mul_eq_zero, or_iff_right hk, sub_eq_zero, s₂, eq_div_iff (by linarith)]

private theorem dT_neg_iff (hq0 : 0 < q) (hq1 : q < 1 / 2) : dT q S < 0 ↔ s₂ q < S := by
  constructor
  · intro h
    rcases lt_trichotomy S (s₂ q) with hS | hS | hS
    · linarith [(dT_pos_iff hq0 hq1).mpr hS]
    · linarith [(dT_eq_zero_iff hq0 hq1).mpr hS]
    · exact hS
  · intro h
    rcases lt_trichotomy (dT q S) 0 with hD | hD | hD
    · exact hD
    · linarith [(dT_eq_zero_iff hq0 hq1).mp hD]
    · linarith [(dT_pos_iff hq0 hq1).mp hD]

private theorem u₃_lt_iff (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (1 - q) ^ 2 * T₃ q S + bT q S < 2 * q ^ 2 ↔ s₁ q < S := by
  have h := q_mul_T₃ (S := S) hq0
  have key : q * ((1 - q) ^ 2 * T₃ q S + bT q S - 2 * q ^ 2) =
      -(1 - q) * ((1 - 2 * q) * S + q * (1 - q)) := by
    rw [bT]
    linear_combination (1 - q) ^ 2 * h
  rw [s₁, div_lt_iff₀ (by linarith)]
  constructor
  · intro hu
    have : q * ((1 - q) ^ 2 * T₃ q S + bT q S - 2 * q ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hq0 (by linarith)
    nlinarith
  · intro hS
    have : q * ((1 - q) ^ 2 * T₃ q S + bT q S - 2 * q ^ 2) < 0 := by
      rw [key]
      have : 0 < (1 - 2 * q) * S + q * (1 - q) := by linarith
      nlinarith
    nlinarith

private theorem s₁_lt_s₂ (hq0 : 0 < q) (hq1 : q < 1 / 2) : s₁ q < s₂ q := by
  have h : q / (q - 1) = -q / (1 - q) := by
    rw [show (1 : ℝ) - q = -(q - 1) by ring, neg_div_neg_eq]
  rw [s₁, s₂, h, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [pow_pos hq0 3]

theorem T₁_le_T₂ (hq : q < 1 / 2) : T₁ q S ≤ T₂ q S := by
  have h1 := one_sub_sq_mul_T₁ (S := S) hq
  have h2 := one_sub_sq_mul_T₂ (S := S) hq
  have hpos := one_sub_sq_pos hq
  have hr := Real.sqrt_nonneg (dT q S)
  nlinarith

private theorem dT_nonneg (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S ≤ s₂ q) : 0 ≤ dT q S := by
  rcases hS.lt_or_eq with h | h
  · exact ((dT_pos_iff hq0 hq1).mpr h).le
  · exact ((dT_eq_zero_iff hq0 hq1).mpr h).ge

private theorem cTerm_pos_iff (hq : 0 < q) : 0 < cTerm T S q ↔ T₃ q S < T := by
  rw [cTerm_eq hq, mul_pos_iff_of_pos_left hq, sub_pos]

private theorem cTerm_eq_zero_iff (hq : 0 < q) : cTerm T S q = 0 ↔ T = T₃ q S := by
  rw [cTerm_eq hq, mul_eq_zero, or_iff_right hq.ne', sub_eq_zero]

private theorem cTerm_neg_iff (hq : 0 < q) : cTerm T S q < 0 ↔ T < T₃ q S := by
  rw [cTerm_eq hq]
  constructor
  · intro h
    by_contra h'
    nlinarith
  · intro h
    exact mul_neg_of_pos_of_neg hq (sub_neg.mpr h)

-- For `0 < q < 1/2` and `S > s₁`, `X < 0` whenever `T ≤ T₃`.
private theorem xTerm_neg_of_le_T₃ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : s₁ q < S)
    (hT : T ≤ T₃ q S) : xTerm T S q < 0 := by
  have hu := (u₃_lt_iff hq0 hq1).mpr hS
  have hx := xTerm_eq (T := T) (S := S) (q := q)
  have hpos := one_sub_sq_pos hq1
  have h1 : (1 - q) * xTerm T S q < 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hT hpos.le]
  nlinarith

-- For `0 < q < 1/2` and `S ≤ s₁`, `X ≥ 0` at `T = T₃`.
private theorem xTerm_T₃_nonneg (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S ≤ s₁ q) :
    0 ≤ xTerm (T₃ q S) S q := by
  have hu : 2 * q ^ 2 ≤ (1 - q) ^ 2 * T₃ q S + bT q S :=
    not_lt.mp fun h => (not_lt.mpr hS) ((u₃_lt_iff hq0 hq1).mp h)
  have hx := xTerm_eq (T := T₃ q S) (S := S) (q := q)
  have h1 : 0 ≤ (1 - q) * xTerm (T₃ q S) S q := by linarith
  nlinarith

-- For `0 < q < 1/2`, `X < 0` whenever `T ≤ T₁`.
private theorem xTerm_neg_of_le_T₁ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hT : T ≤ T₁ q S) :
    xTerm T S q < 0 := by
  have h1 := one_sub_sq_mul_T₁ (S := S) hq1
  have hx := xTerm_eq (T := T) (S := S) (q := q)
  have hpos := one_sub_sq_pos hq1
  have hr := Real.sqrt_nonneg (dT q S)
  have h2 : (1 - q) * xTerm T S q < 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hT hpos.le, pow_pos hq0 2]
  nlinarith

-- For `0 < q < 1/2` and `S ≤ s₁`, `X ≥ 0` whenever `T ≥ T₂`.
private theorem xTerm_nonneg_of_T₂_le (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S ≤ s₁ q)
    (hT : T₂ q S ≤ T) : 0 ≤ xTerm T S q := by
  have hu : 2 * q ^ 2 ≤ (1 - q) ^ 2 * T₃ q S + bT q S :=
    not_lt.mp fun h => (not_lt.mpr hS) ((u₃_lt_iff hq0 hq1).mp h)
  have hD := dT_eq (S := S) hq0
  have hq4 : (q ^ 2) ^ 2 ≤ dT q S := by rw [hD]; nlinarith [pow_pos hq0 2]
  have hrq : q ^ 2 ≤ √(dT q S) :=
    (Real.le_sqrt (by positivity) (le_trans (by positivity) hq4)).mpr hq4
  have h2 := one_sub_sq_mul_T₂ (S := S) hq1
  have hx := xTerm_eq (T := T) (S := S) (q := q)
  have hpos := one_sub_sq_pos hq1
  have h3 : 0 ≤ (1 - q) * xTerm T S q := by
    nlinarith [mul_le_mul_of_nonneg_left hT hpos.le]
  nlinarith

private theorem delta_pos_of_s₂_lt (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : s₂ q < S) :
    0 < delta T S q := by
  have hD := (dT_neg_iff hq0 hq1).mpr hS
  have h := delta_eq (T := T) (S := S) (q := q)
  have hpos := one_sub_sq_pos hq1
  have h1 : 0 < (1 - q) ^ 2 * delta T S q := by
    rw [h]
    nlinarith [sq_nonneg ((1 - q) ^ 2 * T + bT q S)]
  exact pos_of_mul_pos_right h1 hpos.le

-- For `0 < q < 1/2` and `S ≤ s₂`, `Δ = (1 - q)² (T - T₁) (T - T₂)`.
private theorem delta_eq_mul (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S ≤ s₂ q) :
    delta T S q = (1 - q) ^ 2 * (T - T₁ q S) * (T - T₂ q S) := by
  have hr2 := Real.sq_sqrt (dT_nonneg hq0 hq1 hS)
  have h1 := one_sub_sq_mul_T₁ (S := S) hq1
  have h2 := one_sub_sq_mul_T₂ (S := S) hq1
  have h := delta_eq (T := T) (S := S) (q := q)
  have hpos := one_sub_sq_pos hq1
  apply mul_left_cancel₀ hpos.ne'
  have e1 : (1 - q) ^ 2 * (T - T₁ q S) = (1 - q) ^ 2 * T + bT q S + 2 * √(dT q S) := by
    linear_combination -h1
  have e2 : (1 - q) ^ 2 * (T - T₂ q S) = (1 - q) ^ 2 * T + bT q S - 2 * √(dT q S) := by
    linear_combination -h2
  calc (1 - q) ^ 2 * delta T S q = ((1 - q) ^ 2 * T + bT q S) ^ 2 - 4 * dT q S := h
    _ = ((1 - q) ^ 2 * T + bT q S + 2 * √(dT q S)) *
        ((1 - q) ^ 2 * T + bT q S - 2 * √(dT q S)) := by linear_combination 4 * hr2
    _ = ((1 - q) ^ 2 * (T - T₁ q S)) * ((1 - q) ^ 2 * (T - T₂ q S)) := by rw [e1, e2]
    _ = (1 - q) ^ 2 * ((1 - q) ^ 2 * (T - T₁ q S) * (T - T₂ q S)) := by ring

private theorem T₁_lt_T₂ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S < s₂ q) :
    T₁ q S < T₂ q S := by
  have hr := Real.sqrt_pos.mpr ((dT_pos_iff hq0 hq1).mpr hS)
  have h1 := one_sub_sq_mul_T₁ (S := S) hq1
  have h2 := one_sub_sq_mul_T₂ (S := S) hq1
  have hpos := one_sub_sq_pos hq1
  nlinarith

-- For `0 < q < 1/2` and `S ≤ s₂`, `2 √D ≤ (1 - q)² T₃ + B`, so `T₂ ≤ T₃`; strictly for `S > s₁`.
private theorem two_sqrt_le_u₃ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S ≤ s₂ q) :
    2 * √(dT q S) ≤ (1 - q) ^ 2 * T₃ q S + bT q S ∧
      (s₁ q < S → 2 * √(dT q S) < (1 - q) ^ 2 * T₃ q S + bT q S) := by
  have hDnn := dT_nonneg hq0 hq1 hS
  have hD := dT_eq (S := S) hq0
  have hq2 := pow_pos hq0 2
  have hu₃ : q ^ 2 ≤ (1 - q) ^ 2 * T₃ q S + bT q S := by
    refine le_of_not_gt fun h => ?_
    nlinarith
  have hr2 := Real.sq_sqrt hDnn
  have hr0 := Real.sqrt_nonneg (dT q S)
  have hsq : (2 * √(dT q S)) ^ 2 ≤ ((1 - q) ^ 2 * T₃ q S + bT q S) ^ 2 := by
    nlinarith [sq_nonneg ((1 - q) ^ 2 * T₃ q S + bT q S - 2 * q ^ 2)]
  refine ⟨(sq_le_sq₀ (by positivity) (by linarith)).mp hsq, fun hS₁ => ?_⟩
  have hlt := (u₃_lt_iff hq0 hq1).mpr hS₁
  have hsq' : (2 * √(dT q S)) ^ 2 < ((1 - q) ^ 2 * T₃ q S + bT q S) ^ 2 := by
    have : 0 < ((1 - q) ^ 2 * T₃ q S + bT q S - 2 * q ^ 2) ^ 2 := by
      have : (1 - q) ^ 2 * T₃ q S + bT q S - 2 * q ^ 2 ≠ 0 := by linarith
      positivity
    nlinarith
  exact (sq_lt_sq₀ (by positivity) (by linarith)).mp hsq'

private theorem T₂_le_T₃ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S ≤ s₂ q) :
    T₂ q S ≤ T₃ q S := by
  have h := (two_sqrt_le_u₃ hq0 hq1 hS).1
  have h2 := one_sub_sq_mul_T₂ (S := S) hq1
  have hpos := one_sub_sq_pos hq1
  nlinarith

private theorem T₂_lt_T₃ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS₁ : s₁ q < S) (hS : S ≤ s₂ q) :
    T₂ q S < T₃ q S := by
  have h := (two_sqrt_le_u₃ hq0 hq1 hS).2 hS₁
  have h2 := one_sub_sq_mul_T₂ (S := S) hq1
  have hpos := one_sub_sq_pos hq1
  nlinarith

private theorem T₁_eq_T₂_of_eq_s₂ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S = s₂ q) :
    T₁ q S = T₂ q S := by
  have hD := (dT_eq_zero_iff hq0 hq1).mpr hS
  have h1 := one_sub_sq_mul_T₁ (S := S) hq1
  have h2 := one_sub_sq_mul_T₂ (S := S) hq1
  rw [hD, Real.sqrt_zero] at h1 h2
  exact mul_left_cancel₀ (one_sub_sq_pos hq1).ne' (by rw [h1, h2]; ring)

/-! ### The number of equilibria as a function of the temptation -/

-- For `0 < q < 1/2` and `S > s₂`: three equilibria for `T < T₃` and two for `T ≥ T₃`.
theorem numEquilibria_of_s₂_lt (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : s₂ q < S) (T : ℝ) :
    numEquilibria T S q = if T < T₃ q S then 3 else 2 := by
  have hΔ := delta_pos_of_s₂_lt (T := T) hq0 hq1 hS
  have hs₁ : s₁ q < S := (s₁_lt_s₂ hq0 hq1).trans hS
  rw [numEquilibria_eq hq0]
  rcases lt_trichotomy T (T₃ q S) with hT | hT | hT
  · have hc := (cTerm_neg_iff (S := S) hq0).mpr hT
    have hx := xTerm_neg_of_le_T₃ hq0 hq1 hs₁ hT.le
    simp [hc.not_gt, hc.ne, hx, hΔ, hT]
  · have hc := (cTerm_eq_zero_iff (S := S) hq0).mpr hT
    have hx := xTerm_neg_of_le_T₃ hq0 hq1 hs₁ hT.le
    subst hT
    simp [hc, hx]
  · have hc := (cTerm_pos_iff (S := S) hq0).mpr hT
    simp [hc, hT.not_gt]

-- For `0 < q < 1/2` and `S = s₂` (where `T₁ = T₂`): three equilibria for `T < T₃` with `T ≠ T₁`,
-- two otherwise.
theorem numEquilibria_of_eq_s₂ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S = s₂ q) (T : ℝ) :
    numEquilibria T S q = if T < T₃ q S ∧ T ≠ T₁ q S then 3 else 2 := by
  have hs₁ : s₁ q < S := hS ▸ s₁_lt_s₂ hq0 hq1
  have h12 := T₁_eq_T₂_of_eq_s₂ hq0 hq1 hS
  have hΔ := delta_eq_mul (T := T) hq0 hq1 hS.le
  rw [numEquilibria_eq hq0]
  rcases lt_trichotomy T (T₃ q S) with hT | hT | hT
  · have hc := (cTerm_neg_iff (S := S) hq0).mpr hT
    have hx := xTerm_neg_of_le_T₃ hq0 hq1 hs₁ hT.le
    by_cases h1 : T = T₁ q S
    · have hd : delta T S q = 0 := by rw [hΔ, h1]; ring
      subst h1
      simp [hc.not_gt, hc.ne, hx, hd]
    · have hd : 0 < delta T S q := by
        rw [hΔ, ← h12, mul_assoc]
        exact mul_pos (one_sub_sq_pos hq1) (mul_self_pos.mpr (sub_ne_zero.mpr h1))
      simp [hc.not_gt, hc.ne, hx, hd, hT, h1]
  · have hc := (cTerm_eq_zero_iff (S := S) hq0).mpr hT
    have hx := xTerm_neg_of_le_T₃ hq0 hq1 hs₁ hT.le
    subst hT
    simp [hc, hx]
  · have hc := (cTerm_pos_iff (S := S) hq0).mpr hT
    simp [hc, hT.not_gt]

-- For `0 < q < 1/2` and `s₁ < S < s₂`: three equilibria for `T < T₁` or `T₂ < T < T₃`, one for
-- `T₁ < T < T₂`, two otherwise.
theorem numEquilibria_of_s₁_lt_of_lt_s₂ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS₁ : s₁ q < S)
    (hS₂ : S < s₂ q) (T : ℝ) :
    numEquilibria T S q =
      if T < T₁ q S ∨ (T₂ q S < T ∧ T < T₃ q S) then 3
      else if T₁ q S < T ∧ T < T₂ q S then 1 else 2 := by
  have h12 := T₁_lt_T₂ hq0 hq1 hS₂
  have h23 := T₂_lt_T₃ hq0 hq1 hS₁ hS₂.le
  have hΔ := delta_eq_mul (T := T) hq0 hq1 hS₂.le
  have hpos := one_sub_sq_pos hq1
  rw [numEquilibria_eq hq0]
  rcases lt_trichotomy T (T₃ q S) with hT | hT | hT
  · have hc := (cTerm_neg_iff (S := S) hq0).mpr hT
    have hx := xTerm_neg_of_le_T₃ hq0 hq1 hS₁ hT.le
    rcases lt_trichotomy T (T₁ q S) with h1 | h1 | h1
    · have hd : 0 < delta T S q := by
        rw [hΔ, mul_assoc]
        exact mul_pos hpos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      simp [hc.not_gt, hc.ne, hx, hd, h1]
    · have hd : delta T S q = 0 := by rw [hΔ, h1]; ring
      subst h1
      simp [hc.not_gt, hc.ne, hx, hd, h12.not_gt]
    · rcases lt_trichotomy T (T₂ q S) with h2 | h2 | h2
      · have hd : delta T S q < 0 := by
          rw [hΔ, mul_assoc]
          exact mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        simp [hc.not_gt, hc.ne, hd.not_gt, hd.ne, h1, h2, h1.not_gt, h2.not_gt]
      · have hd : delta T S q = 0 := by rw [hΔ, h2]; ring
        subst h2
        simp [hc.not_gt, hc.ne, hx, hd, h12.not_gt, h12]
      · have hd : 0 < delta T S q := by
          rw [hΔ, mul_assoc]
          exact mul_pos hpos (mul_pos (by linarith) (by linarith))
        simp [hc.not_gt, hc.ne, hx, hd, h1.not_gt, h2, hT]
  · have hc := (cTerm_eq_zero_iff (S := S) hq0).mpr hT
    have hx := xTerm_neg_of_le_T₃ hq0 hq1 hS₁ hT.le
    subst hT
    simp [hc, hx, (h12.trans h23).not_gt, h23.not_gt]
  · have hc := (cTerm_pos_iff (S := S) hq0).mpr hT
    simp [hc, hT.not_gt, (h12.trans (h23.trans hT)).not_gt, (h23.trans hT).not_gt]

-- For `0 < q < 1/2` and `S ≤ s₁`: three equilibria for `T < T₁`, two for `T = T₁` and for
-- `T > T₃`, one for `T₁ < T ≤ T₃`.
theorem numEquilibria_of_le_s₁ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hS : S ≤ s₁ q) (T : ℝ) :
    numEquilibria T S q =
      if T < T₁ q S then 3 else if T = T₁ q S ∨ T₃ q S < T then 2 else 1 := by
  have hS₂ : S < s₂ q := hS.trans_lt (s₁_lt_s₂ hq0 hq1)
  have h12 := T₁_lt_T₂ hq0 hq1 hS₂
  have h23 := T₂_le_T₃ hq0 hq1 hS₂.le
  have hΔ := delta_eq_mul (T := T) hq0 hq1 hS₂.le
  have hpos := one_sub_sq_pos hq1
  rw [numEquilibria_eq hq0]
  rcases lt_trichotomy T (T₃ q S) with hT | hT | hT
  · have hc := (cTerm_neg_iff (S := S) hq0).mpr hT
    rcases lt_trichotomy T (T₁ q S) with h1 | h1 | h1
    · have hx := xTerm_neg_of_le_T₁ hq0 hq1 h1.le
      have hd : 0 < delta T S q := by
        rw [hΔ, mul_assoc]
        exact mul_pos hpos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      simp [hc.not_gt, hc.ne, hx, hd, h1]
    · have hx := xTerm_neg_of_le_T₁ hq0 hq1 h1.le
      have hd : delta T S q = 0 := by rw [hΔ, h1]; ring
      subst h1
      simp [hc.not_gt, hc.ne, hx, hd]
    · rcases lt_or_ge T (T₂ q S) with h2 | h2
      · have hd : delta T S q < 0 := by
          rw [hΔ, mul_assoc]
          exact mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        simp [hc.not_gt, hc.ne, hd.not_gt, hd.ne, h1.not_gt, h1.ne', hT.not_gt]
      · have hx := xTerm_nonneg_of_T₂_le hq0 hq1 hS h2
        simp [hc.not_gt, hc.ne, hx.not_gt, h1.not_gt, h1.ne', hT.not_gt]
  · have hc := (cTerm_eq_zero_iff (S := S) hq0).mpr hT
    have h13 : T₁ q S < T₃ q S := h12.trans_le h23
    subst hT
    have hx := xTerm_T₃_nonneg hq0 hq1 hS
    simp [hc, hx.not_gt, h13.not_gt, h13.ne']
  · have hc := (cTerm_pos_iff (S := S) hq0).mpr hT
    have h13 : T₁ q S < T := h12.trans_le (h23.trans hT.le)
    simp [hc, h13.not_gt, hT]

end TemptationThresholds

/-! ### Measurability and the sum of the probabilities -/

theorem measurable_numEquilibria {q : ℝ} (hq : 0 < q) :
    Measurable fun p : ℝ × ℝ => numEquilibria p.1 p.2 q := by
  have h : (fun p : ℝ × ℝ => numEquilibria p.1 p.2 q) = fun p =>
      if 0 < cTerm p.1 p.2 q then 2
      else if cTerm p.1 p.2 q = 0 then (if xTerm p.1 p.2 q < 0 then 2 else 1)
      else if xTerm p.1 p.2 q < 0 ∧ 0 < delta p.1 p.2 q then 3
      else if xTerm p.1 p.2 q < 0 ∧ delta p.1 p.2 q = 0 then 2 else 1 :=
    funext fun p => numEquilibria_eq hq p.1 p.2
  have hc : Measurable fun p : ℝ × ℝ => cTerm p.1 p.2 q := by
    unfold cTerm
    fun_prop
  have hx : Measurable fun p : ℝ × ℝ => xTerm p.1 p.2 q := by
    unfold xTerm
    fun_prop
  have hd : Measurable fun p : ℝ × ℝ => delta p.1 p.2 q := by
    unfold delta xTerm cTerm
    fun_prop
  have hxs : MeasurableSet {p : ℝ × ℝ | xTerm p.1 p.2 q < 0} := measurableSet_lt hx measurable_const
  rw [h]
  refine Measurable.ite (measurableSet_lt measurable_const hc) measurable_const ?_
  refine Measurable.ite (measurableSet_eq_fun hc measurable_const)
    (Measurable.ite hxs measurable_const measurable_const) ?_
  exact Measurable.ite (hxs.inter (measurableSet_lt measurable_const hd)) measurable_const
    (Measurable.ite (hxs.inter (measurableSet_eq_fun hd measurable_const)) measurable_const
      measurable_const)

-- For a probability measure and a measurable `f` with values in `{1, 2, 3}`, the masses of
-- `{f = 1}`, `{f = 2}` and `{f = 3}` add up to one.
private theorem measureReal_eq_one_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℕ}
    (hf : Measurable f) (h : ∀ x, f x = 1 ∨ f x = 2 ∨ f x = 3) :
    μ.real {x | f x = 1} = 1 - μ.real {x | f x = 2} - μ.real {x | f x = 3} := by
  have hm : ∀ k : ℕ, MeasurableSet {x | f x = k} := fun k => hf (measurableSet_singleton k)
  have hu : {x | f x = 1} ∪ ({x | f x = 2} ∪ {x | f x = 3}) = univ := by
    ext x
    simpa using h x
  have h23 : Disjoint {x | f x = 2} {x | f x = 3} :=
    Set.disjoint_left.mpr fun x (h2 : f x = 2) (h3 : f x = 3) => by omega
  have h1 : Disjoint {x | f x = 1} ({x | f x = 2} ∪ {x | f x = 3}) :=
    Set.disjoint_left.mpr fun x (h1 : f x = 1) h' => by
      rcases h' with (h2 : f x = 2) | (h3 : f x = 3) <;> omega
  have e := measureReal_union h1 ((hm 2).union (hm 3)) (μ := μ)
  rw [measureReal_union h23 (hm 3), hu, probReal_univ] at e
  linarith

/-! ### A Gaussian temptation -/

section RandomTemptation

variable {q S σ : ℝ}

/-- **Probability of `k` replicator–mutator equilibria for a Gaussian temptation.** For reals
`T₀`, `σ`, `S`, `q` and a natural number `k`, the probability under the Gaussian law `N(T₀, σ²)`
(`gaussianReal T₀ (σ ^ 2).toNNReal`, the Dirac mass at `T₀` when `σ = 0`) of the set of
temptations `T` for which the replicator–mutator social dilemma with sucker's payoff `S` and
mutation probability `q` has exactly `k` equilibria (`numEquilibria T S q = k`).

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 3 (`T ~ N(T₀, σ²)` with `S` fixed). -/
noncomputable def probRandomTemptation (T₀ σ S q : ℝ) (k : ℕ) : ℝ :=
  (gaussianReal T₀ (σ ^ 2).toNNReal).real {T | numEquilibria T S q = k}

private theorem var_ne_zero (hσ : 0 < σ) : (σ ^ 2).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (pow_pos hσ 2)).ne'

private theorem sqrt_two_var (hσ : 0 < σ) : √(2 * ((σ ^ 2).toNNReal : ℝ)) = σ * √2 := by
  rw [Real.coe_toNNReal _ (sq_nonneg σ), show 2 * σ ^ 2 = (σ * √2) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring]
  exact Real.sqrt_sq (by positivity)

private theorem gaussian_Ioi (hσ : 0 < σ) (μ a : ℝ) :
    (gaussianReal μ (σ ^ 2).toNNReal).real (Ioi a) =
      1 / 2 - 1 / 2 * erf ((a - μ) / (σ * √2)) := by
  rw [gaussianReal_real_Ioi_eq_erf μ a (var_ne_zero hσ), sqrt_two_var hσ]
  ring

private theorem gaussian_Iio (hσ : 0 < σ) (μ a : ℝ) :
    (gaussianReal μ (σ ^ 2).toNNReal).real (Iio a) =
      1 / 2 * (1 + erf ((a - μ) / (σ * √2))) := by
  rw [gaussianReal_real_Iio_eq_erf μ a (var_ne_zero hσ), sqrt_two_var hσ]
  ring

private theorem gaussian_Ioo (hσ : 0 < σ) (μ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal μ (σ ^ 2).toNNReal).real (Ioo a b) =
      1 / 2 * (erf ((b - μ) / (σ * √2)) - erf ((a - μ) / (σ * √2))) := by
  rw [gaussianReal_real_Ioo_eq_erf μ (var_ne_zero hσ) hab, sqrt_two_var hσ]
  ring

private theorem gaussian_Iio_union_Ioo (hσ : 0 < σ) (μ : ℝ) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    (gaussianReal μ (σ ^ 2).toNNReal).real (Iio a ∪ Ioo b c) =
      1 / 2 * (1 + erf ((a - μ) / (σ * √2)) + erf ((c - μ) / (σ * √2)) -
        erf ((b - μ) / (σ * √2))) := by
  have hd : Disjoint (Iio a) (Ioo b c) :=
    Set.disjoint_left.mpr fun x (hx : x < a) hx' => by linarith [hx'.1]
  rw [measureReal_union hd measurableSet_Ioo, gaussian_Iio hσ, gaussian_Ioo hσ μ hbc]
  ring

private theorem gaussian_congr (hσ : 0 < σ) (μ : ℝ) {s t : Set ℝ} (F : Finset ℝ)
    (h : ∀ x ∉ F, x ∈ s ↔ x ∈ t) :
    (gaussianReal μ (σ ^ 2).toNNReal).real s = (gaussianReal μ (σ ^ 2).toNNReal).real t :=
  gaussianReal_real_congr_of_countable μ (var_ne_zero hσ) F.countable_toSet
    fun x hx => h x (by simpa using hx)

private theorem delta_ne_zero_of_ne (hq0 : 0 < q) (hq1 : q < 1 / 2) {T : ℝ} (h1 : T ≠ T₁ q S)
    (h2 : T ≠ T₂ q S) : delta T S q ≠ 0 := by
  rcases le_or_gt S (s₂ q) with hS | hS
  · rw [delta_eq_mul hq0 hq1 hS]
    exact mul_ne_zero (mul_ne_zero (one_sub_sq_pos hq1).ne' (sub_ne_zero.mpr h1))
      (sub_ne_zero.mpr h2)
  · exact (delta_pos_of_s₂_lt hq0 hq1 hS).ne'

-- For `0 < q < 1/2`, away from `T₁`, `T₂` and `T₃`, there are two equilibria exactly when
-- `T > T₃`.
private theorem numEquilibria_eq_two_iff (hq0 : 0 < q) (hq1 : q < 1 / 2) {T : ℝ}
    (h1 : T ≠ T₁ q S) (h2 : T ≠ T₂ q S) (h3 : T ≠ T₃ q S) :
    numEquilibria T S q = 2 ↔ T₃ q S < T := by
  have hd := delta_ne_zero_of_ne hq0 hq1 h1 h2
  have hc : cTerm T S q ≠ 0 := fun h => h3 ((cTerm_eq_zero_iff hq0).mp h)
  rw [numEquilibria_eq hq0, ← cTerm_pos_iff hq0]
  split_ifs <;> simp_all

theorem probRandomTemptation_two (hq0 : 0 < q) (hq1 : q < 1 / 2) (hσ : 0 < σ) (T₀ : ℝ) :
    probRandomTemptation T₀ σ S q 2 = 1 / 2 - 1 / 2 * erf ((T₃ q S - T₀) / (σ * √2)) := by
  rw [probRandomTemptation, ← gaussian_Ioi hσ]
  refine gaussian_congr hσ T₀ {T₁ q S, T₂ q S, T₃ q S} fun T hT => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hT
  exact numEquilibria_eq_two_iff hq0 hq1 hT.1 hT.2.1 hT.2.2

theorem probRandomTemptation_three_of_s₂_le (hq0 : 0 < q) (hq1 : q < 1 / 2) (hσ : 0 < σ)
    (T₀ : ℝ) (hS : s₂ q ≤ S) :
    probRandomTemptation T₀ σ S q 3 = 1 / 2 * (1 + erf ((T₃ q S - T₀) / (σ * √2))) := by
  rw [probRandomTemptation, ← gaussian_Iio hσ]
  refine gaussian_congr hσ T₀ {T₁ q S} fun T hT => ?_
  simp only [Finset.mem_singleton] at hT
  simp only [mem_ofPred_eq, mem_Iio]
  rcases hS.lt_or_eq with hS | hS
  · rw [numEquilibria_of_s₂_lt hq0 hq1 hS]
    split_ifs <;> simp_all
  · rw [numEquilibria_of_eq_s₂ hq0 hq1 hS.symm]
    split_ifs <;> simp_all

theorem probRandomTemptation_three_of_s₁_lt_of_lt_s₂ (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hσ : 0 < σ) (T₀ : ℝ) (hS₁ : s₁ q < S) (hS₂ : S < s₂ q) :
    probRandomTemptation T₀ σ S q 3 = 1 / 2 * (1 + erf ((T₁ q S - T₀) / (σ * √2)) +
      erf ((T₃ q S - T₀) / (σ * √2)) - erf ((T₂ q S - T₀) / (σ * √2))) := by
  rw [probRandomTemptation, ← gaussian_Iio_union_Ioo hσ T₀ (T₁_lt_T₂ hq0 hq1 hS₂).le
    (T₂_lt_T₃ hq0 hq1 hS₁ hS₂.le).le]
  congr 1
  ext T
  simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioo]
  rw [numEquilibria_of_s₁_lt_of_lt_s₂ hq0 hq1 hS₁ hS₂]
  split_ifs <;> simp_all

theorem probRandomTemptation_three_of_le_s₁ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hσ : 0 < σ)
    (T₀ : ℝ) (hS : S ≤ s₁ q) :
    probRandomTemptation T₀ σ S q 3 = 1 / 2 * (1 + erf ((T₁ q S - T₀) / (σ * √2))) := by
  rw [probRandomTemptation, ← gaussian_Iio hσ]
  congr 1
  ext T
  simp only [mem_ofPred_eq, mem_Iio]
  rw [numEquilibria_of_le_s₁ hq0 hq1 hS]
  split_ifs <;> simp_all

theorem probRandomTemptation_one (hq0 : 0 < q) (T₀ σ : ℝ) :
    probRandomTemptation T₀ σ S q 1 =
      1 - probRandomTemptation T₀ σ S q 2 - probRandomTemptation T₀ σ S q 3 := by
  have hf : Measurable fun T => numEquilibria T S q := by
    have h := (measurable_numEquilibria hq0).comp (measurable_id.prodMk (measurable_const (a := S)))
    simp only [Function.comp_def, id_eq] at h
    exact h
  exact measureReal_eq_one_sub (gaussianReal T₀ (σ ^ 2).toNNReal)
    (f := fun T => numEquilibria T S q) hf fun T => numEquilibria_mem hq0 T S

-- For `0 < q₁ < q₂`, `T₃ q₁ S < T₃ q₂ S` when `S > 0` and `T₃ q₂ S < T₃ q₁ S` when `S < 0`.
private theorem T₃_lt_T₃ {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hlt : q₁ < q₂) :
    (0 < S → T₃ q₁ S < T₃ q₂ S) ∧ (S < 0 → T₃ q₂ S < T₃ q₁ S) := by
  rw [T₃, T₃, div_lt_div_iff₀ hq₁ hq₂, div_lt_div_iff₀ hq₂ hq₁]
  constructor <;> intro hS <;> nlinarith [mul_lt_mul_of_pos_left hlt hq₁]

theorem strictAntiOn_probRandomTemptation_two (hσ : 0 < σ) (T₀ : ℝ) (hS : 0 < S) :
    StrictAntiOn (fun q => probRandomTemptation T₀ σ S q 2) (Ioo 0 (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  simp only [probRandomTemptation_two hq₁.1 hq₁.2 hσ, probRandomTemptation_two hq₂.1 hq₂.2 hσ]
  have hT := (T₃_lt_T₃ hq₁.1 hq₂.1 hlt).1 hS
  have := strictMono_erf (div_lt_div_of_pos_right (sub_lt_sub_right hT T₀)
    (by positivity : (0 : ℝ) < σ * √2))
  linarith

theorem strictMonoOn_probRandomTemptation_two (hσ : 0 < σ) (T₀ : ℝ) (hS : S < 0) :
    StrictMonoOn (fun q => probRandomTemptation T₀ σ S q 2) (Ioo 0 (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  simp only [probRandomTemptation_two hq₁.1 hq₁.2 hσ, probRandomTemptation_two hq₂.1 hq₂.2 hσ]
  have hT := (T₃_lt_T₃ hq₁.1 hq₂.1 hlt).2 hS
  have := strictMono_erf (div_lt_div_of_pos_right (sub_lt_sub_right hT T₀)
    (by positivity : (0 : ℝ) < σ * √2))
  linarith

private theorem eventually_probRandomTemptation_two (hσ : 0 < σ) (T₀ : ℝ) :
    (fun q => 1 / 2 - 1 / 2 * erf ((T₃ q S - T₀) / (σ * √2))) =ᶠ[𝓝[>] 0]
      fun q => probRandomTemptation T₀ σ S q 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  rw [probRandomTemptation_two hq.1 hq.2 hσ]

private theorem T₃_eventuallyEq :
    (fun q => T₃ q S) =ᶠ[𝓝[>] 0] fun q => S + -S * q⁻¹ := by
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  rw [T₃]
  field_simp
  ring

theorem tendsto_probRandomTemptation_two_of_pos (hσ : 0 < σ) (T₀ : ℝ) (hS : 0 < S) :
    Tendsto (fun q => probRandomTemptation T₀ σ S q 2) (𝓝[>] 0) (𝓝 1) := by
  refine Tendsto.congr' (eventually_probRandomTemptation_two hσ T₀) ?_
  have h1 : Tendsto (fun q => T₃ q S) (𝓝[>] 0) atBot := by
    refine Tendsto.congr' T₃_eventuallyEq.symm ?_
    have : Tendsto (fun q : ℝ => S * q⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop hS
    refine tendsto_atBot_add_const_left _ S ?_
    simpa [neg_mul] using this
  have h2 : Tendsto (fun q => (T₃ q S - T₀) / (σ * √2)) (𝓝[>] 0) atBot :=
    (tendsto_atBot_add_const_right _ (-T₀) h1).atBot_div_const (by positivity)
  have h3 := ((tendsto_erf_atBot.comp h2).const_mul (1 / 2)).const_sub (1 / 2)
  rw [show (1 / 2 : ℝ) - 1 / 2 * -1 = 1 by norm_num] at h3
  exact h3

theorem tendsto_probRandomTemptation_two_of_neg (hσ : 0 < σ) (T₀ : ℝ) (hS : S < 0) :
    Tendsto (fun q => probRandomTemptation T₀ σ S q 2) (𝓝[>] 0) (𝓝 0) := by
  refine Tendsto.congr' (eventually_probRandomTemptation_two hσ T₀) ?_
  have h1 : Tendsto (fun q => T₃ q S) (𝓝[>] 0) atTop := by
    refine Tendsto.congr' T₃_eventuallyEq.symm ?_
    exact tendsto_atTop_add_const_left _ S
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by linarith))
  have h2 : Tendsto (fun q => (T₃ q S - T₀) / (σ * √2)) (𝓝[>] 0) atTop :=
    (tendsto_atTop_add_const_right _ (-T₀) h1).atTop_div_const (by positivity)
  have h3 := ((tendsto_erf_atTop.comp h2).const_mul (1 / 2)).const_sub (1 / 2)
  rw [show (1 / 2 : ℝ) - 1 / 2 * 1 = 0 by norm_num] at h3
  exact h3

end RandomTemptation

/-! ### Thresholds of the sucker's payoff -/

-- `S₁ = ((q - 1) (T₀ + 1) - 2 √(T₀ - 2 q T₀)) / q`.
noncomputable def S₁ (q T₀ : ℝ) : ℝ := ((q - 1) * (T₀ + 1) - 2 * √(T₀ - 2 * q * T₀)) / q

-- `S₂ = ((q - 1) (T₀ + 1) + 2 √(T₀ - 2 q T₀)) / q`.
noncomputable def S₂ (q T₀ : ℝ) : ℝ := ((q - 1) * (T₀ + 1) + 2 * √(T₀ - 2 * q * T₀)) / q

-- `S₃ = -q T₀ / (1 - q)`; for `q ≠ 1`, the sucker's payoff at which `c = S + q (T₀ - S)`
-- vanishes.
noncomputable def S₃ (q T₀ : ℝ) : ℝ := -q * T₀ / (1 - q)

section SuckerThresholds

variable {q T₀ S : ℝ}

private theorem q_mul_S₁ (hq : 0 < q) :
    q * S₁ q T₀ + (1 - q) * (T₀ + 1) = -2 * √(T₀ - 2 * q * T₀) := by
  rw [S₁]
  field_simp
  ring

private theorem q_mul_S₂ (hq : 0 < q) :
    q * S₂ q T₀ + (1 - q) * (T₀ + 1) = 2 * √(T₀ - 2 * q * T₀) := by
  rw [S₂]
  field_simp
  ring

private theorem one_sub_mul_S₃ (hq : q < 1) : (1 - q) * S₃ q T₀ = -q * T₀ := by
  have : 1 - q ≠ 0 := (by linarith : (0 : ℝ) < 1 - q).ne'
  rw [S₃]
  field_simp

private theorem cTerm_eq_S (hq : q < 1) : cTerm T₀ S q = (1 - q) * (S - S₃ q T₀) := by
  have h := one_sub_mul_S₃ (T₀ := T₀) hq
  rw [cTerm]
  linear_combination h

private theorem xTerm_eq_S :
    xTerm T₀ S q = q * S + (1 - q) * (T₀ + 1) - 2 * (1 - q) := by
  rw [xTerm]
  ring

private theorem delta_eq_S :
    delta T₀ S q = (q * S + (1 - q) * (T₀ + 1)) ^ 2 - 4 * (T₀ - 2 * q * T₀) := by
  rw [delta, xTerm, cTerm]
  ring

private theorem delta_eq_mul_S (hq0 : 0 < q) (hq1 : q < 1 / 2) (hT : 0 ≤ T₀) :
    delta T₀ S q = q ^ 2 * (S - S₁ q T₀) * (S - S₂ q T₀) := by
  have hρ := Real.sq_sqrt (by nlinarith : 0 ≤ T₀ - 2 * q * T₀)
  have h1 := q_mul_S₁ (T₀ := T₀) hq0
  have h2 := q_mul_S₂ (T₀ := T₀) hq0
  have e1 : q * (S - S₁ q T₀) = q * S + (1 - q) * (T₀ + 1) + 2 * √(T₀ - 2 * q * T₀) := by
    linear_combination -h1
  have e2 : q * (S - S₂ q T₀) = q * S + (1 - q) * (T₀ + 1) - 2 * √(T₀ - 2 * q * T₀) := by
    linear_combination -h2
  calc delta T₀ S q = (q * S + (1 - q) * (T₀ + 1)) ^ 2 - 4 * (T₀ - 2 * q * T₀) := delta_eq_S
    _ = (q * S + (1 - q) * (T₀ + 1) + 2 * √(T₀ - 2 * q * T₀)) *
        (q * S + (1 - q) * (T₀ + 1) - 2 * √(T₀ - 2 * q * T₀)) := by linear_combination 4 * hρ
    _ = (q * (S - S₁ q T₀)) * (q * (S - S₂ q T₀)) := by rw [e1, e2]
    _ = q ^ 2 * (S - S₁ q T₀) * (S - S₂ q T₀) := by ring

private theorem delta_pos_S (hq1 : q < 1 / 2) (hT : T₀ < 0) : 0 < delta T₀ S q := by
  rw [delta_eq_S]
  nlinarith [sq_nonneg (q * S + (1 - q) * (T₀ + 1))]

private theorem S₁_le_S₂ (hq : 0 < q) : S₁ q T₀ ≤ S₂ q T₀ := by
  have h1 := q_mul_S₁ (T₀ := T₀) hq
  have h2 := q_mul_S₂ (T₀ := T₀) hq
  have hr := Real.sqrt_nonneg (T₀ - 2 * q * T₀)
  nlinarith

-- For `q < 1`, `w₃ = q S₃ + (1 - q) (T₀ + 1)` satisfies `(1 - q) w₃ = (1 - 2 q) T₀ + (1 - q)²`.
private theorem w₃_eq (hq : q < 1) :
    (1 - q) * (q * S₃ q T₀ + (1 - q) * (T₀ + 1)) = (1 - 2 * q) * T₀ + (1 - q) ^ 2 := by
  have h := one_sub_mul_S₃ (T₀ := T₀) hq
  linear_combination q * h

private theorem S₂_le_S₃ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hT : 0 ≤ T₀) :
    S₂ q T₀ ≤ S₃ q T₀ := by
  have hw := w₃_eq (T₀ := T₀) (by linarith : q < 1)
  have hρ := Real.sq_sqrt (by nlinarith : 0 ≤ T₀ - 2 * q * T₀)
  have hr := Real.sqrt_nonneg (T₀ - 2 * q * T₀)
  have h2 := q_mul_S₂ (T₀ := T₀) hq0
  have h1q : 0 < 1 - q := by linarith
  have hw0 : 0 < q * S₃ q T₀ + (1 - q) * (T₀ + 1) := by
    have : 0 < (1 - q) * (q * S₃ q T₀ + (1 - q) * (T₀ + 1)) := by rw [hw]; nlinarith
    exact pos_of_mul_pos_right this h1q.le
  have hsq : (2 * √(T₀ - 2 * q * T₀)) ^ 2 ≤ (q * S₃ q T₀ + (1 - q) * (T₀ + 1)) ^ 2 := by
    nlinarith [sq_nonneg (q * S₃ q T₀ + (1 - q) * (T₀ + 1) - 2 * (1 - q))]
  have hle := (sq_le_sq₀ (by positivity) hw0.le).mp hsq
  nlinarith

private theorem cTerm_neg_iff_S (hq : q < 1) : cTerm T₀ S q < 0 ↔ S < S₃ q T₀ := by
  have h1q : 0 < 1 - q := by linarith
  rw [cTerm_eq_S hq]
  constructor
  · intro h
    by_contra h'
    nlinarith
  · intro h
    exact mul_neg_of_pos_of_neg h1q (sub_neg.mpr h)

private theorem cTerm_pos_iff_S (hq : q < 1) : 0 < cTerm T₀ S q ↔ S₃ q T₀ < S := by
  rw [cTerm_eq_S hq, mul_pos_iff_of_pos_left (by linarith), sub_pos]

private theorem cTerm_eq_zero_iff_S (hq : q < 1) : cTerm T₀ S q = 0 ↔ S = S₃ q T₀ := by
  rw [cTerm_eq_S hq, mul_eq_zero, or_iff_right (by linarith), sub_eq_zero]

theorem numEquilibria_eq_three_iff {q : ℝ} (hq : 0 < q) (T S : ℝ) :
    numEquilibria T S q = 3 ↔ cTerm T S q < 0 ∧ xTerm T S q < 0 ∧ 0 < delta T S q := by
  rw [numEquilibria_eq hq]
  rcases lt_trichotomy (cTerm T S q) 0 with hc | hc | hc
  · rw [ite_eq_right hc.not_gt, ite_eq_right hc.ne]
    by_cases h4 : xTerm T S q < 0 ∧ 0 < delta T S q
    · rw [ite_eq_left h4]
      exact ⟨fun _ => ⟨hc, h4⟩, fun _ => rfl⟩
    · rw [ite_eq_right h4]
      refine ⟨fun h => ?_, fun h => absurd h.2 h4⟩
      split_ifs at h <;> omega
  · have hc' : ¬ 0 < cTerm T S q := by rw [hc]; exact lt_irrefl 0
    rw [ite_eq_right hc', ite_eq_left hc]
    refine ⟨fun h => ?_, fun h => absurd h.1 (by rw [hc]; exact lt_irrefl 0)⟩
    split_ifs at h <;> omega
  · rw [ite_eq_left hc]
    exact ⟨fun h => absurd h (by norm_num), fun h => absurd h.1 hc.not_gt⟩

-- For `0 < q < 1/2` and `T₀ ≥ (1 - q)² / (1 - 2 q)`: three equilibria exactly when `S < S₁`.
theorem numEquilibria_eq_three_iff_of_le_T₀ (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : (1 - q) ^ 2 / (1 - 2 * q) ≤ T₀) (S : ℝ) :
    numEquilibria T₀ S q = 3 ↔ S < S₁ q T₀ := by
  have h1q : 0 < 1 - q := by linarith
  have h12q : 0 < 1 - 2 * q := by linarith
  have hT0 : 0 ≤ T₀ := le_trans (by positivity) hT
  have hw := w₃_eq (T₀ := T₀) (by linarith : q < 1)
  have hT' : (1 - q) ^ 2 ≤ (1 - 2 * q) * T₀ := by rwa [div_le_iff₀ h12q, mul_comm] at hT
  have hρ2 := Real.sq_sqrt (by nlinarith : 0 ≤ T₀ - 2 * q * T₀)
  have hρ : 1 - q ≤ √(T₀ - 2 * q * T₀) := by
    rw [Real.le_sqrt h1q.le (by nlinarith)]
    nlinarith
  have h1 := q_mul_S₁ (T₀ := T₀) hq0
  have h2 := q_mul_S₂ (T₀ := T₀) hq0
  have h12 := S₁_le_S₂ (T₀ := T₀) hq0
  have h23 := S₂_le_S₃ hq0 hq1 hT0
  rw [numEquilibria_eq_three_iff hq0, cTerm_neg_iff_S (by linarith), xTerm_eq_S,
    delta_eq_mul_S hq0 hq1 hT0]
  constructor
  · rintro ⟨_, hx, hd⟩
    refine lt_of_not_ge fun hS => ?_
    have hS2 : S₂ q T₀ < S := by
      refine lt_of_not_ge fun h' => ?_
      have : q ^ 2 * (S - S₁ q T₀) * (S - S₂ q T₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    nlinarith [mul_lt_mul_of_pos_left hS2 hq0]
  · intro hS
    refine ⟨hS.trans_le (h12.trans h23), ?_, ?_⟩
    · nlinarith [mul_lt_mul_of_pos_left hS hq0, Real.sqrt_nonneg (T₀ - 2 * q * T₀)]
    · rw [mul_assoc]
      exact mul_pos (pow_pos hq0 2)
        (mul_pos_of_neg_of_neg (sub_neg.mpr hS) (sub_neg.mpr (hS.trans_le h12)))

-- For `0 < q < 1/2` and `0 ≤ T₀ ≤ (1 - q)² / (1 - 2 q)`: three equilibria exactly when `S < S₁`
-- or `S₂ < S < S₃`.
theorem numEquilibria_eq_three_iff_of_T₀_le (hq0 : 0 < q) (hq1 : q < 1 / 2) (hT0 : 0 ≤ T₀)
    (hT : T₀ ≤ (1 - q) ^ 2 / (1 - 2 * q)) (S : ℝ) :
    numEquilibria T₀ S q = 3 ↔ S < S₁ q T₀ ∨ (S₂ q T₀ < S ∧ S < S₃ q T₀) := by
  have h12q : 0 < 1 - 2 * q := by linarith
  have hw := w₃_eq (T₀ := T₀) (by linarith : q < 1)
  have hT' : (1 - 2 * q) * T₀ ≤ (1 - q) ^ 2 := by rwa [le_div_iff₀ h12q, mul_comm] at hT
  have hw3 : q * S₃ q T₀ + (1 - q) * (T₀ + 1) ≤ 2 * (1 - q) := by nlinarith
  have h12 := S₁_le_S₂ (T₀ := T₀) hq0
  have h23 := S₂_le_S₃ hq0 hq1 hT0
  rw [numEquilibria_eq_three_iff hq0, cTerm_neg_iff_S (by linarith), xTerm_eq_S,
    delta_eq_mul_S hq0 hq1 hT0]
  constructor
  · rintro ⟨hc, _, hd⟩
    rcases lt_or_ge S (S₁ q T₀) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨lt_of_not_ge fun h' => ?_, hc⟩
      have : q ^ 2 * (S - S₁ q T₀) * (S - S₂ q T₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
  · rintro (hS | ⟨hS2, hS3⟩)
    · have hS3 : S < S₃ q T₀ := hS.trans_le (h12.trans h23)
      refine ⟨hS3, ?_, ?_⟩
      · nlinarith [mul_lt_mul_of_pos_left hS3 hq0]
      · rw [mul_assoc]
        exact mul_pos (pow_pos hq0 2)
          (mul_pos_of_neg_of_neg (sub_neg.mpr hS) (sub_neg.mpr (hS.trans_le h12)))
    · refine ⟨hS3, ?_, ?_⟩
      · nlinarith [mul_lt_mul_of_pos_left hS3 hq0]
      · rw [mul_assoc]
        exact mul_pos (pow_pos hq0 2)
          (mul_pos (sub_pos.mpr (h12.trans_lt hS2)) (sub_pos.mpr hS2))

-- For `0 < q < 1/2`, away from `S₁`, `S₂` and `S₃`, there are two equilibria exactly when
-- `S > S₃`.
private theorem numEquilibria_eq_two_iff_S (hq0 : 0 < q) (hq1 : q < 1 / 2) {S : ℝ}
    (h1 : S ≠ S₁ q T₀) (h2 : S ≠ S₂ q T₀) (h3 : S ≠ S₃ q T₀) :
    numEquilibria T₀ S q = 2 ↔ S₃ q T₀ < S := by
  have hd : delta T₀ S q ≠ 0 := by
    rcases le_or_gt 0 T₀ with hT | hT
    · rw [delta_eq_mul_S hq0 hq1 hT]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq0.ne') (sub_ne_zero.mpr h1))
        (sub_ne_zero.mpr h2)
    · exact (delta_pos_S hq1 hT).ne'
  have hc : cTerm T₀ S q ≠ 0 := fun h => h3 ((cTerm_eq_zero_iff_S (by linarith)).mp h)
  rw [numEquilibria_eq hq0, ← cTerm_pos_iff_S (by linarith)]
  split_ifs <;> simp_all

end SuckerThresholds

/-! ### A Gaussian sucker's payoff -/

section RandomSucker

variable {q T₀ σ : ℝ}

/-- **Probability of `k` replicator–mutator equilibria for a Gaussian sucker's payoff.** For
reals `T₀`, `S₀`, `σ`, `q` and a natural number `k`, the probability under the Gaussian law
`N(S₀, σ²)` (`gaussianReal S₀ (σ ^ 2).toNNReal`, the Dirac mass at `S₀` when `σ = 0`) of the set
of sucker's payoffs `S` for which the replicator–mutator social dilemma with temptation `T₀` and
mutation probability `q` has exactly `k` equilibria (`numEquilibria T₀ S q = k`).

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 4 (`S ~ N(S₀, η²)` with `T = T₀` fixed). -/
noncomputable def probRandomSucker (T₀ S₀ σ q : ℝ) (k : ℕ) : ℝ :=
  (gaussianReal S₀ (σ ^ 2).toNNReal).real {S | numEquilibria T₀ S q = k}

theorem probRandomSucker_two (hq0 : 0 < q) (hq1 : q < 1 / 2) (hσ : 0 < σ) (S₀ : ℝ) :
    probRandomSucker T₀ S₀ σ q 2 = 1 / 2 - 1 / 2 * erf ((S₃ q T₀ - S₀) / (σ * √2)) := by
  rw [probRandomSucker, ← gaussian_Ioi hσ]
  refine gaussian_congr hσ S₀ {S₁ q T₀, S₂ q T₀, S₃ q T₀} fun S hS => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
  exact numEquilibria_eq_two_iff_S hq0 hq1 hS.1 hS.2.1 hS.2.2

theorem probRandomSucker_three_of_le_T₀ (hq0 : 0 < q) (hq1 : q < 1 / 2) (hσ : 0 < σ)
    (S₀ : ℝ) (hT : (1 - q) ^ 2 / (1 - 2 * q) ≤ T₀) :
    probRandomSucker T₀ S₀ σ q 3 = 1 / 2 * (1 + erf ((S₁ q T₀ - S₀) / (σ * √2))) := by
  rw [probRandomSucker, ← gaussian_Iio hσ]
  congr 1
  ext S
  exact numEquilibria_eq_three_iff_of_le_T₀ hq0 hq1 hT S

theorem probRandomSucker_three_of_T₀_le (hq0 : 0 < q) (hq1 : q < 1 / 2) (hσ : 0 < σ)
    (S₀ : ℝ) (hT0 : 0 ≤ T₀) (hT : T₀ ≤ (1 - q) ^ 2 / (1 - 2 * q)) :
    probRandomSucker T₀ S₀ σ q 3 = 1 / 2 * (1 + erf ((S₁ q T₀ - S₀) / (σ * √2)) +
      erf ((S₃ q T₀ - S₀) / (σ * √2)) - erf ((S₂ q T₀ - S₀) / (σ * √2))) := by
  rw [probRandomSucker, ← gaussian_Iio_union_Ioo hσ S₀ (S₁_le_S₂ hq0) (S₂_le_S₃ hq0 hq1 hT0)]
  congr 1
  ext S
  exact numEquilibria_eq_three_iff_of_T₀_le hq0 hq1 hT0 hT S

theorem probRandomSucker_one (hq0 : 0 < q) (S₀ σ : ℝ) :
    probRandomSucker T₀ S₀ σ q 1 =
      1 - probRandomSucker T₀ S₀ σ q 2 - probRandomSucker T₀ S₀ σ q 3 := by
  have hf : Measurable fun S => numEquilibria T₀ S q := by
    have h := (measurable_numEquilibria hq0).comp
      ((measurable_const (a := T₀)).prodMk measurable_id)
    simp only [Function.comp_def, id_eq] at h
    exact h
  exact measureReal_eq_one_sub (gaussianReal S₀ (σ ^ 2).toNNReal)
    (f := fun S => numEquilibria T₀ S q) hf fun S => numEquilibria_mem hq0 T₀ S

-- For `q₁ < q₂ < 1`, `S₃ q₂ T₀ ≤ S₃ q₁ T₀` when `T₀ ≥ 0`, strictly when `T₀ > 0`.
private theorem S₃_le_S₃ {q₁ q₂ : ℝ} (hq₂ : q₂ < 1) (hlt : q₁ < q₂) :
    (0 ≤ T₀ → S₃ q₂ T₀ ≤ S₃ q₁ T₀) ∧ (0 < T₀ → S₃ q₂ T₀ < S₃ q₁ T₀) := by
  have h1 : 0 < 1 - q₁ := by linarith
  have h2 : 0 < 1 - q₂ := by linarith
  rw [S₃, S₃, div_le_div_iff₀ h2 h1, div_lt_div_iff₀ h2 h1]
  constructor
  · intro hT
    nlinarith [mul_le_mul_of_nonneg_left hlt.le hT]
  · intro hT
    nlinarith [mul_lt_mul_of_pos_left hlt hT]

theorem monotoneOn_probRandomSucker_two (hσ : 0 < σ) (S₀ : ℝ) (hT : 0 ≤ T₀) :
    MonotoneOn (fun q => probRandomSucker T₀ S₀ σ q 2) (Ioo 0 (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hle
  simp only [probRandomSucker_two hq₁.1 hq₁.2 hσ, probRandomSucker_two hq₂.1 hq₂.2 hσ]
  rcases hle.lt_or_eq with hlt | rfl
  · have hS := (S₃_le_S₃ (T₀ := T₀) (by linarith [hq₂.2]) hlt).1 hT
    have := strictMono_erf.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hS S₀)
      (by positivity : (0 : ℝ) ≤ σ * √2))
    linarith
  · exact le_rfl

theorem strictMonoOn_probRandomSucker_two (hσ : 0 < σ) (S₀ : ℝ) (hT : 0 < T₀) :
    StrictMonoOn (fun q => probRandomSucker T₀ S₀ σ q 2) (Ioo 0 (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  simp only [probRandomSucker_two hq₁.1 hq₁.2 hσ, probRandomSucker_two hq₂.1 hq₂.2 hσ]
  have hS := (S₃_le_S₃ (T₀ := T₀) (by linarith [hq₂.2]) hlt).2 hT
  have := strictMono_erf (div_lt_div_of_pos_right (sub_lt_sub_right hS S₀)
    (by positivity : (0 : ℝ) < σ * √2))
  linarith

end RandomSucker

/-! ### The four social dilemmas -/

theorem SocialDilemma.Ordering.nonneg {g : SocialDilemma} {T S : ℝ} (h : g.Ordering T S) :
    0 ≤ T := by
  cases g <;> simp only [SocialDilemma.Ordering] at h <;> linarith [h.1]

theorem SocialDilemma.Ordering.pos_of_snowDrift_or_harmony {g : SocialDilemma} {T S : ℝ}
    (hg : g = .snowDrift ∨ g = .harmony) (h : g.Ordering T S) : 0 < S := by
  rcases hg with rfl | rfl <;> exact h.2.2.1

theorem SocialDilemma.Ordering.neg_of_prisonersDilemma_or_stagHunt {g : SocialDilemma} {T S : ℝ}
    (hg : g = .prisonersDilemma ∨ g = .stagHunt) (h : g.Ordering T S) : S < 0 := by
  rcases hg with rfl | rfl <;> exact h.2.2.2

section RandomTemptation

variable {q S σ : ℝ}

-- For `0 < q < 1/2`, `σ > 0` and `S > 0`: `p₃ = 1 - p₂`, `p₁ = 0` and
-- `p₂ > 1/2 - 1/2 erf (-(S + T₀) / (σ √2))`.
theorem probRandomTemptation_of_pos (hq0 : 0 < q) (hq1 : q < 1 / 2) (hσ : 0 < σ) (T₀ : ℝ)
    (hS : 0 < S) :
    probRandomTemptation T₀ σ S q 3 = 1 - probRandomTemptation T₀ σ S q 2 ∧
      probRandomTemptation T₀ σ S q 1 = 0 ∧
      1 / 2 - 1 / 2 * erf (-(S + T₀) / (σ * √2)) < probRandomTemptation T₀ σ S q 2 := by
  have hs₂ : s₂ q ≤ S := (div_neg_of_pos_of_neg hq0 (by linarith)).le.trans hS.le
  have h3 := probRandomTemptation_three_of_s₂_le hq0 hq1 hσ T₀ hs₂
  have h2 := probRandomTemptation_two (S := S) hq0 hq1 hσ T₀
  have h1 := probRandomTemptation_one (S := S) hq0 T₀ σ
  refine ⟨by rw [h3, h2]; ring, by rw [h1, h3, h2]; ring, ?_⟩
  have hT : T₃ q S < -S := by
    rw [T₃, div_lt_iff₀ hq0]
    nlinarith
  have := strictMono_erf (div_lt_div_of_pos_right (sub_lt_sub_right hT T₀)
    (by positivity : (0 : ℝ) < σ * √2))
  rw [h2, show -(S + T₀) = -S - T₀ by ring]
  linarith

private theorem half_lt_one_half_sub (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    1 / 2 < 1 / 2 - 1 / 2 * erf (-y / (σ * √2)) := by
  have : 0 < erf (y / (σ * √2)) := erf_pos_of_pos (by positivity)
  rw [neg_div, erf_neg]
  linarith

end RandomTemptation

/-! ### The statement -/

/-- **Replicator–mutator social dilemmas: equilibrium counts under Gaussian payoffs.** For the
replicator–mutator social dilemma with temptation `T`, sucker's payoff `S` and mutation
probability `q` (`equilibria`, `numEquilibria`, `SocialDilemma.Ordering`):

1. For all real `T`, `S`, `q`, the equilibria are the roots in `[0, 1]` of
   `(T + S - 1) x³ + (1 - T - 2S + q (S - 1 - T)) x² + (S + q (T - S)) x`; `x = 0` is one, and
   the others are the roots in `[0, 1]` of
   `h x = (T + S - 1) x² + (1 - T - 2S + q (S - 1 - T)) x + S + q (T - S)`.

Let `σ > 0` and `0 < q < 1/2`, and write `s₁ = -q (1 - q) / (1 - 2q)`, `s₂ = q / (q - 1)`,
`T₃ = (q - 1) S / q` and
`T_{1,2} = (-((1 - q) q S + q² + 2q - 1) ∓ 2 √(2q³ - q² - (2q³ - 3q² + q) S)) / (1 - q)²`. For a
Gaussian temptation `T ~ N(T₀, σ²)` and a fixed `S`, let `p_k` be the probability of exactly `k`
equilibria (`probRandomTemptation T₀ σ S q k`), and write `e(y) = erf ((y - T₀) / (σ √2))`.

2. For all real `T₀` and `S` (so in every game), `p₂ = 1/2 - 1/2 e(T₃)`.
3. In the Snow-Drift and Harmony games (`T₀` and `S` in the game's ordering), `p₃ = 1 - p₂`,
   `p₁ = 0` and `p₂ > 1/2 - 1/2 erf (-(S + T₀) / (σ √2)) > 1/2`; as a function of
   `q ∈ (0, 1/2)`, `p₂` is strictly decreasing and tends to `1` as `q → 0⁺`.
4. In the Prisoner's Dilemma and the Stag Hunt, `p₁ = 1 - p₂ - p₃`, where
   `p₃ = 1/2 (1 + e(T₁))` for `S ≤ s₁`, `p₃ = 1/2 (1 + e(T₁) + e(T₃) - e(T₂))` for
   `s₁ < S < s₂`, and `p₃ = 1/2 (1 + e(T₃))` for `S ≥ s₂`; as a function of `q ∈ (0, 1/2)`,
   `p₂` is strictly increasing and tends to `0` as `q → 0⁺`.
5. For a Gaussian sucker's payoff `S ~ N(S₀, σ²)` and a fixed `T = T₀`, with `T₀` and `S₀` in the
   ordering of one of the four games, let `p_k` be the probability of exactly `k` equilibria
   (`probRandomSucker T₀ S₀ σ q k`), write `f(y) = erf ((y - S₀) / (σ √2))`,
   `S_{1,2} = ((q - 1) (T₀ + 1) ∓ 2 √(T₀ - 2q T₀)) / q` and `S₃ = -q T₀ / (1 - q)`. Then
   `p₁ = 1 - p₂ - p₃`, `p₂ = 1/2 - 1/2 f(S₃)`, `p₃ = 1/2 (1 + f(S₁))` for
   `T₀ ≥ (1 - q)² / (1 - 2q)` and `p₃ = 1/2 (1 + f(S₁) + f(S₃) - f(S₂))` for
   `T₀ ≤ (1 - q)² / (1 - 2q)`; as a function of `q ∈ (0, 1/2)`, `p₂` is nondecreasing in all four
   games, and strictly increasing when `T₀ > 0`.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 3.1 (clause 1 and the thresholds), Theorem 1
(Section 2.3) with Sections 3.2–3.3 and Lemma 1 (clauses 2–4), and Theorem 2 (Section 2.3) with
Section 4 and Lemma 2 (clause 5). The source states the two cases of `p₃` in clause 5 for strict
inequalities, and the statement of its Theorem 2 writes `p₂` with `S₀ - q T₀ / (1 - q)` in place
of `S₃ - S₀ = -q T₀ / (1 - q) - S₀`, which its Section 4.1 derives. -/
theorem numEquilibria_gaussian_laws :
    (∀ T S q x : ℝ, x ∈ equilibria T S q ↔ x ∈ Icc 0 1 ∧
      (T + S - 1) * x ^ 3 + (1 - T - 2 * S + q * (S - 1 - T)) * x ^ 2 +
        (S + q * (T - S)) * x = 0) ∧
    (∀ T S q : ℝ, 0 ∈ equilibria T S q) ∧
    (∀ T S q x : ℝ, x ≠ 0 → (x ∈ equilibria T S q ↔ x ∈ Icc 0 1 ∧
      (T + S - 1) * x ^ 2 + (1 - T - 2 * S + q * (S - 1 - T)) * x + (S + q * (T - S)) = 0)) ∧
    ∀ σ : ℝ, 0 < σ →
      (∀ T₀ S q : ℝ, 0 < q → q < 1 / 2 →
        probRandomTemptation T₀ σ S q 2 = 1 / 2 - 1 / 2 * erf ((T₃ q S - T₀) / (σ * √2))) ∧
      (∀ (g : SocialDilemma) (T₀ S : ℝ), (g = .snowDrift ∨ g = .harmony) → g.Ordering T₀ S →
        (∀ q : ℝ, 0 < q → q < 1 / 2 →
          probRandomTemptation T₀ σ S q 3 = 1 - probRandomTemptation T₀ σ S q 2 ∧
          probRandomTemptation T₀ σ S q 1 = 0 ∧
          1 / 2 - 1 / 2 * erf (-(S + T₀) / (σ * √2)) < probRandomTemptation T₀ σ S q 2 ∧
          1 / 2 < 1 / 2 - 1 / 2 * erf (-(S + T₀) / (σ * √2))) ∧
        StrictAntiOn (fun q => probRandomTemptation T₀ σ S q 2) (Ioo 0 (1 / 2)) ∧
        Tendsto (fun q => probRandomTemptation T₀ σ S q 2) (𝓝[>] 0) (𝓝 1)) ∧
      (∀ (g : SocialDilemma) (T₀ S : ℝ), (g = .prisonersDilemma ∨ g = .stagHunt) →
        g.Ordering T₀ S →
        (∀ q : ℝ, 0 < q → q < 1 / 2 →
          probRandomTemptation T₀ σ S q 1 =
            1 - probRandomTemptation T₀ σ S q 2 - probRandomTemptation T₀ σ S q 3 ∧
          (S ≤ s₁ q → probRandomTemptation T₀ σ S q 3 =
            1 / 2 * (1 + erf ((T₁ q S - T₀) / (σ * √2)))) ∧
          (s₁ q < S → S < s₂ q → probRandomTemptation T₀ σ S q 3 =
            1 / 2 * (1 + erf ((T₁ q S - T₀) / (σ * √2)) + erf ((T₃ q S - T₀) / (σ * √2)) -
              erf ((T₂ q S - T₀) / (σ * √2)))) ∧
          (s₂ q ≤ S → probRandomTemptation T₀ σ S q 3 =
            1 / 2 * (1 + erf ((T₃ q S - T₀) / (σ * √2))))) ∧
        StrictMonoOn (fun q => probRandomTemptation T₀ σ S q 2) (Ioo 0 (1 / 2)) ∧
        Tendsto (fun q => probRandomTemptation T₀ σ S q 2) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ (g : SocialDilemma) (T₀ S₀ : ℝ), g.Ordering T₀ S₀ →
        (∀ q : ℝ, 0 < q → q < 1 / 2 →
          probRandomSucker T₀ S₀ σ q 1 =
            1 - probRandomSucker T₀ S₀ σ q 2 - probRandomSucker T₀ S₀ σ q 3 ∧
          probRandomSucker T₀ S₀ σ q 2 = 1 / 2 - 1 / 2 * erf ((S₃ q T₀ - S₀) / (σ * √2)) ∧
          ((1 - q) ^ 2 / (1 - 2 * q) ≤ T₀ → probRandomSucker T₀ S₀ σ q 3 =
            1 / 2 * (1 + erf ((S₁ q T₀ - S₀) / (σ * √2)))) ∧
          (T₀ ≤ (1 - q) ^ 2 / (1 - 2 * q) → probRandomSucker T₀ S₀ σ q 3 =
            1 / 2 * (1 + erf ((S₁ q T₀ - S₀) / (σ * √2)) + erf ((S₃ q T₀ - S₀) / (σ * √2)) -
              erf ((S₂ q T₀ - S₀) / (σ * √2))))) ∧
        MonotoneOn (fun q => probRandomSucker T₀ S₀ σ q 2) (Ioo 0 (1 / 2)) ∧
        (0 < T₀ → StrictMonoOn (fun q => probRandomSucker T₀ S₀ σ q 2) (Ioo 0 (1 / 2)))) := by
  refine ⟨fun T S q x => mem_equilibria_iff, fun T S q => ?_, fun T S q x hx => ?_,
    fun σ hσ => ⟨fun T₀ S q hq0 hq1 => probRandomTemptation_two hq0 hq1 hσ T₀, ?_, ?_, ?_⟩⟩
  · rw [mem_equilibria_iff]
    simp
  · rw [mem_equilibria_iff]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by linear_combination x * h⟩
    have hmul : x * ((T + S - 1) * x ^ 2 + (1 - T - 2 * S + q * (S - 1 - T)) * x +
        (S + q * (T - S))) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left hx
  · intro g T₀ S hg hord
    have hS := hord.pos_of_snowDrift_or_harmony hg
    refine ⟨fun q hq0 hq1 => ?_, strictAntiOn_probRandomTemptation_two hσ T₀ hS,
      tendsto_probRandomTemptation_two_of_pos hσ T₀ hS⟩
    obtain ⟨h3, h1, hlt⟩ := probRandomTemptation_of_pos hq0 hq1 hσ T₀ hS
    exact ⟨h3, h1, hlt, half_lt_one_half_sub hσ (by linarith [hord.nonneg])⟩
  · intro g T₀ S hg hord
    have hS := hord.neg_of_prisonersDilemma_or_stagHunt hg
    exact ⟨fun q hq0 hq1 => ⟨probRandomTemptation_one hq0 T₀ σ,
      fun h => probRandomTemptation_three_of_le_s₁ hq0 hq1 hσ T₀ h,
      fun h h' => probRandomTemptation_three_of_s₁_lt_of_lt_s₂ hq0 hq1 hσ T₀ h h',
      fun h => probRandomTemptation_three_of_s₂_le hq0 hq1 hσ T₀ h⟩,
      strictMonoOn_probRandomTemptation_two hσ T₀ hS,
      tendsto_probRandomTemptation_two_of_neg hσ T₀ hS⟩
  · intro g T₀ S₀ hord
    have hT₀ := hord.nonneg
    exact ⟨fun q hq0 hq1 => ⟨probRandomSucker_one hq0 S₀ σ, probRandomSucker_two hq0 hq1 hσ S₀,
      fun h => probRandomSucker_three_of_le_T₀ hq0 hq1 hσ S₀ h,
      fun h => probRandomSucker_three_of_T₀_le hq0 hq1 hσ S₀ hT₀ h⟩,
      monotoneOn_probRandomSucker_two hσ S₀ hT₀,
      fun h => strictMonoOn_probRandomSucker_two hσ S₀ h⟩

end Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma
