/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.LifeCyclePathWeight
public import MathlibExt.Probability.FiniteConditioning
import MathlibExt.Analysis.SpectralRadiusSummableReal
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Variance partition for absorbing life-cycle chains

The theorem
`WantedExt.Biology.StateVariancePartitionWanted.
variance_eq_individual_stochasticity_add_unobserved_heterogeneity`
partitions cohort variance into individual stochasticity and unobserved heterogeneity.
The groups and living stages are finite, mixing and initial-stage probabilities are
normalized and nonnegative, and transient matrices are nonnegative and column
substochastic with complexified spectral radius below one. Path-weighted first and
second observable moments are summable. Private helpers normalize the countable path
weights by grouping paths by length and telescoping surviving mass, then expand
centered second moments.
The identity holds without nonnegative initial-stage weights; that hypothesis is
retained in the theorem's statement.

## Main results

* `WantedExt.Biology.StateVariancePartitionWanted.
variance_eq_individual_stochasticity_add_unobserved_heterogeneity`
  gives the variance partition, the finite-conditioning expressions, and vanishing
  between-group variance when all positive-weight groups have the same mean.

## References

* S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
  "Interacting effects of unobserved heterogeneity and individual stochasticity in
  the life history of the southern fulmar", Journal of Animal Ecology (2018),
  Eqs. (11)–(12) and (14). https://doi.org/10.1111/1365-2656.12752.
-/

@[expose] public section

namespace WantedExt.Biology.StateVariancePartitionWanted

open MathlibExt.Probability.FiniteConditioning (cellMean cellVar)
open WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted (pathWeight)

private theorem weight_length_sum {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (n : ℕ) (j : S) :
    (∑ f : Fin n → S, pathWeight U j (List.ofFn f)) =
      ∑ i, (1 - ∑ x, U x i) * (U ^ n) i j := by
  classical
  induction n generalizing j with
  | zero => simp [pathWeight, Matrix.one_apply]
  | succ n ih =>
    have he := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => S))
      (fun p => pathWeight U j (List.ofFn (Fin.cons p.1 p.2)))
      (fun f => pathWeight U j (List.ofFn f)) (fun p => rfl)
    rw [← he, Fintype.sum_prod_type]
    simp only [List.ofFn_cons, pathWeight, ← Finset.mul_sum, ih]
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    ring

private theorem weight_length_telescope {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (n : ℕ) (j : S) :
    (∑ f : Fin n → S, pathWeight U j (List.ofFn f)) =
      (∑ i, (U ^ n) i j) - ∑ i, (U ^ (n + 1)) i j := by
  rw [weight_length_sum]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_mul,
    pow_succ', Matrix.mul_apply]
  congr 1
  rw [Finset.sum_comm]

private theorem weight_lengths_hasSum {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    HasSum (fun n : ℕ => ∑ f : Fin n → S, pathWeight U j (List.ofFn f)) 1 := by
  classical
  have hs : Summable (fun n : ℕ => ∑ i, (U ^ n) i j) :=
    summable_sum (fun i _ => summable_pow_apply_of_spectralRadius_map_lt_one U hρ i j)
  have ht : Summable (fun n : ℕ => ∑ i, (U ^ (n + 1)) i j) :=
    hs.comp_injective Nat.succ_injective
  have hm : Summable (fun n : ℕ => ∑ f : Fin n → S, pathWeight U j (List.ofFn f)) :=
    (hs.sub ht).congr (fun n => (weight_length_telescope U n j).symm)
  have hmval : (∑' n : ℕ, ∑ f : Fin n → S, pathWeight U j (List.ofFn f)) = 1 := by
    simp_rw [weight_length_telescope]
    rw [hs.tsum_sub ht]
    have hz := hs.tsum_eq_zero_add
    simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hz
    linarith
  exact hmval ▸ hm.hasSum

private theorem weight_hasSum {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    HasSum (pathWeight U j) 1 := by
  classical
  let f : ((n : ℕ) × (Fin n → S)) → ℝ := fun p => pathWeight U j (List.ofFn p.2)
  have hm := weight_lengths_hasSum U hρ j
  have hf : Summable f := (summable_sigma_of_nonneg (f := f)
    (fun p => by
      change 0 ≤ pathWeight U j (List.ofFn p.2)
      clear hm f
      induction List.ofFn p.2 generalizing j with
      | nil => exact sub_nonneg.mpr (hUsub j)
      | cons x l ih => exact mul_nonneg (hU0 x j) (ih x))).mpr
      ⟨fun n => (hasSum_fintype (fun g : Fin n → S =>
          pathWeight U j (List.ofFn g))).summable,
        by simpa only [tsum_fintype] using hm.summable⟩
  have hsum : HasSum f 1 := HasSum.sigma_of_hasSum hm
    (fun n => hasSum_fintype (fun g : Fin n → S => pathWeight U j (List.ofFn g))) hf
  apply (List.equivSigmaTuple (α := S)).symm.hasSum_iff.mp
  simpa only [Function.comp_def, List.equivSigmaTuple_symm_apply] using hsum

private theorem weighted_square {ι : Type*} (w ξ : ι → ℝ)
    (hw : HasSum w 1) (hfirst : Summable (fun i => w i * ξ i))
    (hsecond : Summable (fun i => w i * (ξ i) ^ 2)) (c : ℝ) :
    (∑' i, w i * (ξ i - c) ^ 2) =
      (∑' i, w i * (ξ i) ^ 2) - 2 * c * (∑' i, w i * ξ i) + c ^ 2 := by
  have he : (fun i => w i * (ξ i - c) ^ 2) =
      (fun i => w i * (ξ i) ^ 2 - 2 * c * (w i * ξ i) + c ^ 2 * w i) := by
    funext i
    ring
  rw [he, (hsecond.sub (hfirst.mul_left (2 * c))).tsum_add
    (hw.summable.mul_left (c ^ 2)), hsecond.tsum_sub (hfirst.mul_left (2 * c)),
    tsum_mul_left, tsum_mul_left, hw.tsum_eq, mul_one]

private theorem group_square {S ι : Type*} [Fintype S]
    (a : S → ℝ) (w ξ : S → ι → ℝ)
    (hasum : ∑ j, a j = 1)
    (hw : ∀ j, HasSum (w j) 1)
    (hfirst : ∀ j, Summable (fun i => w j i * ξ j i))
    (hsecond : ∀ j, Summable (fun i => w j i * (ξ j i) ^ 2)) (c : ℝ) :
    let μ := ∑ j, a j * ∑' i, w j i * ξ j i
    (∑ j, a j * ∑' i, w j i * (ξ j i - c) ^ 2) =
      (∑ j, a j * ∑' i, w j i * (ξ j i - μ) ^ 2) + (μ - c) ^ 2 := by
  dsimp only
  let μ := ∑ j, a j * ∑' i, w j i * ξ j i
  have he (d : ℝ) : (∑ j, a j * ∑' i, w j i * (ξ j i - d) ^ 2) =
      (∑ j, a j * ∑' i, w j i * (ξ j i) ^ 2) - 2 * d * μ + d ^ 2 := by
    calc
      _ = ∑ j, (a j * (∑' i, w j i * (ξ j i) ^ 2) -
          2 * d * (a j * ∑' i, w j i * ξ j i) + a j * d ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        have hj := weighted_square (w j) (ξ j) (hw j) (hfirst j) (hsecond j) d
        calc
          _ = a j * ((∑' i, w j i * (ξ j i) ^ 2) -
              2 * d * (∑' i, w j i * ξ j i) + d ^ 2) := by rw [hj]
          _ = _ := by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hasum, one_mul]
  rw [he c, he μ]
  ring

/-- **Variance partition into individual stochasticity and unobserved heterogeneity.**
For finitely many groups `G` and finitely many living stages `S`, a newborn chooses a
fixed group with probability `π k`, then an initial stage with conditional probability
`a k j`, and follows the absorbing chain whose transient matrix `U k` is entrywise
nonnegative, has column sums at most `1` and has spectral radius below `1`. The entry
`U k i j` is the probability of moving from `j` to `i`. The joint weight of a
group, initial stage and living-stage path is `π k * a k j * pathWeight (U k) j l`;
the group stays fixed, as in the block-diagonal joint chain, irrespective of whether
indices are ordered by group or stage.

For any real observable `ξ k j l` of the group, the initial stage and the path with
finite first and second moments, let `μ k` and `v k` be its group mean and variance.
Its cohort variance is the sum of `∑ k, π k * v k` (individual stochasticity among
individuals with the same stage-specific rates) and `∑ k, π k * (μ k - m) ^ 2`
(unobserved heterogeneity), where `m = ∑ k, π k * μ k`. The between-group term is
zero when all groups of positive mixing probability have the same mean.

Paths range over `List S`, so lifetimes need not have finite support. The
summability assumptions express the finite-moment condition. The finite
conditioning functionals are used only for the finite mixing distribution.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in
the life history of the southern fulmar", Journal of Animal Ecology (2018),
Eqs. (11)–(12) and (14).
https://doi.org/10.1111/1365-2656.12752. -/
public theorem variance_eq_individual_stochasticity_add_unobserved_heterogeneity
    {G S : Type*} [Fintype G] [Fintype S] [DecidableEq S]
    (π : G → ℝ) (a : G → S → ℝ) (U : G → Matrix S S ℝ)
    (ξ : G → S → List S → ℝ)
    (hπ0 : ∀ k, 0 ≤ π k) (hπsum : ∑ k, π k = 1)
    (ha0 : ∀ k j, 0 ≤ a k j) (hasum : ∀ k, ∑ j, a k j = 1)
    (hU0 : ∀ k i j, 0 ≤ U k i j)
    (hUsub : ∀ k j, ∑ i, U k i j ≤ 1)
    (hρ : ∀ k, spectralRadius ℂ ((U k).map (algebraMap ℝ ℂ)) < 1)
    (hfirst : ∀ k j, Summable (fun l => pathWeight (U k) j l * ξ k j l))
    (hsecond : ∀ k j, Summable (fun l => pathWeight (U k) j l * (ξ k j l) ^ 2)) :
    let μ : G → ℝ := fun k =>
      ∑ j, a k j * ∑' l : List S, pathWeight (U k) j l * ξ k j l
    let v : G → ℝ := fun k =>
      ∑ j, a k j * ∑' l : List S, pathWeight (U k) j l * (ξ k j l - μ k) ^ 2
    let m := cellMean π (fun _ => ()) μ ()
    let within := cellMean π (fun _ => ()) v ()
    let between := cellVar π (fun _ => ()) μ ()
    (∑ k, π k * ∑ j, a k j *
      ∑' l : List S, pathWeight (U k) j l * (ξ k j l - m) ^ 2) =
        within + between ∧
    m = ∑ k, π k * μ k ∧
    within = ∑ k, π k * v k ∧
    between = ∑ k, π k * (μ k - m) ^ 2 ∧
    (∀ c : ℝ, (∀ k, 0 < π k → μ k = c) → between = 0)
    := by
  classical
  let μ : G → ℝ := fun k =>
    ∑ j, a k j * ∑' l : List S, pathWeight (U k) j l * ξ k j l
  let v : G → ℝ := fun k =>
    ∑ j, a k j * ∑' l : List S, pathWeight (U k) j l * (ξ k j l - μ k) ^ 2
  have hm (Y : G → ℝ) : cellMean π (fun _ => ()) Y () = ∑ k, π k * Y k := by
    simp [cellMean, MathlibExt.Probability.FiniteConditioning.cellMass, hπsum]
  have hb : cellVar π (fun _ => ()) μ () =
      ∑ k, π k * (μ k - ∑ k, π k * μ k) ^ 2 := by
    simp [cellVar, hm, MathlibExt.Probability.FiniteConditioning.cellMass, hπsum]
  change (∑ k, π k * ∑ j, a k j *
    ∑' l : List S, pathWeight (U k) j l *
      (ξ k j l - cellMean π (fun _ => ()) μ ()) ^ 2) =
      cellMean π (fun _ => ()) v () + cellVar π (fun _ => ()) μ () ∧
    cellMean π (fun _ => ()) μ () = ∑ k, π k * μ k ∧
    cellMean π (fun _ => ()) v () = ∑ k, π k * v k ∧
    cellVar π (fun _ => ()) μ () =
      ∑ k, π k * (μ k - cellMean π (fun _ => ()) μ ()) ^ 2 ∧
    (∀ c : ℝ, (∀ k, 0 < π k → μ k = c) → cellVar π (fun _ => ()) μ () = 0)
  rw [hm μ, hm v, hb]
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · have hk (k : G) := group_square (a k) (pathWeight (U k)) (ξ k) (hasum k)
      (fun j => weight_hasSum (U k) (hU0 k) (hUsub k) (hρ k) j)
      (hfirst k) (hsecond k) (∑ k, π k * μ k)
    calc
      _ = ∑ k, π k * (v k + (μ k - ∑ k, π k * μ k) ^ 2) := by
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg (fun x => π k * x) (hk k)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib]
  · intro c hc
    have hmean : (∑ k, π k * μ k) = c := by
      calc
        _ = ∑ k, π k * c := by
          apply Finset.sum_congr rfl
          intro k _
          rcases (hπ0 k).eq_or_lt with hzero | hpos
          · rw [← hzero, zero_mul, zero_mul]
          · rw [hc k hpos]
        _ = c := by rw [← Finset.sum_mul, hπsum, one_mul]
    rw [hmean]
    apply Finset.sum_eq_zero
    intro k _
    rcases (hπ0 k).eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul]
    · rw [hc k hpos, sub_self, zero_pow (by decide), mul_zero]

end WantedExt.Biology.StateVariancePartitionWanted
