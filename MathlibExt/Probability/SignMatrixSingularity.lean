/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Singularity probability of random sign matrices (Oberwolfach Report 6/2020)

A. Litvak (with K. Tikhomirov), Singularity of sparse Bernoulli matrices, Oberwolfach Report 6/2020,
p. 390: the old folklore conjecture `P{B_n is singular} = (1/2 + o_n(1))^n` for an `n × n` random
matrix `B_n` with i.i.d. `±1` entries.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import MathlibExt.Probability.RandomBernoulliMatrices.Main

/-!
# Singularity probability of random sign matrices

The singularity probability of an `n × n` matrix with independent uniform `±1` entries is
`(1/2 + o(1))^n` (K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191
(2020)). Here the probability is the proportion of the `2^(n²)` sign patterns whose matrix is
singular, and the statement is that its `n`-th root tends to `1/2`. The proof realizes the
patterns as the coordinates of the product of `n²` Rademacher measures and applies
`corollary_2`.

Source: A. Litvak (with K. Tikhomirov), Singularity of sparse Bernoulli matrices, in New
Perspectives and Computational Challenges in High Dimensions, Oberwolfach Reports 17 (2020), no. 6,
p. 390, (1), DOI 10.4171/OWR/2020/6. UnsolvedMath record UM-30004384 (`OWR-17469-006`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The probability is the proportion of the `2^{n²}` sign patterns whose `±1` matrix is singular
(determinant `0` over `ℤ`, equivalently over `ℝ`). `P = (1/2 + o(1))^n` is stated as `P^{1/n} →
1/2`, which is equivalent (put `o(1) = P^{1/n} - 1/2`). The report records on p. 391 that
Tikhomirov's theorem gives the affirmative answer.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.SignMatrixSingularityOWR17469Problem006Wanted

open Filter Topology

/-- The `n × n` integer matrix with entries `±1` given by a sign pattern `s` (`true ↦ 1`,
`false ↦ -1`). -/
def signMatrix {n : ℕ} (s : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if s i j then 1 else -1

/-- The probability that the random sign matrix `B_n`, with independent entries uniform on
`{-1, 1}`, is singular: the proportion of the `2^(n²)` sign patterns whose matrix has determinant
`0`. -/
noncomputable def singularityProbability (n : ℕ) : ℝ :=
  ((Finset.univ.filter fun s : Fin n → Fin n → Bool => (signMatrix s).det = 0).card : ℝ) /
    2 ^ (n ^ 2)

/-- The folklore conjecture recalled by Litvak (Oberwolfach Report 6/2020, p. 390, (1)):
`P(B_n is singular) = (1/2 + o(1))^n`, i.e. the `n`-th root of the singularity probability tends
to `1/2`. -/
def signMatrixSingularitySharp : Prop :=
  Tendsto (fun n : ℕ => singularityProbability n ^ (1 / (n : ℝ))) atTop (𝓝 (1 / 2))

open MeasureTheory ProbabilityTheory MathlibExt.Probability.RandomBernoulliMatrices
  MathlibExt.Probability.RandomBernoulliMatricesWanted.RandomBernoulliMatrices

/-- The product of `n²` Rademacher measures on the matrix entries. -/
private noncomputable def signPi (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi fun _ => rademacherMeasure

private local instance : IsProbabilityMeasure rademacherMeasure := by
  unfold rademacherMeasure
  infer_instance

private local instance (n : ℕ) : IsProbabilityMeasure (signPi n) := by
  unfold signPi
  infer_instance

/-- Each `±1` pattern of `n²` entries has `bernProb (1/2)`-weight `2^(-n²)`. -/
private theorem bernProb_half_eq (n : ℕ) (T : Set (Fin n × Fin n → Bool)) [DecidablePred (· ∈ T)] :
    bernProb (1 / 2 : ℝ) T = ((Finset.univ.filter (· ∈ T)).card : ℝ) / 2 ^ (n ^ 2) := by
  have hw : ∀ v : Fin n × Fin n → Bool, wWeight (fun _ => (1 / 2 : ℝ)) v = (2 ^ (n ^ 2))⁻¹ := by
    intro v
    unfold wWeight
    have : ∀ i, (if v i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun i => by
      split_ifs <;> norm_num
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [one_div, inv_pow, sq]
  simp only [bernProb, wProb, Set.indicator_apply, hw]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The singularity probability is the probability, under the product of Rademacher measures,
that the matrix of coordinates is singular. -/
private theorem singularityProbability_eq (n : ℕ) :
    singularityProbability n =
      (signPi n).real {ω | (Matrix.of fun i j => ω (i, j)).det = 0} := by
  classical
  have hindep : iIndepFun (fun (x : Fin n × Fin n) (ω : Fin n × Fin n → ℝ) => ω x) (signPi n) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hlaw : ∀ x : Fin n × Fin n,
      HasLaw (fun ω : Fin n × Fin n → ℝ => ω x) (bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num⟩)
        (signPi n) :=
    fun x => (measurePreserving_eval (fun _ => rademacherMeasure) x).hasLaw
  have htr := measureReal_eq_bernProb
    (X := fun (x : Fin n × Fin n) (ω : Fin n × Fin n → ℝ) => ω x) (by norm_num) hindep hlaw
    {f | (Matrix.of fun i j => f (i, j)).det = 0}
  change _ = (signPi n).real {ω | (fun x => ω x) ∈ {f : Fin n × Fin n → ℝ |
    (Matrix.of fun i j => f (i, j)).det = 0}}
  rw [htr, bernProb_half_eq, singularityProbability]
  congr 2
  refine Finset.card_equiv (Equiv.curry (Fin n) (Fin n) Bool).symm fun v => ?_
  have hmap : (Matrix.of fun i j =>
      if (Equiv.curry (Fin n) (Fin n) Bool).symm v (i, j) then (1 : ℝ) else -1) =
      (Int.castRingHom ℝ).mapMatrix (signMatrix v) := by
    ext i j
    simp only [signMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Equiv.curry_symm_apply, Function.uncurry_apply_pair]
    split_ifs <;> simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hmap,
    ← RingHom.map_det, eq_intCast, Int.cast_eq_zero]

/-- **Singularity probability of random sign matrices.** The proportion of the `2^(n²)` sign
patterns whose matrix is singular is `(1/2 + o(1))^n`, as `corollary_2` states for the product of
`n²` Rademacher measures. -/
private theorem exists_singularityProbability_eq :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ n > 0, singularityProbability n = (1 / 2 + o n) ^ n := by
  obtain ⟨o, ho, h⟩ := corollary_2 (Ω := fun n => Fin n × Fin n → ℝ) (fun _ => inferInstance)
    (P := signPi) (M := fun n ω => Matrix.of fun i j => ω (i, j))
    (fun n => iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id))
    (fun n i j => (measurePreserving_eval (fun _ => rademacherMeasure) (i, j)).hasLaw)
  exact ⟨o, ho, fun n hn => (singularityProbability_eq n).trans (h n hn)⟩

/--
Resolved true: Tikhomirov proved that for an `n × n` random matrix with independent `±1` entries
`P{M_n is singular} = (1/2 + o_n(1))^n`, as the report itself states on p. 391 ("A recent
breakthrough result of K. Tikhomirov provides the affirmative answer to this conjecture"). Source:
A. Litvak (with K. Tikhomirov), Singularity of sparse Bernoulli matrices, in New Perspectives and
Computational Challenges in High Dimensions, Oberwolfach Reports 17 (2020), no. 6, p. 390, (1), DOI
10.4171/OWR/2020/6; resolution: K. Tikhomirov, Singularity of random Bernoulli matrices, Ann. of
Math. (2) 191 (2020), 593-634, arXiv:1812.09016, abstract: for an n × n random matrix M_n with
independent ±1 entries, P{M_n is singular} = (1/2 + o_n(1))^n; Oberwolfach Report 6/2020, p. 391,
https://arxiv.org/abs/1812.09016.
-/
theorem signMatrixSingularitySharp_holds : signMatrixSingularitySharp := by
  obtain ⟨o, ho, h⟩ := exists_singularityProbability_eq
  have hto : Tendsto o atTop (𝓝 0) := (Asymptotics.isLittleO_one_iff ℝ).mp ho
  have hlim : Tendsto (fun n => 1 / 2 + o n) atTop (𝓝 (1 / 2)) := by
    simpa using hto.const_add (1 / 2 : ℝ)
  refine hlim.congr' ?_
  have hpos : ∀ᶠ n in atTop, 0 ≤ 1 / 2 + o n :=
    hlim.eventually (eventually_ge_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hpos, eventually_gt_atTop 0] with n hn hn0
  rw [h n hn0, one_div (n : ℝ), Real.pow_rpow_inv_natCast hn hn0.ne']

end MathlibExt.Probability.SignMatrixSingularityOWR17469Problem006Wanted
