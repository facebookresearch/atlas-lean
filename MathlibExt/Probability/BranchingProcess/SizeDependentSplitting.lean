/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Population-size-dependent binary splitting driven by uniform variables

A discrete-time population-size-dependent Galton–Watson process with binary splitting: in every
cycle each of the `z` present individuals is replaced by two with probability `p z` and stays
alone otherwise. Following the coupling construction of Chigansky, Jagers and Klebaner, the
process is built from an array `U n j` of independent variables uniform on `[0, 1]`: in cycle
`n` the individual `j < z` splits exactly when `U n j ≤ p z`. One array drives the processes of
every probability function at once, so processes with different probability functions can be
compared path by path.

## Main definitions

* `successes p U n z ω`: the number of `j < z` with `U n j ω ≤ p z`.
* `process p U z₀`: the process started from `z₀` individuals,
  `process p U z₀ (n + 1) = process p U z₀ n + successes p U n (process p U z₀ n)`.
* `IsUniformArray U μ`: the `U n j` are measurable, independent and uniform on `[0, 1]`.
* `linearLimit v U z₀`: the limit of `process (fun _ ↦ v) U z₀ n / (1 + v) ^ n`.

## Main results

In the probabilistic results `U` is an array of independent variables uniform on `[0, 1]`
under a probability measure `μ`.

* `exists_isUniformArray`: the coordinate array of a product of uniform laws is uniform.
* `process_mono`: if `p z ≤ q z'` whenever `z ≤ z'` and `z₀ ≤ z₀'`, then
  `process p U z₀ n ≤ process q U z₀' n` pathwise.
* `setIntegral_process_succ`: for probabilities in `[0, 1]`, given `process p U z₀ n = z` the
  next generation has mean `z (1 + p z)`.
* `measure_le_abs_process_succ_sub`: for probabilities in `[0, 1]` and `c > 0`, the deviation
  of the next generation from that mean is at least `c` with probability at most
  `2 ^ n z₀ / (4 c ^ 2)`.
* `tendstoInMeasure_density`: for `p z = g (z / K)` with `g` continuous on `[0, ∞)` and valued
  in `[0, 1]` there, and initial numbers with `z₀ K / K → x₀`, the density `process / K`
  converges in probability, as `K → ∞`, to the iterates of `x ↦ x (1 + g x)` at `x₀`.
* `process_ae_eq_two_pow_mul`, `linearLimit_ae_eq_of_one`: with probabilities at least `1`
  the process is almost surely `2 ^ n z₀`, and `linearLimit 1 U z₀ = z₀` almost surely.
* `integral_process_le`: if `p z ≤ v` for every `z`, with `v ∈ [0, 1]`, the mean of
  `process p U z₀ n` is at most `z₀ (1 + v) ^ n`.
* `integral_sq_process_succ_sub_le`, `integral_abs_process_succ_sub_le`: for probabilities in
  `[0, 1]` and `Z = process p U z₀`, the deviation `Z (n + 1) - Z n (1 + p (Z n))` has second
  moment at most `(∫ Z n) / 4` and absolute first moment at most `√((∫ Z n) / 4)`.
* `ae_tendsto_linearLimit`, `tendsto_integral_abs_sub_linearLimit`: for `0 < v ≤ 1` the
  normalized process `process (fun _ ↦ v) U z₀ n / (1 + v) ^ n` converges to
  `linearLimit v U z₀` almost surely and in `L¹`.

## References

* P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when
  does it show?", *Journal of Mathematical Biology* 76(3) (2018), 679–695, Mathematical setup
  (Eqs. (1)–(4), Theorem 1) and Proofs (Eqs. (11)–(12) and the coupling construction).
  https://doi.org/10.1007/s00285-017-1154-1
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace MathlibExt.Probability.SizeDependentSplitting

variable {Ω : Type*}

/-- **Successful splittings in one cycle of size-dependent binary splitting.** For
probabilities `p : ℕ → ℝ`, variables `U : ℕ → ℕ → Ω → ℝ`, a cycle index `n` and a population
size `z`, `successes p U n z ω` is the number of indices `j < z` with `U n j ω ≤ p z`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, proof of Theorem 2 (the
indicators `ξ_{n,j} = 1{U_{n,j} ≤ vK/(K + Z_{n-1})}`), https://doi.org/10.1007/s00285-017-1154-1. -/
noncomputable def successes (p : ℕ → ℝ) (U : ℕ → ℕ → Ω → ℝ) (n z : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range z).filter fun j => U n j ω ≤ p z).card

/-- **Population-size-dependent binary splitting process.** Started from `z₀` individuals,
`process p U z₀ 0 = z₀` and `process p U z₀ (n + 1) = Z + successes p U n Z` with
`Z = process p U z₀ n`: in cycle `n` the individual `j < Z` splits in two exactly when
`U n j ≤ p Z`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eqs. (1) and (3),
and Proofs, proof of Theorem 2 (coupling construction),
https://doi.org/10.1007/s00285-017-1154-1. -/
noncomputable def process (p : ℕ → ℝ) (U : ℕ → ℕ → Ω → ℝ) (z₀ : ℕ) : ℕ → Ω → ℕ
  | 0, _ => z₀
  | n + 1, ω => process p U z₀ n ω + successes p U n (process p U z₀ n ω) ω

/-- **Array of independent variables uniform on the unit interval.** `IsUniformArray U μ` says
that every `U n j` is measurable, that the family `(U n j)` indexed by `(n, j) : ℕ × ℕ` is
independent under `μ`, and that each `U n j` has law `volume.restrict (Icc 0 1)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, proof of Theorem 2 (i.i.d.
uniform variables `U_{n,j}`), https://doi.org/10.1007/s00285-017-1154-1. -/
structure IsUniformArray [MeasurableSpace Ω] (U : ℕ → ℕ → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ n j, Measurable (U n j)
  indep : iIndepFun (fun i : ℕ × ℕ => U i.1 i.2) μ
  map_eq : ∀ n j, μ.map (U n j) = volume.restrict (Icc 0 1)

/-- **Limit of the normalized constant-probability splitting process.** For a constant
splitting probability `v`, `linearLimit v U z₀ ω` is
`limUnder atTop (fun n ↦ process (fun _ ↦ v) U z₀ n ω / (1 + v) ^ n)`; where the sequence does
not converge, `limUnder` returns an unspecified value.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eqs. (3)–(4),
https://doi.org/10.1007/s00285-017-1154-1. -/
noncomputable def linearLimit (v : ℝ) (U : ℕ → ℕ → Ω → ℝ) (z₀ : ℕ) (ω : Ω) : ℝ :=
  limUnder atTop fun n => (process (fun _ => v) U z₀ n ω : ℝ) / (1 + v) ^ n

section Deterministic

variable (p : ℕ → ℝ) (U : ℕ → ℕ → Ω → ℝ)

private lemma successes_le (n z : ℕ) (ω : Ω) : successes p U n z ω ≤ z :=
  (Finset.card_filter_le _ _).trans (Finset.card_range z).le

/-- **Deterministic bound on size-dependent splitting.** For any probabilities `p` and variables
`U`, `process p U z₀ n ω ≤ 2 ^ n * z₀` for every cycle `n` and every `ω`: in every cycle each
individual is replaced by at most two.

Source: a direct consequence of the binary-splitting recursion of P. Chigansky, P. Jagers and
F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol.
76(3) (2018) 679–695, Mathematical setup, Eqs. (1) and (3),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem process_le_two_pow_mul (z₀ n : ℕ) (ω : Ω) : process p U z₀ n ω ≤ 2 ^ n * z₀ := by
  induction n with
  | zero => simp [process]
  | succ n ih =>
    have h := successes_le p U n (process p U z₀ n ω) ω
    calc process p U z₀ (n + 1) ω ≤ 2 * process p U z₀ n ω := by
          simp only [process]; omega
      _ ≤ 2 * (2 ^ n * z₀) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) * z₀ := by ring

private lemma successes_cast (n z : ℕ) (ω : Ω) :
    (successes p U n z ω : ℝ) = ∑ j ∈ Finset.range z, (Iic (p z)).indicator 1 (U n j ω) := by
  unfold successes
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : U n j ω ≤ p z <;> simp [h]

/-- **Pathwise comparison of size-dependent splitting processes.** Let `p q : ℕ → ℝ` satisfy
`p z ≤ q z'` whenever `z ≤ z'`, and let `z₀ ≤ z₀'`. Then, driven by the same array `U`,
`process p U z₀ n ω ≤ process q U z₀' n ω` for every cycle `n` and every `ω`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, proof of Theorem 2
(`Z_n ≤ Y_n` and `V_n ≤ Y_n`), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem process_mono {p q : ℕ → ℝ} (hpq : ∀ z z', z ≤ z' → p z ≤ q z') {z₀ z₀' : ℕ}
    (h0 : z₀ ≤ z₀') (n : ℕ) (ω : Ω) : process p U z₀ n ω ≤ process q U z₀' n ω := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    simp only [process, successes]
    refine Nat.add_le_add ih (Finset.card_le_card ?_)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1.trans_le ih, hj.2.trans (hpq _ _ ih)⟩

end Deterministic

section Sigma

variable {U : ℕ → ℕ → Ω → ℝ}

-- σ-algebra generated by one variable of the array.
set_option warn.classDefReducibility false in
private noncomputable def coordSigma (U : ℕ → ℕ → Ω → ℝ) (i : ℕ × ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (U i.1 i.2) inferInstance

-- σ-algebra generated by the rows `m < n` of the array.
set_option warn.classDefReducibility false in
private noncomputable def pastSigma (U : ℕ → ℕ → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ {i : ℕ × ℕ | i.1 < n}, coordSigma U i

-- σ-algebra generated by row `n` of the array.
set_option warn.classDefReducibility false in
private noncomputable def rowSigma (U : ℕ → ℕ → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ {i : ℕ × ℕ | i.1 = n}, coordSigma U i

private lemma measurable_coord_of_mem {S : Set (ℕ × ℕ)} {i : ℕ × ℕ} (hi : i ∈ S) :
    Measurable[⨆ k ∈ S, coordSigma U k] (U i.1 i.2) :=
  Measurable.of_comap_le (le_iSup₂_of_le (f := fun k (_ : k ∈ S) => coordSigma U k) i hi le_rfl)

private lemma pastSigma_mono (n : ℕ) : pastSigma U n ≤ pastSigma U (n + 1) :=
  biSup_mono fun i (hi : i.1 < n) => (show i.1 < n + 1 by omega)

private lemma measurable_successes_cast {m' : MeasurableSpace Ω} {n : ℕ}
    (h : ∀ j, Measurable[m'] (U n j)) (p : ℕ → ℝ) (z : ℕ) :
    Measurable[m'] fun ω => (successes p U n z ω : ℝ) := by
  have : (fun ω => (successes p U n z ω : ℝ)) =
      fun ω => ∑ j ∈ Finset.range z, (Iic (p z)).indicator (1 : ℝ → ℝ) (U n j ω) := by
    funext ω
    exact successes_cast p U n z ω
  rw [this]
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_one.indicator measurableSet_Iic).comp (h j)

private lemma measurableSet_fiber (p : ℕ → ℝ) (z₀ : ℕ) :
    ∀ n z, MeasurableSet[pastSigma U n] (process p U z₀ n ⁻¹' {z}) := by
  intro n
  induction n with
  | zero =>
    intro z
    by_cases h : z₀ = z
    · have : process p U z₀ 0 ⁻¹' {z} = univ := by ext ω; simp [process, h]
      rw [this]
      exact @MeasurableSet.univ Ω (pastSigma U 0)
    · have : process p U z₀ 0 ⁻¹' {z} = ∅ := by ext ω; simp [process, h]
      rw [this]
      exact @MeasurableSet.empty Ω (pastSigma U 0)
  | succ n ih =>
    intro k
    have hset : process p U z₀ (n + 1) ⁻¹' {k} = ⋃ y : ℕ, (process p U z₀ n ⁻¹' {y} ∩
        (fun ω => (successes p U n y ω : ℝ)) ⁻¹' {(k : ℝ) - y}) := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, process]
      constructor
      · intro h
        refine ⟨_, rfl, ?_⟩
        rw [← h]
        push_cast
        ring
      · rintro ⟨y, hy, h⟩
        subst hy
        have : ((process p U z₀ n ω + successes p U n (process p U z₀ n ω) ω : ℕ) : ℝ) = k := by
          push_cast
          linarith
        exact_mod_cast this
    rw [hset]
    refine MeasurableSet.iUnion fun y => (pastSigma_mono n _ (ih y)).inter ?_
    have hrow : ∀ j, Measurable[pastSigma U (n + 1)] (U n j) := fun j =>
      measurable_coord_of_mem (S := {i : ℕ × ℕ | i.1 < n + 1}) (i := (n, j))
        (show n < n + 1 by omega)
    exact measurable_successes_cast hrow p y (measurableSet_singleton _)

end Sigma

section Probability

variable [MeasurableSpace Ω] {μ : Measure Ω} {U : ℕ → ℕ → Ω → ℝ}

private lemma IsUniformArray.measure_le (hU : IsUniformArray U μ) (n j : ℕ) {t : ℝ}
    (ht1 : t ≤ 1) : μ {ω | U n j ω ≤ t} = ENNReal.ofReal t := by
  have h := congrArg (fun ν : Measure ℝ => ν (Iic t)) (hU.map_eq n j)
  rw [Measure.map_apply (hU.measurable n j) measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic] at h
  have hI : Iic t ∩ Icc 0 1 = Icc 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans ht1⟩
  rw [hI, Real.volume_Icc, sub_zero] at h
  exact h

private lemma pastSigma_le (hU : IsUniformArray U μ) (n : ℕ) :
    pastSigma U n ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun i _ => (hU.measurable i.1 i.2).comap_le

private lemma indep_past_row (hU : IsUniformArray U μ) (n : ℕ) :
    Indep (pastSigma U n) (rowSigma U n) μ := by
  refine indep_iSup_of_disjoint (m := coordSigma U) (fun i => (hU.measurable i.1 i.2).comap_le)
    hU.indep.iIndep ?_
  rw [Set.disjoint_left]
  intro i hi hi'
  simp only [mem_ofPred_eq] at hi hi'
  omega

private lemma successes_moments [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {p : ℕ → ℝ} (hp : ∀ z, p z ∈ Icc (0 : ℝ) 1) (n z : ℕ) :
    MemLp (fun ω => (successes p U n z ω : ℝ)) 2 μ ∧
      ∫ ω, (successes p U n z ω : ℝ) ∂μ = z * p z ∧
      Var[fun ω => (successes p U n z ω : ℝ); μ] ≤ z / 4 := by
  set X : ℕ → Ω → ℝ := fun j ω => (Iic (p z)).indicator 1 (U n j ω) with hXdef
  have hX : ∀ j, Measurable (X j) := fun j =>
    (measurable_one.indicator measurableSet_Iic).comp (hU.measurable n j)
  have hbd : ∀ j ω, X j ω ∈ Icc (0 : ℝ) 1 := by
    intro j ω
    simp only [X, Set.indicator_apply, mem_Iic, Pi.one_apply]
    split_ifs <;> simp
  have hXL : ∀ j, MemLp (X j) 2 μ := fun j =>
    MemLp.of_bound (hX j).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      have := hbd j ω
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2])
  have hint : ∀ j, ∫ ω, X j ω ∂μ = p z := by
    intro j
    have : X j = (U n j ⁻¹' Iic (p z)).indicator 1 := by
      funext ω
      by_cases h : U n j ω ≤ p z <;> simp [X, h]
    rw [this, integral_indicator_one ((hU.measurable n j) measurableSet_Iic), measureReal_def]
    rw [show U n j ⁻¹' Iic (p z) = {ω | U n j ω ≤ p z} from rfl,
      hU.measure_le n j (hp z).2, ENNReal.toReal_ofReal (hp z).1]
  have hS : (fun ω => (successes p U n z ω : ℝ)) = ∑ j ∈ Finset.range z, X j := by
    funext ω
    rw [successes_cast, Finset.sum_apply]
  have hmean : ∫ ω, (∑ j ∈ Finset.range z, X j) ω ∂μ = z * p z := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => (hXL j).integrable one_le_two]
    simp [hint]
  have hvar : Var[∑ j ∈ Finset.range z, X j; μ] ≤ z / 4 := by
    rw [IndepFun.variance_sum (fun j _ => hXL j) (fun j _ j' _ hjj' => ?_)]
    · calc ∑ j ∈ Finset.range z, Var[X j; μ] ≤ ∑ _j ∈ Finset.range z, (1 / 4 : ℝ) :=
            Finset.sum_le_sum fun j _ => by
              have := variance_le_sq_of_bounded (μ := μ) (a := 0) (b := 1)
                (ae_of_all _ (hbd j)) (hX j).aemeasurable
              norm_num at this ⊢
              linarith
        _ = z / 4 := by simp; ring
    · exact (hU.indep.indepFun (i := (n, j)) (j := (n, j')) (by simp [hjj'])).comp
        (measurable_one.indicator measurableSet_Iic) (measurable_one.indicator measurableSet_Iic)
  rw [hS]
  exact ⟨memLp_finsetSum' _ fun j _ => hXL j, hmean, hvar⟩

private lemma measure_le_abs_successes_sub [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {p : ℕ → ℝ} (hp : ∀ z, p z ∈ Icc (0 : ℝ) 1) (n z : ℕ) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ |(successes p U n z ω : ℝ) - z * p z|} ≤ ENNReal.ofReal (z / (4 * c ^ 2)) := by
  obtain ⟨hmem, hmean, hvar⟩ := successes_moments hU hp n z
  have key := meas_ge_le_variance_div_sq hmem hc
  rw [hmean] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  calc Var[fun ω => (successes p U n z ω : ℝ); μ] / c ^ 2 ≤ (z / 4) / c ^ 2 :=
        div_le_div_of_nonneg_right hvar (by positivity)
    _ = z / (4 * c ^ 2) := by ring

/-- **Existence of an array of independent uniform variables.** Under the product measure
`Measure.infinitePi (fun _ ↦ volume.restrict (Icc 0 1))` on `ℕ × ℕ → ℝ`, which is a probability
measure, the coordinate array `fun n j ω ↦ ω (n, j)` is an array of independent variables uniform
on `[0, 1]`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, proof of Theorem 2 (the array
of i.i.d. uniform variables `U_{n,j}`), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem exists_isUniformArray :
    ∃ μ : Measure (ℕ × ℕ → ℝ), IsProbabilityMeasure μ ∧
      IsUniformArray (fun n j ω => ω (n, j)) μ := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨Measure.infinitePi fun _ => volume.restrict (Icc (0 : ℝ) 1), inferInstance,
    fun n j => measurable_pi_apply _, ?_, fun n j => Measure.infinitePi_map_eval _ (n, j)⟩
  exact iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

/-- **Conditional mean of the next generation.** Let `U` be an array of independent variables
uniform on `[0, 1]` under a probability measure `μ`, and let `p z ∈ [0, 1]` for every `z`. Then
for every cycle `n` and size `z`, on the event `{process p U z₀ n = z}` the next generation has
integral `z (1 + p z)` times the probability of the event:
`∫ ω in {process p U z₀ n = z}, process p U z₀ (n + 1) ω = z (1 + p z) μ.real {…}`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (2) and the
display after it (`E(X_n | X_{n-1} = x) = f(x)`), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem setIntegral_process_succ [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {p : ℕ → ℝ} (hp : ∀ z, p z ∈ Icc (0 : ℝ) 1) (z₀ n z : ℕ) :
    ∫ ω in process p U z₀ n ⁻¹' {z}, (process p U z₀ (n + 1) ω : ℝ) ∂μ =
      z * (1 + p z) * μ.real (process p U z₀ n ⁻¹' {z}) := by
  set A := process p U z₀ n ⁻¹' {z} with hAdef
  have hApast : MeasurableSet[pastSigma U n] A := measurableSet_fiber p z₀ n z
  have hA : MeasurableSet A := pastSigma_le hU n _ hApast
  set X : ℕ → Ω → ℝ := fun j => (U n j ⁻¹' Iic (p z)).indicator 1 with hXdef
  have hC : ∀ j, MeasurableSet (U n j ⁻¹' Iic (p z)) := fun j =>
    (hU.measurable n j) measurableSet_Iic
  have hCrow : ∀ j, MeasurableSet[rowSigma U n] (U n j ⁻¹' Iic (p z)) := fun j =>
    measurable_coord_of_mem (S := {i : ℕ × ℕ | i.1 = n}) (i := (n, j)) rfl measurableSet_Iic
  have h1 : EqOn (fun ω => (process p U z₀ (n + 1) ω : ℝ))
      (fun ω => (z : ℝ) + ∑ j ∈ Finset.range z, X j ω) A := by
    intro ω hω
    simp only [hAdef, mem_preimage, mem_singleton_iff] at hω
    have hsucc : (process p U z₀ (n + 1) ω : ℝ) =
        process p U z₀ n ω + successes p U n (process p U z₀ n ω) ω := by
      simp only [process, Nat.cast_add]
    dsimp only
    rw [hsucc, hω, successes_cast]
    congr 1
  have hXint : ∀ j, Integrable (X j) (μ.restrict A) := fun j =>
    (integrable_const (1 : ℝ)).indicator (hC j)
  have hXval : ∀ j, ∫ ω in A, X j ω ∂μ = μ.real A * p z := by
    intro j
    rw [integral_indicator_one (hC j), measureReal_restrict_apply (hC j), measureReal_def,
      measureReal_def, Set.inter_comm, (Indep_iff _ _ μ).1 (indep_past_row hU n) _ _ hApast
        (hCrow j), ENNReal.toReal_mul]
    rw [show U n j ⁻¹' Iic (p z) = {ω | U n j ω ≤ p z} from rfl,
      hU.measure_le n j (hp z).2, ENNReal.toReal_ofReal (hp z).1]
  rw [setIntegral_congr_fun hA h1, integral_add (integrable_const _)
      (integrable_finsetSum _ fun j _ => hXint j), integral_finsetSum _ fun j _ => hXint j,
    setIntegral_const]
  simp only [hXval, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul]
  ring

/-- **Chebyshev bound for one cycle of size-dependent splitting.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `p z ∈ [0, 1]`
for every `z`, and let `c > 0`. Writing `Z n = process p U z₀ n`, the probability that
`|Z (n + 1) - Z n (1 + p (Z n))| ≥ c` is at most `2 ^ n z₀ / (4 c ^ 2)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, Eqs. (11)–(12) (the
martingale difference `ε_n` and its conditional variance),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem measure_le_abs_process_succ_sub [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {p : ℕ → ℝ} (hp : ∀ z, p z ∈ Icc (0 : ℝ) 1) (z₀ n : ℕ) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ |(process p U z₀ (n + 1) ω : ℝ) -
        process p U z₀ n ω * (1 + p (process p U z₀ n ω))|} ≤
      ENNReal.ofReal (2 ^ n * z₀ / (4 * c ^ 2)) := by
  set N := 2 ^ n * z₀ with hN
  set Z := process p U z₀ n with hZ
  set B : ℕ → Set Ω := fun z => {ω | c ≤ |(successes p U n z ω : ℝ) - z * p z|} with hB
  have hBrow : ∀ z, MeasurableSet[rowSigma U n] (B z) := by
    intro z
    have hrow : ∀ j, Measurable[rowSigma U n] (U n j) := fun j =>
      measurable_coord_of_mem (S := {i : ℕ × ℕ | i.1 = n}) (i := (n, j)) rfl
    exact (continuous_abs.measurable.comp
      ((measurable_successes_cast hrow p z).sub_const _)) measurableSet_Ici
  have hsub : {ω | c ≤ |(process p U z₀ (n + 1) ω : ℝ) - Z ω * (1 + p (Z ω))|} ⊆
      ⋃ z ∈ Finset.range (N + 1), (Z ⁻¹' {z} ∩ B z) := by
    intro ω hω
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, Finset.mem_range]
    refine ⟨Z ω, Nat.lt_succ_of_le (process_le_two_pow_mul p U z₀ n ω), rfl, ?_⟩
    have hsucc : (process p U z₀ (n + 1) ω : ℝ) = Z ω + successes p U n (Z ω) ω := by
      rw [hZ]
      simp only [process, Nat.cast_add]
    have heq : (process p U z₀ (n + 1) ω : ℝ) - Z ω * (1 + p (Z ω)) =
        (successes p U n (Z ω) ω : ℝ) - Z ω * p (Z ω) := by
      rw [hsucc]
      ring
    simp only [mem_ofPred_eq] at hω
    rw [heq] at hω
    exact hω
  have hfib : ∀ z, MeasurableSet (Z ⁻¹' {z}) := fun z =>
    pastSigma_le hU n _ (measurableSet_fiber p z₀ n z)
  calc μ {ω | c ≤ |(process p U z₀ (n + 1) ω : ℝ) - Z ω * (1 + p (Z ω))|}
      ≤ μ (⋃ z ∈ Finset.range (N + 1), (Z ⁻¹' {z} ∩ B z)) := measure_mono hsub
    _ ≤ ∑ z ∈ Finset.range (N + 1), μ (Z ⁻¹' {z} ∩ B z) := measure_biUnion_finset_le _ _
    _ = ∑ z ∈ Finset.range (N + 1), μ (Z ⁻¹' {z}) * μ (B z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        exact (Indep_iff _ _ μ).1 (indep_past_row hU n) _ _ (measurableSet_fiber p z₀ n z)
          (hBrow z)
    _ ≤ ∑ z ∈ Finset.range (N + 1), μ (Z ⁻¹' {z}) * ENNReal.ofReal (N / (4 * c ^ 2)) := by
        refine Finset.sum_le_sum fun z hz => ?_
        gcongr
        refine (measure_le_abs_successes_sub hU hp n z hc).trans (ENNReal.ofReal_le_ofReal ?_)
        have hz' : (z : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hz)
        gcongr
    _ = (∑ z ∈ Finset.range (N + 1), μ (Z ⁻¹' {z})) * ENNReal.ofReal (N / (4 * c ^ 2)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ENNReal.ofReal (N / (4 * c ^ 2)) := by
        gcongr
        rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_left.2
          fun ω (h1 : Z ω = a) (h2 : Z ω = b) => hab (h1.symm.trans h2)) fun z _ => hfib z]
        exact prob_le_one
    _ = ENNReal.ofReal (2 ^ n * z₀ / (4 * c ^ 2)) := by rw [one_mul, hN]; push_cast; rfl

/-- **Fixed-horizon law of large numbers for density-dependent splitting.** Let `U` be an
array of independent variables uniform on `[0, 1]` under a probability measure `μ`, let
`g : ℝ → ℝ` be continuous on `[0, ∞)` with `g x ∈ [0, 1]` for `x ≥ 0`, and for `K > 0` let the
splitting probability at size `z` be `g (z / K)`. Let the initial numbers `z₀ K` satisfy
`z₀ K / K → x₀` as `K → ∞`. Then for every cycle `n` the density
`process (fun z ↦ g (z / K)) U (z₀ K) n / K` converges in probability, as `K → ∞`, to the
constant `F^[n] x₀`, where `F x = x (1 + g x)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Theorem 1 (stated
there for `g x = v / (1 + x)`, after Kurtz 1970 and Klebaner 1993),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem tendstoInMeasure_density [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ x → g x ∈ Icc (0 : ℝ) 1) (hgc : ContinuousOn g (Ici 0))
    {z₀ : ℝ → ℕ} {x₀ : ℝ} (h0 : Tendsto (fun K => (z₀ K : ℝ) / K) atTop (𝓝 x₀)) (n : ℕ) :
    TendstoInMeasure μ (fun K ω => (process (fun z => g (z / K)) U (z₀ K) n ω : ℝ) / K) atTop
      (fun _ => (fun x => x * (1 + g x))^[n] x₀) := by
  rw [tendstoInMeasure_iff_dist]
  set F : ℝ → ℝ := fun x => x * (1 + g x) with hF
  have hx₀ : 0 ≤ x₀ := ge_of_tendsto h0 ((eventually_gt_atTop 0).mono fun K hK => by positivity)
  have hF0 : ∀ x, 0 ≤ x → 0 ≤ F x := fun x hx => mul_nonneg hx (by linarith [(hg x hx).1])
  have hcn : ∀ n, 0 ≤ F^[n] x₀ := by
    intro n
    induction n with
    | zero => simpa using hx₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hF0 _ ih
  induction n with
  | zero =>
    intro ε hε
    have hev : ∀ᶠ K in atTop, dist ((z₀ K : ℝ) / K) x₀ < ε := h0 (Metric.ball_mem_nhds _ hε)
    refine tendsto_const_nhds.congr' (hev.mono fun K hK => ?_)
    dsimp only
    have : {ω | ε ≤ dist ((process (fun z => g (z / K)) U (z₀ K) 0 ω : ℝ) / K)
        (F^[0] x₀)} = ∅ := by
      ext ω
      simp only [process, Function.iterate_zero, id_eq, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_le]
      exact hK
    rw [this, measure_empty]
  | succ n ih =>
    intro ε hε
    obtain ⟨δ, hδ, hδF⟩ := Metric.continuousWithinAt_iff.1
      ((continuousWithinAt_id.mul (continuousWithinAt_const.add (hgc _ (hcn n)))) :
        ContinuousWithinAt F (Ici 0) (F^[n] x₀)) (ε / 2) (by linarith)
    set X : ℝ → ℕ → Ω → ℝ := fun K m ω => (process (fun z => g (z / K)) U (z₀ K) m ω : ℝ) / K
      with hX
    have hA := ih δ hδ
    have hbound : ∀ᶠ K in atTop, μ {ω | ε / 2 ≤ dist (X K (n + 1) ω) (F (X K n ω))} ≤
        ENNReal.ofReal (2 ^ n * ((z₀ K : ℝ) / K) * K⁻¹ / ε ^ 2) := by
      filter_upwards [eventually_gt_atTop 0] with K hK
      have hp : ∀ z : ℕ, g (z / K) ∈ Icc (0 : ℝ) 1 := fun z => hg _ (by positivity)
      have hsub : {ω | ε / 2 ≤ dist (X K (n + 1) ω) (F (X K n ω))} ⊆
          {ω | ε * K / 2 ≤ |(process (fun z => g (z / K)) U (z₀ K) (n + 1) ω : ℝ) -
            process (fun z => g (z / K)) U (z₀ K) n ω *
              (1 + g (process (fun z => g (z / K)) U (z₀ K) n ω / K))|} := by
        intro ω hω
        simp only [mem_ofPred_eq, hX, hF, Real.dist_eq] at hω ⊢
        have heq : (process (fun z => g (z / K)) U (z₀ K) (n + 1) ω : ℝ) / K -
            (process (fun z => g (z / K)) U (z₀ K) n ω : ℝ) / K *
              (1 + g ((process (fun z => g (z / K)) U (z₀ K) n ω : ℝ) / K)) =
            ((process (fun z => g (z / K)) U (z₀ K) (n + 1) ω : ℝ) -
              process (fun z => g (z / K)) U (z₀ K) n ω *
                (1 + g (process (fun z => g (z / K)) U (z₀ K) n ω / K))) / K := by
          field_simp
        rw [heq, abs_div, abs_of_pos hK, le_div_iff₀ hK] at hω
        linarith
      refine (measure_mono hsub).trans ((measure_le_abs_process_succ_sub hU hp (z₀ K) n
        (by positivity : 0 < ε * K / 2)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      field_simp
      ring
    have hB : Tendsto (fun K => μ {ω | ε / 2 ≤ dist (X K (n + 1) ω) (F (X K n ω))}) atTop
        (𝓝 0) := by
      have hlim : Tendsto (fun K : ℝ => 2 ^ n * ((z₀ K : ℝ) / K) * K⁻¹ / ε ^ 2) atTop
          (𝓝 (2 ^ n * x₀ * 0 / ε ^ 2)) :=
        ((tendsto_const_nhds.mul h0).mul tendsto_inv_atTop_zero).div_const _
      rw [mul_zero, zero_div] at hlim
      have := ENNReal.tendsto_ofReal hlim
      rw [ENNReal.ofReal_zero] at this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
        (Eventually.of_forall fun _ => zero_le) hbound
    have hincl : ∀ K, 0 < K → {ω | ε ≤ dist (X K (n + 1) ω) (F^[n + 1] x₀)} ⊆
        {ω | ε / 2 ≤ dist (X K (n + 1) ω) (F (X K n ω))} ∪
          {ω | δ ≤ dist (X K n ω) (F^[n] x₀)} := by
      intro K hK ω hω
      simp only [mem_ofPred_eq, mem_union] at hω ⊢
      by_contra hcon
      push Not at hcon
      have hXn : 0 ≤ X K n ω := by simp only [hX]; positivity
      have h2 : dist (F (X K n ω)) (F (F^[n] x₀)) < ε / 2 := hδF (mem_Ici.2 hXn) hcon.2
      have h1 : dist (X K (n + 1) ω) (F (X K n ω)) < ε / 2 := hcon.1
      have h3 : ε ≤ dist (X K (n + 1) ω) (F (F^[n] x₀)) := by
        rw [← Function.iterate_succ_apply' F n x₀]
        exact hω
      have := dist_triangle (X K (n + 1) ω) (F (X K n ω)) (F (F^[n] x₀))
      linarith
    have hsum := hB.add hA
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    exact (measure_mono (hincl K hK)).trans (measure_union_le _ _)

/-- **Splitting with certainty doubles the population.** Let `U` be an array of independent
variables uniform on `[0, 1]` under `μ`, and let `p z ≥ 1` for every `z`. Then almost surely
`process p U z₀ n = 2 ^ n z₀` for every cycle `n`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Remark 1, and
Proofs, the case `v = 1` of the proof of Theorem 2, https://doi.org/10.1007/s00285-017-1154-1. -/
theorem process_ae_eq_two_pow_mul (hU : IsUniformArray U μ) {p : ℕ → ℝ} (hp : ∀ z, 1 ≤ p z)
    (z₀ : ℕ) : ∀ᵐ ω ∂μ, ∀ n, process p U z₀ n ω = 2 ^ n * z₀ := by
  have hle : ∀ᵐ ω ∂μ, ∀ n j, U n j ω ≤ 1 := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro j
    have h1 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ≤ 1 :=
      (ae_restrict_mem measurableSet_Icc).mono fun x hx => hx.2
    rw [← hU.map_eq n j] at h1
    exact ae_of_ae_map (hU.measurable n j).aemeasurable h1
  filter_upwards [hle] with ω hω n
  induction n with
  | zero => simp [process]
  | succ n ih =>
    simp only [process, successes]
    rw [Finset.filter_true_of_mem fun j _ => (hω n j).trans (hp _), Finset.card_range, ih]
    ring

/-- **Limit of the normalized process when every individual splits.** Let `U` be an array of
independent variables uniform on `[0, 1]` under `μ`. Then `linearLimit 1 U z₀ = z₀` almost
surely: with splitting probability `1` the process is `2 ^ n z₀` and its normalization by `2 ^ n`
is constant.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Remark 1
(`W(Z₀) = Z₀` for `v = 1`), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem linearLimit_ae_eq_of_one (hU : IsUniformArray U μ) (z₀ : ℕ) :
    ∀ᵐ ω ∂μ, linearLimit 1 U z₀ ω = z₀ := by
  filter_upwards [process_ae_eq_two_pow_mul hU (p := fun _ => 1) (fun _ => le_rfl) z₀]
    with ω hω
  unfold linearLimit
  have : (fun n => (process (fun _ => (1 : ℝ)) U z₀ n ω : ℝ) / (1 + 1) ^ n) =
      fun _ => (z₀ : ℝ) := by
    funext n
    rw [hω n]
    push_cast
    field_simp
    ring
  rw [this]
  exact tendsto_const_nhds.limUnder_eq

section LinearLimit

open scoped ENNReal

private noncomputable def rowFiltration (hU : IsUniformArray U μ) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq := pastSigma U
  mono' := monotone_nat_of_le_succ (pastSigma_mono (U := U))
  le' := pastSigma_le hU

omit [MeasurableSpace Ω] in
private lemma count_measurable_past (p : ℕ → ℝ) (z₀ n : ℕ) :
    Measurable[pastSigma U n] (process p U z₀ n) := by
  rw [measurable_iff_comap_le]
  intro s hs
  change ∃ t : Set ℕ, MeasurableSet t ∧ process p U z₀ n ⁻¹' t = s at hs
  obtain ⟨t, _, rfl⟩ := hs
  have h : process p U z₀ n ⁻¹' t = ⋃ z : t, process p U z₀ n ⁻¹' {(z : ℕ)} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff]
    exact ⟨fun hω => ⟨⟨_, hω⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.property⟩
  rw [h]
  exact MeasurableSet.iUnion fun z => measurableSet_fiber p z₀ n z

private noncomputable def scaledCount (v : ℝ) (U : ℕ → ℕ → Ω → ℝ) (z₀ n : ℕ) (ω : Ω) : ℝ :=
  (process (fun _ => v) U z₀ n ω : ℝ) / (1 + v) ^ n

omit [MeasurableSpace Ω] in
private lemma scaledCount_measurable_past (v : ℝ) (z₀ n : ℕ) :
    Measurable[pastSigma U n] (scaledCount v U z₀ n) :=
  (measurable_from_nat.comp (count_measurable_past (fun _ => v) z₀ n)).div_const _

omit [MeasurableSpace Ω] in
private lemma scaledCount_nonneg {v : ℝ} (hv : 0 ≤ v) (z₀ n : ℕ) (ω : Ω) :
    0 ≤ scaledCount v U z₀ n ω := by
  have : 0 < 1 + v := by linarith
  unfold scaledCount
  positivity

private lemma scaledCount_memLp [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 ≤ v) (z₀ n : ℕ) (p : ℝ≥0∞) : MemLp (scaledCount v U z₀ n) p μ := by
  refine MemLp.of_bound ((scaledCount_measurable_past (U := U) v z₀ n).mono
    (pastSigma_le hU n) le_rfl).aestronglyMeasurable ((2 : ℝ) ^ n * z₀ / (1 + v) ^ n)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (scaledCount_nonneg hv z₀ n ω)]
  have h : 0 < 1 + v := by linarith
  exact div_le_div_of_nonneg_right (by exact_mod_cast process_le_two_pow_mul (fun _ => v) U z₀ n ω)
    (pow_pos h _).le

-- Independence from every past event, not just from the event naming the current count.
open scoped RCLike in
private lemma integral_row_on_past {𝕜 : Type*} [RCLike 𝕜]
    [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {n : ℕ} {A : Set Ω} (hA : MeasurableSet[pastSigma U n] A) {g : Ω → 𝕜}
    (hg : Measurable[rowSigma U n] g) :
    ∫ ω in A, g ω ∂μ = (μ.real A : 𝕜) * ∫ ω, g ω ∂μ := by
  have hAm : MeasurableSet A := pastSigma_le hU n _ hA
  have hg_le : rowSigma U n ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun i _ => (hU.measurable i.1 i.2).comap_le
  let χ : Ω → 𝕜 := A.indicator 1
  have hχ : Measurable[pastSigma U n] χ := by
    let _ : MeasurableSpace Ω := pastSigma U n
    exact measurable_const.indicator hA
  have hind : IndepFun χ g μ := by
    rw [IndepFun_iff_Indep, Indep_iff]
    exact fun A' B' hA' hB' => (Indep_iff _ _ μ).1 (indep_past_row hU n) A' B'
      (hχ.comap_le _ hA') (hg.comap_le _ hB')
  have hi := hind.integral_mul_eq_mul_integral
    (hχ.mono (pastSigma_le hU n) le_rfl).aestronglyMeasurable
    (hg.mono hg_le le_rfl).aestronglyMeasurable
  have hfun : χ * g = A.indicator g := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [χ, hω]
  have hχInt : (∫ ω, χ ω ∂μ) = (μ.real A : 𝕜) := by
    change (∫ ω, A.indicator (fun _ => (1 : 𝕜)) ω ∂μ) = _
    rw [integral_indicator_const _ hAm, RCLike.real_smul_eq_coe_mul, mul_one]
  rw [hfun, integral_indicator hAm, hχInt] at hi
  exact hi

omit [MeasurableSpace Ω] in
private lemma oneRow_meas (v : ℝ) (n z : ℕ) :
    Measurable[rowSigma U n] (fun ω => (z : ℝ) + successes (fun _ => v) U n z ω) :=
  measurable_const.add (measurable_successes_cast (fun j =>
    measurable_coord_of_mem (S := {i : ℕ × ℕ | i.1 = n}) (i := (n, j)) rfl) _ _)

private lemma row_mean [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (n z : ℕ) :
    ∫ ω, ((z : ℝ) + successes (fun _ => v) U n z ω) ∂μ = z * (1 + v) := by
  have hm : ∀ j, ∫ ω, (U n j ⁻¹' Iic v).indicator (1 : Ω → ℝ) ω ∂μ = v := by
    intro j
    rw [integral_indicator_one ((hU.measurable n j) measurableSet_Iic), measureReal_def]
    exact (congrArg ENNReal.toReal (hU.measure_le n j hv.2)).trans (ENNReal.toReal_ofReal hv.1)
  simp_rw [successes_cast]
  have hi : ∀ j, Integrable (fun ω => (Iic v).indicator (1 : ℝ → ℝ) (U n j ω)) μ := by
    intro j
    change Integrable ((U n j ⁻¹' Iic v).indicator (1 : Ω → ℝ)) μ
    exact (integrable_const 1).indicator ((hU.measurable n j) measurableSet_Iic)
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hi j),
    integral_finsetSum _ fun j _ => hi j]
  simp only [integral_const, probReal_univ, one_smul]
  change (z : ℝ) + ∑ j ∈ Finset.range z, (∫ ω, (U n j ⁻¹' Iic v).indicator (1 : Ω → ℝ) ω ∂μ) = _
  simp [hm]
  ring

private lemma scaledCount_setIntegral_succ [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (z₀ n : ℕ) (s : Set Ω)
    (hs : MeasurableSet[pastSigma U n] s) :
    ∫ ω in s, scaledCount v U z₀ n ω ∂μ = ∫ ω in s, scaledCount v U z₀ (n + 1) ω ∂μ := by
  let Z := process (fun _ => v) U z₀ n
  let A : ℕ → Set Ω := fun z => s ∩ Z ⁻¹' {z}
  have hAp : ∀ z, MeasurableSet[pastSigma U n] (A z) := fun z =>
    hs.inter (measurableSet_fiber (fun _ => v) z₀ n z)
  have hAm : ∀ z, MeasurableSet (A z) := fun z => pastSigma_le hU n _ (hAp z)
  have hd : Pairwise fun a b => Disjoint (A a) (A b) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω ha hb => hab ?_
    exact ((mem_singleton_iff.1 ha.2).symm.trans (mem_singleton_iff.1 hb.2))
  have hu : ⋃ z, A z = s := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, A]
    exact ⟨fun ⟨_, hω, _⟩ => hω, fun hω => ⟨Z ω, hω, rfl⟩⟩
  have hi : ∀ k, Integrable (scaledCount v U z₀ k) μ := fun k =>
    (scaledCount_memLp hU hv.1 z₀ k 1).integrable le_rfl
  rw [← hu, integral_iUnion hAm hd (hi n).integrableOn,
    integral_iUnion hAm hd (hi (n + 1)).integrableOn]
  congr 1
  funext z
  have left : EqOn (scaledCount v U z₀ n) (fun _ => (z : ℝ) / (1 + v) ^ n) (A z) := by
    intro ω hω
    have hz : Z ω = z := mem_singleton_iff.1 hω.2
    unfold scaledCount
    change (Z ω : ℝ) / (1 + v) ^ n = _
    rw [hz]
  have right : EqOn (scaledCount v U z₀ (n + 1))
      (fun ω => ((z : ℝ) + successes (fun _ => v) U n z ω) / (1 + v) ^ (n + 1)) (A z) := by
    intro ω hω
    have hz : Z ω = z := mem_singleton_iff.1 hω.2
    simp only [scaledCount, process, Nat.cast_add]
    change ((Z ω : ℝ) + successes (fun _ => v) U n (Z ω) ω) / _ = _
    rw [hz]
  rw [setIntegral_congr_fun (hAm z) left, setIntegral_congr_fun (hAm z) right,
    setIntegral_const, smul_eq_mul,
    integral_row_on_past hU (hAp z) ((oneRow_meas v n z).div_const _),
    integral_div, row_mean hU hv, pow_succ]
  have hb : 1 + v ≠ 0 := by linarith [hv.1]
  rw [mul_div_mul_right _ _ hb]
  rfl

private lemma scaledCount_martingale [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (z₀ : ℕ) :
    Martingale (scaledCount v U z₀) (rowFiltration hU) μ := by
  apply martingale_of_setIntegral_eq_succ
  · exact fun n => (scaledCount_measurable_past v z₀ n).stronglyMeasurable
  · exact fun n => (scaledCount_memLp hU hv.1 z₀ n 1).integrable le_rfl
  · exact scaledCount_setIntegral_succ hU hv z₀

private lemma scaledCount_mean [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (z₀ n : ℕ) :
    ∫ ω, scaledCount v U z₀ n ω ∂μ = z₀ := by
  simpa [scaledCount, process, integral_const, probReal_univ] using
    ((scaledCount_martingale hU hv z₀).setIntegral_eq (Nat.zero_le n)
      (s := Set.univ) MeasurableSet.univ).symm

end LinearLimit

section Moments

open scoped ENNReal

/-- **Measurability of size-dependent splitting.** If every `U n j` is measurable, then for any
probabilities `p`, initial size `z₀` and cycle `n`, the population `process p U z₀ n` is
measurable.

Source: the model of P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real
time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup,
Eqs. (1) and (3), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem measurable_process (hU : ∀ n j, Measurable (U n j)) (p : ℕ → ℝ) (z₀ n : ℕ) :
    Measurable (process p U z₀ n) :=
  (count_measurable_past p z₀ n).mono (iSup₂_le fun i _ => (hU i.1 i.2).comap_le) le_rfl

/-- **Moments of size-dependent splitting.** If every `U n j` is measurable and `μ` is a finite
measure, then for any probabilities `p`, initial size `z₀`, cycle `n` and exponent `q`, the
real-valued population `fun ω ↦ (process p U z₀ n ω : ℝ)` satisfies `MemLp · q μ`.

Source: the model of P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real
time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup,
Eqs. (1) and (3), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem memLp_process [IsFiniteMeasure μ] (hU : ∀ n j, Measurable (U n j)) (p : ℕ → ℝ)
    (z₀ n : ℕ) (q : ℝ≥0∞) : MemLp (fun ω => (process p U z₀ n ω : ℝ)) q μ :=
  MemLp.of_bound ((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp
    (measurable_process hU p z₀ n)).aestronglyMeasurable (2 ^ n * z₀) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast process_le_two_pow_mul p U z₀ n ω)

/-- **Integrability of size-dependent splitting.** If every `U n j` is measurable and `μ` is a
finite measure, then for any probabilities `p`, initial size `z₀` and cycle `n`, the real-valued
population `fun ω ↦ (process p U z₀ n ω : ℝ)` is integrable.

Source: the model of P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real
time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup,
Eqs. (1) and (3), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem integrable_process [IsFiniteMeasure μ] (hU : ∀ n j, Measurable (U n j)) (p : ℕ → ℝ)
    (z₀ n : ℕ) : Integrable (fun ω => (process p U z₀ n ω : ℝ)) μ :=
  (memLp_process hU p z₀ n 1).integrable le_rfl

/-- **Moments of the deviation in one cycle.** If every `U n j` is measurable and `μ` is a
finite measure, then for any probabilities `p`, initial size `z₀`, cycle `n` and exponent `q`,
writing `Z n = process p U z₀ n`, the deviation `fun ω ↦ Z (n + 1) ω - Z n ω (1 + p (Z n ω))`
satisfies `MemLp · q μ`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, Eqs. (11)–(12) (the
martingale difference `ε_n`), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem memLp_process_succ_sub [IsFiniteMeasure μ] (hU : ∀ n j, Measurable (U n j))
    (p : ℕ → ℝ) (z₀ n : ℕ) (q : ℝ≥0∞) :
    MemLp (fun ω => (process p U z₀ (n + 1) ω : ℝ) -
      process p U z₀ n ω * (1 + p (process p U z₀ n ω))) q μ := by
  refine (memLp_process hU p z₀ (n + 1) q).sub (MemLp.of_bound
    ((measurable_from_nat (f := fun k : ℕ => (k : ℝ) * (1 + p k))).comp
      (measurable_process hU p z₀ n)).aestronglyMeasurable
    (∑ k ∈ Finset.range (2 ^ n * z₀ + 1), |(k : ℝ) * (1 + p k)|) (ae_of_all _ fun ω => ?_))
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun k : ℕ => |(k : ℝ) * (1 + p k)|)
    (fun k _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (process_le_two_pow_mul p U z₀ n ω)))

/-- **Mean bound for size-dependent splitting.** Let `U` be an array of independent variables
uniform on `[0, 1]` under a probability measure `μ`, let `v ∈ [0, 1]`, and let `p z ≤ v` for
every `z`. Then for every cycle `n` the population `process p U z₀ n` has mean at most
`z₀ (1 + v) ^ n`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, proof of Theorem 2 (the
comparison `Z_n ≤ Y_n` with the process of constant probability `v`) and Mathematical setup,
Eqs. (3)–(4), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem integral_process_le [IsProbabilityMeasure μ] (hU : IsUniformArray U μ) {p : ℕ → ℝ}
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hpv : ∀ z, p z ≤ v) (z₀ n : ℕ) :
    ∫ ω, (process p U z₀ n ω : ℝ) ∂μ ≤ z₀ * (1 + v) ^ n := by
  have h1v : (0 : ℝ) < 1 + v := by linarith [hv.1]
  have hmean := scaledCount_mean hU hv z₀ n
  unfold scaledCount at hmean
  rw [integral_div, div_eq_iff (pow_ne_zero _ h1v.ne')] at hmean
  rw [← hmean]
  exact integral_mono (integrable_process hU.measurable p z₀ n)
    (integrable_process hU.measurable _ z₀ n) fun ω => by
      exact_mod_cast process_mono U (p := p) (q := fun _ => v) (fun z _ _ => hpv z)
        (le_refl z₀) n ω

/-- **Second moment of the deviation in one cycle.** Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ`, and let `p z ∈ [0, 1]` for every
`z`. Writing `Z n = process p U z₀ n`, the deviation of the next generation from its conditional
mean satisfies `∫ (Z (n + 1) - Z n (1 + p (Z n))) ^ 2 ≤ (∫ Z n) / 4`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, Eqs. (11)–(12) (the
martingale difference `ε_n` and its conditional variance),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem integral_sq_process_succ_sub_le [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {p : ℕ → ℝ} (hp : ∀ z, p z ∈ Icc (0 : ℝ) 1) (z₀ n : ℕ) :
    ∫ ω, ((process p U z₀ (n + 1) ω : ℝ) -
        process p U z₀ n ω * (1 + p (process p U z₀ n ω))) ^ 2 ∂μ ≤
      (∫ ω, (process p U z₀ n ω : ℝ) ∂μ) / 4 := by
  let A : ℕ → Set Ω := fun z => process p U z₀ n ⁻¹' {z}
  have hAp : ∀ z, MeasurableSet[pastSigma U n] (A z) := measurableSet_fiber p z₀ n
  have hAm : ∀ z, MeasurableSet (A z) := fun z => pastSigma_le hU n _ (hAp z)
  have hd : Pairwise fun a b => Disjoint (A a) (A b) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω ha hb => hab ?_
    exact (mem_singleton_iff.1 ha).symm.trans (mem_singleton_iff.1 hb)
  let I := Finset.range (2 ^ n * z₀ + 1)
  have hu : ⋃ z ∈ I, A z = univ := by
    ext ω
    simp only [I, A, mem_iUnion, Finset.mem_range, mem_preimage, mem_singleton_iff, mem_univ,
      iff_true]
    exact ⟨process p U z₀ n ω, Nat.lt_succ_of_le (process_le_two_pow_mul p U z₀ n ω), rfl⟩
  have hE := (memLp_process_succ_sub (μ := μ) hU.measurable p z₀ n 2).integrable_sq
  have hZ := (integrable_process (μ := μ) hU.measurable p z₀ n).div_const 4
  have hrow : ∀ j, Measurable[rowSigma U n] (U n j) := fun j =>
    measurable_coord_of_mem (S := {i : ℕ × ℕ | i.1 = n}) (i := (n, j)) rfl
  rw [← integral_div, ← setIntegral_univ,
    ← setIntegral_univ (f := fun ω => (process p U z₀ n ω : ℝ) / 4), ← hu,
    integral_biUnion_finset I (fun z _ => hAm z) (fun a _ b _ h => hd h)
      (fun _ _ => hE.integrableOn),
    integral_biUnion_finset I (fun z _ => hAm z) (fun a _ b _ h => hd h)
      (fun _ _ => hZ.integrableOn)]
  refine Finset.sum_le_sum fun z _ => ?_
  have h1 : EqOn (fun ω => ((process p U z₀ (n + 1) ω : ℝ) -
      process p U z₀ n ω * (1 + p (process p U z₀ n ω))) ^ 2)
      (fun ω => ((successes p U n z ω : ℝ) - z * p z) ^ 2) (A z) := by
    intro ω hω
    have hz : process p U z₀ n ω = z := mem_singleton_iff.1 hω
    simp only [process, Nat.cast_add, hz]
    ring
  have h2 : EqOn (fun ω => (process p U z₀ n ω : ℝ) / 4) (fun _ => (z : ℝ) / 4) (A z) := by
    intro ω hω
    have hz : process p U z₀ n ω = z := mem_singleton_iff.1 hω
    simp only [hz]
  obtain ⟨hmem, hmean, hvar⟩ := successes_moments hU hp n z
  rw [variance_eq_integral hmem.aemeasurable, hmean] at hvar
  rw [setIntegral_congr_fun (hAm z) h1, setIntegral_congr_fun (hAm z) h2, setIntegral_const,
    smul_eq_mul, integral_row_on_past hU (hAp z)
      (((measurable_successes_cast hrow p z).sub_const _).pow_const 2)]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  exact hvar

/-- **Absolute first moment of the deviation in one cycle.** Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ`, and let `p z ∈ [0, 1]` for every
`z`. Writing `Z n = process p U z₀ n`, the deviation of the next generation from its conditional
mean satisfies `∫ |Z (n + 1) - Z n (1 + p (Z n))| ≤ √((∫ Z n) / 4)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, Eqs. (11)–(12) (the
martingale difference `ε_n` and its conditional variance),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem integral_abs_process_succ_sub_le [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {p : ℕ → ℝ} (hp : ∀ z, p z ∈ Icc (0 : ℝ) 1) (z₀ n : ℕ) :
    ∫ ω, |(process p U z₀ (n + 1) ω : ℝ) -
        process p U z₀ n ω * (1 + p (process p U z₀ n ω))| ∂μ ≤
      √((∫ ω, (process p U z₀ n ω : ℝ) ∂μ) / 4) := by
  have key : ∀ f : Ω → ℝ, MemLp f 2 μ → (∫ ω, |f ω| ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
    intro f hf
    have hf' : MemLp (fun ω => |f ω|) 2 μ := hf.norm
    have h := variance_nonneg (fun ω => |f ω|) μ
    rw [variance_eq_sub hf', sub_nonneg] at h
    change (∫ ω, |f ω| ∂μ) ^ 2 ≤ ∫ ω, |f ω| ^ 2 ∂μ at h
    simp only [sq_abs] at h
    exact h
  exact Real.le_sqrt_of_sq_le ((key _ (memLp_process_succ_sub hU.measurable p z₀ n 2)).trans
    (integral_sq_process_succ_sub_le hU hp z₀ n))

end Moments

section LinearLimitSecondMoments

open scoped ENNReal

private lemma oneRow_square_le [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (n z : ℕ) :
    (∫ ω, ((z : ℝ) + successes (fun _ => v) U n z ω) ^ 2 ∂μ) ≤
      (z * (1 + v)) ^ 2 + z / 4 := by
  let X : ℕ → Ω → ℝ := fun j ω => (Iic v).indicator 1 (U n j ω)
  have hXm : ∀ j, Measurable (X j) := fun j =>
    (measurable_one.indicator measurableSet_Iic).comp (hU.measurable n j)
  have hXbd : ∀ j ω, X j ω ∈ Icc (0 : ℝ) 1 := by
    intro j ω
    simp only [X, Set.indicator_apply, mem_Iic, Pi.one_apply]
    split_ifs <;> simp
  have hX : ∀ j, MemLp (X j) 2 μ := fun j =>
    MemLp.of_bound (hXm j).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hXbd j ω).1]
      exact (hXbd j ω).2)
  have hs : (fun ω => (successes (fun _ : ℕ => v) U n z ω : ℝ)) =
      ∑ j ∈ Finset.range z, X j := by
    funext ω
    rw [successes_cast, Finset.sum_apply]
  have hvsum : Var[∑ j ∈ Finset.range z, X j; μ] ≤ z / 4 := by
    rw [IndepFun.variance_sum (fun j _ => hX j) (fun j _ j' _ hj => ?_)]
    · calc ∑ j ∈ Finset.range z, Var[X j; μ] ≤ ∑ _j ∈ Finset.range z, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun j _ => by
            have := variance_le_sq_of_bounded (μ := μ) (a := 0) (b := 1)
              (ae_of_all _ (hXbd j)) (hXm j).aemeasurable
            norm_num at this ⊢
            linarith
        _ = z / 4 := by simp; ring
    · exact (hU.indep.indepFun (i := (n, j)) (j := (n, j')) (by simp [hj])).comp
        (measurable_one.indicator measurableSet_Iic) (measurable_one.indicator measurableSet_Iic)
  let g : Ω → ℝ := fun ω => (z : ℝ) + successes (fun _ => v) U n z ω
  have hg : MemLp g 2 μ := by
    have hz : (fun _ : Ω => (z : ℝ)) + ∑ j ∈ Finset.range z, X j = g := by
      funext ω
      simpa only [g, Pi.add_apply] using congrArg (fun f : Ω → ℝ => (z : ℝ) + f ω) hs.symm
    rw [← hz]
    exact (memLp_const _).add (memLp_finsetSum' _ fun j _ => hX j)
  have hvg : Var[g; μ] ≤ z / 4 := by
    change Var[fun ω => (z : ℝ) + (successes (fun _ => v) U n z ω : ℝ); μ] ≤ _
    simp_rw [← hs] at hvsum
    rw [variance_const_add (by
      rw [hs]
      exact (memLp_finsetSum' _ fun j _ => hX j).aestronglyMeasurable) _]
    exact hvsum
  have hh := variance_eq_sub hg
  change Var[g; μ] = (∫ ω, g ω ^ 2 ∂μ) - (∫ ω, g ω ∂μ) ^ 2 at hh
  have hm : ∫ ω, g ω ∂μ = z * (1 + v) := row_mean hU hv n z
  rw [hm] at hh
  change (∫ ω, g ω ^ 2 ∂μ) ≤ _
  linarith

private lemma meanSquare_succ_bound [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (z₀ n : ℕ) :
    (∫ ω, scaledCount v U z₀ (n + 1) ω ^ 2 ∂μ) ≤
      (∫ ω, scaledCount v U z₀ n ω ^ 2 ∂μ) + z₀ / (4 * (1 + v) ^ (n + 2)) := by
  let Z := process (fun _ => v) U z₀ n
  let A : ℕ → Set Ω := fun z => Z ⁻¹' {z}
  have hAp : ∀ z, MeasurableSet[pastSigma U n] (A z) := measurableSet_fiber _ _ _
  have hAm : ∀ z, MeasurableSet (A z) := fun z => pastSigma_le hU n _ (hAp z)
  have hd : Pairwise fun a b => Disjoint (A a) (A b) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω ha hb => hab ?_
    exact (mem_singleton_iff.1 ha).symm.trans (mem_singleton_iff.1 hb)
  let I := Finset.range (2 ^ n * z₀ + 1)
  have hu : ⋃ z ∈ I, A z = Set.univ := by
    ext ω
    simp only [I, A, mem_iUnion, Finset.mem_range, mem_preimage, mem_singleton_iff, mem_univ,
      iff_true]
    exact ⟨Z ω, Nat.lt_succ_of_le (process_le_two_pow_mul (fun _ => v) U z₀ n ω), rfl⟩
  let X := scaledCount v U z₀ n
  let Y := scaledCount v U z₀ (n + 1)
  let c := (4 * (1 + v) ^ (n + 2))⁻¹
  let g : Ω → ℝ := fun ω => X ω ^ 2 + X ω * c
  have hs : 0 < 1 + v := by linarith [hv.1]
  have hX : MemLp X 2 μ := scaledCount_memLp hU hv.1 _ _ _
  have hY : MemLp Y 2 μ := scaledCount_memLp hU hv.1 _ _ _
  have hsq : ∀ {f : Ω → ℝ}, MemLp f 2 μ → Integrable (fun ω => f ω ^ 2) μ :=
    fun hf => hf.integrable_sq
  have hi : Integrable g μ := (hsq hX).add ((hX.integrable (by norm_num)).mul_const c)
  have hfinal : (∫ ω, Y ω ^ 2 ∂μ) ≤ ∫ ω, g ω ∂μ := by
    rw [← setIntegral_univ, ← setIntegral_univ (f := g), ← hu,
      integral_biUnion_finset I (fun z _ => hAm z) (fun a _ b _ h => hd h)
        (fun _ _ => (hsq hY).integrableOn),
      integral_biUnion_finset I (fun z _ => hAm z) (fun a _ b _ h => hd h)
        (fun _ _ => hi.integrableOn)]
    apply Finset.sum_le_sum
    intro z _
    let R : Ω → ℝ := fun ω => (z : ℝ) + successes (fun _ => v) U n z ω
    have hy : EqOn (fun ω => Y ω ^ 2) (fun ω => R ω ^ 2 / ((1 + v) ^ (n + 1)) ^ 2) (A z) := by
      intro ω hω
      have hz : Z ω = z := mem_singleton_iff.1 hω
      simp only [Y, scaledCount, process, Nat.cast_add, div_pow]
      change ((Z ω : ℝ) + successes (fun _ => v) U n (Z ω) ω) ^ 2 / _ = _
      rw [hz]
    have hx : EqOn g
        (fun _ => ((z : ℝ) / (1 + v) ^ n) ^ 2 + ((z : ℝ) / (1 + v) ^ n) * c) (A z) := by
      intro ω hω
      have hz : Z ω = z := mem_singleton_iff.1 hω
      simp only [g, X, scaledCount]
      change ((Z ω : ℝ) / _) ^ 2 + ((Z ω : ℝ) / _) * c = _
      rw [hz]
    rw [setIntegral_congr_fun (hAm z) hy, setIntegral_congr_fun (hAm z) hx, setIntegral_const,
      smul_eq_mul, integral_row_on_past hU (hAp z) (((oneRow_meas v n z).pow_const 2).div_const _),
      integral_div]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    calc (∫ ω, R ω ^ 2 ∂μ) / ((1 + v) ^ (n + 1)) ^ 2 ≤
        ((z * (1 + v)) ^ 2 + z / 4) / ((1 + v) ^ (n + 1)) ^ 2 :=
          div_le_div_of_nonneg_right (oneRow_square_le hU hv _ _) (by positivity)
      _ = ((z : ℝ) / (1 + v) ^ n) ^ 2 + ((z : ℝ) / (1 + v) ^ n) * c := by
          unfold c
          rw [show n + 2 = (n + 1) + 1 by omega]
          rw [pow_succ (1 + v) (n + 1), pow_succ (1 + v) n]
          field_simp [ne_of_gt hs, pow_ne_zero _ (ne_of_gt hs)]
  calc (∫ ω, Y ω ^ 2 ∂μ) ≤ ∫ ω, g ω ∂μ := hfinal
    _ = (∫ ω, X ω ^ 2 ∂μ) + z₀ / (4 * (1 + v) ^ (n + 2)) := by
      rw [integral_add (hsq hX) ((hX.integrable (by norm_num)).mul_const c), integral_mul_const,
        scaledCount_mean hU hv z₀ n, div_eq_mul_inv]

private lemma meanSquare_uniform_bound [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (z₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (∫ ω, scaledCount v U z₀ n ω ^ 2 ∂μ) ≤ C := by
  let C₀ := (z₀ : ℝ) / (4 * v * (1 + v))
  have hC : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hb : 1 < 1 + v := by linarith
  have hb0 : 0 < 1 + v := by linarith
  refine ⟨(z₀ : ℝ) ^ 2 + C₀, by positivity, fun n => ?_⟩
  have key : ∀ k, (∫ ω, scaledCount v U z₀ k ω ^ 2 ∂μ) ≤
      (z₀ : ℝ) ^ 2 + C₀ * (1 - ((1 + v) ^ k)⁻¹) := by
    intro k
    induction k with
    | zero => simp [scaledCount, process]
    | succ k ih =>
      apply (meanSquare_succ_bound hU ⟨hv.le, hv₁⟩ z₀ k).trans
      refine (add_le_add ih le_rfl).trans_eq ?_
      unfold C₀
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (1 + v) (k + 1), pow_succ (1 + v) k]
      field_simp [hv.ne', hb0.ne', pow_ne_zero _ hb0.ne']
      ring
  apply (key n).trans
  have hInv : 0 ≤ ((1 + v) ^ n)⁻¹ := by positivity
  have hInside : 1 - ((1 + v) ^ n)⁻¹ ≤ 1 := sub_le_self _ hInv
  linarith [mul_le_mul_of_nonneg_left hInside hC]

end LinearLimitSecondMoments

section LinearLimitConvergence

open scoped ENNReal

private lemma scaledCount_l2_sup_lt_top [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (z₀ : ℕ) :
    (⨆ n, eLpNorm (scaledCount v U z₀ n) 2 μ) < ∞ := by
  obtain ⟨C, _, hC⟩ := meanSquare_uniform_bound hU hv hv₁ z₀
  apply lt_of_le_of_lt (b := ENNReal.ofReal C ^ (1 / 2 : ℝ)) _ (by finiteness)
  apply iSup_le
  intro n
  let X := scaledCount v U z₀ n
  have hX : MemLp X 2 μ := scaledCount_memLp hU hv.le z₀ n 2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hX.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  -- All values of the normalized count are non-negative.
  simp_rw [ENNReal.rpow_two]
  calc ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ = ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ := by
        apply lintegral_congr
        intro ω
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (scaledCount_nonneg hv.le z₀ n ω),
          ENNReal.ofReal_pow (scaledCount_nonneg hv.le z₀ n ω)]
    _ = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hX.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC n)

private lemma scaledCount_uniformIntegrable [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (z₀ : ℕ) :
    UniformIntegrable (scaledCount v U z₀) 1 μ := by
  obtain ⟨C, hC0, hC⟩ := meanSquare_uniform_bound hU hv hv₁ z₀
  have hX : ∀ n, MemLp (scaledCount v U z₀ n) 2 μ := fun n => scaledCount_memLp hU hv.le z₀ n 2
  apply uniformIntegrable_of le_rfl (by norm_num) (fun n => (hX n).aestronglyMeasurable)
  intro ε hε
  by_cases hεt : ε = ∞
  · subst ε
    exact ⟨0, fun _ => le_top⟩
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  let K : NNReal := ⟨C / ε.toReal + 1, by positivity⟩
  have hK : 0 < (K : ℝ) := by
    change 0 < C / ε.toReal + 1
    exact add_pos_of_nonneg_of_pos (div_nonneg hC0 hε'.le) zero_lt_one
  refine ⟨K, fun n => ?_⟩
  let X := scaledCount v U z₀ n
  let A : Set Ω := {ω | K ≤ ‖X ω‖₊}
  have hm : Measurable X := (scaledCount_measurable_past v z₀ n).mono (pastSigma_le hU n) le_rfl
  have hA : MeasurableSet A := measurableSet_le (measurable_const (a := K)) hm.nnNorm
  have hi : Integrable (A.indicator X) μ := ((hX n).integrable (by norm_num)).indicator hA
  change eLpNorm (A.indicator X) 1 μ ≤ ε
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi, ← ENNReal.ofReal_toReal hεt]
  apply ENNReal.ofReal_le_ofReal
  calc (∫ ω, ‖A.indicator X ω‖ ∂μ) ≤ ∫ ω, X ω ^ 2 / (K : ℝ) ∂μ := by
        apply integral_mono hi.norm ((hX n).integrable_sq.div_const _)
        intro ω
        change ‖A.indicator X ω‖ ≤ X ω ^ 2 / (K : ℝ)
        have hpos : 0 ≤ X ω := scaledCount_nonneg hv.le z₀ n ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg hpos, le_div_iff₀ hK]
          have hle : (K : ℝ) ≤ X ω := by
            change K ≤ ‖X ω‖₊ at hω
            simpa [Real.norm_eq_abs, abs_of_nonneg hpos] using (show (K : ℝ) ≤ (‖X ω‖₊ : ℝ) from hω)
          nlinarith only [mul_le_mul_of_nonneg_right hle hpos]
        · rw [Set.indicator_of_notMem hω, norm_zero]
          positivity
    _ ≤ C / (K : ℝ) := by rw [integral_div]; exact div_le_div_of_nonneg_right (hC n) hK.le
    _ ≤ ε.toReal := by
      rw [div_le_iff₀ hK]
      change C ≤ ε.toReal * (C / ε.toReal + 1)
      rw [mul_add, mul_div_cancel₀ _ hε'.ne']; linarith

private lemma linearLimit_facts [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (z₀ : ℕ) :
    MemLp (linearLimit v U z₀) 2 μ ∧ (∫ ω, linearLimit v U z₀ ω ∂μ) = z₀ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => scaledCount v U z₀ n ω) atTop (𝓝 (linearLimit v U z₀ ω))) := by
  let f := scaledCount v U z₀
  let ℱ := rowFiltration hU
  let Y := ℱ.limitProcess f μ
  have hm : Martingale f ℱ μ := scaledCount_martingale hU ⟨hv.le, hv₁⟩ z₀
  have hUi : UniformIntegrable f 1 μ := scaledCount_uniformIntegrable hU hv hv₁ z₀
  have hY : MemLp Y 2 μ :=
    hm.submartingale.memLp_limitProcess (scaledCount_l2_sup_lt_top hU hv hv₁ z₀)
  have hAe : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (Y ω)) :=
    hm.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hUi
  have hEq : linearLimit v U z₀ =ᵐ[μ] Y := hAe.mono fun _ hω => hω.limUnder_eq
  refine ⟨hY.ae_eq hEq.symm, ?_, ?_⟩
  · rw [integral_congr_ae hEq]
    have hT : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, Y ω ∂μ)) :=
      tendsto_integral_of_L1' Y (Eventually.of_forall hm.integrable)
        (hm.submartingale.tendsto_eLpNorm_one_limitProcess hUi)
    have hconst : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (z₀ : ℝ)) := by
      simp only [f, scaledCount_mean hU ⟨hv.le, hv₁⟩]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hT hconst
  · filter_upwards [hAe, hEq] with ω hT hEqω
    simpa only [hEqω] using hT

/-- **Square integrability of the normalized limit.** Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ`, and let `0 < v ≤ 1`. Then
`linearLimit v U z₀` satisfies `MemLp · 2 μ`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eqs. (3)–(4),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem memLp_linearLimit [IsProbabilityMeasure μ] (hU : IsUniformArray U μ) {v : ℝ}
    (hv : 0 < v) (hv₁ : v ≤ 1) (z₀ : ℕ) : MemLp (linearLimit v U z₀) 2 μ :=
  (linearLimit_facts hU hv hv₁ z₀).1

/-- **Almost sure convergence of the normalized constant-probability process.** Let `U` be an
array of independent variables uniform on `[0, 1]` under a probability measure `μ`, and let
`0 < v ≤ 1`. Then almost surely `process (fun _ ↦ v) U z₀ n / (1 + v) ^ n` converges to
`linearLimit v U z₀` as `n → ∞`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eqs. (3)–(4),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem ae_tendsto_linearLimit [IsProbabilityMeasure μ] (hU : IsUniformArray U μ) {v : ℝ}
    (hv : 0 < v) (hv₁ : v ≤ 1) (z₀ : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (process (fun _ => v) U z₀ n ω : ℝ) / (1 + v) ^ n) atTop
      (𝓝 (linearLimit v U z₀ ω)) :=
  (linearLimit_facts hU hv hv₁ z₀).2.2

/-- **`L¹` convergence of the normalized constant-probability process.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, and let `0 < v ≤ 1`.
Then `∫ |process (fun _ ↦ v) U z₀ n / (1 + v) ^ n - linearLimit v U z₀| ∂μ` tends to `0` as
`n → ∞`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eqs. (3)–(4),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem tendsto_integral_abs_sub_linearLimit [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (z₀ : ℕ) :
    Tendsto (fun n => ∫ ω, |(process (fun _ => v) U z₀ n ω : ℝ) / (1 + v) ^ n -
      linearLimit v U z₀ ω| ∂μ) atTop (𝓝 0) := by
  have hm := scaledCount_martingale hU ⟨hv.le, hv₁⟩ z₀
  have hUi := scaledCount_uniformIntegrable hU hv hv₁ z₀
  have hEq : linearLimit v U z₀ =ᵐ[μ] (rowFiltration hU).limitProcess (scaledCount v U z₀) μ :=
    (hm.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hUi).mono
      fun _ hω => hω.limUnder_eq
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hm.submartingale.tendsto_eLpNorm_one_limitProcess hUi)
  rw [ENNReal.toReal_zero] at hlim
  refine hlim.congr fun n => ?_
  have hae : scaledCount v U z₀ n - (rowFiltration hU).limitProcess (scaledCount v U z₀) μ =ᵐ[μ]
      fun ω => scaledCount v U z₀ n ω - linearLimit v U z₀ ω :=
    hEq.mono fun ω hω => by simp only [Pi.sub_apply, hω]
  have hmeas : AEStronglyMeasurable
      (fun ω => scaledCount v U z₀ n ω - linearLimit v U z₀ ω) μ :=
    (scaledCount_memLp hU hv.le z₀ n 2).aestronglyMeasurable.sub
      (memLp_linearLimit hU hv hv₁ z₀).aestronglyMeasurable
  change (eLpNorm (scaledCount v U z₀ n -
    (rowFiltration hU).limitProcess (scaledCount v U z₀) μ) 1 μ).toReal = _
  rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm hmeas,
    ← integral_norm_eq_lintegral_eNorm hmeas]
  rfl

/-- **Nonnegativity of the normalized limit.** Let `U` be an array of independent variables
uniform on `[0, 1]` under a probability measure `μ`, and let `0 < v ≤ 1`. Then
`0 ≤ linearLimit v U z₀` almost surely.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eqs. (3)–(4),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem linearLimit_nonneg [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (z₀ : ℕ) : 0 ≤ᵐ[μ] linearLimit v U z₀ :=
  (linearLimit_facts hU hv hv₁ z₀).2.2.mono fun ω h =>
    le_of_tendsto_of_tendsto' tendsto_const_nhds h fun n => scaledCount_nonneg hv.le z₀ n ω

end LinearLimitConvergence

section LinearLimitLaws

open scoped ENNReal

private def splitGen (v : ℝ) (s : ℂ) : ℂ := (1 - (v : ℂ)) * s + (v : ℂ) * s ^ 2

omit [MeasurableSpace Ω] in
private lemma successes_cast_fin (v : ℝ) (n z : ℕ) (ω : Ω) :
    z + successes (fun _ => v) U n z ω = ∑ j : Fin z, (if U n j ω ≤ v then 2 else 1 : ℕ) := by
  classical
  have h : ∀ j : Fin z, (if U n j ω ≤ v then 2 else 1 : ℕ) =
      1 + (if U n j ω ≤ v then 1 else 0) := fun j => by split_ifs <;> rfl
  calc z + successes (fun _ => v) U n z ω =
      z + ∑ j ∈ Finset.range z, (if U n j ω ≤ v then 1 else 0 : ℕ) := by
        simp [successes, Finset.sum_boole]
    _ = ∑ j ∈ Finset.range z, (1 + (if U n j ω ≤ v then 1 else 0 : ℕ)) := by
      simp [Finset.sum_add_distrib]
    _ = ∑ j : Fin z, (1 + (if U n j ω ≤ v then 1 else 0 : ℕ)) :=
      (Fin.sum_univ_eq_sum_range (fun j => 1 + (if U n j ω ≤ v then 1 else 0 : ℕ)) z).symm
    _ = _ := Finset.sum_congr rfl fun j _ => (h j).symm

private lemma row_integral_pow [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (n z : ℕ) (s : ℂ) :
    ∫ ω, s ^ (z + successes (fun _ => v) U n z ω) ∂μ = splitGen v s ^ z := by
  let F : ℝ → ℂ := fun x => if x ≤ v then s ^ 2 else s
  have hF : Measurable F := measurable_const.piecewise measurableSet_Iic measurable_const
  have hi : iIndepFun (fun j : Fin z => U n j) μ :=
    hU.indep.precomp (g := fun j : Fin z => (n, (j : ℕ)))
      (fun a b e => Fin.ext (congrArg Prod.snd e))
  have hrow : ∀ ω, s ^ (z + successes (fun _ => v) U n z ω) = ∏ j : Fin z, F (U n j ω) := by
    intro ω
    rw [successes_cast_fin, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : U n j ω ≤ v <;> simp [F, hj]
  have hterm : ∀ j : Fin z, (∫ ω, F (U n j ω) ∂μ) = splitGen v s := by
    intro j
    let A : Set Ω := U n j ⁻¹' Iic v
    have hA : MeasurableSet A := (hU.measurable _ _) measurableSet_Iic
    have hFcomp : (fun ω => F (U n j ω)) = A.indicator (fun _ => s ^ 2 - s) + fun _ => s := by
      funext ω
      by_cases hω : U n j ω ≤ v <;> simp [A, F, hω]
    have hMass : μ.real A = v := by
      rw [measureReal_def]
      exact (congrArg ENNReal.toReal (hU.measure_le n j hv.2)).trans (ENNReal.toReal_ofReal hv.1)
    rw [hFcomp]
    change (∫ ω, A.indicator (fun _ => s ^ 2 - s) ω + s ∂μ) = _
    rw [integral_add ((integrable_const _).indicator hA) (integrable_const _),
      integral_indicator_const _ hA, hMass, integral_const, probReal_univ, one_smul,
      Complex.real_smul]
    unfold splitGen
    ring
  simp_rw [hrow]
  rw [hi.integral_fun_prod_comp (fun j => (hU.measurable n j).aemeasurable)
    (fun _ => hF.aestronglyMeasurable)]
  simp [hterm]

private lemma count_pow_integrable [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    (v : ℝ) (z₀ n : ℕ) (s : ℂ) :
    Integrable (fun ω => s ^ (process (fun _ => v) U z₀ n ω)) μ := by
  have hm : Measurable (process (fun _ => v) U z₀ n) :=
    (count_measurable_past _ z₀ n).mono (pastSigma_le hU n) le_rfl
  have hp : Measurable (fun ω => s ^ (process (fun _ => v) U z₀ n ω)) :=
    (measurable_from_nat (f := fun k => s ^ k)).comp hm
  apply (MemLp.of_bound (p := 1) hp.aestronglyMeasurable
    (max ‖s‖ 1 ^ (2 ^ n * z₀)) (ae_of_all _ fun ω => ?_)).integrable le_rfl
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _).trans <|
    pow_le_pow_right₀ (le_max_right _ _) (process_le_two_pow_mul _ _ _ _ _)

private lemma count_integral_pow_succ [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (z₀ n : ℕ) (s : ℂ) :
    ∫ ω, s ^ (process (fun _ => v) U z₀ (n + 1) ω) ∂μ =
      ∫ ω, splitGen v s ^ (process (fun _ => v) U z₀ n ω) ∂μ := by
  let Z := process (fun _ => v) U z₀ n
  let A : ℕ → Set Ω := fun z => Z ⁻¹' {z}
  have hAp : ∀ z, MeasurableSet[pastSigma U n] (A z) := measurableSet_fiber _ _ _
  have hAm : ∀ z, MeasurableSet (A z) := fun z => pastSigma_le hU n _ (hAp z)
  have hd : Pairwise fun a b => Disjoint (A a) (A b) := by
    intro a b hab
    exact Set.disjoint_left.2 fun _ ha hb =>
      hab ((mem_singleton_iff.1 ha).symm.trans (mem_singleton_iff.1 hb))
  have hu : ⋃ z, A z = Set.univ := by
    ext ω
    simp only [mem_iUnion, mem_preimage, mem_singleton_iff, A, mem_univ, iff_true]
    exact ⟨Z ω, rfl⟩
  let F : Ω → ℂ := fun ω => s ^ process (fun _ => v) U z₀ (n + 1) ω
  let G : Ω → ℂ := fun ω => splitGen v s ^ Z ω
  change (∫ ω, F ω ∂μ) = ∫ ω, G ω ∂μ
  rw [← setIntegral_univ, ← setIntegral_univ (f := G), ← hu,
    integral_iUnion hAm hd (count_pow_integrable hU v z₀ (n + 1) s).integrableOn,
    integral_iUnion hAm hd (count_pow_integrable hU v z₀ n (splitGen v s)).integrableOn]
  congr 1
  funext z
  have hF : EqOn F (fun ω => s ^ (z + successes (fun _ => v) U n z ω)) (A z) := by
    intro ω hω
    have hz : Z ω = z := mem_singleton_iff.1 hω
    change s ^ (Z ω + successes _ U n (Z ω) ω) = _
    rw [hz]
  have hG : EqOn G (fun _ => splitGen v s ^ z) (A z) := by
    intro ω hω
    have hz : Z ω = z := mem_singleton_iff.1 hω
    simp [G, hz]
  have hrow : Measurable[rowSigma U n]
      (fun ω => s ^ (z + successes (fun _ => v) U n z ω)) := by
    let Y : Ω → ℕ := fun ω => z + successes (fun _ => v) U n z ω
    have hm : Measurable[rowSigma U n] Y := by
      rw [measurable_iff_comap_le]
      intro t ht
      change ∃ A : Set ℕ, MeasurableSet A ∧ Y ⁻¹' A = t at ht
      obtain ⟨A, _, rfl⟩ := ht
      have hIm : MeasurableSet ((fun k : ℕ => (k : ℝ)) '' A) :=
        (A.to_countable.image _).measurableSet
      have he : Y ⁻¹' A = (fun ω => (Y ω : ℝ)) ⁻¹' ((fun k : ℕ => (k : ℝ)) '' A) := by
        ext ω
        simp only [mem_preimage, mem_image, Nat.cast_inj]
        exact ⟨fun hω => ⟨_, hω, rfl⟩, fun ⟨a, ha, e⟩ => e ▸ ha⟩
      rw [he]
      apply (oneRow_meas (U := U) v n z) at hIm
      simpa only [Y, Nat.cast_add] using hIm
    exact (measurable_from_nat (f := fun k => s ^ k)).comp hm
  rw [setIntegral_congr_fun (hAm z) hF, setIntegral_congr_fun (hAm z) hG,
    integral_row_on_past hU (hAp z) hrow, row_integral_pow hU hv,
    setIntegral_const, Complex.real_smul]
  rfl

private lemma count_integral_pow [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (z₀ n : ℕ) (s : ℂ) :
    ∫ ω, s ^ (process (fun _ => v) U z₀ n ω) ∂μ = ((splitGen v)^[n] s) ^ z₀ := by
  induction n generalizing s with
  | zero => simp [process, integral_const, probReal_univ]
  | succ n ih => rw [count_integral_pow_succ hU hv, ih, Function.iterate_succ_apply]

private noncomputable def countCharBase (v : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((↑(t / (1 + v) ^ n) : ℂ) * Complex.I)

private lemma charFun_count [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (z₀ n : ℕ) (t : ℝ) :
    charFun (μ.map (scaledCount v U z₀ n)) t = ((splitGen v)^[n] (countCharBase v n t)) ^ z₀ := by
  rw [charFun_apply_real, integral_map (scaledCount_memLp hU hv.1 z₀ n 2).aemeasurable
    (by fun_prop)]
  convert count_integral_pow hU hv z₀ n (countCharBase v n t) using 2
  funext ω
  simp only [countCharBase, scaledCount, ← Complex.exp_nat_mul,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_one]
  congr 1
  ring

private lemma charFun_count_tendsto [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (z₀ : ℕ) (t : ℝ) :
    Tendsto (fun n => charFun (μ.map (scaledCount v U z₀ n)) t) atTop
      (𝓝 (charFun (μ.map (linearLimit v U z₀)) t)) := by
  have h := linearLimit_facts hU hv hv₁ z₀
  have hX := fun n => scaledCount_memLp hU hv.le z₀ n 2
  have ht := tendstoInMeasure_of_tendsto_ae (fun n => (hX n).aestronglyMeasurable) h.2.2
  exact (ht.tendstoInDistribution_of_aemeasurable (fun n => (hX n).aemeasurable)
    h.1.aemeasurable).tendsto_charFun t

private lemma charFun_limit_add [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (r s : ℕ) (t : ℝ) :
    charFun (μ.map (linearLimit v U (r + s))) t =
      charFun (μ.map (linearLimit v U r)) t * charFun (μ.map (linearLimit v U s)) t := by
  apply tendsto_nhds_unique (charFun_count_tendsto hU hv hv₁ (r + s) t)
  convert (charFun_count_tendsto hU hv hv₁ r t).mul (charFun_count_tendsto hU hv hv₁ s t) using 1
  funext n
  simp only [charFun_count hU ⟨hv.le, hv₁⟩, pow_add]

private lemma charFun_limit_one [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (t : ℝ) :
    charFun (μ.map (linearLimit v U 1)) ((1 + v) * t) =
      splitGen v (charFun (μ.map (linearLimit v U 1)) t) := by
  have ha : 1 + v ≠ 0 := by linarith
  have h := charFun_count_tendsto hU hv hv₁ 1
  have hC : Continuous (splitGen v) := by unfold splitGen; fun_prop
  apply tendsto_nhds_unique ((h ((1 + v) * t)).comp (tendsto_add_atTop_nat 1))
  convert (hC.continuousAt.tendsto.comp (h t)) using 1
  funext n
  have hbase : countCharBase v (n + 1) ((1 + v) * t) = countCharBase v n t := by
    unfold countCharBase
    congr 3
    rw [pow_succ, mul_comm (1 + v) t, mul_div_mul_right _ _ ha]
  simp only [Function.comp_apply, charFun_count hU ⟨hv.le, hv₁⟩, hbase, pow_one,
    Function.iterate_succ_apply']

end LinearLimitLaws

section LinearLimitAtoms

open scoped ENNReal

private lemma limitLaw_distrib_add [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (r s : ℕ) :
    μ.map (linearLimit v U (r + s)) = μ.map (linearLimit v U r) ∗ μ.map (linearLimit v U s) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv]
  exact charFun_limit_add hU hv hv₁ r s t

/-- **Exponential moments of the linear replication limit.** Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ` and `0 < v ≤ 1`. For every real `t`
and every initial number `z₀`,
`∫ exp (t linearLimit v U z₀) dμ = (∫ exp (t linearLimit v U 1) dμ) ^ z₀`. Both sides are Bochner
integrals, which are `0` for a non-integrable function, and the identity holds in that case too.

Source: derived here from the law of `linearLimit v U (r + s)`, the convolution of the laws of
`linearLimit v U r` and `linearLimit v U s`. It is the exponential-moment form of the display
`W(Z₀) = ∑_{i=1}^{Z₀} W_i` after Eq. (4) of P. Chigansky, P. Jagers and F. C. Klebaner, "What can
be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695,
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem integral_exp_mul_linearLimit [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (t : ℝ) (z₀ : ℕ) :
    ∫ ω, Real.exp (t * linearLimit v U z₀ ω) ∂μ =
      (∫ ω, Real.exp (t * linearLimit v U 1 ω) ∂μ) ^ z₀ := by
  have hm : ∀ z, AEMeasurable (linearLimit v U z) μ := fun z =>
    (linearLimit_facts hU hv hv₁ z).1.aemeasurable
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (t * x)) := by fun_prop
  have hInt : ∀ z, ∫ ω, Real.exp (t * linearLimit v U z ω) ∂μ =
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * linearLimit v U z ω)) ∂μ).toReal := fun z =>
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      ((by fun_prop : Measurable fun x : ℝ => Real.exp (t * x)).comp_aemeasurable
        (hm z)).aestronglyMeasurable
  rw [hInt, hInt, ← ENNReal.toReal_pow]
  congr 1
  induction z₀ with
  | zero =>
    have hp : ∀ n ω, process (fun _ => v) U 0 n ω = 0 := by
      intro n ω
      induction n with
      | zero => rfl
      | succ n ih => simp [process, ih, successes]
    have h0 : ∀ ω, linearLimit v U 0 ω = 0 := by
      intro ω
      unfold linearLimit
      simp only [hp, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds.limUnder_eq
    simp [h0]
  | succ z ih =>
    rw [← lintegral_map' hf.aemeasurable (hm _), limitLaw_distrib_add hU hv hv₁ z 1,
      Measure.lintegral_conv hf]
    simp_rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [lintegral_const_mul _ hf]
    rw [lintegral_mul_const _ hf, lintegral_map' hf.aemeasurable (hm _),
      lintegral_map' hf.aemeasurable (hm _), ih, pow_succ]

private lemma limitLaw_stretch [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) :
    (μ.map (linearLimit v U 1)).map (fun x => (1 + v) * x) =
      ENNReal.ofReal (1 - v) • μ.map (linearLimit v U 1) +
        ENNReal.ofReal v • (μ.map (linearLimit v U 1) ∗ μ.map (linearLimit v U 1)) := by
  let ν := μ.map (linearLimit v U 1)
  change ν.map (fun x => (1 + v) * x) = ENNReal.ofReal (1 - v) • ν + ENNReal.ofReal v • (ν ∗ ν)
  have hν : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have h₁ : IsFiniteMeasure (ENNReal.ofReal (1 - v) • ν) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have h₂ : IsFiniteMeasure (ENNReal.ofReal v • (ν ∗ ν)) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_mul, charFun_limit_one hU hv hv₁]
  have hi (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * x * Complex.I)) ρ :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all _ fun x => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]; simp)
  have rhs : charFun (ENNReal.ofReal (1 - v) • ν + ENNReal.ofReal v • (ν ∗ ν)) t =
      (1 - (v : ℂ)) * charFun ν t + (v : ℂ) * charFun ν t ^ 2 := by
    rw [charFun_apply_real, integral_add_measure (hi _) (hi _), integral_smul_measure,
      integral_smul_measure, Complex.real_smul, Complex.real_smul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hv₁), ENNReal.toReal_ofReal hv.le,
      ← charFun_apply_real, ← charFun_apply_real, charFun_conv, Complex.ofReal_sub,
      Complex.ofReal_one, pow_two]
  rw [rhs]
  rfl

private lemma conv_singleton_formula (ρ σ : Measure ℝ) [IsFiniteMeasure σ] (x : ℝ) :
    (ρ ∗ σ) {x} = ∫⁻ y, σ {x - y} ∂ρ := by
  rw [← lintegral_indicator_one (measurableSet_singleton x)]
  rw [Measure.lintegral_conv (μ := ρ) (ν := σ)
    (f := ({x} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞))
    (measurable_one.indicator (measurableSet_singleton x))]
  apply lintegral_congr
  intro y
  rw [← lintegral_indicator_one (measurableSet_singleton (x - y))]
  apply lintegral_congr
  intro z
  have he : y + z = x ↔ z = x - y := by constructor <;> intro h <;> linarith
  simp [Set.indicator_apply, he]

private lemma negative_singleton_zero (ν : Measure ℝ) (h : ∀ᵐ x ∂ν, 0 ≤ x)
    {x : ℝ} (hx : x < 0) : ν {x} = 0 := by
  apply measure_mono_null _ (ae_iff.mp h)
  intro y hy
  change ¬0 ≤ y
  rwa [mem_singleton_iff.1 hy, not_le]

private lemma selfConv_at_zero (ν : Measure ℝ) [IsFiniteMeasure ν] (h : ∀ᵐ x ∂ν, 0 ≤ x) :
    (ν ∗ ν) {0} = ν {0} * ν {0} := by
  rw [conv_singleton_formula]
  have he : (fun y : ℝ => ν {0 - y}) =ᵐ[ν]
      ({0} : Set ℝ).indicator (fun _ => ν {0}) := by
    filter_upwards [h] with y hy
    by_cases h0 : y = 0
    · subst y; simp
    · have hneg : 0 - y < 0 := by linarith [lt_of_le_of_ne hy (Ne.symm h0)]
      rw [Set.indicator_of_notMem (by simpa using h0), negative_singleton_zero ν h hneg]
  rw [lintegral_congr_ae he, lintegral_indicator (measurableSet_singleton (0 : ℝ)),
    lintegral_const, Measure.restrict_apply_univ]

private lemma limitLaw_one_atom_eq [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (x : ℝ) :
    let ν := μ.map (linearLimit v U 1)
    ν.real {x} = (1 - v) * ν.real {(1 + v) * x} + v * (ν ∗ ν).real {(1 + v) * x} := by
  let ν := μ.map (linearLimit v U 1)
  have hscale := congrArg (fun ρ : Measure ℝ => ρ {(1 + v) * x}) (limitLaw_stretch hU hv hv₁)
  have hpre : (fun y => (1 + v) * y) ⁻¹' {(1 + v) * x} = {x} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    exact mul_right_inj' (by linarith)
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), hpre, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hscale
  have hR := congrArg ENNReal.toReal hscale
  change (ν {x}).toReal = (ENNReal.ofReal (1 - v) * ν {(1 + v) * x} +
    ENNReal.ofReal v * (ν ∗ ν) {(1 + v) * x}).toReal at hR
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hv₁), ENNReal.toReal_ofReal hv.le] at hR
  exact hR

private lemma finite_large_atoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] {c : ℝ≥0∞} (hc : 0 < c) :
    {x | c ≤ ν {x}}.Finite := by
  classical
  by_contra h
  let t : Set α := {x | c ≤ ν {x}}
  have hi : t.Infinite := h
  let f : ℕ ↪ t := hi.natEmbedding
  let E : ℕ → Set α := fun n => {(f n : α)}
  have hd : Pairwise fun n m => Disjoint (E n) (E m) := by
    intro n m hnm
    apply Set.disjoint_singleton.2
    exact fun e => hnm (f.injective (Subtype.ext e))
  have ht := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint (μ := ν)
    (fun n => (measurableSet_singleton (f n : α)).nullMeasurableSet) hd
  have hle (n : ℕ) : c ≤ ν (⋃ i ≥ n, E i) :=
    (f n).property.trans (measure_mono
      (subset_iUnion_of_subset n (subset_iUnion_of_subset le_rfl subset_rfl)))
  exact hc.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle)

private lemma noAtoms_of_binary_fixed_law (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {v : ℝ} (hv : 0 < v) (hv₁ : v < 1) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hνnd : ν {0} ≠ 1)
    (hstep : ∀ x : ℝ,
      ν.real {x} = (1 - v) * ν.real {(1 + v) * x} + v * (ν ∗ ν).real {(1 + v) * x}) :
    ∀ x : ℝ, ν {x} = 0 := by
  classical
  have hzero : ν {0} = 0 := by
    have h0 := hstep 0
    simp only [mul_zero, measureReal_def, selfConv_at_zero ν hν, ENNReal.toReal_mul] at h0
    let p := (ν {0}).toReal
    change p = (1 - v) * p + v * (p * p) at h0
    have ha : v * p * (1 - p) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp ha with hp | hp
    · rcases mul_eq_zero.mp hp with hv' | hzero
      · exact (hv.ne' hv').elim
      · have key := ENNReal.ofReal_toReal (measure_ne_top ν ({0} : Set ℝ))
        change ENNReal.ofReal p = _ at key
        simpa only [hzero, ENNReal.ofReal_zero] using key.symm
    · have he : p = 1 := by linarith
      have key := ENNReal.ofReal_toReal (measure_ne_top ν ({0} : Set ℝ))
      change ENNReal.ofReal p = _ at key
      rw [he, ENNReal.ofReal_one] at key
      exact (hνnd key.symm).elim
  intro x
  by_contra hx
  let T : Set ℝ := {y | ν {x} ≤ ν {y}}
  have hT : T.Finite := finite_large_atoms ν (pos_iff_ne_zero.mpr hx)
  have hxT : x ∈ T := show ν {x} ≤ ν {x} from le_rfl
  obtain ⟨a, ha, haMax⟩ := hT.toFinset.exists_max_image (fun y => ν {y})
    ⟨x, hT.mem_toFinset.2 hxT⟩
  have hm : ∀ y : ℝ, ν {y} ≤ ν {a} := by
    intro y
    by_cases hy : y ∈ T
    · exact haMax y (hT.mem_toFinset.2 hy)
    · exact (le_of_not_ge hy).trans (hT.mem_toFinset.1 ha)
  let S : Set ℝ := {y | ν {y} = ν {a}}
  have hS : S.Finite := hT.subset fun y hy => by
    change ν {x} ≤ ν {y}
    rw [show ν {y} = ν {a} from hy]
    exact hT.mem_toFinset.1 ha
  obtain ⟨b, hb, hbMax⟩ := hS.toFinset.exists_max_image id ⟨a, hS.mem_toFinset.2 rfl⟩
  have hbMass : ν {b} = ν {a} := hS.mem_toFinset.1 hb
  have hmass : ν {b} ≠ 0 := ne_of_gt ((pos_iff_ne_zero.2 hx).trans_le (hbMass ▸ hm x))
  have hbPos : 0 < b := by
    rcases lt_trichotomy b 0 with hneg | heq | hp
    · exact (hmass (negative_singleton_zero ν hν hneg)).elim
    · exact (hmass (heq.symm ▸ hzero)).elim
    · exact hp
  have hc (y : ℝ) : (ν ∗ ν) {y} ≤ ν {a} := by
    rw [conv_singleton_formula]
    calc (∫⁻ w, ν {y - w} ∂ν) ≤ ∫⁻ _, ν {a} ∂ν := lintegral_mono fun w => hm _
      _ = ν {a} := by simp
  have hstepb := hstep b
  have hA : ν.real {(1 + v) * b} ≤ ν.real {a} :=
    ENNReal.toReal_mono (measure_ne_top ν _) (hm _)
  have hB : (ν ∗ ν).real {(1 + v) * b} ≤ ν.real {a} :=
    ENNReal.toReal_mono (measure_ne_top ν _) (hc _)
  change (ν {b}).toReal = _ at hstepb
  rw [hbMass] at hstepb
  have he : ν.real {(1 + v) * b} = ν.real {a} := by
    apply le_antisymm hA
    by_contra hh
    have hn : (1 - v) * ν.real {(1 + v) * b} < (1 - v) * ν.real {a} :=
      mul_lt_mul_of_pos_left (lt_of_not_ge hh) (sub_pos.mpr hv₁)
    have hp : v * (ν ∗ ν).real {(1 + v) * b} ≤ v * ν.real {a} := mul_le_mul_of_nonneg_left hB hv.le
    change ν.real {a} = _ at hstepb
    nlinarith only [hn, hp, hstepb]
  have he' : ν {(1 + v) * b} = ν {a} := by
    change (ν {(1 + v) * b}).toReal = (ν {a}).toReal at he
    simpa only [ENNReal.ofReal_toReal (measure_ne_top ν _)] using congrArg ENNReal.ofReal he
  have hb' : (1 + v) * b ≤ b := hbMax _ (hS.mem_toFinset.2 he')
  nlinarith only [hb', mul_pos hv hbPos]

private lemma limitLaw_one_atomless [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v < 1) (x : ℝ) : μ.map (linearLimit v U 1) {x} = 0 := by
  let W := linearLimit v U 1
  let ν := μ.map W
  have hW := linearLimit_facts hU hv hv₁.le 1
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hW.1.aemeasurable).2 inferInstance
  have hν : ∀ᵐ y ∂ν, 0 ≤ y :=
    (ae_map_iff hW.1.aemeasurable (measurableSet_le measurable_const measurable_id)).2
      (linearLimit_nonneg hU hv hv₁.le 1)
  have hnondeg : ν {0} ≠ 1 := by
    intro hm
    have hmass : ∀ᵐ y ∂ν, y ∈ ({0} : Set ℝ) :=
      (ae_mem_iff_measure_eq (measurableSet_singleton 0).nullMeasurableSet).2
        (hm.trans measure_univ.symm)
    have hz : ∀ᵐ ω ∂μ, W ω ∈ ({0} : Set ℝ) :=
      (ae_map_iff hW.1.aemeasurable (measurableSet_singleton 0)).1 hmass
    have he : W =ᵐ[μ] (fun _ => (0 : ℝ)) := hz.mono fun _ h => mem_singleton_iff.1 h
    have hmean : (∫ ω, W ω ∂μ) = 1 := by simpa only [Nat.cast_one] using hW.2.1
    rw [integral_congr_ae he, integral_zero] at hmean
    exact zero_ne_one hmean
  exact noAtoms_of_binary_fixed_law ν hv hv₁ hν hnondeg (limitLaw_one_atom_eq hU hv hv₁.le) x

-- The three properties used to transport the normalized limit through increasing maps.
lemma linearLimit_properties [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv : 0 < v) (hv₁ : v < 1) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    MemLp (linearLimit v U z₀) 2 μ ∧ (∀ᵐ ω ∂μ, 0 < linearLimit v U z₀ ω) ∧
      ∀ x : ℝ, μ {ω | linearLimit v U z₀ ω = x} = 0 := by
  have hW := (linearLimit_facts hU hv hv₁.le z₀).1
  have hAtoms : ∀ x : ℝ, μ {ω | linearLimit v U z₀ ω = x} = 0 := by
    intro x
    change μ (linearLimit v U z₀ ⁻¹' {x}) = 0
    rw [← Measure.map_apply_of_aemeasurable hW.aemeasurable (measurableSet_singleton x)]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hz₀)
    rw [show r.succ = r + 1 from rfl, limitLaw_distrib_add hU hv hv₁.le, conv_singleton_formula]
    simp [limitLaw_one_atomless hU hv hv₁]
  refine ⟨hW, ?_, hAtoms⟩
  have hne : ∀ᵐ ω ∂μ, linearLimit v U z₀ ω ≠ 0 :=
    ae_iff.mpr (by simpa only [ne_eq, not_not] using hAtoms 0)
  filter_upwards [linearLimit_nonneg hU hv hv₁.le z₀, hne] with ω hge hneω
  exact lt_of_le_of_ne hge (Ne.symm hneω)

end LinearLimitAtoms

end Probability

end MathlibExt.Probability.SizeDependentSplitting

namespace WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted

open MeasureTheory
open MathlibExt.Probability.SizeDependentSplitting

/-- **Branching property of the linear replication limit.** Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ` and `0 < v ≤ 1`. For every initial
number `z₀` and `s ≥ 0`,
`∫ exp (-s linearLimit v U z₀) dμ = (∫ exp (-s linearLimit v U 1) dμ) ^ z₀`: the limit started from
`z₀` individuals has the Laplace transform of a sum of `z₀` independent copies of the limit started
from one.

The hypothesis `s ≥ 0` is the source's range for the Laplace transform; the identity holds for
every real `s` (`integral_exp_mul_linearLimit`), so the proof does not use it.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, the display
`W(Z₀) = ∑_{i=1}^{Z₀} W_i` after Eq. (4), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem laplace_linearLimit_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) (s : ℝ) (_hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * linearLimit v U z₀ ω) ∂μ =
      (∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ) ^ z₀ :=
  integral_exp_mul_linearLimit hU hv0 hv1 (-s) z₀

end WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted
