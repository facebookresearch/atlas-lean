/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Separation.CompletelyRegular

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

private lemma process_le_two_pow_mul (z₀ n : ℕ) (ω : Ω) : process p U z₀ n ω ≤ 2 ^ n * z₀ := by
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

private lemma measure_le_abs_successes_sub [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {p : ℕ → ℝ} (hp : ∀ z, p z ∈ Icc (0 : ℝ) 1) (n z : ℕ) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ |(successes p U n z ω : ℝ) - z * p z|} ≤ ENNReal.ofReal (z / (4 * c ^ 2)) := by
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
  have hmem : MemLp (∑ j ∈ Finset.range z, X j) 2 μ := memLp_finsetSum' _ fun j _ => hXL j
  have key := meas_ge_le_variance_div_sq hmem hc
  rw [hmean] at key
  calc μ {ω | c ≤ |(successes p U n z ω : ℝ) - z * p z|}
      = μ {ω | c ≤ |(∑ j ∈ Finset.range z, X j) ω - z * p z|} := by
        rw [← hS]
    _ ≤ ENNReal.ofReal (Var[∑ j ∈ Finset.range z, X j; μ] / c ^ 2) := key
    _ ≤ ENNReal.ofReal (z / (4 * c ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc Var[∑ j ∈ Finset.range z, X j; μ] / c ^ 2 ≤ (z / 4) / c ^ 2 :=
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

end Probability

end MathlibExt.Probability.SizeDependentSplitting
