/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.CTLEscapePaintbox

/-!
# Tests for paintbox coalescence of HIV lineages under symmetric CTL attack

The linear escape graph, the death rates `k_i = 1 + (e - i) Δk` and the survival probability
`2 Δk / k_i` are evaluated at small parameters. The sweep weight `Γ^{(0)}` for `e = 2`, `Δk = 1` is
`0` with probability `1 / 3` and its law has total mass `1`. The paintbox product for `e = 3` is
`Ξ_{A,1} Ξ_{A,0}` in this order, and for `e = 1` it is the identity matrix.

The jump chain is run by hand from a state with one fully escaped cell whose target-cell density
`2 / 3` is the equilibrium `1 / (1 + 1 / 2)` of `targetFlow`: the total event rate is `3`, the
exponential input `3` gives the holding time `1`, and the uniform input `1 / 2` picks a clonal
infection while `9 / 10` picks the death of the cell. Away from equilibrium, from the density
`1 / 9`, the integrated event rate follows the rising density in closed form, and at the next event
the uniform input `1 / 4` picks a clonal infection by the rates at that time, where the rates at the
starting density would pick the death of the cell. The initial state, complete escape and the
ancestral partition of a sample are computed on small lists, and with no epitope under attack every
sample of `2` among the `3` initial cells has distinct ancestors: `genealogyProb` of the partition
into singletons is `1`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory ProbabilityTheory.Paintbox

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.CTLEscapePaintbox

open Domains.Biology.PopulationGenetics.Coalescent.CTLEscapePaintbox

/-! ### The linear escape graph and the death rates -/

example : linearVariant 3 2 = ![true, true, false] := by decide

example : linearVariant 3 0 = ![false, false, false] := by decide

example : linearVariant 2 2 = ![true, true] := by decide

-- `k_1 = 1 + 2 · (1/2)` for three epitopes; the rate is `1` once every epitope has escaped.
example : deathRate 3 (1 / 2) 1 = 2 := by norm_num [deathRate]

example : deathRate 3 (1 / 2) 3 = 1 := by norm_num [deathRate]

example : deathRate 3 (1 / 2) 5 = 1 := by norm_num [deathRate]

example : deathRate 2 2 0 = 5 := by norm_num [deathRate]

-- `2 Δk / k_0 = 1 / (1 + 3/2)` for three epitopes and `Δk = 1/2`.
example : survivalProb 3 (1 / 2) 0 = 2 / 5 := by norm_num [survivalProb, deathRate]

example : survivalProb 2 1 0 = 2 / 3 := by norm_num [survivalProb, deathRate]

/-! ### The sweep weight and the paintboxes -/

private theorem expMeasure_one_singleton_zero : expMeasure 1 {0} = 0 := by
  rw [expMeasure, gammaMeasure]
  exact withDensity_absolutelyContinuous _ _ (by simp)

-- `Γ^{(0)}` for `e = 2`, `Δk = 1` vanishes exactly when its Bernoulli factor does: probability
-- `1 - 2/3`.
example : sweepWeightLaw 2 1 0 {0} = ENNReal.ofReal (1 / 3) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hm : Measurable fun w : ℝ × ℝ => Real.exp (2 * w.1) * w.2 := by fun_prop
  have hpre : (fun w : ℝ × ℝ => Real.exp (2 * w.1) * w.2) ⁻¹' {0} = Set.univ ×ˢ {0} := by
    ext w
    simp [(Real.exp_pos _).ne']
  rw [sweepWeightLaw, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton 0),
    Measure.map_apply hm (measurableSet_singleton 0), hpre, Measure.prod_prod,
    expMeasure_one_singleton_zero]
  norm_num [survivalProb, deathRate]

example : sweepWeightLaw 2 1 0 Set.univ = 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hm : Measurable fun w : ℝ × ℝ => Real.exp (2 * w.1) * w.2 := by fun_prop
  rw [sweepWeightLaw, add_apply, smul_apply, smul_apply, measure_univ,
    Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  norm_num [survivalProb, deathRate]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

example (A : NNReal) (e : ℕ) (Δk : ℝ) (i n : ℕ) :
    sweepPaintbox A e Δk i n = poissonPaintMatrix A (sweepWeightLaw e Δk i) := rfl

-- Three epitopes: `Ξ_{A,1}` acts first, then `Ξ_{A,0}`.
example (A : NNReal) (Δk : ℝ) (n : ℕ) :
    escapePaintbox A 3 Δk n = sweepPaintbox A 3 Δk 1 n * sweepPaintbox A 3 Δk 0 n := by
  simp [escapePaintbox, List.range_succ]

example (A : NNReal) (Δk : ℝ) (n : ℕ) : escapePaintbox A 1 Δk n = 1 := by
  simp [escapePaintbox]

example (A : NNReal) (Δk : ℝ) (n : ℕ) : escapePaintbox A 0 Δk n = 1 := by
  simp [escapePaintbox]

example (A : NNReal) (e : ℕ) (Δk : ℝ) (n : ℕ) (Δ : Finpartition (univ : Finset (Fin n))) :
    escapePaintboxLaw A e Δk n Δ = escapePaintbox A e Δk n ⊥ Δ := rfl

/-! ### The target-cell flow and the event rates -/

example : targetFlow 2 1 (1 / 2) 5 = 1 / 2 := by norm_num [targetFlow]

example : targetFlow 1 1 0 1 = 1 / 2 - 1 / 2 * Real.exp (-2) := by
  norm_num [targetFlow]
  ring

example (g c h₀ : ℝ) : targetFlow g c h₀ 0 = h₀ := by simp [targetFlow]

/-- The parameters `e = 1`, `Δk = 0`, `γ = 3`, `g = 1` of the hand-run chain. -/
noncomputable abbrev P₁ : Params := ⟨1, 0, 3, 1⟩

example : cellRates ⟨2, 1, 3, 1⟩ (1 / 2) 1 1 = [3, 3 / 2, 2] := by
  norm_num [cellRates, deathRate]

example : cellRates ⟨2, 1, 3, 1⟩ (1 / 2) 2 1 = [3, 0, 1] := by
  norm_num [cellRates, deathRate]

example : eventRates ⟨2, 1, 3, 1⟩ (1 / 2) [(0, 5), (2, 7)] 1 = [3, 3 / 2, 3, 3, 0, 1] := by
  norm_num [eventRates, cellRates, deathRate]

/-- The state of the hand-run chain: one escaped cell at the equilibrium density `2 / 3`. -/
noncomputable abbrev x₁ : State := ⟨2 / 3, [(1, 0)]⟩

private theorem flow_x₁ (r : ℝ) : targetFlow 1 (1 / 2) (2 / 3) r = 2 / 3 := by
  norm_num [targetFlow]

private theorem rates_x₁ : eventRates P₁ 0 [(1, 0)] (2 / 3) = [2, 0, 1] := by
  norm_num [eventRates, cellRates, deathRate]

private theorem cumulativeRate_x₁ (s : ℝ) : cumulativeRate P₁ 2 0 x₁ s = 3 * s := by
  norm_num [cumulativeRate, flow_x₁, rates_x₁]
  ring

example : cumulativeRate P₁ 2 0 x₁ 2 = 6 := by
  rw [cumulativeRate_x₁]
  norm_num

private theorem holdingTime_x₁ : holdingTime P₁ 2 0 x₁ 3 = 1 := by
  have : {s : ℝ | 0 ≤ s ∧ 3 ≤ cumulativeRate P₁ 2 0 x₁ s} = Set.Ici 1 := by
    ext s
    simp only [cumulativeRate_x₁, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      exact ⟨by linarith, by linarith⟩
  rw [holdingTime, this, csInf_Ici]

example : holdingTime P₁ 2 0 x₁ 3 = 1 := holdingTime_x₁

-- A negative level is reached at once: the holding time is `0`, not negative.
example : holdingTime P₁ 2 0 x₁ (-3) = 0 := by
  have : {s : ℝ | 0 ≤ s ∧ -3 ≤ cumulativeRate P₁ 2 0 x₁ s} = Set.Ici 0 := by
    ext s
    simp only [cumulativeRate_x₁, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨h, -⟩
      exact h
    · intro h
      exact ⟨h, by linarith⟩
  rw [holdingTime, this, csInf_Ici]

/-! ### A chain away from equilibrium -/

/-- The parameters `e = 1`, `Δk = 0`, `γ = 3`, `g = 1` of the chain away from equilibrium. -/
noncomputable abbrev P₃ : Params := ⟨1, 0, 3, 1⟩

/-- One escaped cell at the target-cell density `1 / 9`, below the equilibrium `2 / 3`. -/
noncomputable abbrev x₃ : State := ⟨1 / 9, [(1, 0)]⟩

private theorem rates_sum_x₃ (h : ℝ) : (eventRates P₃ 0 [(1, 0)] h).sum = 3 * h + 1 := by
  norm_num [eventRates, cellRates, deathRate]

private theorem flow_x₃ (r : ℝ) :
    targetFlow 1 (1 / 2) (1 / 9) r = 2 / 3 - 5 / 9 * Real.exp (-(3 / 2 * r)) := by
  norm_num [targetFlow]
  ring_nf

-- The infection rate `3 h` grows with the target-cell density, so the integrated rate is
-- `∫₀ˢ (3 - 5/3 e^{-3r/2}) dr`, below the rate `3` at equilibrium and above the rate `4/3` at the
-- start.
private theorem cumulativeRate_x₃ (s : ℝ) :
    cumulativeRate P₃ 2 0 x₃ s = 3 * s - 10 / 9 * (1 - Real.exp (-(3 / 2 * s))) := by
  have hf : (fun r : ℝ => (eventRates P₃ 0 x₃.cells
      (targetFlow P₃.g (x₃.cells.length / (2 : ℕ)) x₃.h r)).sum) =
      fun r => 3 - 5 / 3 * Real.exp (-(3 / 2 * r)) := by
    funext r
    have : ((x₃.cells.length : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rw [this, rates_sum_x₃, show x₃.h = 1 / 9 from rfl, show P₃.g = 1 from rfl, flow_x₃]
    ring
  have hd : ∀ r ∈ Set.uIcc 0 s, HasDerivAt (fun r : ℝ => 3 * r + 10 / 9 * Real.exp (-(3 / 2 * r)))
      (3 - 5 / 3 * Real.exp (-(3 / 2 * r))) r := by
    intro r _
    have h1 := ((hasDerivAt_id r).const_mul (3 : ℝ))
    have h2 := (((hasDerivAt_id r).const_mul (-(3 / 2 : ℝ))).exp).const_mul (10 / 9 : ℝ)
    convert h1.add h2 using 1
    · funext x
      simp [neg_mul]
    · simp only [id, mul_one]
      ring_nf
  unfold cumulativeRate
  rw [hf, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

example : cumulativeRate P₃ 2 0 x₃ 0 = 0 := by
  rw [cumulativeRate_x₃]
  simp

private theorem holdingTime_x₃ : 1 / 3 ≤ holdingTime P₃ 2 0 x₃ 1 := by
  have hexp : ∀ s : ℝ, 0 ≤ s → Real.exp (-(3 / 2 * s)) ≤ 1 := fun s hs =>
    Real.exp_le_one_iff.2 (by linarith)
  refine le_csInf ⟨1, by norm_num, ?_⟩ fun s ⟨hs, h⟩ => ?_
  · rw [cumulativeRate_x₃]
    nlinarith [Real.exp_pos (-(3 / 2 * (1 : ℝ)))]
  · rw [cumulativeRate_x₃] at h
    nlinarith [Real.exp_pos (-(3 / 2 * s)), hexp s hs]

-- The exponential input `1` gives a holding time of at least `1 / 3`, during which the density
-- rises above `1 / 9`. At the event the clonal infection rate `3 h` exceeds a quarter of the total
-- rate `3 h + 1`, so the uniform input `1 / 4` picks a clonal infection, while the rates at the
-- starting density `1 / 9` would pick the death of the cell.
example : (step P₃ 2 0 x₃ (1, 1 / 4)).cells = [(1, 0), (1, 0)] := by
  have hne : x₃.cells ≠ [] := by decide
  have hlt : Real.exp (-(3 / 2 * holdingTime P₃ 2 0 x₃ 1)) < 1 :=
    Real.exp_lt_one_iff.2 (by linarith [holdingTime_x₃])
  have hc : ((([(1, 0)] : List (ℕ × ℕ)).length : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  have hev : ∀ h : ℝ, eventRates P₃ 0 [(1, 0)] h = [3 * h, 0, 1] := fun h => by
    norm_num [eventRates, cellRates, deathRate]
  simp only [step, hne, ite_false]
  rw [hc, flow_x₃, hev]
  generalize Real.exp (-(3 / 2 * holdingTime P₃ 2 0 x₃ 1)) = y at hlt ⊢
  have hy : 1 / 4 * [3 * (2 / 3 - 5 / 9 * y), 0, 1].sum < 3 * (2 / 3 - 5 / 9 * y) := by
    simp only [List.sum_cons, List.sum_nil]
    linarith
  have hpick : pickIndex [3 * (2 / 3 - 5 / 9 * y), 0, 1]
      (1 / 4 * [3 * (2 / 3 - 5 / 9 * y), 0, 1].sum) = 0 := by
    simp only [pickIndex, hy, ↓reduceIte]
  rw [hpick]
  decide

-- The class `𝓔_1` starts with `⌊μ E⌋ = ⌊3 / 2⌋ = 1` cell.
example : initialState ⟨1, 1, 2, 1⟩ 3 (1 / 2) = ⟨1 / 2, [(0, 0), (0, 1), (0, 2), (1, 3)]⟩ := by
  have h : ⌊(1 / 2 : ℝ) * ((3 : ℕ) : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  simp only [initialState, h]
  norm_num [List.range_succ]

/-! ### Choosing and applying an event -/

example : pickIndex [1, 2, 3] 0 = 0 := by norm_num [pickIndex]

example : pickIndex [1, 2, 3] 1 = 1 := by norm_num [pickIndex]

example : pickIndex [1, 2, 3] (7 / 2) = 2 := by norm_num [pickIndex]

example : pickIndex [1, 2, 3] 6 = 3 := by norm_num [pickIndex]

example : applyEvent [(0, 4), (2, 7)] 3 = [(0, 4), (2, 7), (2, 7)] := by decide

example : applyEvent [(0, 4), (2, 7)] 1 = [(0, 4), (2, 7), (1, 4)] := by decide

example : applyEvent [(0, 4), (2, 7)] 5 = [(0, 4)] := by decide

example : applyEvent [(0, 4), (2, 7)] 6 = [(0, 4), (2, 7)] := by decide

/-! ### One step of the jump chain -/

example (P : Params) (E : ℕ) (μ h : ℝ) (u : ℝ × ℝ) :
    step P E μ ⟨h, []⟩ u = ⟨h, []⟩ := by
  simp [step]

-- The uniform input `1/2` lands in the clonal-infection rate `2` of the total `3`.
example : step P₁ 2 0 x₁ (3, 1 / 2) = ⟨2 / 3, [(1, 0), (1, 0)]⟩ := by
  have hne : x₁.cells ≠ [] := by decide
  simp only [step, hne, ite_false, holdingTime_x₁]
  norm_num [flow_x₁, rates_x₁, pickIndex, applyEvent]

-- The uniform input `9/10` lands in the death rate `1`.
example : step P₁ 2 0 x₁ (3, 9 / 10) = ⟨2 / 3, []⟩ := by
  have hne : x₁.cells ≠ [] := by decide
  simp only [step, hne, ite_false, holdingTime_x₁]
  norm_num [flow_x₁, rates_x₁, pickIndex, applyEvent]

example : inputLaw (Set.univ ×ˢ Set.Icc 0 (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [inputLaw, Measure.prod_prod, measure_univ, one_mul,
    Measure.restrict_apply measurableSet_Icc, Set.Icc_inter_Icc, Real.volume_Icc]
  norm_num

example : inputLaw (Set.univ ×ˢ Set.Icc 1 2) = 0 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [inputLaw, Measure.prod_prod, measure_univ, one_mul,
    Measure.restrict_apply measurableSet_Icc, Set.Icc_inter_Icc, Real.volume_Icc]
  norm_num

/-- The parameters `e = 1`, `Δk = 0`, `γ = 0`, `g = 1`: no infections, so every cell dies at rate
`1`. -/
noncomputable abbrev P₂ : Params := ⟨1, 0, 0, 1⟩

/-- One escaped cell at the target-cell density `1 / 3`, below the equilibrium `2 / 3`. -/
noncomputable abbrev x₂ : State := ⟨1 / 3, [(1, 0)]⟩

private theorem cumulativeRate_x₂ (s : ℝ) : cumulativeRate P₂ 2 0 x₂ s = s := by
  norm_num [cumulativeRate, eventRates, cellRates, deathRate]

private theorem holdingTime_x₂ : holdingTime P₂ 2 0 x₂ 2 = 2 := by
  have : {s : ℝ | 0 ≤ s ∧ 2 ≤ cumulativeRate P₂ 2 0 x₂ s} = Set.Ici 2 := by
    ext s
    simp only [cumulativeRate_x₂, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨by linarith, h⟩
  rw [holdingTime, this, csInf_Ici]

-- Rate `1` and the exponential input `2`: the cell dies after time `2`, while the target-cell
-- density relaxes from `1 / 3` towards `2 / 3` at rate `g (1 + 1 / 2) = 3 / 2`.
example : step P₂ 2 0 x₂ (2, 1 / 2) = ⟨2 / 3 - 1 / 3 * Real.exp (-3), []⟩ := by
  have hne : x₂.cells ≠ [] := by decide
  simp only [step, hne, ite_false, holdingTime_x₂]
  norm_num [targetFlow, eventRates, cellRates, deathRate, pickIndex, applyEvent]
  ring_nf

/-! ### The initial state, escape and the sampled genealogy -/

/-- Two epitopes, `γ = 2`: `⌊3 · (2 - 1)⌋ = 3` cells of class `0` and `⌊(1/3) · 3⌋ = 1` of class
`1`. -/
example : initialState ⟨2, 1, 2, 1⟩ 3 (1 / 3) = ⟨1 / 2, [(0, 0), (0, 1), (0, 2), (1, 3)]⟩ := by
  norm_num [initialState, List.range_succ]

/-- One epitope: the class `𝓔_1` is present at the start. -/
example : initialState ⟨1, 1, 2, 1⟩ 3 (1 / 3) = ⟨1 / 2, [(0, 0), (0, 1), (0, 2), (1, 3)]⟩ := by
  norm_num [initialState, List.range_succ]

/-- The parameters `e = 0`, `Δk = 1`, `γ = 2`, `g = 1`: no epitope under attack. -/
noncomputable abbrev P₀ : Params := ⟨0, 1, 2, 1⟩

private theorem initialState_P₀ : initialState P₀ 3 0 = ⟨1 / 2, [(0, 0), (0, 1), (0, 2)]⟩ := by
  norm_num [initialState, List.range_succ]

example : ¬IsEscaped 1 ⟨1, []⟩ := by simp [IsEscaped]

example : IsEscaped 1 ⟨1, [(1, 0), (1, 3)]⟩ := by simp [IsEscaped]

example : ¬IsEscaped 1 ⟨1, [(1, 0), (0, 3)]⟩ := by simp [IsEscaped]

example : ¬IsEscaped 1 ⟨1, [(2, 0)]⟩ := by simp [IsEscaped]

/-- The partition of `Fin 2` into singletons. -/
abbrev bot2 : Finpartition (univ : Finset (Fin 2)) := ⊥

/-- The partition of `Fin 2` with one block. -/
abbrev top2 : Finpartition (univ : Finset (Fin 2)) := ⊤

private theorem card_embedding_filter {m N : ℕ} (P : (Fin m → Fin N) → Prop) [DecidablePred P] :
    #{f : Fin m ↪ Fin N | P f} = #{g : Fin m → Fin N | Function.Injective g ∧ P g} := by
  rw [← card_map ⟨fun f : Fin m ↪ Fin N => (f : Fin m → Fin N), DFunLike.coe_injective⟩]
  congr 1
  ext g
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f.injective, hf⟩
  · rintro ⟨hg, hP⟩
    exact ⟨⟨g, hg⟩, hP, rfl⟩

-- Two of the three cells share the ancestor `0`: of the `6` ordered samples of two cells, `2`
-- have a common ancestor.
example : sampleAncestryProb [(1, 0), (1, 0), (1, 1)] 2 top2 = 1 / 3 := by
  have h : #{f : Fin 2 ↪ Fin [(1, 0), (1, 0), (1, 1)].length |
      Finpartition.ofSetoid (Setoid.ker fun i => ([(1, 0), (1, 0), (1, 1)].get (f i)).2) =
        top2} = 2 := by
    rw [card_embedding_filter (fun g : Fin 2 → Fin [(1, 0), (1, 0), (1, 1)].length =>
      Finpartition.ofSetoid (Setoid.ker fun i => ([(1, 0), (1, 0), (1, 1)].get (g i)).2) = top2)]
    decide
  rw [sampleAncestryProb, h]
  norm_num [Nat.descFactorial]

example : sampleAncestryProb [(1, 0), (1, 0), (1, 1)] 2 bot2 = 2 / 3 := by
  have h : #{f : Fin 2 ↪ Fin [(1, 0), (1, 0), (1, 1)].length |
      Finpartition.ofSetoid (Setoid.ker fun i => ([(1, 0), (1, 0), (1, 1)].get (f i)).2) =
        bot2} = 4 := by
    rw [card_embedding_filter (fun g : Fin 2 → Fin [(1, 0), (1, 0), (1, 1)].length =>
      Finpartition.ofSetoid (Setoid.ker fun i => ([(1, 0), (1, 0), (1, 1)].get (g i)).2) = bot2)]
    decide
  rw [sampleAncestryProb, h]
  norm_num [Nat.descFactorial]

-- Fewer cells than sampled lineages: probability `0`.
example : sampleAncestryProb [(1, 0)] 2 bot2 = 0 := by
  simp [sampleAncestryProb]

private theorem escapeSampleProb_P₀ (ω : ℕ → ℝ × ℝ) : escapeSampleProb P₀ 3 0 2 bot2 ω = 1 := by
  classical
  have hesc : IsEscaped P₀.e
      (IteratedRandomMap.run (step P₀ 3 0) (initialState P₀ 3 0) ω 0) := by
    simp [initialState_P₀, IsEscaped]
  have h : ∃ m, IsEscaped P₀.e (IteratedRandomMap.run (step P₀ 3 0) (initialState P₀ 3 0) ω m) :=
    ⟨0, hesc⟩
  have hcard : #{f : Fin 2 ↪ Fin [(0, 0), (0, 1), (0, 2)].length |
      Finpartition.ofSetoid (Setoid.ker fun i => ([(0, 0), (0, 1), (0, 2)].get (f i)).2) =
        bot2} = 6 := by
    rw [card_embedding_filter (fun g : Fin 2 → Fin [(0, 0), (0, 1), (0, 2)].length =>
      Finpartition.ofSetoid (Setoid.ker fun i => ([(0, 0), (0, 1), (0, 2)].get (g i)).2) = bot2)]
    decide
  rw [escapeSampleProb, dite_eq_left_of_eq_true (eq_true h), (Nat.find_eq_zero _).2 hesc,
    IteratedRandomMap.run_zero,
    initialState_P₀, sampleAncestryProb, hcard]
  norm_num [Nat.descFactorial]

private theorem run_P₀_empty (ω : ℕ → ℝ × ℝ) (m : ℕ) :
    IteratedRandomMap.run (step P₀ 0 0) (initialState P₀ 0 0) ω m = ⟨1 / 2, []⟩ := by
  induction m with
  | zero => norm_num [initialState]
  | succ m ih =>
    rw [IteratedRandomMap.run_succ, ih]
    simp [step]

-- With no infected cell the chain never escapes, and the sample counts `0`.
example (ω : ℕ → ℝ × ℝ) : escapeSampleProb P₀ 0 0 2 bot2 ω = 0 := by
  have h : ¬∃ m, IsEscaped P₀.e
      (IteratedRandomMap.run (step P₀ 0 0) (initialState P₀ 0 0) ω m) := by
    rintro ⟨m, hm⟩
    rw [run_P₀_empty] at hm
    exact hm.1 rfl
  simp [escapeSampleProb, h]

-- With no epitope under attack, the initial state has escaped already and its cells have
-- distinct ancestors.
example : genealogyProb P₀ 3 0 2 bot2 = 1 := by
  simp [genealogyProb, escapeSampleProb_P₀]

end DomainsTest.Biology.PopulationGenetics.Coalescent.CTLEscapePaintbox
