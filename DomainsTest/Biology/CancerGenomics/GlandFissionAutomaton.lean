/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.GlandFissionAutomaton

/-!
# Tests for the gland-fission cellular automaton

Every definition of `Domains.Biology.CancerGenomics.GlandFissionAutomaton` is unfolded on small
instances: the side-`2` lattice (centre `(1, 1, 1)`, eight sites, three of the centre's six
neighbours inside), the side-`1` lattice (no neighbour inside), parameters with `α = 1 / 5`,
`μ = 1 / 2` and `σ = 1`, or `μ = 4 / 5` and `σ = 2` (where `μ ≠ 1 - μ` and `σ ≠ σ ^ 2`), and
draws whose death coin is `1 / 10` (below `α / F = 1 / 5`) or `1 / 2` (above it), with selector `4`
(index `4 mod 3 = 1` among three empty neighbours).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set StatMech.Lattice
open Domains.Biology.CancerGenomics.GlandFission
open scoped unitInterval ENNReal NNReal

namespace DomainsTest.Biology.CancerGenomics.GlandFission

/-! ### Parameters, clamp and death probability -/

example : (sourceParams (1 / 10000) (1 / 5)).side = 400 := rfl
example : (sourceParams (1 / 10000) (1 / 5)).target = 8000000 := rfl
example : (sourceParams (1 / 10000) (1 / 5)).deathRate = 1 / 5 := rfl
example : (sourceParams (1 / 10000) (1 / 5)).alterationProb = 1 / 10000 := rfl
example : (sourceParams (1 / 10000) (1 / 5)).fitnessSD = 1 / 5 := rfl
example : (sourceParams (1 / 10000) (1 / 5)).sampleSize = 5 := rfl

example : clampFitness 0 = 1 := by norm_num [clampFitness]
example : clampFitness 3 = 3 := by norm_num [clampFitness]
example : clampFitness 7 = 5 := by norm_num [clampFitness]
example : clampFitness (5 / 2) ≠ 1 := by norm_num [clampFitness]

/-- Test parameters: side `2`, target `2`, `α = 1 / 5`, `μ = 1 / 2`, `σ = 1`, one gland per
side. -/
noncomputable def P2 : Params := ⟨2, 2, 1 / 5, 1 / 2, 1, 1⟩

/-- Test parameters on the side-`1` lattice. -/
noncomputable def P1 : Params := ⟨1, 1, 1 / 5, 1 / 2, 1, 1⟩

example : deathProb P2 ⟨2, ∅⟩ = 1 / 10 := by norm_num [deathProb, P2]
example : deathProb P2 ⟨2, ∅⟩ ≠ 2 / 5 := by norm_num [deathProb, P2]
example : deathProb P2 ⟨1, ∅⟩ = 1 / 5 := by norm_num [deathProb, P2]
example : deathProb P2 ⟨0, ∅⟩ = 0 := by norm_num [deathProb, P2]

/-! ### Lattice, centre and neighbours -/

example : InLattice 2 ![0, 1, 1] := by decide
example : ¬ InLattice 2 ![2, 0, 0] := by decide
example : ¬ InLattice 2 ![-1, 0, 0] := by decide
example : ![1, 0, 1] ∈ lattice 2 := by
  simp only [lattice, Fintype.mem_piFinset]
  decide
example : ![1, 0, 2] ∉ lattice 2 := by
  simp only [lattice, Fintype.mem_piFinset]
  decide
example : (lattice 2).card = 8 := by
  simp [lattice, Fintype.card_piFinset]

example : centre 400 = ![200, 200, 200] := by decide
example : centre 3 = ![1, 1, 1] := by decide
example : centre 2 = ![1, 1, 1] := by decide

example : initial 3 ![1, 1, 1] = some ⟨1, ∅⟩ := by
  simp only [initial, show (![1, 1, 1] : Site 3) = centre 3 by decide, ↓reduceIte]
example : (initial 3 ![0, 1, 1]).isNone = true := by decide
example : (initial 2 ![1, 1, 1]).isSome = true := by decide

example : unitSteps.length = 6 := rfl
example : (![0, 0, -1] : Site 3) ∈ unitSteps := by decide
example : (![1, 1, 0] : Site 3) ∉ unitSteps := by decide

example : emptyNeighbours 2 (initial 2) (centre 2) = [![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] := by
  decide

/-- The side-`2` configuration with glands at `(0, 1, 1)` (carrying alteration `3`) and at the
centre `(1, 1, 1)`. -/
def C2 : Config := fun x => if x = ![0, 1, 1] then some ⟨1, {3}⟩ else initial 2 x

example : emptyNeighbours 2 C2 (centre 2) = [![1, 0, 1], ![1, 1, 0]] := by decide
example : emptyNeighbours 1 (initial 1) (centre 1) = [] := by decide
example : emptyNeighbours 3 (initial 3) (centre 3) =
    [![2, 1, 1], ![0, 1, 1], ![1, 2, 1], ![1, 0, 1], ![1, 1, 2], ![1, 1, 0]] := by
  decide

example : chosenNeighbour 2 (initial 2) (centre 2) 4 = ![1, 0, 1] := by decide
example : chosenNeighbour 2 (initial 2) (centre 2) 5 = ![1, 1, 0] := by decide
example : chosenNeighbour 2 (initial 2) (centre 2) 4 ≠ ![0, 1, 1] := by decide
example : chosenNeighbour 1 (initial 1) (centre 1) 4 = centre 1 := by decide

/-! ### Daughters and updates -/

/-- Alteration coins `3 / 4` and `1 / 4`. -/
noncomputable def wq : Fin 2 → I :=
  ![⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩]

/-- Normal draws `0` and `1 / 2`. -/
noncomputable def zq : Fin 2 → ℝ := ![0, 1 / 2]

private theorem wq_one_lt : ((wq 1 : I) : ℝ) < P2.alterationProb := by norm_num [wq, P2]

private theorem not_wq_zero_lt : ¬ ((wq 0 : I) : ℝ) < P2.alterationProb := by norm_num [wq, P2]

example : (daughter P2 3 ⟨2, {0}⟩ 1 wq zq).alterations = {0, 7} := by
  simp only [daughter, wq_one_lt, ↓reduceIte]
  decide
example : (daughter P2 3 ⟨2, {0}⟩ 1 wq zq).alterations ≠ {0, 8} := by
  simp only [daughter, wq_one_lt, ↓reduceIte]
  decide
example : (daughter P2 3 ⟨2, {0}⟩ 1 wq zq).fitness = 5 / 2 := by
  simp only [daughter, wq_one_lt, ↓reduceIte]
  norm_num [zq, P2, clampFitness]
example : (daughter P2 3 ⟨2, {0}⟩ 0 wq zq).alterations = {0} := by
  simp only [daughter, not_wq_zero_lt, ↓reduceIte]
example : (daughter P2 3 ⟨2, {0}⟩ 0 wq zq).fitness = 2 := by
  simp only [daughter, not_wq_zero_lt, ↓reduceIte]

/-- Test parameters as `P2` but with `μ = 4 / 5` and `σ = 2`, where `μ ≠ 1 - μ` and
`σ ≠ σ ^ 2`. -/
noncomputable def P3 : Params := ⟨2, 2, 1 / 5, 4 / 5, 2, 1⟩

private theorem wq_zero_lt_P3 : ((wq 0 : I) : ℝ) < P3.alterationProb := by norm_num [wq, P3]

private theorem wq_one_lt_P3 : ((wq 1 : I) : ℝ) < P3.alterationProb := by norm_num [wq, P3]

example : (daughter P3 3 ⟨2, {0}⟩ 0 wq zq).alterations = {0, 6} := by
  simp only [daughter, wq_zero_lt_P3, ↓reduceIte]
  decide
example : (daughter P3 3 ⟨2, {0}⟩ 0 wq zq).fitness = 2 := by
  simp only [daughter, wq_zero_lt_P3, ↓reduceIte]
  norm_num [zq, P3, clampFitness]
example : (daughter P3 3 ⟨2, {0}⟩ 1 wq zq).alterations = {0, 7} := by
  simp only [daughter, wq_one_lt_P3, ↓reduceIte]
  decide
example : (daughter P3 3 ⟨2, {0}⟩ 1 wq zq).fitness = 3 := by
  simp only [daughter, wq_one_lt_P3, ↓reduceIte]
  norm_num [zq, P3, clampFitness]

/-- A draw at the centre with selector `4` and death coin `u`. -/
noncomputable def drawAt (u : I) : Draw := (centre 2, 4, u, wq, zq)

private theorem initial_centre : initial 2 (centre 2) = some ⟨1, ∅⟩ := by
  simp [initial]

private theorem neighbours_ne : emptyNeighbours 2 (initial 2) (centre 2) ≠ [] := by decide

private theorem side_P2 : P2.side = 2 := rfl

example : step P2 0 (initial 2) (drawAt ⟨1 / 10, by norm_num, by norm_num⟩) =
    Function.update (initial 2) (centre 2) none := by
  have hx : (drawAt ⟨1 / 10, by norm_num, by norm_num⟩).1 = centre 2 := rfl
  have hu : ((drawAt ⟨1 / 10, by norm_num, by norm_num⟩).2.2.1 : ℝ) < deathProb P2 ⟨1, ∅⟩ := by
    norm_num [drawAt, deathProb, P2]
  simp only [step, hx, side_P2, initial_centre, neighbours_ne, hu, ↓reduceIte]

/-- The configuration after the division of the centre gland under death coin `1 / 2`. -/
noncomputable def C2div : Config :=
  step P2 0 (initial 2) (drawAt ⟨1 / 2, by norm_num, by norm_num⟩)

private theorem C2div_eq : C2div = Function.update
    (Function.update (initial 2) (centre 2) (some (daughter P2 0 ⟨1, ∅⟩ 0 wq zq)))
    ![1, 0, 1] (some (daughter P2 0 ⟨1, ∅⟩ 1 wq zq)) := by
  have hn : chosenNeighbour 2 (initial 2) (centre 2) 4 = ![1, 0, 1] := by decide
  have hx : (drawAt ⟨1 / 2, by norm_num, by norm_num⟩).1 = centre 2 := rfl
  have hk : (drawAt ⟨1 / 2, by norm_num, by norm_num⟩).2.1 = 4 := rfl
  have hw : (drawAt ⟨1 / 2, by norm_num, by norm_num⟩).2.2.2.1 = wq := rfl
  have hz : (drawAt ⟨1 / 2, by norm_num, by norm_num⟩).2.2.2.2 = zq := rfl
  have hu : ¬ ((drawAt ⟨1 / 2, by norm_num, by norm_num⟩).2.2.1 : ℝ) < deathProb P2 ⟨1, ∅⟩ := by
    norm_num [drawAt, deathProb, P2]
  simp only [C2div, step, hx, hk, hw, hz, side_P2, initial_centre, neighbours_ne, hu,
    ↓reduceIte, hn]

private theorem C2div_eq_ite : C2div = fun x =>
    if x = ![1, 0, 1] then some (daughter P2 0 ⟨1, ∅⟩ 1 wq zq)
    else if x = centre 2 then some (daughter P2 0 ⟨1, ∅⟩ 0 wq zq) else initial 2 x := by
  rw [C2div_eq]
  funext x
  simp only [Function.update_apply]

example : (C2div ![1, 0, 1]).isSome = true := by rw [C2div_eq_ite]; decide
example : (C2div ![0, 1, 1]).isNone = true := by rw [C2div_eq_ite]; decide
example : (C2div ![1, 1, 0]).isNone = true := by rw [C2div_eq_ite]; decide
example : (C2div (centre 2)).isSome = true := by rw [C2div_eq_ite]; decide
example : glandCount 2 C2div = 2 := by rw [C2div_eq_ite]; decide
example : (C2div ![1, 0, 1]).map Gland.alterations = some {1} := by
  rw [C2div_eq_ite]
  simp only [↓reduceIte, Option.map_some, daughter, wq_one_lt]
  decide
example : (C2div (centre 2)).map Gland.alterations = some ∅ := by
  have h : centre 2 ≠ ![1, 0, 1] := by decide
  rw [C2div_eq_ite]
  simp only [h, ↓reduceIte, Option.map_some, daughter, not_wq_zero_lt]

example : step P2 0 (initial 2) ((![0, 0, 0] : Site 3), 4, ⟨0, by norm_num, by norm_num⟩, wq, zq)
    = initial 2 := by
  have h : initial 2 ![0, 0, 0] = none := by
    simp only [initial, show (![0, 0, 0] : Site 3) ≠ centre 2 by decide, ↓reduceIte]
  simp only [step, h]

example : step P1 0 (initial 1) (centre 1, 4, ⟨0, by norm_num, by norm_num⟩, wq, zq)
    = initial 1 := by
  have hc : initial 1 (centre 1) = some ⟨1, ∅⟩ := by simp [initial]
  have hn : emptyNeighbours 1 (initial 1) (centre 1) = [] := by decide
  simp only [step, hc, P1, hn, ↓reduceIte]

example (ω : ℕ → Draw) : config P2 ω 0 = initial 2 := rfl
example (ω : ℕ → Draw) : config P2 ω 1 = step P2 0 (initial 2) (ω 0) := rfl
example (ω : ℕ → Draw) : config P2 ω 2 = step P2 1 (config P2 ω 1) (ω 1) := rfl

example : (step P3 0 (initial 2) (drawAt ⟨1 / 2, by norm_num, by norm_num⟩) (centre 2)).map
    Gland.alterations = some {0} := by
  have hx : (drawAt ⟨1 / 2, by norm_num, by norm_num⟩).1 = centre 2 := rfl
  have hk : (drawAt ⟨1 / 2, by norm_num, by norm_num⟩).2.1 = 4 := rfl
  have hw : (drawAt ⟨1 / 2, by norm_num, by norm_num⟩).2.2.2.1 = wq := rfl
  have hz : (drawAt ⟨1 / 2, by norm_num, by norm_num⟩).2.2.2.2 = zq := rfl
  have hu : ¬ ((drawAt ⟨1 / 2, by norm_num, by norm_num⟩).2.2.1 : ℝ) < deathProb P3 ⟨1, ∅⟩ := by
    norm_num [drawAt, deathProb, P3]
  have hn : chosenNeighbour 2 (initial 2) (centre 2) 4 = ![1, 0, 1] := by decide
  have hne : centre 2 ≠ ![1, 0, 1] := by decide
  simp only [step, hx, hk, hw, hz, show P3.side = 2 from rfl, initial_centre, neighbours_ne, hu,
    ↓reduceIte, hn, Function.update_of_ne hne, Function.update_self, Option.map_some, daughter,
    wq_zero_lt_P3]
  decide

/-! ### Gland counts and the final tumour -/

example : glandCount 2 (initial 2) = 1 := by decide
example : glandCount 2 C2 = 2 := by decide
example : glandCount 2 (fun _ => none) = 0 := by decide
example : glandCount 1 C2 = 0 := by decide

example (ω : ℕ → Draw) : finalTumour P1 ω = some (initial 1) := by
  classical
  have h0 : P1.target ≤ glandCount P1.side (config P1 ω 0) := by
    change 1 ≤ glandCount 1 (initial 1)
    decide
  unfold finalTumour
  split_ifs with h
  · rw [(Nat.find_eq_zero h).2 h0]
    rfl
  · exact absurd ⟨0, h0⟩ h

/-- A draw sequence whose first update divides the centre gland. -/
noncomputable def ωdiv : ℕ → Draw := fun _ => drawAt ⟨1 / 2, by norm_num, by norm_num⟩

example : finalTumour P2 ωdiv = some C2div := by
  classical
  have h0 : ¬ P2.target ≤ glandCount P2.side (config P2 ωdiv 0) := by
    change ¬ 2 ≤ glandCount 2 (initial 2)
    decide
  have h1 : P2.target ≤ glandCount P2.side (config P2 ωdiv 1) := by
    change 2 ≤ glandCount 2 C2div
    rw [C2div_eq_ite]
    decide
  unfold finalTumour
  split_ifs with h
  · have hfind : Nat.find h = 1 :=
      le_antisymm (Nat.find_min' h h1) (Nat.one_le_iff_ne_zero.2 fun hz =>
        h0 (hz ▸ Nat.find_spec h))
    rw [hfind]
    rfl
  · exact absurd ⟨1, h1⟩ h

/-! ### Samples and presence patterns -/

example : latticeList 2 = [![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0],
    ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]] := by decide

example : leftSample 2 1 C2 = [![0, 1, 1]] := by decide
example : rightSample 2 1 C2 = [![1, 1, 1]] := by decide
example : leftSample 2 5 C2 = [![0, 1, 1], ![1, 1, 1]] := by decide
example : rightSample 2 5 C2 = [![1, 1, 1], ![0, 1, 1]] := by decide

example : presencePattern C2 [![0, 1, 1], ![1, 1, 1], ![0, 0, 0]] 3 = [true, false, false] := by
  decide
example : presencePattern C2 [![0, 1, 1], ![1, 1, 1]] 4 = [false, false] := by decide

example : samplePattern P2 C2 3 = [true, false] := by decide
example : samplePattern P2 C2 3 ≠ [false, true] := by decide

/-! ### Laws of the draws -/

example : siteLaw 2 {![0, 0, 0]} = 1 / 8 := by
  have hins : insert (centre 2) (lattice 2) = lattice 2 := by
    simp only [lattice]
    decide
  rw [siteLaw, hins, show ({![0, 0, 0]} : Set (Site 3)) = (({![0, 0, 0]} : Finset (Site 3)) :
    Set (Site 3)) by simp, uniformOn_apply_finset]
  have h1 : (lattice 2 ∩ {![0, 0, 0]}).card = 1 := by
    simp only [lattice]
    decide
  have h8 : (lattice 2).card = 8 := by
    simp [lattice, Fintype.card_piFinset]
  rw [h1, h8]
  norm_num

example : siteLaw 2 {![2, 0, 0]} = 0 := by
  rw [siteLaw, show ({![2, 0, 0]} : Set (Site 3)) = (({![2, 0, 0]} : Finset (Site 3)) :
    Set (Site 3)) by simp, uniformOn_apply_finset]
  have h0 : (insert (centre 2) (lattice 2) ∩ {![2, 0, 0]}).card = 0 := by
    simp only [lattice]
    decide
  rw [h0]
  simp

example : siteLaw 0 {centre 0} = 1 := by
  rw [siteLaw, show ({centre 0} : Set (Site 3)) = (({centre 0} : Finset (Site 3)) :
    Set (Site 3)) by simp, uniformOn_apply_finset]
  have h : insert (centre 0) (lattice 0) = {centre 0} := by
    simp only [lattice]
    decide
  rw [h, Finset.inter_self, Finset.card_singleton]
  simp

example : drawLaw 2 {d | (d.2.2.1 : ℝ) < 1 / 5} = ENNReal.ofReal (1 / 5) := by
  have hset : {d : Draw | (d.2.2.1 : ℝ) < 1 / 5} =
      univ ×ˢ (univ ×ˢ (Iio (⟨1 / 5, by norm_num, by norm_num⟩ : I) ×ˢ univ)) := by
    ext d
    simp only [mem_prod, mem_univ, true_and, and_true, mem_Iio]
    exact Iff.rfl
  rw [hset, drawLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    unitInterval.volume_Iio]
  simp

example : drawLaw 2 {d | (d.2.2.1 : ℝ) < 1 / 5} ≠ ENNReal.ofReal (4 / 5) := by
  rw [drawLaw_deathCoin_lt 2 (by norm_num) (by norm_num)]
  rw [Ne, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)]
  norm_num

example : drawLaw 2 {d | (d.2.2.2.1 1 : ℝ) < 1 / 2} = ENNReal.ofReal (1 / 2) :=
  drawLaw_alterationCoin_lt 2 1 (by norm_num) (by norm_num)

example : drawLaw 2 {d | d.1 = ![1, 0, 1]} = 1 / 8 := by
  rw [drawLaw_site (by norm_num) (by simp only [lattice]; decide)]
  norm_num

example : (drawLaw 2).real {d | d.2.1.val % 3 = 1} = 1 / 3 := by
  rw [drawLaw_real_slot_mod 2 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : drawLaw 2 {d | (d.2.2.2.1 1 : ℝ) < 1 / 2} = ENNReal.ofReal (1 / 2) := by
  have hset : {d : Draw | (d.2.2.2.1 1 : ℝ) < 1 / 2} =
      univ ×ˢ (univ ×ˢ (univ ×ˢ
        ((Function.eval 1 ⁻¹' Iio (⟨1 / 2, by norm_num, by norm_num⟩ : I)) ×ˢ univ))) := by
    ext d
    simp only [mem_prod, mem_univ, true_and, and_true, mem_preimage, Function.eval, mem_Iio]
    exact Iff.rfl
  rw [hset, drawLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (measurePreserving_eval (fun _ : Fin 2 => (volume : Measure I)) 1).measure_preimage
      measurableSet_Iio.nullMeasurableSet, unitInterval.volume_Iio]
  simp

example : drawLaw 2 {d | d.2.1 = 4} = 1 / 60 := by
  have hset : {d : Draw | d.2.1 = 4} =
      univ ×ˢ ((({4} : Finset (Fin 60)) : Set (Fin 60)) ×ˢ univ) := by
    ext d
    simp
  rw [hset, drawLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul,
    mul_one, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter, Finset.card_singleton,
    Finset.card_univ, Fintype.card_fin]
  norm_num

example : drawLaw 2 {d | d.1 = ![1, 0, 1]} = 1 / 8 := by
  have hset : {d : Draw | d.1 = ![1, 0, 1]} =
      (({![1, 0, 1]} : Finset (Site 3)) : Set (Site 3)) ×ˢ univ := by
    ext d
    simp
  have hins : insert (centre 2) (lattice 2) = lattice 2 := by
    simp only [lattice]
    decide
  have h1 : (lattice 2 ∩ {![1, 0, 1]}).card = 1 := by
    simp only [lattice]
    decide
  rw [hset, drawLaw, Measure.prod_prod, measure_univ, mul_one, siteLaw, hins,
    uniformOn_apply_finset, h1, card_lattice]
  norm_num

example : (drawLaw 2).map (fun d => d.2.2.2.2 0) = gaussianReal 0 1 := by
  unfold drawLaw
  exact ((measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) 0).comp
    (measurePreserving_snd.comp (measurePreserving_snd.comp
      (measurePreserving_snd.comp measurePreserving_snd)))).map_eq

example : drawLaw 400 {d | clampFitness (1 + (1 / 5) * d.2.2.2.2 0) = 1} = 1 / 2 :=
  drawLaw_newFitness_eq_one 400 0 (by norm_num)

example : (drawSeqLaw 2).map (fun ω => ω 7) = drawLaw 2 := by
  unfold drawSeqLaw
  exact Measure.infinitePi_map_eval _ 7

example : IsProbabilityMeasure (drawSeqLaw 2) := by
  unfold drawSeqLaw
  infer_instance

end DomainsTest.Biology.CancerGenomics.GlandFission
