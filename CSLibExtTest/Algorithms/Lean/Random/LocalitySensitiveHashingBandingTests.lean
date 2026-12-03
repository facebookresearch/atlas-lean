/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing.Banding
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for banding amplification of locality-sensitive families

Exact banding probabilities, the empty cases `b = 0` and `r = 0`, and the twenty-band,
five-row example are checked by direct computation. Two bands of two fair coins give `7 / 16`
both through the banding formula and by counting the sixteen seed assignments without it. The
hypotheses `0 ≤ p₁` and `p₂ ≤ 1` of the amplified bounds are shown to be needed, and the
banding probability is not monotone outside `[0, 1]`. The MinHash cases apply the AND transfer
and the banded bounds to the existing Jaccard family, and a random cut of the unit interval
applies the banding formula to a continuous seed law.
-/

open Cslib.Algorithms.Lean.LocalitySensitiveHashing
open Cslib.Bioinformatics.Sketching.MinHash (minHash uniformOn_minHash_collision)
open MeasureTheory ProbabilityTheory

section BandingProb

example : bandingProb 2 2 (1 / 2) = 7 / 16 := by norm_num [bandingProb]
example : bandingProb 3 2 (1 / 2) = 37 / 64 := by norm_num [bandingProb]
example : bandingProb 2 3 (1 / 2) = 15 / 64 := by norm_num [bandingProb]
example : bandingProb 2 2 (1 / 4) = 31 / 256 := by norm_num [bandingProb]
example : bandingProb 2 2 1 = 1 := by norm_num [bandingProb]
example : bandingProb 2 2 0 = 0 := by norm_num [bandingProb]

-- One row per band is the OR-construction; one band is the AND-construction.
example (b : ℕ) (s : ℝ) : bandingProb b 1 s = 1 - (1 - s) ^ b := by simp [bandingProb]
example (r : ℕ) (s : ℝ) : bandingProb 1 r s = s ^ r := by simp [bandingProb]

-- No band makes no candidate; empty bands make every pair one.
example (r : ℕ) (s : ℝ) : bandingProb 0 r s = 0 := by simp [bandingProb]
example (b : ℕ) (hb : b ≠ 0) (s : ℝ) : bandingProb b 0 s = 1 := by simp [bandingProb, hb]

-- Twenty bands of five rows separate similarity `4 / 5` from `1 / 5`.
example : 0.99 < bandingProb 20 5 (4 / 5) ∧ bandingProb 20 5 (4 / 5) < 1 := by
  norm_num [bandingProb]
example : 0 < bandingProb 20 5 (1 / 5) ∧ bandingProb 20 5 (1 / 5) < 0.01 := by
  norm_num [bandingProb]

example : bandingProb 3 2 (1 / 4) ≤ bandingProb 3 2 (1 / 2) :=
  bandingProb_monotoneOn 3 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)

example : bandingProb 3 2 (1 / 4) < bandingProb 3 2 (1 / 2) :=
  bandingProb_strictMonoOn (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)

example : bandingProb 2 2 (1 / 2) ≤ bandingProb 2 2 1 :=
  bandingProb_monotoneOn 2 2 ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num)

-- One band of one row is the identity, strictly monotone already.
example : bandingProb 1 1 0 < bandingProb 1 1 1 :=
  bandingProb_strictMonoOn one_ne_zero one_ne_zero ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_lt_one

-- Monotonicity fails outside `[0, 1]`: one band of two rows gives `s ^ 2`.
example : ¬ MonotoneOn (bandingProb 1 2) (Set.Icc (-1) 1) := by
  intro h
  have := h (a := -1) (b := 0) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  norm_num [bandingProb] at this

-- With empty bands the probability is constant, so not strictly monotone.
example : ¬ StrictMonoOn (bandingProb 2 0) (Set.Icc 0 1) := by
  intro h
  have := h (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  norm_num [bandingProb] at this

end BandingProb

section Events

variable {Ω X Y : Type*}

example (h : Ω → X → Y) (r : ℕ) (x y : X) : bandCandidate h 0 r x y = ∅ := by
  ext ω
  simp [bandCandidate]

example (h : Ω → X → Y) (b : ℕ) (hb : b ≠ 0) (x y : X) :
    bandCandidate h b 0 x y = Set.univ := by
  ext ω
  simpa [bandCandidate] using ⟨⟨0, Nat.pos_of_ne_zero hb⟩⟩

example (h : Ω → X → Y) (r : ℕ) (ω : Fin r → Ω) (x y : X) :
    andHash h r ω x = andHash h r ω y ↔ ∀ j, h (ω j) x = h (ω j) y := by
  simp [andHash, funext_iff]


/- Being a candidate is not transitive, so it is not the collision relation of one hash:
with seeds the hashes themselves, `0 ~ 1` in band 0 and `1 ~ 2` in band 1, but not `0 ~ 2`. -/
example : ∃ ω : Fin 2 × Fin 1 → (Fin 3 → Fin 2),
    ω ∈ bandCandidate (fun (h : Fin 3 → Fin 2) x => h x) 2 1 0 1 ∧
    ω ∈ bandCandidate (fun (h : Fin 3 → Fin 2) x => h x) 2 1 1 2 ∧
    ω ∉ bandCandidate (fun (h : Fin 3 → Fin 2) x => h x) 2 1 0 2 := by
  refine ⟨fun p => if p.1 = 0 then ![0, 0, 1] else ![1, 0, 0], ?_⟩
  simp only [bandCandidate, Set.mem_ofPred_eq]
  decide

/- One disagreeing row breaks its band: rows must all agree, and each row reads its own
seed. -/
example : (fun p : Fin 1 × Fin 2 => (if p.2 = 0 then ![0, 0] else ![0, 1] : Fin 2 → Fin 2)) ∉
    bandCandidate (fun (h : Fin 2 → Fin 2) x => h x) 1 2 0 1 := by
  simp only [bandCandidate, Set.mem_ofPred_eq]
  decide
end Events

section Coin

private noncomputable abbrev coin : Measure Bool := uniformOn Set.univ

/-- The hash keeps its input when the coin shows `true`, so `true` and `false` collide exactly
when it shows `false`. -/
private def gate (ω x : Bool) : Bool := x && ω

private theorem coin_collision :
    (coin {ω | gate ω true = gate ω false}).toReal = 1 / 2 := by
  have hset : {ω : Bool | gate ω true = gate ω false} = {false} := by
    ext ω
    cases ω <;> simp [gate]
  rw [coin, hset, uniformOn_univ, Measure.count_singleton]
  simp

example : ((Measure.pi fun _ : Fin 2 × Fin 2 => coin)
    (bandCandidate gate 2 2 true false)).toReal = 7 / 16 := by
  rw [toReal_measure_bandCandidate _ MeasurableSet.of_discrete, coin_collision]
  norm_num [bandingProb]

-- The sixteen seed assignments, counted without the library's events or theorems.
example : (Finset.univ.filter fun ω : Fin 2 × Fin 2 → Bool =>
    ∃ i : Fin 2, ∀ j : Fin 2, (true && ω (i, j)) = (false && ω (i, j))).card = 7 := by
  decide

-- Three bands of two rows and two bands of three rows differ.
example : ((Measure.pi fun _ : Fin 3 × Fin 2 => coin)
    (bandCandidate gate 3 2 true false)).toReal = 37 / 64 := by
  rw [toReal_measure_bandCandidate _ MeasurableSet.of_discrete, coin_collision]
  norm_num [bandingProb]

example : ((Measure.pi fun _ : Fin 2 × Fin 3 => coin)
    (bandCandidate gate 2 3 true false)).toReal = 15 / 64 := by
  rw [toReal_measure_bandCandidate _ MeasurableSet.of_discrete, coin_collision]
  norm_num [bandingProb]

example : (Measure.pi (fun _ : Fin 3 => coin)
    {ω | andHash gate 3 ω true = andHash gate 3 ω false}).toReal = 1 / 8 := by
  rw [measure_andHash_collision, ENNReal.toReal_pow, coin_collision]
  norm_num

example : MeasurableSet (bandCandidate gate 2 2 true false) :=
  measurableSet_bandCandidate MeasurableSet.of_discrete 2 2


/- Shared seeds break the formula: if every band reuses one row-seed vector, two bands of two
fair coins collide with probability `1 / 4`, not the banding probability `7 / 16`. -/
example :
    (Measure.pi (fun _ : Fin 2 => coin)
      {θ | ∃ _ : Fin 2, ∀ j, (true && θ j) = (false && θ j)}).toReal = 1 / 4 ∧
    bandingProb 2 2 (1 / 2) = 7 / 16 := by
  constructor
  · have hset : {θ : Fin 2 → Bool | ∃ _ : Fin 2, ∀ j, (true && θ j) = (false && θ j)} =
        Set.univ.pi fun _ => {false} := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff,
        true_implies]
      constructor
      · rintro ⟨-, h⟩ j
        simpa using h j
      · intro h
        exact ⟨0, fun j => by simp [h j]⟩
    rw [hset, Measure.pi_pi]
    simp [uniformOn_univ]
    norm_num
  · norm_num [bandingProb]

/- Two bands of two rows: this seed function makes no band agree on both rows, even though
each band has an agreeing row. -/
example : (fun p : Fin 2 × Fin 2 => decide (p.1 ≠ p.2)) ∉ bandCandidate gate 2 2 true false := by
  simp only [bandCandidate, Set.mem_ofPred_eq, gate]
  decide
end Coin

section Necessity

private noncomputable def boolDist (x y : Bool) : ℝ := if x = y then 0 else 1

private noncomputable abbrev unitLaw : Measure Unit := Measure.dirac ()

private theorem identity_collision :
    (unitLaw {ω | (fun (_ : Unit) (x : Bool) => x) ω true =
      (fun (_ : Unit) (x : Bool) => x) ω false}).toReal = 0 := by
  simp

-- Every pair is near and none is far, so the identity hash is sensitive with any `p₁ ≤ 0`.
private theorem identity_sensitive (p₁ : ℝ) (hp₁ : p₁ ≤ 0) :
    IsLocalitySensitive boolDist unitLaw (fun _ x => x) 1 2 p₁ 0 := by
  rw [isLocalitySensitive_iff]
  refine ⟨by norm_num, fun _ _ => MeasurableSet.of_discrete, fun _ _ _ => ?_, fun x y hxy => ?_⟩
  · exact hp₁.trans ENNReal.toReal_nonneg
  · exfalso
    cases x <;> cases y <;> norm_num [boolDist] at hxy

-- Without `0 ≤ p₁` the AND-construction is not sensitive with `(-1) ^ 2 = 1`.
example : ¬ IsLocalitySensitive boolDist (Measure.pi fun _ : Fin 2 => unitLaw)
    (andHash (fun _ x => x) 2) 1 2 ((-1) ^ 2) (0 ^ 2) := by
  rw [isLocalitySensitive_iff]
  rintro ⟨-, -, hnear, -⟩
  have h := hnear true false (by norm_num [boolDist])
  rw [measure_andHash_collision, ENNReal.toReal_pow, identity_collision] at h
  norm_num at h

example : IsLocalitySensitive boolDist (Measure.pi fun _ : Fin 2 => unitLaw)
    (andHash (fun _ x => x) 2) 1 2 (0 ^ 2) (0 ^ 2) :=
  isLocalitySensitive_andHash (identity_sensitive 0 le_rfl) le_rfl 2

-- Without `0 ≤ p₁` the near bound fails: the bound is `1`, the probability `0`.
example : ¬ bandingProb 1 2 (-1) ≤ ((Measure.pi fun _ : Fin 1 × Fin 2 => unitLaw)
    (bandCandidate (fun _ x => x) 1 2 true false)).toReal := by
  rw [toReal_measure_bandCandidate _ MeasurableSet.of_discrete, identity_collision]
  norm_num [bandingProb]

example : bandingProb 1 2 0 ≤ ((Measure.pi fun _ : Fin 1 × Fin 2 => unitLaw)
    (bandCandidate (fun _ x => x) 1 2 true false)).toReal :=
  bandCandidate_near (identity_sensitive 0 le_rfl) le_rfl 1 2 (by norm_num [boolDist])

-- A constant hash makes every pair collide; it is sensitive with any `p₂ ≥ 1`.
private theorem constant_sensitive (p₂ : ℝ) (hp₂ : 1 ≤ p₂) :
    IsLocalitySensitive boolDist unitLaw (fun _ _ => ()) 0 1 1 p₂ := by
  rw [isLocalitySensitive_iff]
  refine ⟨by norm_num, fun _ _ => MeasurableSet.of_discrete, fun _ _ _ => ?_, fun _ _ _ => ?_⟩
  · simp [unitLaw]
  · simpa [unitLaw] using hp₂

example : IsLocalitySensitive boolDist unitLaw (fun _ _ => ()) 0 1 1 2 :=
  constant_sensitive 2 (by norm_num)

-- Without `p₂ ≤ 1` the far bound fails: the bound is `0`, the probability `1`.
example : ¬ ((Measure.pi fun _ : Fin 2 × Fin 1 => unitLaw)
    (bandCandidate (fun _ _ => ()) 2 1 true false)).toReal ≤ bandingProb 2 1 2 := by
  rw [toReal_measure_bandCandidate _ MeasurableSet.of_discrete]
  norm_num [bandingProb, unitLaw]

example : ((Measure.pi fun _ : Fin 2 × Fin 1 => unitLaw)
    (bandCandidate (fun _ _ => ()) 2 1 true false)).toReal ≤ bandingProb 2 1 1 :=
  bandCandidate_far (constant_sensitive 1 le_rfl) le_rfl 2 1 (by norm_num [boolDist])

end Necessity

section MinHash

local instance : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
local instance : MeasurableSingletonClass (Equiv.Perm (Fin 3)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

-- `{0, 1}` and `{1, 2}` have Jaccard similarity `1 / 3`.
example : ((Measure.pi fun _ : Fin 2 × Fin 2 => uniformOn (Set.univ : Set (Equiv.Perm (Fin 3))))
    (bandCandidate minHash 2 2 ({0, 1} : Finset (Fin 3)) {1, 2})).toReal = 17 / 81 := by
  rw [toReal_measure_bandCandidate_minHash 2 2 _ _ (by decide)]
  have hi : (({0, 1} : Finset (Fin 3)) ∩ {1, 2}).card = 1 := by decide
  have hu : (({0, 1} : Finset (Fin 3)) ∪ {1, 2}).card = 3 := by decide
  norm_num [bandingProb, hi, hu]

private abbrev NonemptySubset := {A : Finset (Fin 3) // A.Nonempty}

private noncomputable def jaccardDist (A B : NonemptySubset) : ℝ :=
  1 - ((A.val ∩ B.val).card : ℝ) / (A.val ∪ B.val).card

-- The AND transfer applies to the MinHash family.
example (r : ℕ) :
    IsLocalitySensitive jaccardDist
      (Measure.pi fun _ : Fin r => uniformOn (Set.univ : Set (Equiv.Perm (Fin 3))))
      (andHash (fun π (A : NonemptySubset) => minHash π A.val) r) (1 / 3) (2 / 3)
      ((1 - 1 / 3) ^ r) ((1 - 2 / 3) ^ r) :=
  isLocalitySensitive_andHash (isLocalitySensitive_minHash (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num) r

private def leftSet : NonemptySubset := ⟨{0, 1}, ⟨0, by decide⟩⟩
private def rightSet : NonemptySubset := ⟨{1, 2}, ⟨1, by decide⟩⟩

private theorem overlap_dist : (1 : ℝ) - ((leftSet.val ∩ rightSet.val).card : ℝ) /
    (leftSet.val ∪ rightSet.val).card = 2 / 3 := by
  have hi : (leftSet.val ∩ rightSet.val).card = 1 := by decide
  have hu : (leftSet.val ∪ rightSet.val).card = 3 := by decide
  norm_num [hi, hu]

-- The pair at Jaccard distance `2 / 3` meets both banded bounds at equality.
example : bandingProb 2 2 (1 / 3) ≤
    ((Measure.pi fun _ : Fin 2 × Fin 2 => uniformOn (Set.univ : Set (Equiv.Perm (Fin 3))))
      (bandCandidate (fun π (A : NonemptySubset) => minHash π A.val) 2 2 leftSet
        rightSet)).toReal := by
  have hs := isLocalitySensitive_minHash (U := Fin 3) (d₁ := 2 / 3) (d₂ := 1) (by norm_num)
    (by norm_num) le_rfl
  have h := bandCandidate_near hs (by norm_num) 2 2 (x := leftSet) (y := rightSet)
    overlap_dist.le
  norm_num at h ⊢
  exact h

example : ((Measure.pi fun _ : Fin 2 × Fin 2 => uniformOn (Set.univ : Set (Equiv.Perm (Fin 3))))
      (bandCandidate (fun π (A : NonemptySubset) => minHash π A.val) 2 2 leftSet
        rightSet)).toReal ≤ bandingProb 2 2 (1 / 3) := by
  have hs := isLocalitySensitive_minHash (U := Fin 3) (d₁ := 0) (d₂ := 2 / 3) le_rfl
    (by norm_num) (by norm_num)
  have h := bandCandidate_far hs (by norm_num) 2 2 (x := leftSet) (y := rightSet)
    overlap_dist.ge
  norm_num at h ⊢
  exact h

end MinHash

section Continuous

private abbrev UnitInput := ↥(Set.Icc (0 : ℝ) 1)
private noncomputable def unitSeed : Measure ℝ := volume.restrict (Set.Icc 0 1)

local instance : IsProbabilityMeasure unitSeed := by
  rw [isProbabilityMeasure_iff, unitSeed, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private noncomputable def cutHash (ω : ℝ) (x : UnitInput) : Bool := decide (ω ≤ (x : ℝ))

private theorem cutCollision_compl (x y : UnitInput) :
    ({ω | cutHash ω x = cutHash ω y} : Set ℝ)ᶜ = Set.uIoc (x : ℝ) (y : ℝ) := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred, Set.mem_uIoc, cutHash, ← not_le]
  by_cases hx : ω ≤ (x : ℝ) <;> by_cases hy : ω ≤ (y : ℝ) <;> simp [hx, hy]

private theorem cutCollision_measurable (x y : UnitInput) :
    MeasurableSet {ω | cutHash ω x = cutHash ω y} := by
  have h : MeasurableSet ({ω | cutHash ω x = cutHash ω y} : Set ℝ)ᶜ := by
    rw [cutCollision_compl]
    exact measurableSet_uIoc
  simpa only [compl_compl] using h.compl

private theorem cutCollision_mass (x y : UnitInput) :
    (unitSeed {ω | cutHash ω x = cutHash ω y}).toReal = 1 - |(y : ℝ) - (x : ℝ)| := by
  have hsub : Set.uIoc (x : ℝ) (y : ℝ) ⊆ Set.Icc 0 1 := by
    intro ω hω
    rcases Set.mem_uIoc.mp hω with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨x.property.1.trans hx.le, hy.trans y.property.2⟩
    · exact ⟨y.property.1.trans hy.le, hx.trans x.property.2⟩
  have hsep : (unitSeed (Set.uIoc (x : ℝ) (y : ℝ))).toReal = |(y : ℝ) - (x : ℝ)| := by
    rw [unitSeed, Measure.restrict_apply measurableSet_uIoc, Set.inter_eq_left.mpr hsub,
      Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  have htotal := probReal_add_probReal_compl (μ := unitSeed) (cutCollision_measurable x y)
  change (unitSeed {ω | cutHash ω x = cutHash ω y}).toReal +
    (unitSeed ({ω | cutHash ω x = cutHash ω y} : Set ℝ)ᶜ).toReal = 1 at htotal
  rw [cutCollision_compl, hsep] at htotal
  linarith only [htotal]

private noncomputable def quarter : UnitInput := ⟨1 / 4, by norm_num, by norm_num⟩
private noncomputable def threeQuarters : UnitInput := ⟨3 / 4, by norm_num, by norm_num⟩

-- Two inputs at distance `1 / 2` collide under one cut with probability `1 / 2`.
example : ((Measure.pi fun _ : Fin 2 × Fin 2 => unitSeed)
    (bandCandidate cutHash 2 2 quarter threeQuarters)).toReal = 7 / 16 := by
  rw [toReal_measure_bandCandidate _ (cutCollision_measurable _ _), cutCollision_mass]
  norm_num [bandingProb, quarter, threeQuarters]

end Continuous

#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.andHash
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandCandidate
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandingProb
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.measure_andHash_collision
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.isLocalitySensitive_andHash
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.measurableSet_bandCandidate
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.toReal_measure_bandCandidate
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandingProb_monotoneOn
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandingProb_strictMonoOn
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandCandidate_near
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandCandidate_far
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.toReal_measure_bandCandidate_minHash
