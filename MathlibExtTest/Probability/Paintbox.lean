/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Paintbox

/-!
# Tests for paintbox partitions of a finite set

Merging blocks by colour is computed by `decide` on partitions of `Fin 2` and `Fin 3`: a constant
colouring merges every block, distinct colours merge nothing, and the partition with one block is
kept. The paintbox with one colour of probability `a` sends the two singletons of `Fin 2` to the
partition with one block with probability `a ^ 2`; the weighted paintbox with zero total weight is
the identity matrix and with one positive weight merges everything; the Poisson paintbox with mean
`0` has no colours and is the identity matrix, so is the Poisson paintbox of any mean whose weights
are all `0`, and no paintbox splits a block. With two colours of probabilities `a` and `b` the two
singletons merge with probability `a ^ 2 + b ^ 2` and stay apart with probability `2 a b`, the two
entries of their row, which sums to `(a + b) ^ 2`. With every weight `1`, the Poisson paintbox of
mean `A` is the mixture, with the Poisson weights `e^{-A} A ^ K / K!`, of the weighted paintboxes
with `K` weights `1`; these merge the two singletons with probability `1` for `K = 1` and `1 / 2`
for `K = 2`, so the Poisson paintbox merges them with probability at least `A e^{-A}`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory ProbabilityTheory.Paintbox

namespace MathlibExtTest.Probability.Paintbox

/-- The partition of `Fin 2` into the singletons `{0}` and `{1}`. -/
abbrev bot2 : Finpartition (univ : Finset (Fin 2)) := ⊥

/-- The partition of `Fin 2` with the single block `{0, 1}`. -/
abbrev top2 : Finpartition (univ : Finset (Fin 2)) := ⊤

/-! ### Merging by colour -/

-- The colour of a point is the colour of its block.
example : blockColour bot2 (fun B => if (1 : Fin 2) ∈ B.1 then (7 : ℕ) else 3) 1 = 7 := by
  decide

example : blockColour bot2 (fun B => if (1 : Fin 2) ∈ B.1 then (7 : ℕ) else 3) 0 = 3 := by
  decide

-- One colour for every block: the two singletons merge into one block.
example : mergeByColour bot2 (fun _ => (0 : Fin 1)) = top2 := by decide

-- Distinct colours: nothing merges.
example : mergeByColour bot2 (fun B => if (0 : Fin 2) ∈ B.1 then (0 : Fin 2) else 1) = bot2 := by
  decide

-- The partition with one block stays one block, whatever its colour.
example : mergeByColour top2 (fun _ => (1 : Fin 2)) = top2 := by decide

-- On `Fin 3`, colouring `{0}` and `{2}` alike merges exactly them.
example : (2 : Fin 3) ∈ (mergeByColour (⊥ : Finpartition (univ : Finset (Fin 3)))
    (fun B => if (1 : Fin 3) ∈ B.1 then (1 : Fin 2) else 0)).part 0 := by decide

example : (1 : Fin 3) ∉ (mergeByColour (⊥ : Finpartition (univ : Finset (Fin 3)))
    (fun B => if (1 : Fin 3) ∈ B.1 then (1 : Fin 2) else 0)).part 0 := by decide

/-! ### The paintbox with given colour probabilities -/

private theorem card_parts_bot2 : Fintype.card bot2.parts = 2 := by
  rw [Fintype.card_coe]
  decide

-- One colour of probability `a`: both singletons take it and merge, with probability `a ^ 2`.
example (a : ℝ) : paintMatrix ![a] bot2 top2 = a ^ 2 := by
  have h : mergeByColour bot2 (default : bot2.parts → Fin 1) = top2 := by decide
  simp only [paintMatrix, Fintype.sum_unique, h, ite_true, Matrix.cons_val_fin_one, prod_const,
    card_univ, card_parts_bot2]

-- With one colour the singletons are never kept apart.
example (a : ℝ) : paintMatrix ![a] bot2 bot2 = 0 := by
  have h : mergeByColour bot2 (default : bot2.parts → Fin 1) ≠ bot2 := by decide
  simp only [paintMatrix, Fintype.sum_unique, h, ite_false]

-- Two colours of probabilities `a` and `b`: the two singletons merge when they take the same
-- colour, with probability `a ^ 2 + b ^ 2`.
private theorem paintMatrix_two_bot2_top2 (a b : ℝ) :
    paintMatrix ![a, b] bot2 top2 = a ^ 2 + b ^ 2 := by
  have hf : (univ.filter fun c : bot2.parts → Fin 2 => mergeByColour bot2 c = top2) =
      {fun _ => 0, fun _ => 1} := by decide
  have hne : (fun _ => 0 : bot2.parts → Fin 2) ≠ fun _ => 1 := by decide
  rw [paintMatrix, ← Finset.sum_filter, hf, Finset.sum_pair hne]
  simp [prod_const, card_univ]

-- They stay apart when they take different colours, with probability `2 a b`.
private theorem paintMatrix_two_bot2_bot2 (a b : ℝ) :
    paintMatrix ![a, b] bot2 bot2 = 2 * a * b := by
  have hf : (univ.filter fun c : bot2.parts → Fin 2 => mergeByColour bot2 c = bot2) =
      {fun B => if (0 : Fin 2) ∈ B.1 then 0 else 1,
        fun B => if (0 : Fin 2) ∈ B.1 then 1 else 0} := by decide
  have hne : (fun B => if (0 : Fin 2) ∈ B.1 then 0 else 1 : bot2.parts → Fin 2) ≠
      fun B => if (0 : Fin 2) ∈ B.1 then 1 else 0 := by decide
  have hparts : bot2.parts = {{0}, {1}} := by decide
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [paintMatrix, ← Finset.sum_filter, hf, Finset.sum_pair hne]
  simp only [Finset.prod_coe_sort bot2.parts
      (fun B => ![a, b] (if (0 : Fin 2) ∈ B then 0 else 1)),
    Finset.prod_coe_sort bot2.parts (fun B => ![a, b] (if (0 : Fin 2) ∈ B then 1 else 0)), hparts,
    Finset.prod_pair h01]
  simp
  ring

-- The two entries make up the row of the two singletons, which sums to `(a + b) ^ 2`.
example (a b : ℝ) :
    paintMatrix ![a, b] bot2 top2 + paintMatrix ![a, b] bot2 bot2 = (a + b) ^ 2 := by
  rw [paintMatrix_two_bot2_top2, paintMatrix_two_bot2_bot2]
  ring

/-! ### The paintbox with given colour weights -/

-- Zero total weight: nothing merges.
example : weightPaintMatrix ![(0 : ℝ)] bot2 bot2 = 1 := by
  simp [weightPaintMatrix]

example : weightPaintMatrix (fun j : Fin 0 => (j : ℝ)) top2 top2 = 1 := by
  simp [weightPaintMatrix]

-- One positive weight is the colour probability `1`: everything merges.
example : weightPaintMatrix ![(2 : ℝ)] bot2 top2 = 1 := by
  have h : mergeByColour bot2 (default : bot2.parts → Fin 1) = top2 := by decide
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  simp only [weightPaintMatrix, Matrix.cons_val_fin_one, h2, ite_false,
    paintMatrix, Fintype.sum_unique, h, ite_true, prod_const, card_univ, card_parts_bot2]
  norm_num

example : weightPaintMatrix ![(2 : ℝ)] bot2 bot2 = 0 := by
  have h : mergeByColour bot2 (default : bot2.parts → Fin 1) ≠ bot2 := by decide
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  simp only [weightPaintMatrix, Matrix.cons_val_fin_one, h2, ite_false,
    paintMatrix, Fintype.sum_unique, h]

/-! ### The Poisson paintbox -/

private theorem poissonMeasure_zero : poissonMeasure 0 = Measure.dirac 0 := by
  ext s hs
  rw [poissonMeasure, Measure.sum_apply _ hs, tsum_eq_single 0]
  · simp
  · intro m hm
    simp [hm]

-- Mean `0`: there are no colours, and the Poisson paintbox is the identity matrix.
example (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (poissonPaintMatrix (α := Fin 2) 0 ν : Matrix _ _ ℝ) = 1 := by
  funext P Q
  simp only [poissonPaintMatrix, poissonMeasure_zero]
  rw [Measure.dirac_prod, integral_map (by fun_prop) (by
    exact (Measurable.aestronglyMeasurable (by
      exact measurable_from_prod_countable_right fun K => by
        exact (measurable_weightPaintMatrix K P Q).comp
          (measurable_pi_iff.2 fun j => measurable_pi_apply (j : ℕ)))))]
  simp [weightPaintMatrix]

-- All weights `0`: whatever the number of colours, nothing merges.
example (A : NNReal) :
    (poissonPaintMatrix (α := Fin 2) A (Measure.dirac 0) : Matrix _ _ ℝ) = 1 := by
  funext P Q
  have hpi : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : ℝ)), ∀ j, y j = 0 :=
    ae_all_iff.2 fun j =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.dirac (0 : ℝ)) j)
        |>.quasiMeasurePreserving.ae ((ae_dirac_iff (measurableSet_singleton 0)).2 rfl)
  have hae : ∀ᵐ x ∂(poissonMeasure A).prod
      (Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : ℝ)),
      weightPaintMatrix (fun j : Fin x.1 => x.2 j) P Q = (1 : Matrix _ _ ℝ) P Q :=
    (Measure.quasiMeasurePreserving_snd.ae hpi).mono fun x hx => by simp [weightPaintMatrix, hx]
  simp only [poissonPaintMatrix]
  rw [integral_congr_ae hae]
  simp

-- One colour of weight `1` merges the two singletons.
private theorem weightPaintMatrix_ones_one :
    weightPaintMatrix (fun _ : Fin 1 => (1 : ℝ)) bot2 top2 = 1 := by
  have h : mergeByColour bot2 (default : bot2.parts → Fin 1) = top2 := by decide
  simp only [weightPaintMatrix, one_ne_zero, ite_false, paintMatrix, Fintype.sum_unique, h,
    ite_true, prod_const, card_univ, card_parts_bot2]
  norm_num

-- Two colours of weight `1` merge them with probability `1 / 2`.
example : weightPaintMatrix (fun _ : Fin 2 => (1 : ℝ)) bot2 top2 = 1 / 2 := by
  have hs : (∑ _j : Fin 2, (1 : ℝ)) = 2 := by norm_num
  have hw : (fun _ : Fin 2 => (1 : ℝ) / 2) = ![1 / 2, 1 / 2] := by
    funext j
    fin_cases j <;> rfl
  simp only [weightPaintMatrix, hs, two_ne_zero, ite_false, hw, paintMatrix_two_bot2_top2]
  norm_num

-- Every weight `1`: the Poisson paintbox is the Poisson mixture of the weighted paintboxes with
-- `K` weights `1`.
private theorem poissonPaintMatrix_dirac_one (A : NNReal)
    (P Q : Finpartition (univ : Finset (Fin 2))) :
    poissonPaintMatrix A (Measure.dirac 1) P Q = ∑' K : ℕ,
      Real.exp (-A) * A ^ K / K.factorial * weightPaintMatrix (fun _ : Fin K => (1 : ℝ)) P Q := by
  have hpi : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (1 : ℝ)), ∀ j, y j = 1 :=
    ae_all_iff.2 fun j =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.dirac (1 : ℝ)) j)
        |>.quasiMeasurePreserving.ae ((ae_dirac_iff (measurableSet_singleton 1)).2 rfl)
  have hae : ∀ᵐ x ∂(poissonMeasure A).prod
      (Measure.infinitePi fun _ : ℕ => Measure.dirac (1 : ℝ)),
      weightPaintMatrix (fun j : Fin x.1 => x.2 j) P Q =
        weightPaintMatrix (fun _ : Fin x.1 => (1 : ℝ)) P Q :=
    (Measure.quasiMeasurePreserving_snd.ae hpi).mono fun x hx => by simp [hx]
  have hmap : ((poissonMeasure A).prod
      (Measure.infinitePi fun _ : ℕ => Measure.dirac (1 : ℝ))).map Prod.fst =
      poissonMeasure A := by
    simp [Measure.map_fst_prod]
  have hint := integral_map (μ := (poissonMeasure A).prod
      (Measure.infinitePi fun _ : ℕ => Measure.dirac (1 : ℝ)))
    (f := fun K : ℕ => weightPaintMatrix (fun _ : Fin K => (1 : ℝ)) P Q)
    measurable_fst.aemeasurable AEStronglyMeasurable.of_discrete
  simp only [poissonPaintMatrix]
  rw [integral_congr_ae hae, ← hint, hmap, integral_poissonMeasure]
  simp only [smul_eq_mul]

-- So the Poisson paintbox with every weight `1` merges the two singletons with probability at
-- least `A e^{-A}`, the probability of exactly one colour: positive for `A > 0`.
example (A : NNReal) : A * Real.exp (-A) ≤ poissonPaintMatrix A (Measure.dirac 1) bot2 top2 := by
  have hrow : ∀ K : ℕ, weightPaintMatrix (fun _ : Fin K => (1 : ℝ)) ∈
      Matrix.rowStochastic ℝ (Finpartition (univ : Finset (Fin 2))) :=
    fun K => weightPaintMatrix_mem_rowStochastic fun _ => zero_le_one
  have hnn : ∀ K : ℕ, 0 ≤ Real.exp (-A) * A ^ K / K.factorial *
      weightPaintMatrix (fun _ : Fin K => (1 : ℝ)) bot2 top2 :=
    fun K => mul_nonneg (by positivity) (Matrix.nonneg_of_mem_rowStochastic (hrow K))
  have hsum : Summable fun K : ℕ => Real.exp (-A) * A ^ K / K.factorial *
      weightPaintMatrix (fun _ : Fin K => (1 : ℝ)) bot2 top2 :=
    Summable.of_nonneg_of_le hnn
      (fun K => mul_le_of_le_one_right (by positivity)
        (Matrix.le_one_of_mem_rowStochastic (hrow K)))
      (hasSum_one_poissonMeasure A).summable
  rw [poissonPaintMatrix_dirac_one]
  calc (A : ℝ) * Real.exp (-A) = Real.exp (-A) * A ^ 1 / (Nat.factorial 1) *
        weightPaintMatrix (fun _ : Fin 1 => (1 : ℝ)) bot2 top2 := by
        rw [weightPaintMatrix_ones_one]
        simp
        ring
    _ ≤ _ := hsum.le_tsum 1 fun K _ => hnn K

-- No paintbox splits the block of `top2`.
example (A : NNReal) (ν : Measure ℝ) : poissonPaintMatrix A ν top2 bot2 = 0 := by
  have h : ¬top2 ≤ bot2 := fun h => absurd (le_antisymm h bot_le) (by decide)
  simp [poissonPaintMatrix, weightPaintMatrix_eq_zero_of_not_le _ h]

end MathlibExtTest.Probability.Paintbox
