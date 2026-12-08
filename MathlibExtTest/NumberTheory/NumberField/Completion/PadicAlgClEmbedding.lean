/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import MathlibExt.NumberTheory.NumberField.Completion.PadicAlgClEmbedding

open NumberField NumberField.PadicAlgClEmbedding IsDedekindDomain
open scoped NNReal

#check @NumberField.PadicAlgClEmbedding.maximalIdeal
#check @NumberField.PadicAlgClEmbedding.mem_maximalIdeal_iff
#check @NumberField.PadicAlgClEmbedding.natCast_mem_maximalIdeal
#check @NumberField.PadicAlgClEmbedding.valuation_lt_one_iff
#check @NumberField.PadicAlgClEmbedding.valuation_isEquiv_comap
#check @NumberField.PadicAlgClEmbedding.withValMap
#check @NumberField.PadicAlgClEmbedding.withValMap_apply
#check @NumberField.PadicAlgClEmbedding.isUniformInducing_withValMap
#check @NumberField.PadicAlgClEmbedding.completionEmbedding
#check @NumberField.PadicAlgClEmbedding.continuous_completionEmbedding
#check @NumberField.PadicAlgClEmbedding.completionEmbedding_coe
#check @NumberField.PadicAlgClEmbedding.range_completionEmbedding
#check @NumberField.PadicAlgClEmbedding.exists_continuous_ringHom_adicCompletion

-- Mathlib's height one prime of a finite place is a different declaration.
#check @NumberField.FinitePlace.maximalIdeal

/-- `K = ℚ`, `ℓ = 2` and `ι = algebraMap ℚ (PadicAlgCl 2)`: the embedding of the completion of
`ℚ` at `maximalIdeal ι` into `PadicAlgCl 2` is continuous, and its range is the closure of `ℚ`. -/
example :
    Continuous (completionEmbedding (algebraMap ℚ (PadicAlgCl 2))) ∧
      Set.range (completionEmbedding (algebraMap ℚ (PadicAlgCl 2))) =
        closure (Set.range (algebraMap ℚ (PadicAlgCl 2))) :=
  ⟨continuous_completionEmbedding _, range_completionEmbedding _⟩

/-- The height one prime of `𝓞 ℚ` defined by `algebraMap ℚ (PadicAlgCl 2)` contains `2`. -/
example : ((2 : ℕ) : 𝓞 ℚ) ∈ (maximalIdeal (algebraMap ℚ (PadicAlgCl 2))).asIdeal :=
  natCast_mem_maximalIdeal _

-- The existence statement for `K = ℚ`, `ℓ = 2` and `ι = algebraMap ℚ (PadicAlgCl 2)`.
#check exists_continuous_ringHom_adicCompletion (algebraMap ℚ (PadicAlgCl 2))

/-- The extension agrees with `ι` on the image of `K`, here on a product. -/
example {K : Type*} [Field K] [NumberField K] (ι : K →+* PadicAlgCl 3) (x y : K) :
    completionEmbedding ι ((x * y : K) : (maximalIdeal ι).adicCompletion K) = ι x * ι y := by
  rw [completionEmbedding_coe, map_mul]

/-- The equivalence of valuations compares any two values, not only values with `1`. -/
example {K : Type*} [Field K] [NumberField K] (ι : K →+* PadicAlgCl 2) (x y : K) :
    (maximalIdeal ι).valuation K x < (maximalIdeal ι).valuation K y ↔
      (Valued.v : Valuation (PadicAlgCl 2) ℝ≥0) (ι x) < Valued.v (ι y) :=
  (valuation_isEquiv_comap ι).lt_iff_lt

open NumberField.FinitePlace in
/-- With `NumberField.FinitePlace` open as well, `maximalIdeal ι` still elaborates to this file's
declaration, and Mathlib's absolute value `NumberField.place ι`, which is `x ↦ ‖ι x‖`, is `< 1`
exactly on it. -/
example {K : Type*} [Field K] [NumberField K] (ι : K →+* PadicAlgCl 2) (x : 𝓞 K) :
    x ∈ (maximalIdeal ι).asIdeal ↔ place ι (algebraMap (𝓞 K) K x) < 1 := by
  rw [mem_maximalIdeal_iff, NumberField.place_apply]
