/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.Completion.PadicAlgClEmbedding

open NumberField NumberField.PadicAlgClEmbedding IsDedekindDomain

#check @NumberField.PadicAlgClEmbedding.place
#check @NumberField.PadicAlgClEmbedding.mem_place_iff
#check @NumberField.PadicAlgClEmbedding.natCast_mem_place
#check @NumberField.PadicAlgClEmbedding.valuation_lt_one_iff
#check @NumberField.PadicAlgClEmbedding.valuation_lt_pow_iff
#check @NumberField.PadicAlgClEmbedding.withValMap
#check @NumberField.PadicAlgClEmbedding.withValMap_apply
#check @NumberField.PadicAlgClEmbedding.isUniformInducing_withValMap
#check @NumberField.PadicAlgClEmbedding.completionEmbedding
#check @NumberField.PadicAlgClEmbedding.continuous_completionEmbedding
#check @NumberField.PadicAlgClEmbedding.completionEmbedding_coe
#check @NumberField.PadicAlgClEmbedding.range_completionEmbedding
#check @NumberField.PadicAlgClEmbedding.exists_continuous_ringHom_adicCompletion

/-- `K = ℚ`, `ℓ = 2` and `ι = algebraMap ℚ (PadicAlgCl 2)`: the embedding of the completion of
`ℚ` at `place ι` into `PadicAlgCl 2` is continuous, and its range is the closure of `ℚ`. -/
example :
    Continuous (completionEmbedding (algebraMap ℚ (PadicAlgCl 2))) ∧
      Set.range (completionEmbedding (algebraMap ℚ (PadicAlgCl 2))) =
        closure (Set.range (algebraMap ℚ (PadicAlgCl 2))) :=
  ⟨continuous_completionEmbedding _, range_completionEmbedding _⟩

/-- The place of `ℚ` defined by `algebraMap ℚ (PadicAlgCl 2)` contains `2`. -/
example : ((2 : ℕ) : 𝓞 ℚ) ∈ (place (algebraMap ℚ (PadicAlgCl 2))).asIdeal :=
  natCast_mem_place _

-- The existence statement for `K = ℚ`, `ℓ = 2` and `ι = algebraMap ℚ (PadicAlgCl 2)`.
#check exists_continuous_ringHom_adicCompletion (algebraMap ℚ (PadicAlgCl 2))

/-- The extension agrees with `ι` on the image of `K`, here on a product. -/
example {K : Type*} [Field K] [NumberField K] (ι : K →+* PadicAlgCl 3) (x y : K) :
    completionEmbedding ι ((x * y : K) : (place ι).adicCompletion K) = ι x * ι y := by
  rw [completionEmbedding_coe, map_mul]
