/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated.RelativeSmallness
public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGeneratedFactorization

@[expose] public section
set_option autoImplicit false

universe w u v
open CategoryTheory Limits MorphismProperty
open CategoryTheory.SmallObject

namespace UniformRelativeGenerationReadback

variable {M : Type u} [Category.{v} M] [HomotopicalAlgebra.ModelCategory M]

/-- Conventional source smallness constructs both complete model-category factorization records. -/
theorem constructedFactors
    (I J : MorphismProperty M) [I.IsSmall.{w}] [J.IsSmall.{w}]
    [LocallySmall.{w} M] [HasCoproducts.{w} M]
    (hI : UniformRelativeSourceSmallness.{w} I)
    (hJ : UniformRelativeSourceSmallness.{w} J)
    (hIteration : ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], HasIterationOfShape κ.ord.ToType M)
    (hIrlp : I.rlp = HomotopicalAlgebra.trivialFibrations M)
    (hJrlp : J.rlp = HomotopicalAlgebra.fibrations M) :
    Nonempty
      (FunctorialFactorizationData (HomotopicalAlgebra.cofibrations M)
          (HomotopicalAlgebra.trivialFibrations M) ×
        FunctorialFactorizationData (HomotopicalAlgebra.trivialCofibrations M)
          (HomotopicalAlgebra.fibrations M)) := by
  obtain ⟨κ, hκ, hb, d, _, _⟩ :=
    HomotopicalAlgebra.exists_cofibrantGenerationData_of_uniform_relative_smallness
      I J hI hJ hIteration hIrlp hJrlp
  let : Fact κ.IsRegular := hκ
  let : OrderBot κ.ord.ToType := hb
  exact ⟨(d.cofibrantFactorizationData, d.fibrantFactorizationData)⟩

end UniformRelativeGenerationReadback

#check @CategoryTheory.SmallObject.exists_common_relative_source_bound
#check @CategoryTheory.SmallObject.isCardinalForSmallObjectArgument_of_uniform_bounds
#check @CategoryTheory.SmallObject.exists_common_relative_generation_cardinal
#check @HomotopicalAlgebra.exists_cofibrantGenerationData_of_uniform_relative_smallness

#print axioms CategoryTheory.SmallObject.exists_common_relative_source_bound
#print axioms CategoryTheory.SmallObject.isCardinalForSmallObjectArgument_of_uniform_bounds
#print axioms CategoryTheory.SmallObject.exists_common_relative_generation_cardinal
#print axioms HomotopicalAlgebra.exists_cofibrantGenerationData_of_uniform_relative_smallness
#print axioms UniformRelativeGenerationReadback.constructedFactors
