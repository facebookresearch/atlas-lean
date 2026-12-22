/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.Algebra.Homology.ElementEulerPrimeFiltration

/-!
# Tests for prime-filtration Euler decompositions
-/

@[expose] public section

#check Module.ElementEulerPrimeFactor
#check @Module.ElementEulerPrimeFactor.value
#check @Module.ElementEulerPrimeFactor.value_eq_ite
#check @Module.ElementEulerPrimeFactor.localLengthAt
#check @Module.ElementEulerPrimeFactor.eq_iff_prime_eq
#check @Module.ElementEulerPrimeFactor.count_eq_countP_prime
#check @Module.ElementEulerPrimeFactor.localLengthAt_eq_one
#check @Module.ElementEulerPrimeFactor.localLengthAt_eq_zero_of_not_le
#check Module.ElementEulerPrimeDecomposition
#check @Module.ElementEulerPrimeDecomposition.localized_length_eq_countP_of_minimal
#check @Module.ElementEulerPrimeDecomposition.exists_factor_prime_eq_of_isMin
#check @Module.ElementEulerPrimeDecomposition.eq_sum_localizedLength_mul
#check @Module.ElementEulerPrimeDecomposition.factor_minimal_support_of_not_mem_of_supportDim_le_one
#check @Module.ElementEulerPrimeDecomposition.factor_prime_isMin_of_not_mem_of_supportDim_le_one
#check @Module.ElementEulerPrimeDecomposition.eq_sum_localizedLength_mul_of_supportDim_le_one
#check @Module.ElementEulerPrimeDecomposition.eq_sum_localizedLength_mul_ite_of_supportDim_le_one
#check @Module.exists_elementEulerPrimeDecomposition

#print axioms Module.exists_elementEulerPrimeDecomposition
#print axioms Module.ElementEulerPrimeFactor.value_eq_ite
#print axioms Module.ElementEulerPrimeFactor.localLengthAt_eq_one
#print axioms Module.ElementEulerPrimeFactor.localLengthAt_eq_zero_of_not_le
#print axioms Module.ElementEulerPrimeDecomposition.localized_length_eq_countP_of_minimal
#print axioms Module.ElementEulerPrimeDecomposition.exists_factor_prime_eq_of_isMin
#print axioms Module.ElementEulerPrimeDecomposition.eq_sum_localizedLength_mul
#print axioms Module.ElementEulerPrimeDecomposition.factor_prime_isMin_of_not_mem_of_supportDim_le_one
#print axioms Module.ElementEulerPrimeDecomposition.eq_sum_localizedLength_mul_of_supportDim_le_one
#print axioms Module.ElementEulerPrimeDecomposition.eq_sum_localizedLength_mul_ite_of_supportDim_le_one
