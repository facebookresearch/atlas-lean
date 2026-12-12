/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.Algebra.Homology.ElementEuler

/-!
# Tests for one-element Euler characteristics
-/

@[expose] public section

#check Module.ElementEulerFiniteLength
#check @Module.elementEulerCharacteristic
#check @Module.elementEulerCharacteristic_congr
#check @Module.range_lsmul_eq_smul_top
#check @Module.lsmul_eq_restrictScalars_algebraMap
#check @Module.lsmulKernelRestrictScalarsEquiv
#check @Module.lsmulCokernelRestrictScalarsEquiv
#check @Module.length_lsmul_kernel_eq_of_surjective
#check @Module.length_lsmul_cokernel_eq_of_surjective
#check @Module.ElementEulerFiniteLength.changeRingOfSurjective
#check @Module.elementEulerCharacteristic_changeRingOfSurjective
#check @Module.quotient_lsmul_eq_zero_of_mem
#check @Module.quotient_lsmul_injective_of_not_mem
#check @Module.elementCokernelEquivQuotSMulTop
#check @Module.ElementEulerFiniteLength.of_module_length
#check @Module.ElementEulerFiniteLength.of_injective
#check @Module.elementEulerCharacteristic_eq_quotient_of_injective
#check @Module.elementEulerCharacteristic_eq_zero_of_lsmul_eq_zero
#check @Module.elementEulerCharacteristic_quotient_prime_eq_zero_of_mem
#check @Module.elementEulerCharacteristic_quotient_prime_eq_length_of_not_mem
#check @Module.isMaximal_of_isAssociatedPrime_of_cokernel_length_ne_top
#check @Module.ElementEulerFiniteLength.quotient_prime_of_isAssociatedPrime
#check @Module.ElementEulerFiniteLength.of_shortExact
#check @Module.ElementEulerFiniteLength.equiv
#check @Module.elementEulerCharacteristic_equiv
#check @Module.length_lsmul_cokernel_ringEquiv
#check @Module.ElementEulerFiniteLength.ringEquiv
#check @Module.elementEulerCharacteristic_ringEquiv
#check @Module.elementCokernel_length_ne_top_of_surjective
#check @Module.elementLeftCokernel_length_ne_top_of_shortExact
#check @Module.elementEulerCharacteristic_additive

#print axioms Module.elementEulerCharacteristic_eq_quotient_of_injective
#print axioms Module.elementEulerCharacteristic_congr
#print axioms Module.elementEulerCharacteristic_changeRingOfSurjective
#print axioms Module.quotient_lsmul_injective_of_not_mem
#print axioms Module.elementEulerCharacteristic_eq_zero_of_lsmul_eq_zero
#print axioms Module.elementEulerCharacteristic_quotient_prime_eq_zero_of_mem
#print axioms Module.elementEulerCharacteristic_quotient_prime_eq_length_of_not_mem
#print axioms Module.isMaximal_of_isAssociatedPrime_of_cokernel_length_ne_top
#print axioms Module.ElementEulerFiniteLength.quotient_prime_of_isAssociatedPrime
#print axioms Module.ElementEulerFiniteLength.of_shortExact
#print axioms Module.elementEulerCharacteristic_equiv
#print axioms Module.length_lsmul_cokernel_ringEquiv
#print axioms Module.elementEulerCharacteristic_ringEquiv
#print axioms Module.elementLeftCokernel_length_ne_top_of_shortExact
#print axioms Module.elementEulerCharacteristic_additive
