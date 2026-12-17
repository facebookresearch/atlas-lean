/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FlatMGFRigidity

open InformationTheory ProbabilityTheory MeasureTheory

-- A single symmetric pair already rules out nonzero fluctuations.
example {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P] (X : A → ℝ)
    (hp : mgf X P 1 = 1) (hm : mgf X P (-1) = 1) : X =ᵐ[P] 0 :=
  ((flat_mgf_rigidity P X).2 1 one_ne_zero).mp ⟨hp,hm⟩
