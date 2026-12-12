/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RamifiedSUnitsInThePureCubicFieldOf175

open NumberField Ideal MetaMathlibExt

example {K : Type*} [Field K] [NumberField K] (t v : 𝓞 K) (b : Module.Basis (Fin 3) ℤ (𝓞 K))
    (B : ∀ i, b i = ![1, t, v] i) (T : t ^ 3 = 175) (V : t * t = 5 * v) :
    (Ideal.span ({5, t, v} : Set (𝓞 K))) ^ 3 = Ideal.span {5} :=
  (ramified_five_seven_s_unit_lattice t v b B T V).2.2.1
