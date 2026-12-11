/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RelativeNormWitnessAtThirteenOverCubeRootFive

open MetaMathlibExt Module NumberField

example {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (t : k) (T : t ^ 3 = 5) (w : K) (W : w ^ 2 + w + 1 = 0)
    (b : Basis (Fin 2) k K) (E : ⇑b = ![1, w]) (σ : K ≃ₐ[ℚ] K)
    (S : σ (algebraMap k K t) = algebraMap k K t * w) (V : σ w = w) :
    ∃ g : K, Algebra.norm k g = 2+t := by
  have H := a_relative_norm_witness_over_thirteen_in_the_splitting_field_of_x_cubed_minus_five
    t T w W b E σ S V
  exact ⟨_,H.1⟩
