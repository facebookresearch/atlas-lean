/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.ChainComplexKernelTail

/-!
# Global inference for the positive chain embedding

The canonical `ChainComplex.kernelTailEmbedding`, `n ↦ n+1`, preserves and
reflects differential relations. Its positive image is closed under incoming
chain differentials. These global instances expose those properties on `down ℕ`.
-/

@[expose] public section
set_option autoImplicit false

namespace ComplexShape

/-- The canonical positive chain embedding preserves and reflects adjacent relations. -/
instance instIsRelIffKernelTailEmbedding :
    ChainComplex.kernelTailEmbedding.IsRelIff :=
  instIsRelIffEmbeddingDown'Add (1 : ℕ) 1

/-- The positive image of the canonical chain embedding is incoming-closed. -/
instance instIsTruncLEKernelTailEmbedding :
    ChainComplex.kernelTailEmbedding.IsTruncLE :=
  instIsTruncLEEmbeddingDown'Add (1 : ℕ) 1

/-- The positive natural embedding is the canonical kernel-tail embedding. -/
abbrev positiveNatEmbedding : (down ℕ).Embedding (down ℕ) :=
  ChainComplex.kernelTailEmbedding

/-- Relation reflection for the canonical positive embedding. -/
theorem instIsRelIffPositiveNatEmbedding : positiveNatEmbedding.IsRelIff := inferInstance

/-- Incoming closure for the canonical positive embedding. -/
theorem instIsTruncLEPositiveNatEmbedding : positiveNatEmbedding.IsTruncLE := inferInstance

/-- The positive embedding shifts each index by one. -/
theorem positiveNatEmbedding_f (i : ℕ) : positiveNatEmbedding.f i = i + 1 :=
  ChainComplex.kernelTailEmbedding_f i

/-- The positive embedding sends degree zero to degree one. -/
theorem positiveNatEmbedding_f_zero : positiveNatEmbedding.f 0 = 1 :=
  ChainComplex.kernelTailEmbedding_f_zero

/-- The positive embedding sends degree one to degree two. -/
theorem positiveNatEmbedding_f_one : positiveNatEmbedding.f 1 = 2 :=
  ChainComplex.kernelTailEmbedding_f_one

end ComplexShape
