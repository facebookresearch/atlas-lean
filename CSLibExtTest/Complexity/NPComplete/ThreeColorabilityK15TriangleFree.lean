/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFree

/-! # 3-COLORABILITY OF (K_{1,5}, TRIANGLE)-FREE GRAPHS belongs to NP: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFree

-- The theorem, in the form stated for the problem.
example : threeColorabilityK15TriangleFreeDec ∈ Cslib.Complexity.NP :=
  threeColorabilityK15TriangleFree_mem_NP

-- The same membership in the class of `MetaMathlibExt.ComplexityTheory`.
example : threeColorabilityK15TriangleFreeDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  threeColorabilityK15TriangleFree_mem_NP

#print axioms threeColorabilityK15TriangleFree_mem_NP

end
