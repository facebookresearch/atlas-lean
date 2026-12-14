/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.FunctionAlgebraClosure

/-!
# Tests for the uniform closure of a function algebra

The constant functions on `[0, 1]` form a function algebra, so the product of two functions in its
closure is again in its closure.
-/

namespace MathlibExtTest.Topology.ContinuousMap.FunctionAlgebraClosure

open MetaMathlibExt Set

example (f g : C(Icc (0 : ℝ) 1, ℝ))
    (hf : f ∈ closure (range fun c : ℝ => ContinuousMap.const (Icc (0 : ℝ) 1) c))
    (hg : g ∈ closure (range fun c : ℝ => ContinuousMap.const (Icc (0 : ℝ) 1) c)) :
    f * g ∈ closure (range fun c : ℝ => ContinuousMap.const (Icc (0 : ℝ) 1) c) := by
  refine (closure_add_mul_smul_mem _ ?_ ?_ ?_).2.1 f hf g hg
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩
  · rintro c _ ⟨a, rfl⟩; exact ⟨c * a, rfl⟩

end MathlibExtTest.Topology.ContinuousMap.FunctionAlgebraClosure
