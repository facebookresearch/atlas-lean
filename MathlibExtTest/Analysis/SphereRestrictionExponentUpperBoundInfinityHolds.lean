/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundInfinityHolds

@[expose] public section

/-!
# Tests for the infinite endpoint of the sphere extension estimate

The endpoint theorem implies source integrability and a finite extension norm
for every `L∞` source. A nonzero constant source also has an integrable Fourier
phase at every ambient point and a finite extension norm.

Frozen source: Optimization Problems `constants/46a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
-/

open scoped ENNReal
open MeasureTheory
open MathlibExt.Analysis.SphereRestrictionExponentWanted

namespace MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundInfinityHolds

example (f : AmbientSpace → ℂ) (hf : MemLp f ⊤ surfaceMeasure) :
    Integrable f surfaceMeasure := by
  obtain ⟨_, _, h⟩ := upperBoundInfinity_holds
  simpa using (h f hf).1 0

example (f : AmbientSpace → ℂ) (hf : MemLp f ⊤ surfaceMeasure) :
    eLpNorm (extension f) ⊤ volume < ⊤ := by
  obtain ⟨C, hC, h⟩ := upperBoundInfinity_holds
  exact (h f hf).2.trans_lt (ENNReal.mul_lt_top hC hf.eLpNorm_lt_top)

example :
    (∀ x : AmbientSpace, Integrable
      (fun y => (Real.fourierChar (-(inner ℝ y x)) : ℂ) * (1 : ℂ)) surfaceMeasure) ∧
      eLpNorm (extension (fun _ => (1 : ℂ))) ⊤ volume < ⊤ := by
  obtain ⟨C, hC, h⟩ := upperBoundInfinity_holds
  have hf : MemLp (fun _ : AmbientSpace => (1 : ℂ)) ⊤ surfaceMeasure := memLp_top_const 1
  exact ⟨(h _ hf).1, (h _ hf).2.trans_lt (ENNReal.mul_lt_top hC hf.eLpNorm_lt_top)⟩

end MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundInfinityHolds
