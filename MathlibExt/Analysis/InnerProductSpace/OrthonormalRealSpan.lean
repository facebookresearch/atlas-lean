/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Inner products on the closed real span of an orthonormal family are real

For an orthonormal family `v` in a complex inner product space, the inner product of any two vectors in
the closure of the real span of `v` is real.

## Main declarations

* `Orthonormal.inner_im_eq_zero_of_mem_closure_span_real`
-/

@[expose] public section

open Set Complex

namespace Orthonormal

/-- For an orthonormal family `v`, `Im ⟪x, y⟫ = 0` for all `x`, `y` in the closure of the real span of
`v`. -/
theorem inner_im_eq_zero_of_mem_closure_span_real {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : ι → E)
    (hv : Orthonormal ℂ v) :
    ∀ x ∈ closure (↑(Submodule.span ℝ (Set.range v)) : Set E),
      ∀ y ∈ closure (↑(Submodule.span ℝ (Set.range v)) : Set E),
        (inner ℂ x y).im = 0 := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hreal (i j : ι) : (inner ℂ (v i) (v j)).im = 0 := by
    rw [(orthonormal_iff_ite.mp hv) i j]
    split
    · simp
    · simp
  let R (x : E) : Submodule ℝ E :=
    { carrier := {y | (inner ℂ x y).im = 0}
      zero_mem' := by simp
      add_mem' := by
        intro y z hy hz
        change (inner ℂ x y).im = 0 at hy
        change (inner ℂ x z).im = 0 at hz
        change (inner ℂ x (y + z)).im = 0
        rw [inner_add_right, Complex.add_im, hy, hz, add_zero]
      smul_mem' := by
        intro r y hy
        change (inner ℂ x y).im = 0 at hy
        change (inner ℂ x ((r : ℂ) • y)).im = 0
        calc
          (inner ℂ x ((r : ℂ) • y)).im =
              (((r : ℂ) * inner ℂ x y).im) := by
                simp only [inner_smul_right]
          _ = r * (inner ℂ x y).im := by
                simp [Complex.mul_im]
          _ = 0 := by rw [hy, mul_zero] }
  have hR (i : ι) : S ≤ R (v i) := by
    change Submodule.span ℝ (Set.range v) ≤ R (v i)
    apply Submodule.span_le.2
    intro y hy
    rcases hy with ⟨j, rfl⟩
    change (inner ℂ (v i) (v j)).im = 0
    exact hreal i j
  have hspan (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) :
      (inner ℂ x y).im = 0 := by
    have hRy : S ≤ R y := by
      change Submodule.span ℝ (Set.range v) ≤ R y
      apply Submodule.span_le.2
      intro z hz
      rcases hz with ⟨i, rfl⟩
      change (inner ℂ y (v i)).im = 0
      have h := hR i hy
      change (inner ℂ (v i) y).im = 0 at h
      rw [← inner_conj_symm]
      change -((inner ℂ (v i) y).im) = 0
      exact neg_eq_zero.mpr h
    have h := hRy hx
    change (inner ℂ y x).im = 0 at h
    rw [← inner_conj_symm]
    change -((inner ℂ y x).im) = 0
    exact neg_eq_zero.mpr h
  have hclosedL (y : E) :
      IsClosed {x : E | (inner ℂ x y).im = 0} := by
    apply isClosed_eq
    · exact Complex.continuous_im.comp (continuous_id.inner continuous_const)
    · exact continuous_const
  have hclosedR (x : E) :
      IsClosed {y : E | (inner ℂ x y).im = 0} := by
    apply isClosed_eq
    · exact Complex.continuous_im.comp (continuous_const.inner continuous_id)
    · exact continuous_const
  change ∀ x ∈ closure (↑S : Set E), ∀ y ∈ closure (↑S : Set E),
    (inner ℂ x y).im = 0
  have hfirst (x : E) (hx : x ∈ closure (↑S : Set E))
      (y : E) (hy : y ∈ S) : (inner ℂ x y).im = 0 := by
    exact
      (closure_minimal
        (fun z hz ↦ hspan z hz y hy)
        (hclosedL y)) hx
  intro x hx y hy
  exact
    (closure_minimal
      (fun z hz ↦ hfirst x hx z hz)
      (hclosedR x)) hy

end Orthonormal
