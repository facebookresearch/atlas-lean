/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.Analysis.HadamardWellPosedWanted

/-- **Hadamard well-posedness and ill-posedness of a linear operator equation.** Let `X`
and `Y` be normed spaces over `𝕜 ∈ {ℝ, ℂ}` (as `RCLike 𝕜`) and let `T : X →L[𝕜] Y` be a
bounded linear operator. The equation `T x = y` is well-posed in the sense of Hadamard
if all three of the following hold: existence, `Function.Surjective T` (for every `y ∈ Y`
there is `x ∈ X` with `T x = y`); uniqueness, `Function.Injective T` (for every `y ∈ Y`
there is at most one `x ∈ X` with `T x = y`, i.e. `ker T = {0}`); and stability, every
two-sided inverse `g : Y → X` of `T` is `Continuous` for the norm topologies (so the
inverse map `T⁻¹ : Y → X` is continuous). The equation is ill-posed if at least one of
the three fails, i.e. ill-posedness is the negation of well-posedness.

Sources: H. W. Engl, M. Hanke, and A. Neubauer, _Regularization of Inverse Problems_,
Mathematics and Its Applications 375, Springer, 1996, Section 1.1
(https://doi.org/10.1007/978-94-009-1740-8); A. Kirsch, _An Introduction to the
Mathematical Theory of Inverse Problems_, 3rd ed., Applied Mathematical Sciences 120,
Springer, 2021, Section 1.1 (https://doi.org/10.1007/978-3-030-63343-1). -/
public def_wanted hadamardWellPosed {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) :
    (WP : { WP : Prop // WP ↔
      (Function.Surjective ⇑T ∧ Function.Injective ⇑T ∧
        ∀ g : Y → X, Function.LeftInverse g ⇑T → Function.RightInverse g ⇑T →
          Continuous g) }) ×
    { IP : Prop // IP ↔ ¬WP.val }

end MathlibExt.Analysis.HadamardWellPosedWanted
