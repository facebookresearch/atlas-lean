/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Star hulls of function classes and sub-root functions -/

@[expose] public section

open Set
open scoped NNReal

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {𝓧 : Type*}

/-- **Star hull around zero.** Let `𝓧` be a set and let `F` be a nonempty class of functions
`𝓧 → ℝ`. The star hull of `F` around `0` is
$$\operatorname{star}(F, 0) = \{\alpha f : \alpha \in [0, 1],\ f \in F\},$$
where $(\alpha f)(x) = \alpha f(x)$. The proof `_hF` that `F` is nonempty fixes the domain of
the definition; the formula does not use it.

Source: P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher complexities*, Ann.
Statist. 33(4) (2005), 1497–1537, <https://doi.org/10.1214/009053605000000282>, §2, read in the
reprint arXiv:math/0508275v1, p. 7. The source defines
$\operatorname{star}(F, f_0) = \{f_0 + \alpha(f - f_0) : f \in F,\ \alpha \in [0, 1]\}$ for a
function $f_0$; this is the case $f_0 = 0$. -/
def starHull (F : Set (𝓧 → ℝ)) (_hF : F.Nonempty) : Set (𝓧 → ℝ) :=
  {α • f | (α ∈ Icc (0 : ℝ) 1) (f ∈ F)}

/-- **Star-shaped classes.** A nonempty class `F` of functions `𝓧 → ℝ` is star-shaped around `0`
when $\operatorname{star}(F, 0) = F$. This holds exactly when `F` is star-convex at `0`
(`StarConvex ℝ 0 F`): $\alpha f \in F$ for every $f \in F$ and every $\alpha \in [0, 1]$.

The equivalence is derived here. -/
theorem starHull_eq_self_iff {F : Set (𝓧 → ℝ)} (hF : F.Nonempty) :
    starHull F hF = F ↔ StarConvex ℝ 0 F := by
  rw [starConvex_zero_iff]
  constructor
  · intro h f hf a ha₀ ha₁
    rw [← h]
    exact ⟨a, ⟨ha₀, ha₁⟩, f, hf, rfl⟩
  · intro h
    ext g
    constructor
    · rintro ⟨a, ⟨ha₀, ha₁⟩, f, hf, rfl⟩
      exact h hf ha₀ ha₁
    · intro hg
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, g, hg, one_smul ℝ g⟩

/-- **A convex class containing zero is star-shaped around zero.** If a class `F` of functions
`𝓧 → ℝ` is convex and contains the zero function, then $\operatorname{star}(F, 0) = F$.

Source: Bartlett, Bousquet and Mendelson (2005), Remark 5.5, reprint p. 25: convexity ensures
that a class is star-shaped around any of its elements. This is the case of the element `0`. -/
theorem starHull_eq_self_of_convex {F : Set (𝓧 → ℝ)} (hconv : Convex ℝ F)
    (h0 : (0 : 𝓧 → ℝ) ∈ F) : starHull F ⟨0, h0⟩ = F :=
  (starHull_eq_self_iff ⟨0, h0⟩).2 (hconv.starConvex h0)

/-- **Sub-root function.** A function $\psi : [0, \infty) \to [0, \infty)$, here
`ψ : ℝ≥0 → ℝ≥0`, is sub-root if it is nondecreasing and the ratio $r \mapsto \psi(r)/\sqrt{r}$
is nonincreasing on $(0, \infty)$. Nonnegativity of `ψ` holds by its codomain, and the ratio is
compared only at positive `r`.

Source: Bartlett, Bousquet and Mendelson (2005), Definition 3.1, reprint p. 9. -/
def IsSubRoot (ψ : ℝ≥0 → ℝ≥0) : Prop :=
  Monotone ψ ∧ AntitoneOn (fun r : ℝ≥0 => (ψ r : ℝ) / Real.sqrt r) (Ioi 0)

end CSLibExt.MachineLearning.GeneralizationBounds
