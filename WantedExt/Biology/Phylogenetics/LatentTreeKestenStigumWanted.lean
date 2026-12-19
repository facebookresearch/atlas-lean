/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LatentTreeKestenStigum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sample complexity of balanced latent-tree reconstruction

The procedure sees only the labelled leaf samples, not a tree ordering, hidden states,
branch lengths, or a rate matrix. The constants in the sample budget are chosen before the
unknown model. Statements use natural logarithms and heights tending to infinity.
-/

@[expose] public section

namespace LatentTree

open Filter MeasureTheory
open scoped Topology ENNReal

/-- For `0 < f < g < log √2` and every prescribed length tolerance `ε>0`, there are
`κ=κ(f,g,ε)>0` and a leaf-only estimator. For every `δ>0` and all sufficiently large heights
`h`, for every balanced Gaussian tree with `n=2^h` fixed labels and all lengths in `(f,g)`,
`⌈κ(log n)²⌉` i.i.d. leaf samples recover the labelled topology on a measurable event of
probability at least `1−δ`. On that same event, every non-root-incident length and the sum
of the two root-incident lengths are estimated with absolute error strictly below `ε`.
The two root-incident lengths are not required to be individually identifiable.

Sources: E. Mossel, S. Roch and A. Sly, *Robust estimation of latent tree graphical models:
inferring hidden states with inexact parameters*, Theorem 1, §§1.1–1.2 and 2.3–2.4
(arXiv:1109.4668). -/
public theorem_wanted gaussian_polylog_reconstruction {f g : ℝ} (hf : 0 < f) (hfg : f < g)
    (hg : g < Real.log (Real.sqrt 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ κ > 0, ∃ a : Estimator ℝ, ∀ δ > 0, ∀ᶠ h : ℕ in atTop,
      ∀ T : BalancedTree h, InBounds T f g →
        Succeeds (gaussianJoint T).snd (sampleBudget κ h) a (Recovers ε) T δ

/-- For `q ≥ 2`, `0 < f < g < log √2` and every prescribed length tolerance `ε>0`, there
are `κ=κ(q,f,g,ε)>0` and a single estimator not given the rate matrix. For each fixed
unknown strictly positive reversible normalized `q`-state model, each `δ>0` and all
sufficiently large heights `h`, the estimator succeeds with probability at least `1−δ` for
every tree with lengths in `(f,g)` from `⌈κ(log n)²⌉` i.i.d. leaf samples at `n=2^h`.
Success means the correct labelled topology and simultaneous absolute errors strictly below
`ε` for each non-root-incident length and for the sum of the two root-incident lengths.
The height cutoff may depend on the fixed generator, not the choice of tree at that height.

Sources: E. Mossel, S. Roch and A. Sly, *Robust estimation of latent tree graphical models:
inferring hidden states with inexact parameters*, Theorem 3, §3 (fixing `Q`), Proposition 5
(arXiv:1109.4668). -/
public theorem_wanted gtr_polylog_reconstruction {q : ℕ} (hq : 2 ≤ q) {f g : ℝ} (hf : 0 < f)
    (hfg : f < g) (hg : g < Real.log (Real.sqrt 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ κ > 0, ∃ a : Estimator (Fin q), ∀ M : GTR q, ∀ δ > 0, ∀ᶠ h : ℕ in atTop,
      ∀ T : BalancedTree h, InBounds T f g →
        Succeeds (gtrLeaves T M) (sampleBudget κ h) a (Recovers ε) T δ

/-- If `0 < f < g` and `log √2 < g`, there is a `γ>0` such that no estimator of labelled
Gaussian tree topology succeeds with failure tending uniformly to zero on balanced trees
with all weights in `(f,g)` using a sample schedule eventually bounded by `n^γ`, `n=2^h`.
Only the leaves in each independent sample are visible. The restriction `f<g` excludes an
empty open edge-length interval, as in the definition of the model class.

Sources: E. Mossel, S. Roch and A. Sly, *Robust estimation of latent tree graphical models*,
Theorem 2 and §2.5.4 (arXiv:1109.4668). -/
public theorem_wanted gaussian_polynomial_obstruction {f g : ℝ} (hf : 0 < f) (hfg : f < g)
    (hg : Real.log (Real.sqrt 2) < g) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ → ℕ, (∀ᶠ h : ℕ in atTop, (k h : ℝ) ≤ ((2 : ℝ) ^ h) ^ γ) →
      ¬ ∃ a : Estimator ℝ, ∀ δ > 0, ∀ᶠ h : ℕ in atTop, ∀ T : BalancedTree h, InBounds T f g →
        Succeeds (gaussianJoint T).snd (k h) a SameTopology T δ

/-- For a homogeneous Gaussian binary tree with weight `w>0`, the liminf of the root/leaf
mutual information (in nats) is strictly positive precisely for `r=2 exp(-2w)>1`.
If `r<1`, that information divided by `r^h` tends to `(1-r)/(2-r)` with height `h`.
The critical case is included in the equivalence, not in the asymptotic formula.

Sources: E. Mossel, S. Roch and A. Sly, *Robust estimation of latent tree graphical models*,
Definition 5, Theorem 4 and equation (12) (arXiv:1109.4668). -/
public theorem_wanted gaussian_root_information_threshold {w : ℝ} (hw : 0 < w) :
    let r := 2 * Real.exp (-2 * w)
    (0 < liminf (rootInformation w) atTop ↔ 1 < r) ∧
      (r < 1 → Tendsto (fun h : ℕ => rootInformation w h / ENNReal.ofReal (r ^ h)) atTop
        (𝓝 (ENNReal.ofReal ((1 - r) / (2 - r)))))

end LatentTree
