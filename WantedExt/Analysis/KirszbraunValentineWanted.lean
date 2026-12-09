/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

namespace WantedExt.Analysis.KirszbraunValentineWanted

/-- **Kirszbraun–Valentine extension theorem.** Let $H$ be a real Hilbert space, let
$S \subseteq H$ be nonempty, let $L \ge 0$ (as `L : NNReal`), and let $T \colon S \to H$ be
$L$-Lipschitz (`LipschitzWith L T`). Then there exists a map
$\widetilde{T} \colon H \to H$ extending $T$ (`Tt ↑x = T x` for all `x : S`) that is
$L$-Lipschitz (`LipschitzWith L Tt`) with the same constant $L$.

Source: M. D. Kirszbraun, "Über die zusammenziehende und Lipschitzsche Transformationen,"
_Fundamenta Mathematicae_ 22:77–108, 1934, <https://doi.org/10.4064/fm-22-1-77-108>.

Source: F. A. Valentine, "A Lipschitz condition preserving extension for a vector function,"
_American Journal of Mathematics_ 67(1):83–93, 1945, Theorem 1,
<https://doi.org/10.2307/2371917>.

Source: H. H. Bauschke and P. L. Combettes,
_Convex Analysis and Monotone Operator Theory in Hilbert Spaces_, 2nd ed., Springer, 2017,
Theorem 21.12, <https://doi.org/10.1007/978-3-319-48311-5>. -/
theorem_wanted kirszbraun_valentine
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : NNReal) (S : Set H) (hS : S.Nonempty) (T : S → H)
    (hT : LipschitzWith L T) :
    ∃ Tt : H → H, LipschitzWith L Tt ∧ ∀ x : S, Tt ↑x = T x

end WantedExt.Analysis.KirszbraunValentineWanted
