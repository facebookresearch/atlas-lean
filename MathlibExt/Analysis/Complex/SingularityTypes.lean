/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open Filter Set
open scoped Topology

namespace Complex

/-- **Isolated singularity.** The set `domain` records where the representative `f` is defined.
The point `c` is an isolated singularity if some positive-radius punctured disc about `c` lies
in `domain` and `f` is holomorphic there, but there is no disc about `c` of positive radius on
which `f` is both defined and holomorphic. This includes a missing center as well as a center
where `f` is defined but not holomorphic.

Source: [M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*
(edition 1.6, §9.1, Definition 9.1.1, p. 138)][beck2025complexanalysis]. -/
def HasIsolatedSingularityAt (f : ℂ → ℂ) (domain : Set ℂ) (c : ℂ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ Metric.ball c r \ {c} ⊆ domain ∧
    DifferentiableOn ℂ f (Metric.ball c r \ {c})) ∧
  ¬ ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ domain ∧ DifferentiableOn ℂ f (Metric.ball c r)

/-- **Removable isolated singularity.** An isolated singularity of `f` at `c` on `domain` is
removable if a holomorphic function on a disc about `c` agrees with `f` on the punctured disc,
which must lie in `domain`. The extension need not agree with any original value at `c`.

Source: [M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*
(edition 1.6, §9.1, Definition 9.1.1(a), p. 138)][beck2025complexanalysis]. -/
def HasRemovableSingularityAt (f : ℂ → ℂ) (domain : Set ℂ) (c : ℂ) : Prop :=
  HasIsolatedSingularityAt f domain c ∧
    ∃ r : ℝ, 0 < r ∧ Metric.ball c r \ {c} ⊆ domain ∧
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball c r) ∧ EqOn g f (Metric.ball c r \ {c})

/-- **Pole at an isolated singularity.** An isolated singularity of `f` at `c` on `domain` is a
pole if the norm of `f` tends to infinity as the argument tends to `c` off `c`. This limit does not
inspect points outside the domain locally: the isolation condition supplies a punctured disc
contained in `domain`.

Source: [M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*
(edition 1.6, §9.1, Definition 9.1.1(b), p. 138)][beck2025complexanalysis]. -/
def HasPoleAt (f : ℂ → ℂ) (domain : Set ℂ) (c : ℂ) : Prop :=
  HasIsolatedSingularityAt f domain c ∧ Tendsto (fun z ↦ ‖f z‖) (𝓝[≠] c) atTop

/-- **Essential isolated singularity.** An isolated singularity of `f` at `c` on `domain` is
essential if it is neither removable nor a pole, using the extension and norm-limit definitions.

Source: [M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*
(edition 1.6, §9.1, Definition 9.1.1(c), p. 138)][beck2025complexanalysis]. -/
def HasEssentialSingularityAt (f : ℂ → ℂ) (domain : Set ℂ) (c : ℂ) : Prop :=
  HasIsolatedSingularityAt f domain c ∧
    ¬ HasRemovableSingularityAt f domain c ∧ ¬ HasPoleAt f domain c

end Complex
