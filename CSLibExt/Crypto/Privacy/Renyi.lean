/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.RenyiDivergence

/-!
# Rényi differential privacy

A *mechanism* `M : X → Measure Ω` sends a database to the law of the released output, as for
`DifferentiallyPrivate`. Given a neighbouring relation `Adj`, `M` has `ε`-Rényi differential
privacy of order `α`, or is `(α, ε)`-RDP, when the Rényi divergence of `M x` from `M y` is at most
`ε` for all neighbours `x, y` (Mironov, *Rényi Differential Privacy*, IEEE CSF 2017,
arXiv:1702.07476v3, Definition 4). The divergence is `renyiDiv` of
`MathlibExt.InformationTheory.RenyiDivergence` (Definition 3, natural logarithm), at the orders
`α > 1` of Definition 3.

* `RenyiDifferentiallyPrivate`: the definition. It takes the mechanism type, the neighbouring
  relation and the argument order of `DifferentiallyPrivate`, and the conditions `0 ≤ ε` and
  `1 < α` of `CSLibExt.Privacy.RenyiDifferentialPrivacy.IsRDP`, the version for probability mass
  functions on a finite type.
* `RenyiDifferentiallyPrivate.mono`: a larger budget is again a budget.
-/

@[expose] public section

open MeasureTheory

namespace Cslib.Crypto.Privacy


/-- **Rényi differential privacy.** A mechanism `M : X → Measure Ω` is `(α, ε)`-Rényi
differentially private for the neighbouring relation `Adj` if `0 ≤ ε`, `1 < α`, and
`renyiDiv (M x) (M y) α ≤ ε` for all `x, y` with `Adj x y`, where `renyiDiv` is the Rényi
divergence of order `α` between measures, with the natural logarithm (Mironov, *Rényi
Differential Privacy*, IEEE CSF 2017, arXiv:1702.07476v3, Definition 4, at the orders `α > 1` of
Definition 3). Definition 4 states no condition on `ε`; as in `IsRDP`, `0 ≤ ε` is required here,
which matters only when no two databases are neighbours or `M` does not take probability measures,
since otherwise it follows from `renyiDiv_nonneg`. As for `DifferentiallyPrivate`, `M` may take
any measures, but the divergence is meant for probability measures; for others the bound can hold
trivially, since `renyiDiv 0 ν α = ⊥` for `1 < α`. -/
def RenyiDifferentiallyPrivate {X Ω : Type*} [MeasurableSpace Ω] (Adj : X → X → Prop)
    (M : X → Measure Ω) (α ε : ℝ) : Prop :=
  0 ≤ ε ∧ 1 < α ∧ ∀ ⦃x y : X⦄, Adj x y →
    MathlibExt.InformationTheory.RenyiDivergence.renyiDiv (M x) (M y) α ≤ (ε : EReal)


/-- **Monotonicity of the budget.** An `(α, ε)`-Rényi differentially private mechanism is
`(α, ε')`-Rényi differentially private whenever `ε ≤ ε'` (immediate from Mironov, *Rényi
Differential Privacy*, arXiv:1702.07476v3, Definition 4). -/
theorem RenyiDifferentiallyPrivate.mono {X Ω : Type*} [MeasurableSpace Ω]
    {Adj : X → X → Prop} {M : X → Measure Ω} {α ε ε' : ℝ}
    (h : RenyiDifferentiallyPrivate Adj M α ε)
    (hε : ε ≤ ε') : RenyiDifferentiallyPrivate Adj M α ε' :=
  ⟨h.1.trans hε, h.2.1, fun _ _ hxy ↦ (h.2.2 hxy).trans (EReal.coe_le_coe_iff.mpr hε)⟩

end Cslib.Crypto.Privacy
