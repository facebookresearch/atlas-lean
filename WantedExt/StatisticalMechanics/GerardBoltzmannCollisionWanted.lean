/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.LConvolution
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Collision and entropy production at a phase-space slice -/

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace WantedExt.StatisticalMechanics

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "S" d:max => sphere (0 : E d) 1

open Classical in
/-- At any time `t ≥ 0` and position `x` in dimension `d ≥ 1`, supply the angular integral
`A`, gain, loss, signed collision operator and entropy production for a nonnegative density
with measurable velocity slice `F = f t x`. At fixed position the nonnegative measurable
kernel `q` depends only on relative speed and the absolute normal component of relative
velocity. This symmetry is a model assumption, not needed for the loss identity. Kernels
independent of position are included.

Integrate `q` over the unit sphere with surface measure to obtain `A`. For velocities `v,u`
and unit normal `ω`, transfer `p = ⟨v - u, ω⟩ ω` from `v` to `u`. Put `a = F(v-p) F(u+p)` and
`b = F(v) F(u)`. Gain and loss integrate `q(x,v-u,ω)` times `a` and `b`, respectively, against
Lebesgue measure in `u` and surface measure in `ω`. Loss also equals `F(v) (A ⋆ₗ F)(v)`.
If either term is finite almost everywhere in velocity, return their signed difference in
`EReal`, understood up to a null set; otherwise return `none`. The value of extended subtraction
at two infinities is immaterial in the former case.

Entropy production is nonnegative and integrates `q` times `(a-b) log(a/b)` with the same
measures and a factor of `1/4`. The logarithmic factor times the difference must itself be
nonnegative before conversion to a nonnegative extended real. Use zero for two zero products
and positive infinity for exactly one zero product, with zero kernel weight killing infinity.
The source does not specify these boundary conventions in (1.5), or prove this combined
formulation for arbitrary measurable kernels in all positive dimensions.

Source: [P. Gérard, *Solutions globales du problème de Cauchy pour l'équation de Boltzmann*
(Exp. 699, pp. 257–258, (0.3)–(0.5); p. 262, (1.5); p. 264, §1.4(b), (2.1),
(2.4)–(2.5) and the following definition)][gerard1988boltzmann]. -/
public def_wanted gerardBoltzmannCollision {d : ℕ} [NeZero d]
    (q : E d × E d × S d → ℝ≥0) (hq : Measurable q)
    (_hsymm : ∀ (x V W : E d) (ω η : S d), ‖V‖ = ‖W‖ →
      |inner ℝ V (ω : E d)| = |inner ℝ W (η : E d)| → q (x, V, ω) = q (x, W, η))
    (f : ℝ≥0 → E d → E d → ℝ≥0) (t : ℝ≥0) (x : E d) (hf : Measurable (f t x)) :
    let σ := (volume : Measure (E d)).toSphere
    let μ := (volume : Measure (E d)).prod σ
    let F := fun v : E d ↦ (f t x v : ℝ≥0∞)
    let k := fun (V : E d) (ω : S d) ↦ (q (x, V, ω) : ℝ≥0∞)
    let a := fun (v : E d) (z : E d × S d) ↦
      let p := inner ℝ (v - z.1) (z.2 : E d) • (z.2 : E d)
      F (v - p) * F (z.1 + p)
    let b := fun (v : E d) (z : E d × S d) ↦ F v * F z.1
    let D := fun (v : E d) (z : E d × S d) ↦
      ((a v z : EReal) - (b v z : EReal)) * ENNReal.log (a v z / b v z)
    { data : (E d → ℝ≥0∞) × (E d → ℝ≥0∞) × (E d → ℝ≥0∞) ×
        Option (E d → EReal) × (E d → EReal) //
      let (A, gain, loss, Q, e) := data
      (∀ V, A V = ∫⁻ ω, k V ω ∂σ) ∧
      (∀ v, gain v = ∫⁻ z, k (v - z.1) z.2 * a v z ∂μ) ∧
      (∀ v, loss v = ∫⁻ z, k (v - z.1) z.2 * b v z ∂μ) ∧
      (∀ v, loss v = F v * lconvolution A F volume v) ∧
      (Q = if (∀ᵐ v ∂volume, gain v ≠ ⊤) ∨ (∀ᵐ v ∂volume, loss v ≠ ⊤) then
        some (fun v ↦ (gain v : EReal) - (loss v : EReal)) else none) ∧
      (∀ v z, 0 ≤ D v z) ∧
      ∀ v, e v = ↑((4 : ℝ≥0∞)⁻¹ * ∫⁻ z, k (v - z.1) z.2 * (D v z).toENNReal ∂μ) ∧
        0 ≤ e v }

end WantedExt.StatisticalMechanics
