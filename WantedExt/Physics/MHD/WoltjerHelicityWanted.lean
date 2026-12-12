/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Woltjer's magnetic helicity conservation and Beltrami minimum -/

open MeasureTheory

namespace WantedExt.Physics.MHD

open WantedExt.Physics.AstrophysicalFluids

@[expose] public section

/-- Admissible vector potentials for the domain `{f < 0}`: `C²` fields `A` on `ℝ³` obeying the
gauge `n × A = 0` on the boundary `{f = 0}`, written `∇f × A = 0` there (then `B = ∇ × A` is
divergence free and tangent to the boundary). -/
def mhdAdmissiblePotential (f : fluidE3 → ℝ) (A : fluidE3 → fluidE3) : Prop :=
  ContDiff ℝ 2 A ∧ ∀ x, f x = 0 → fluidCross (fluidGrad f x) (A x) = 0

/-- The magnetic helicity `H = ∫_V A · B dV` of the field `B = ∇ × A` on `V`. -/
noncomputable def mhdHelicity (V : Set fluidE3) (A : fluidE3 → fluidE3) : ℝ :=
  ∫ x in V, fluidDot (A x) (fluidCurl A x)

/-- The magnetic energy `W = ½ ∫_V |B|² dV` of `B = ∇ × A` on `V`. -/
noncomputable def mhdEnergy (V : Set fluidE3) (A : fluidE3 → fluidE3) : ℝ :=
  (1 / 2) * ∫ x in V, ‖fluidCurl A x‖ ^ 2

end

/-- **Woltjer's theorem.** Let `V = {f < 0}` be bounded, simply connected, with smooth connected
boundary `{f = 0}` on which `∇f ≠ 0` (outward normal `n = ∇f/|∇f|`). Using admissible
potentials (`mhdAdmissiblePotential`, gauge `n × A = 0` on `∂V`):

* the helicity `H = ∫_V A · B` depends only on `B = ∇ × A` in `V`;
* if `B(t) = ∇ × A(t)` evolves by the ideal induction equation in `V` under a `C²` velocity with
  `u · n = 0` on `∂V`, then `H` is constant in time;
* among fields with fixed `H = h ≠ 0`, `B` is a critical point of `W = ½∫_V |B|²` (with a Lagrange
  multiplier, for all admissible variations) iff `∇ × B = αB` in `V` for a constant `α`, and then
  `W = ½αH`;
* the minimum of `W` subject to `H = h ≠ 0` is `½|λ₁||h|`, where `λ₁` is the curl eigenvalue of
  smallest modulus with the sign of `h`, attained by its Beltrami eigenfield.

Sources: L. Woltjer, "A theorem on force-free magnetic fields", Proceedings of the National
Academy of Sciences 44 (1958), 489–491, doi:10.1073/pnas.44.6.489; H. K. Moffatt, *Magnetic
Field Generation in Electrically Conducting Fluids*, Cambridge University Press (1978),
ISBN 0-521-21640-0. -/
public theorem_wanted woltjer_helicity_beltrami (f : fluidE3 → ℝ) (hf : ContDiff ℝ ⊤ f)
    (hgrad : ∀ x, f x = 0 → fluidGrad f x ≠ 0)
    (hVb : Bornology.IsBounded {x | f x < 0}) (hVsc : IsSimplyConnected {x | f x < 0})
    (hbdry : IsConnected {x | f x = 0}) :
    let V : Set fluidE3 := {x | f x < 0}
    let Adm := mhdAdmissiblePotential f
    let IsEig : ℝ → Prop := fun lam => ∃ A, Adm A ∧ (∃ x ∈ V, fluidCurl A x ≠ 0) ∧
      ∀ x ∈ V, fluidCurl (fluidCurl A) x = lam • fluidCurl A x
    -- gauge invariance
    (∀ A A', Adm A → Adm A' → (∀ x ∈ V, fluidCurl A x = fluidCurl A' x) →
      mhdHelicity V A = mhdHelicity V A') ∧
    -- conservation under ideal evolution
    (∀ (u A : ℝ → fluidE3 → fluidE3),
      ContDiff ℝ 2 (fun z : ℝ × fluidE3 => u z.1 z.2) →
      (∀ t x, f x = 0 → fluidDot (u t x) (fluidGrad f x) = 0) →
      ContDiff ℝ 2 (fun z : ℝ × fluidE3 => A z.1 z.2) → (∀ t, Adm (A t)) →
      mhdInductionOn 0 u (fun t => fluidCurl (A t)) V Set.univ →
      ∀ t, mhdHelicity V (A t) = mhdHelicity V (A 0)) ∧
    -- critical points of the energy at fixed helicity are linear force-free fields
    (∀ A, Adm A → mhdHelicity V A ≠ 0 →
      ((∃ μ : ℝ, ∀ a, Adm a →
          deriv (fun ε : ℝ => mhdEnergy V (A + ε • a)) 0 =
            μ * deriv (fun ε : ℝ => mhdHelicity V (A + ε • a)) 0) ↔
        ∃ α : ℝ, ∀ x ∈ V, fluidCurl (fluidCurl A) x = α • fluidCurl A x) ∧
      ∀ α : ℝ, (∀ x ∈ V, fluidCurl (fluidCurl A) x = α • fluidCurl A x) →
        mhdEnergy V A = (1 / 2) * α * mhdHelicity V A) ∧
    -- the minimum-energy state
    (∀ h : ℝ, h ≠ 0 → ∃ lam₁ : ℝ, IsEig lam₁ ∧ 0 < lam₁ * h ∧
      (∀ lam, IsEig lam → 0 < lam * h → |lam₁| ≤ |lam|) ∧
      IsLeast {w | ∃ A, Adm A ∧ mhdHelicity V A = h ∧ w = mhdEnergy V A}
        ((1 / 2) * |lam₁| * |h|))

end WantedExt.Physics.MHD
