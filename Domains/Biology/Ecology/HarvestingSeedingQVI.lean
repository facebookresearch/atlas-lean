/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Singular harvesting and seeding: the state equation's local and jump inequalities

The local maximum is a gradient constraint, not a bounded-effort quadratic HJB.
A finite intervention is priced at the state before the jump. Its comparison
with a candidate is a separate inequality, particularly for mixed jumps.

Source: Hening, Tran, Phan and Yin, <https://arxiv.org/abs/1810.05609v1>, §2 and Appendix A.
-/

@[expose] public section

open Set Matrix

namespace Domains.Biology.Ecology.SingularHarvesting

/-- In this representation `d+1` is the positive number of species.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, §2 before Eq. (2.1). -/
abbrev Species (d : ℕ) := Fin (d + 1)

/-- A vector of stock levels or intervention amounts.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (2.1)–(2.3). -/
abbrev Stock (d : ℕ) := Species d → ℝ

/-- The closed orthant of viable population densities.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.3). -/
def orthant (d : ℕ) : Set (Stock d) := Ici 0

/-- The strictly positive orthant, used for the lower-contact viscosity condition.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Appendix A, Proposition A.5. -/
def openOrthant (d : ℕ) : Set (Stock d) := {x | ∀ i, 0 < x i}

/-- Coefficients and marginal prices of the singular harvesting–seeding problem.
Only their behavior on the closed orthant is used in the controlled model.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (2.1)–(2.4). -/
structure Model (d : ℕ) where
  drift : Stock d → Stock d
  noise : Stock d → Matrix (Species d) (Species d) ℝ
  harvestPrice : Stock d → Stock d
  seedCost : Stock d → Stock d
  discount : ℝ
  discount_pos : 0 < discount
  drift_zero : drift 0 = 0
  noise_zero : noise 0 = 0

/-- The positive harvest prices and costs are continuous and coordinatewise
non-increasing. Seeding costs more than harvesting pays at any other state.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.4) and Assumption 2.2(b). -/
structure PriceAssumptions {d : ℕ} (m : Model d) : Prop where
  harvest_pos : ∀ x ∈ orthant d, ∀ i, 0 < m.harvestPrice x i
  seed_pos : ∀ x ∈ orthant d, ∀ i, 0 < m.seedCost x i
  harvest_continuous : ContinuousOn m.harvestPrice (orthant d)
  seed_continuous : ContinuousOn m.seedCost (orthant d)
  harvest_antitone : AntitoneOn m.harvestPrice (orthant d)
  seed_antitone : AntitoneOn m.seedCost (orthant d)
  spread : ∀ x ∈ orthant d, ∀ y ∈ orthant d, ∀ i, m.harvestPrice x i < m.seedCost y i

/-- Covariance tensor, retaining the off-diagonal correlations between species.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Appendix B, Assumption B.1. -/
noncomputable def covariance {d : ℕ} (m : Model d) (x : Stock d) :
    Matrix (Species d) (Species d) ℝ := m.noise x * (m.noise x)ᵀ

/-- The discounted diffusion generator on a value, gradient, and Hessian.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.11) and Appendix A. -/
noncomputable def discountedGenerator {d : ℕ} (m : Model d) (x : Stock d) (v : ℝ)
    (p : Stock d) (H : Matrix (Species d) (Species d) ℝ) : ℝ :=
  (∑ i, m.drift x i * p i) + (1 / 2 : ℝ) * (∑ i, ∑ j, covariance m x i j * H i j) -
    m.discount * v

/-- The maximum of the waiting residual, harvest shortfalls, and seeding excesses.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (2.11)–(2.12). -/
noncomputable def qviMax {d : ℕ} (m : Model d) (x : Stock d) (r : ℝ) (p : Stock d) : ℝ :=
  max r (Finset.univ.sup' Finset.univ_nonempty fun i =>
    max (m.harvestPrice x i - p i) (p i - m.seedCost x i))

/-- The local inequality requires waiting to have nonpositive residual and each
marginal value to lie between the harvest price and seeding cost.

Derived here by splitting the finite maximum into inequalities.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.12). -/
theorem qvi_le_zero_iff {d : ℕ} (m : Model d) (x : Stock d) (r : ℝ) (p : Stock d) :
    qviMax m x r p ≤ 0 ↔ r ≤ 0 ∧ ∀ i, m.harvestPrice x i ≤ p i ∧ p i ≤ m.seedCost x i := by
  simp [qviMax, max_le_iff, Finset.sup'_le_iff]

/-- The strict gradient bands give the non-intervention region.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Theorem 2.10(b). -/
def noIntervention {d : ℕ} (m : Model d) (x p : Stock d) : Prop :=
  ∀ i, m.harvestPrice x i < p i ∧ p i < m.seedCost x i

/-- In the strict non-intervention region, the QVI equality reduces to the
vanishing discounted generator.

Derived here since every gradient residual is strictly negative.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.11) and Theorem 2.10(b). -/
theorem qvi_zero_of_noIntervention {d : ℕ} (m : Model d) (x : Stock d) (r : ℝ) (p : Stock d)
    (h : noIntervention m x p) : qviMax m x r p = 0 ↔ r = 0 := by
  have hb : (Finset.univ.sup' Finset.univ_nonempty fun i =>
      max (m.harvestPrice x i - p i) (p i - m.seedCost x i)) < 0 := by
    rw [Finset.sup'_lt_iff]
    intro i _
    exact max_lt (sub_neg.mpr (h i).1) (sub_neg.mpr (h i).2)
  unfold qviMax
  constructor
  · intro he
    by_cases hr : r ≤ (Finset.univ.sup' Finset.univ_nonempty fun i =>
        max (m.harvestPrice x i - p i) (p i - m.seedCost x i))
    · rw [max_eq_right hr] at he
      exact (hb.ne he).elim
    · rwa [max_eq_left (le_of_lt (lt_of_not_ge hr))] at he
  · rintro rfl
    exact max_eq_left hb.le

/-- The payoff from the simultaneous harvest and seed increments of one jump,
valued at the stock before the jump.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.4) and proof of Theorem A.2.
-/
noncomputable def jumpPayoff {d : ℕ} (m : Model d) (x H Z : Stock d) : ℝ :=
  (∑ i, m.harvestPrice x i * H i) - ∑ i, m.seedCost x i * Z i

/-- The immediate reward of moving from `x` to `y` using only net intervention.
Harvest and seeding are the positive and negative parts of `x−y`, respectively.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.6) and proof of Proposition A.3.
-/
noncomputable def transferReward {d : ℕ} (m : Model d) (x y : Stock d) : ℝ :=
  jumpPayoff m x (fun i => max (x i - y i) 0) (fun i => max (y i - x i) 0)

/-- A finite-jump obstacle: the candidate plus the cash from a feasible jump
cannot exceed its value before the jump. This is not just the local gradient band.

Derived here as the inequality needed in the stopped Itô verification proof.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Theorem 2.10 and Eq. (A.7).
-/
def JumpDominates {d : ℕ} (m : Model d) (Φ : Stock d → ℝ) : Prop :=
  ∀ x ∈ orthant d, ∀ H Z : Stock d, 0 ≤ H → 0 ≤ Z → x - H + Z ∈ orthant d →
    Φ (x - H + Z) + jumpPayoff m x H Z ≤ Φ x

/-- Adding the same nonnegative amount to both sides of a trade cannot raise
its payoff, because the seed cost exceeds the harvest price at the pre-jump state.

Derived here without forbidding simultaneous controls in the model.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Assumption 2.2(b) and Eq. (2.4). -/
theorem roundTrip_le {d : ℕ} (m : Model d) (hm : PriceAssumptions m)
    {x H Z D : Stock d} (hx : x ∈ orthant d) (hD : 0 ≤ D) :
    jumpPayoff m x (H + D) (Z + D) ≤ jumpPayoff m x H Z := by
  have h : (∑ i, m.harvestPrice x i * D i) ≤ ∑ i, m.seedCost x i * D i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm.spread x hx x hx i).le (hD i)
  simp only [jumpPayoff, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  linarith

/-- An affine candidate with stock slopes equal to the harvest prices at zero.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, proof of Proposition A.4. -/
noncomputable def affineBarrier {d : ℕ} (m : Model d) (M : ℝ) (x : Stock d) : ℝ :=
  (∑ i, m.harvestPrice 0 i * x i) + M

/-- The source's affine bound satisfies the local QVI at its affine gradient
and zero Hessian when `δ M` dominates the linear-drift remainder.

Derived here by checking the generator and both gradient inequalities separately.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Proposition 2.6 and proof of A.4. -/
theorem affineBarrier_local {d : ℕ} (m : Model d) (hm : PriceAssumptions m)
    (x : Stock d) (hx : x ∈ orthant d) (C M : ℝ)
    (hC : ∀ i, m.drift x i ≤ m.discount * x i + C)
    (hM : C * (∑ i, m.harvestPrice 0 i) ≤ m.discount * M) :
    qviMax m x (discountedGenerator m x (affineBarrier m M x) (m.harvestPrice 0) 0)
      (m.harvestPrice 0) ≤ 0 := by
  have h0 : (0 : Stock d) ∈ orthant d := by
    change (0 : Stock d) ≤ 0
    exact le_rfl
  apply (qvi_le_zero_iff m x _ _).mpr
  refine ⟨?_, fun i => ⟨hm.harvest_antitone h0 hx hx i, (hm.spread 0 h0 x hx i).le⟩⟩
  have h : (∑ i, m.drift x i * m.harvestPrice 0 i) ≤
      ∑ i, (m.discount * x i + C) * m.harvestPrice 0 i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hC i) (hm.harvest_pos 0 h0 i).le
  have h' : (∑ i, (m.discount * x i + C) * m.harvestPrice 0 i) =
      m.discount * (∑ i, m.harvestPrice 0 i * x i) + C * ∑ i, m.harvestPrice 0 i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h'] at h
  simp [discountedGenerator, affineBarrier]
  linarith

/-- The affine upper candidate also dominates every finite jump, including
mixed jumps. Its constant stock slopes lie between the prices at every state.

Derived here by valuing each coordinate linearly across the jump.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Proposition 2.6 and Appendix A.4.
-/
theorem affineBarrier_jump {d : ℕ} (m : Model d) (hm : PriceAssumptions m) (M : ℝ) :
    JumpDominates m (affineBarrier m M) := by
  intro x hx H Z hH hZ _
  have h0 : (0 : Stock d) ∈ orthant d := by
    change (0 : Stock d) ≤ 0
    exact le_rfl
  have h₁ : (∑ i, m.harvestPrice x i * H i) ≤ ∑ i, m.harvestPrice 0 i * H i :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hm.harvest_antitone h0 hx hx i) (hH i)
  have h₂ : (∑ i, m.harvestPrice 0 i * Z i) ≤ ∑ i, m.seedCost x i * Z i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm.spread 0 h0 x hx i).le (hZ i)
  simp only [affineBarrier, jumpPayoff, Pi.sub_apply, Pi.add_apply, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

end Domains.Biology.Ecology.SingularHarvesting
