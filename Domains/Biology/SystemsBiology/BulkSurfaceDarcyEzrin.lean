/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.BulkSurfaceExchange
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Darcy flow and Ezrin polarization

Dirks, Striewski, Wirth, Aalto, Olguin-Olguin and Raz, *A mathematical model for cell
polarization in zebrafish primordial germ cells*, <https://arxiv.org/abs/1912.08627v1>.

The full transport equations (3)–(5) exchange mass between the bulk and the membrane. In the
reduced Darcy system (8)–(12), the inactive concentration is instead fixed to one. The mass
conservation theorem below is for the former, not the latter. The Allen–Cahn energy identity is
for (11) **without advection** and with a time-independent speed in its desorption rate.

We use a smooth cell of membrane dimension `d` in `ℝᵈ⁺¹`: scalar surface fields and tests are traces
of ambient fields. No pressure regularity, global well-posedness or phase-stability theorem is
asserted. The velocity induced by a measure force acts on tests as a distribution, not necessarily
as a function inside the cell.
-/

@[expose] public section

namespace EzrinPolarization

open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

local notation "V[" d "]" => EuclideanSpace ℝ (Fin (d + 1))

/-- A smooth, bounded, nonempty convex cell in `ℝᵈ⁺¹`, presented by a smooth defining
function `ρ`: its interior is `{ρ < 0}`, and `∇ρ` is nonzero on `{ρ = 0}`.

Sources: Dirks et al., arXiv:1912.08627v1, §§1.3, 2.1 (smooth geometry). -/
structure Cell (d : ℕ) where
  /-- A real defining function, negative inside the cell.
Sources: Dirks et al., arXiv:1912.08627v1, §2.1; defining-function presentation. -/
  ρ : V[d] → ℝ
  /-- The defining function is smooth on Euclidean space.
Sources: Dirks et al., arXiv:1912.08627v1, §2.1; smooth-cell presentation. -/
  smooth : ContDiff ℝ ∞ ρ
  /-- Zero is a regular level of the defining function.
Sources: Dirks et al., arXiv:1912.08627v1, §2.1; smooth-cell presentation. -/
  regular : ∀ x, ρ x = 0 → gradient ρ x ≠ 0
  /-- The negative sublevel set is nonempty.
Sources: Dirks et al., arXiv:1912.08627v1, §1.3. -/
  nonempty : {x | ρ x < 0}.Nonempty
  /-- The negative sublevel set is bounded.
Sources: Dirks et al., arXiv:1912.08627v1, §1.3. -/
  bounded : Bornology.IsBounded {x | ρ x < 0}
  /-- The negative sublevel set is convex over the reals.
Sources: Dirks et al., arXiv:1912.08627v1, §1.3. -/
  convex : Convex ℝ {x | ρ x < 0}

/-- For a smooth cell `C`, its bulk measure is Lebesgue volume restricted to `{ρ < 0}`.

Sources: Dirks et al., arXiv:1912.08627v1, §2.2, bulk integrals. -/
def Cell.bulk {d : ℕ} (C : Cell d) : Measure V[d] := volume.restrict {x | C.ρ x < 0}

/-- For a smooth cell `C` in `ℝᵈ⁺¹`, membrane area is Euclidean-normalized `d`-dimensional
Hausdorff measure restricted to the boundary of `{ρ < 0}`.

Sources: Dirks et al., arXiv:1912.08627v1, §2.2, surface measure `H²`. -/
def Cell.area {d : ℕ} (C : Cell d) : Measure V[d] :=
  (μHE[d] : Measure V[d]).restrict (frontier {x | C.ρ x < 0})

/-- For a smooth cell the outward unit normal on its regular boundary is `∇ρ/‖∇ρ‖`.
The same ambient formula is used off the boundary and gives zero at critical points.

Sources: Dirks et al., arXiv:1912.08627v1, (10); defining-function presentation. -/
def Cell.normal {d : ℕ} (C : Cell d) (x : V[d]) : V[d] := ‖gradient C.ρ x‖⁻¹ • gradient C.ρ x

/-- The membrane gradient of a differentiable ambient extension `u` on a smooth cell is its
Euclidean gradient minus the normal component. The formula is evaluated on the regular boundary;
off it this defines an extension, using Mathlib's zero gradient at nondifferentiable points.

Sources: Dirks et al., arXiv:1912.08627v1, §§1.3, 4.1 (surface gradient). -/
def Cell.membraneGrad {d : ℕ} (C : Cell d) (u : V[d] → ℝ) (x : V[d]) : V[d] :=
  gradient u x - ⟪gradient u x, C.normal x⟫ • C.normal x

/-- The dimensionless kinetic constants are positive desorption coefficients `C₁,C₂`, positive
adsorption coefficient `C₃`, a positive cooperativity exponent `α` and desorption exponent `ζ > 1`.

Sources: Dirks et al., arXiv:1912.08627v1, §§2.1–2.2, (6)–(7). -/
structure Kinetics where
  /-- Flow sensitivity `C₁` of the detachment rate.
Sources: Dirks et al., arXiv:1912.08627v1, (6). -/
  c₁ : ℝ
  /-- Basal detachment coefficient `C₂`.
Sources: Dirks et al., arXiv:1912.08627v1, (6). -/
  c₂ : ℝ
  /-- Attachment coefficient `C₃`.
Sources: Dirks et al., arXiv:1912.08627v1, (7). -/
  c₃ : ℝ
  /-- Cooperativity exponent `α`.
Sources: Dirks et al., arXiv:1912.08627v1, (7). -/
  α : ℝ
  /-- Exponent `ζ` of the above-saturation desorption law.
Sources: Dirks et al., arXiv:1912.08627v1, (6). -/
  ζ : ℝ
  /-- The flow sensitivity is positive.
Sources: Dirks et al., arXiv:1912.08627v1, §§2.1–2.2. -/
  flow_pos : 0 < c₁
  /-- The basal detachment rate is positive.
Sources: Dirks et al., arXiv:1912.08627v1, §§2.1–2.2. -/
  basal_pos : 0 < c₂
  /-- The adsorption coefficient is positive.
Sources: Dirks et al., arXiv:1912.08627v1, §§2.1–2.2. -/
  attach_pos : 0 < c₃
  /-- Cooperativity has a positive exponent.
Sources: Dirks et al., arXiv:1912.08627v1, §2.1. -/
  coop_pos : 0 < α
  /-- Above saturation the power is strictly greater than one.
Sources: Dirks et al., arXiv:1912.08627v1, §2.1, (6). -/
  superlinear : 1 < ζ

/-- With surface density `u` and cytosolic density `v`, adsorption is `C₃ u^α (1-u)v` for
`u ≤ 1`, zero above saturation. The physical domain is `u,v ≥ 0`; powers use real exponentiation.

Sources: Dirks et al., arXiv:1912.08627v1, (7). -/
def Kinetics.adsorption (k : Kinetics) (u v : ℝ) : ℝ :=
  if u ≤ 1 then k.c₃ * u ^ k.α * (1 - u) * v else 0

/-- At speed `s ≥ 0` and surface density `u ≥ 0`, desorption is `(C₁s+C₂)u` for `u ≤ 1` and
`(C₁s+C₂)(u^ζ+ζ-1)/ζ` otherwise. The formula extends to all real arguments.

Sources: Dirks et al., arXiv:1912.08627v1, (6). -/
def Kinetics.desorption (k : Kinetics) (s u : ℝ) : ℝ :=
  (k.c₁ * s + k.c₂) * (if u ≤ 1 then u else (u ^ k.ζ + k.ζ - 1) / k.ζ)

/-- At fixed inactive density one, the net local production of active Ezrin at speed `s` and
active density `u` is adsorption minus desorption. Densities and speed are physically nonnegative.

Sources: Dirks et al., arXiv:1912.08627v1, (11), (20). -/
def Kinetics.reaction (k : Kinetics) (s u : ℝ) : ℝ := k.adsorption u 1 - k.desorption s u

private theorem continuous_reaction (k : Kinetics) (s : ℝ) : Continuous (k.reaction s) := by
  have hα := Real.continuous_rpow_const k.coop_pos.le
  have hζ := Real.continuous_rpow_const (zero_le_one.trans k.superlinear.le)
  have ha : Continuous (fun u => k.adsorption u 1) := by
    apply continuous_if _ ((continuous_const.mul hα |>.mul (continuous_const.sub continuous_id)
      |>.mul continuous_const).continuousOn) continuous_const.continuousOn
    intro x hx
    have he : x = 1 := frontier_Iic_subset 1 hx
    simp [he]
  have hd : Continuous (fun u => k.desorption s u) := by
    apply continuous_const.mul
    apply continuous_if _ continuous_id.continuousOn
      (((hζ.add continuous_const).sub continuous_const).div_const _).continuousOn
    intro x hx
    have he : x = 1 := frontier_Iic_subset 1 hx
    have hz : k.ζ ≠ 0 := (zero_lt_one.trans k.superlinear).ne'
    simp [he, hz]
  exact ha.sub hd

private theorem reaction_neg_above (k : Kinetics) {s u : ℝ} (hs : 0 ≤ s) (hu : 1 < u) :
    k.reaction s u < 0 := by
  have hb := add_pos_of_nonneg_of_pos (mul_nonneg k.flow_pos.le hs) k.basal_pos
  have hd : 0 < (u ^ k.ζ + k.ζ - 1) / k.ζ :=
    div_pos (by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hu) k.ζ, k.superlinear])
      (zero_lt_one.trans k.superlinear)
  simpa [Kinetics.reaction, Kinetics.adsorption, Kinetics.desorption, hu.not_ge] using
    neg_lt_zero.mpr (mul_pos hb hd)

/-- At nonnegative density `u` and speed `s`, for the positive kinetic parameters and `ζ>1`,
the local equilibria of the frozen reservoir are zero and the positive subsaturation solutions
of `C₃ u^(α−1)(1−u)=C₁s+C₂`. This covers arbitrary real cooperativity `α>0`.

Sources: Dirks et al., arXiv:1912.08627v1, (6), (7), (20); characterization derived here. -/
theorem Kinetics.reaction_eq_zero_iff (k : Kinetics) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    k.reaction s u = 0 ↔ u = 0 ∨
      0 < u ∧ u < 1 ∧ k.c₃ * u ^ (k.α - 1) * (1 - u) = k.c₁ * s + k.c₂ := by
  rcases hu.eq_or_lt with h | hp
  · subst u
    simp [Kinetics.reaction, Kinetics.adsorption, Kinetics.desorption,
      Real.zero_rpow k.coop_pos.ne']
  by_cases hsat : u ≤ 1
  · have fac : k.reaction s u = (k.c₃ * u ^ (k.α - 1) * (1 - u) - (k.c₁ * s + k.c₂)) * u := by
      simp only [Kinetics.reaction, Kinetics.adsorption, Kinetics.desorption, ite_eq_left hsat,
        mul_one, Real.rpow_sub_one hp.ne']
      field_simp [hp.ne']
    have hb := add_pos_of_nonneg_of_pos (mul_nonneg k.flow_pos.le hs) k.basal_pos
    rw [fac, mul_eq_zero]
    simp only [hp.ne', or_false, false_or, hp, true_and, sub_eq_zero]
    refine ⟨fun he => ⟨lt_of_le_of_ne hsat ?_, he⟩, And.right⟩
    rintro rfl
    simp at he
    linarith
  · simp [ne_of_lt (reaction_neg_above k hs (lt_of_not_ge hsat)), hp.ne',
      not_lt_of_ge (le_of_not_ge hsat)]

/-- For nonnegative `u,s` and the positive kinetic constants, at unit cooperativity (`α = 1`)
the reduced reaction is zero exactly at zero or at the positive root `(C₃−C₂−C₁s)/C₃` when
`s < (C₃−C₂)/C₁`. No above-saturation root is introduced.

Sources: Dirks et al., arXiv:1912.08627v1, Proposition 11, equilibrium locations for `α = 1`. -/
theorem Kinetics.reaction_eq_zero_iff_of_alpha_one (k : Kinetics) (hα : k.α = 1)
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    k.reaction s u = 0 ↔ u = 0 ∨
      s < (k.c₃ - k.c₂) / k.c₁ ∧ u = (k.c₃ - k.c₂ - k.c₁ * s) / k.c₃ := by
  rw [k.reaction_eq_zero_iff hs hu, lt_div_iff₀ k.flow_pos, eq_div_iff k.attach_pos.ne']
  simp only [hα, sub_self, Real.rpow_zero, mul_one]
  apply or_congr_right
  have hb := add_pos_of_nonneg_of_pos (mul_nonneg k.flow_pos.le hs) k.basal_pos
  constructor
  · rintro ⟨hp, _, he⟩
    constructor <;> nlinarith [mul_pos hp k.attach_pos]
  · rintro ⟨hlt, he⟩
    have hp : 0 < u := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hn k.attach_pos.le]
    refine ⟨hp, ?_, by nlinarith⟩
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right hn k.attach_pos.le]

/-- The reduced potential with zero reference at saturation is the oriented integral of desorption
minus adsorption from `1` to `u`, at fixed speed `s` and unit inactive concentration.

Sources: Dirks et al., arXiv:1912.08627v1, §3.3, potential `W_{w,1}`. -/
def Kinetics.potential (k : Kinetics) (s u : ℝ) : ℝ := ∫ z in (1 : ℝ)..u, -k.reaction s z

/-- For positive kinetic parameters, including `α > 0` and `ζ > 1`, the potential at fixed speed
`s` is differentiable, with derivative minus the net reaction also at the cutoff `u = 1`.

Sources: Dirks et al., arXiv:1912.08627v1, §3.3 and (20); derived by the fundamental theorem. -/
theorem Kinetics.potential_hasDerivAt (k : Kinetics) (s u : ℝ) :
    HasDerivAt (k.potential s) (-k.reaction s u) u :=
  ((continuous_reaction k s).neg.integral_hasStrictDerivAt 1 u).hasDerivAt

/-- For a smooth cell in `ℝᵈ⁺¹`, pressure `p` and a vector force `F dη`, the distributional
Darcy velocity on a smooth ambient vector test `q` pairs as `∫Ω p div q − ∫Γ p q·n + ∫ F·q dη`.
The trace term is included even for tests with nonzero normal component. Integrals are Bochner
integrals; the physical interpretation presupposes their integrability and a pressure trace.

Sources: Dirks et al., arXiv:1912.08627v1, (8) and §4.1; integration by parts with trace. -/
def Cell.darcyPairing {d : ℕ} (C : Cell d) (p : V[d] → ℝ) (η : Measure V[d])
    (F q : V[d] → V[d]) : ℝ :=
  (∫ x, p x * LinearMap.trace ℝ V[d] (fderiv ℝ q x).toLinearMap ∂C.bulk) -
    (∫ x, p x * ⟪q x, C.normal x⟫ ∂C.area) + ∫ x, ⟪F x, q x⟫ ∂η

/-- The no-outflow Darcy pressure for a vector force `F dη` has integrable bulk and boundary
pressure, is `C¹` near each membrane point, and `F` is integrable and vanishes `η`-a.e. outside
some compact subset of the interior. The velocity `−∇p + F dη` in integration-by-parts form
annihilates the gradient of every ambient `C²` scalar test: weak incompressibility with no normal
flux. This is the smooth-boundary/regular-trace formulation; the force need not have a density
with respect to volume.

Sources: Dirks et al., arXiv:1912.08627v1, (8)–(10), (13)–(14), §4.1. -/
def Cell.IsDarcyPressure {d : ℕ} (C : Cell d) (p : V[d] → ℝ) (η : Measure V[d])
    (F : V[d] → V[d]) : Prop :=
  Integrable F η ∧ (∃ K : Set V[d], IsCompact K ∧ K ⊆ {x | C.ρ x < 0} ∧
    ∀ᵐ x ∂η, x ∉ K → F x = 0) ∧ Integrable p C.bulk ∧ Integrable p C.area ∧
    (∀ x ∈ frontier {y | C.ρ y < 0}, ContDiffAt ℝ 1 p x) ∧
    ∀ ψ : V[d] → ℝ, ContDiff ℝ 2 ψ → C.darcyPairing p η F (gradient ψ) = 0

/-- The membrane equation at a time slice, with surface diffusion `ε`, active density `u`, rate
`v`, tangential advecting field `b` and desorption speed `s`, tested on all ambient `C¹` functions
`φ`. Both sides must be integrable and `∫ vφ = ∫ u b·∇Γφ − ε ∇Γu·∇Γφ + (a(u,1)−d(s,u))φ`,
all integrals being over the membrane. In (11) `s=‖b‖`; when only transport is removed, `b=0`
but `s` is retained. The density extension `u` must be `C¹` at each membrane point; a jump
cannot acquire a zero diffusion term from a totalized derivative.

Sources: Dirks et al., arXiv:1912.08627v1, (11), §4.1, third variational identity. -/
def Cell.IsMembraneRate {d : ℕ} (C : Cell d) (k : Kinetics) (ε : ℝ) (b : V[d] → V[d])
    (s u v : V[d] → ℝ) : Prop :=
  (∀ x ∈ frontier {y | C.ρ y < 0}, ContDiffAt ℝ 1 u x) ∧
  ∀ φ : V[d] → ℝ, ContDiff ℝ 1 φ →
    let rhs := fun x => u x * ⟪b x, C.membraneGrad φ x⟫ -
      ε * ⟪C.membraneGrad u x, C.membraneGrad φ x⟫ + k.reaction (s x) (u x) * φ x
    Integrable (fun x => v x * φ x) C.area ∧ Integrable rhs C.area ∧
      (∫ x, v x * φ x ∂C.area) = ∫ x, rhs x ∂C.area

/-- Reduced Darcy–Ezrin system on a smooth cell in `ℝᵈ⁺¹` for `T,ε > 0`. Pressure solves
the no-outflow Darcy problem for the prescribed time-dependent compactly supported measure force.
On the boundary the velocity is the tangential trace `−∇p`. At `0<t<T`, the membrane density is
spatially `C¹` at the boundary and its time derivative satisfies the tested advection–diffusion–
reaction equation with this trace and its speed. At each boundary point the time trajectory is
continuous on `[0,T]` and has initial value `u₀`. This definition describes regular solutions,
not existence in the larger weak classes for Lipschitz boundaries.

Sources: Dirks et al., arXiv:1912.08627v1, (6)–(12), §§2.2, 4.1. -/
def Cell.IsReducedSolution {d : ℕ} (C : Cell d) (k : Kinetics) (T ε : ℝ) (u₀ : V[d] → ℝ)
    (η : ℝ → Measure V[d]) (F : ℝ → V[d] → V[d]) (p u : ℝ → V[d] → ℝ) : Prop :=
  0 < T ∧ 0 < ε ∧ (∀ x ∈ frontier {y | C.ρ y < 0}, u 0 x = u₀ x ∧
    ContinuousOn (fun t => u t x) (Icc 0 T)) ∧ ∀ t ∈ Ioo 0 T,
    let b := fun x => -gradient (p t) x
    C.IsDarcyPressure (p t) (η t) (F t) ∧ (∀ x ∈ frontier {y | C.ρ y < 0},
      ⟪b x, C.normal x⟫ = 0 ∧ DifferentiableAt ℝ (fun a => u a x) t) ∧
    C.IsMembraneRate k ε b (fun x => ‖b x‖) (u t) (fun x => deriv (fun a => u a x) t)

/-- Before freezing the bulk reservoir, the dimensional weak balances have currents
`vw − μ∇v` in the cell and `uw − ν∇Γu` on the membrane with exchange into the membrane equal to
`m(a(u/m,v)−d(‖w‖,u/m))` for saturation density `m>0`. In these units `C₁=β₁`, `C₂=β₂` and
`C₃=γ m^α`. The diffusivities are positive, the flow is tangent on the membrane, and both
concentration extensions are differentiable on their respective spatial regions at each time in
`I`, with the cytosolic trace continuous on the bulk closure. Darcy reduction of the fluid equation
is not needed for these solute balances.

Sources: Dirks et al., arXiv:1912.08627v1, §2.1, (3)–(5); weak flux form derived here. -/
def Cell.IsCoupledTransport {d : ℕ} (C : Cell d) (k : Kinetics) (I : Set ℝ) (m μ ν : ℝ)
    (w : ℝ → V[d] → V[d]) (v u : ℝ → V[d] → ℝ) : Prop :=
  0 < m ∧ 0 < μ ∧ 0 < ν ∧ (∀ t ∈ I, ContinuousOn (v t) (closure {x | C.ρ x < 0}) ∧
    (∀ x, C.ρ x < 0 → DifferentiableAt ℝ (v t) x) ∧
    ∀ x ∈ frontier {y | C.ρ y < 0}, DifferentiableAt ℝ (u t) x ∧ ⟪w t x, C.normal x⟫ = 0) ∧
    BulkSurfaceTransport.IsWeakExchangeBalance C.bulk C.area I v u
      (fun t x => v t x • w t x - μ • gradient (v t) x)
      (fun t x => u t x • w t x - ν • C.membraneGrad (u t) x)
      (fun t x => m * (k.adsorption (u t x / m) (v t x) - k.desorption ‖w t x‖ (u t x / m)))

/-- At any two times in a convex time set, a coupled dimensional Ezrin transport solution with
positive saturation and diffusivities, differentiable densities, tangential flow and opposing
boundary exchange has equal total (cytosolic plus membrane) Ezrin mass.

Sources: Dirks et al., arXiv:1912.08627v1, §2.2, total molecule number before freezing `v`. -/
theorem Cell.IsCoupledTransport.totalMass_eq {d : ℕ} {C : Cell d} {k : Kinetics} {I : Set ℝ}
    {m μ ν : ℝ}
    {w : ℝ → V[d] → V[d]} {v u : ℝ → V[d] → ℝ} (h : C.IsCoupledTransport k I m μ ν w v u)
    (hI : Convex ℝ I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (∫ x, v b x ∂C.bulk) + ∫ x, u b x ∂C.area = (∫ x, v a x ∂C.bulk) + ∫ x, u a x ∂C.area :=
  h.2.2.2.2.mass_eq hI ha hb

/-- On a membrane of positive finite area (`area.real univ > 0`), a spatially uniform density
`u`, in the absence of advection and with constant desorption speed `s`, has zero membrane rate
if and only if `a(u,1)−d(s,u)=0`. This is not a classification of nonuniform steady states.

Sources: Dirks et al., arXiv:1912.08627v1, §3.3, (20); weak equivalence derived here. -/
theorem Cell.uniform_steady_iff {d : ℕ} (C : Cell d) (k : Kinetics) (ε s u : ℝ)
    (harea : 0 < C.area.real univ) :
    C.IsMembraneRate k ε (fun _ => 0) (fun _ => s) (fun _ => u) (fun _ => 0) ↔
      k.reaction s u = 0 := by
  constructor
  · intro h
    have hz := (h.2 (fun _ => 1) contDiff_const).2.2
    simpa [Cell.membraneGrad, gradient_fun_const, smul_eq_mul, harea.ne', eq_comm] using hz
  · intro h
    refine ⟨fun _ _ => contDiffAt_const, ?_⟩
    intro φ _
    simp [Cell.membraneGrad, gradient_fun_const, h]

/-- With frozen spatial speed `s` and coefficient `ε`, the pointwise membrane energy density of
an ambient extension `u` is `ε|∇Γu|²/2 + W_{s,1}(u)`, with `W_{s,1}(1)=0`.

Sources: Dirks et al., arXiv:1912.08627v1, §3.3, Allen–Cahn energy. -/
def Cell.energyDensity {d : ℕ} (C : Cell d) (k : Kinetics) (ε : ℝ) (s u : V[d] → ℝ)
    (x : V[d]) : ℝ :=
  ε / 2 * ‖C.membraneGrad u x‖ ^ 2 + k.potential (s x) (u x)

/-- Without advection and with fixed speed field `s`, the membrane energy has derivative
`−∫Γ v²` at `t`, where `v` is the surface rate. Assume that the density extension at `t` is `C¹`
at every membrane point, the tested membrane equation holds, the ambient extension of `v` is `C¹`,
and `uₜ=v`, `(∇Γu)ₜ=∇Γv` almost everywhere.
The energy density is integrable at `t`, strongly measurable almost everywhere for nearby times,
and its time traces have an integrable Lipschitz bound on a common neighborhood of `t`. These
are differentiation-under-the-integral hypotheses, not a dissipation assumption.

Sources: Dirks et al., arXiv:1912.08627v1, §3.3; dissipation identity derived here. -/
theorem Cell.energy_hasDerivAt {d : ℕ} (C : Cell d) (k : Kinetics) (ε t : ℝ) (s : V[d] → ℝ)
    (u : ℝ → V[d] → ℝ) (v : V[d] → ℝ) (hv : ContDiff ℝ 1 v)
    (hweak : C.IsMembraneRate k ε (fun _ => 0) s (u t) v)
    (hd : ∀ᵐ x ∂C.area, HasDerivAt (fun a => u a x) (v x) t ∧
      HasDerivAt (fun a => C.membraneGrad (u a) x) (C.membraneGrad v x) t)
    (hfinite : Integrable (C.energyDensity k ε s (u t)) C.area)
    (hmeas : ∀ᶠ a in 𝓝 t, AEStronglyMeasurable (C.energyDensity k ε s (u a)) C.area)
    {N : Set ℝ} (hN : N ∈ 𝓝 t) {B : V[d] → ℝ} (hB : Integrable B C.area)
    (hlip : ∀ᵐ x ∂C.area, LipschitzOnWith (Real.nnabs (B x))
      (fun a => C.energyDensity k ε s (u a) x) N) :
    HasDerivAt (fun a => ∫ x, C.energyDensity k ε s (u a) x ∂C.area)
      (-(∫ x, v x ^ 2 ∂C.area)) t := by
  let L := fun x => -(ε * ⟪C.membraneGrad (u t) x, C.membraneGrad v x⟫) +
    k.reaction (s x) (u t x) * v x
  obtain ⟨_, hi, he⟩ := hweak.2 v hv
  have hi' : Integrable L C.area := by simpa [L] using hi
  have he' : (∫ x, v x ^ 2 ∂C.area) = ∫ x, L x ∂C.area := by simpa [L, pow_two] using he
  have hdiff : ∀ᵐ x ∂C.area, HasDerivAt (fun a => C.energyDensity k ε s (u a) x) (-L x) t := by
    filter_upwards [hd] with x hx
    apply ((hx.2.norm_sq.const_mul (ε / 2)).add
      ((k.potential_hasDerivAt (s x) (u t x)).comp t hx.1)).congr_deriv
    dsimp [L]
    ring
  have hh := (hasDerivAt_integral_of_dominated_loc_of_lip hN hmeas hfinite
    hi'.neg.aestronglyMeasurable hlip hB hdiff).2
  simpa only [Pi.neg_apply, integral_neg, ← he'] using hh

end

end EzrinPolarization
