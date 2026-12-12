/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Global boundedness of the virus–T-cell model with nonlocal inflow

A virus density `u` and a T-cell density `v` on a bounded domain `Ω` with homogeneous Neumann
boundary conditions, coupled by the predator–prey reaction–diffusion system of Reisch and
Langemann:

`u_t = u w(u) - γ u v + α Δu`, `v_t = j[u] - η (1 - u) v + β Δv`,

with the logistic growth `w(u) = (1 - u)(u - u_min)/(u + κ)` of a strong Allee effect and the
nonlocal inflow `j[u](x) = δ χ_Θ(x) ∫_Ω u`, through which T cells produced outside the domain
enter it in proportion to the total viral load.

`Params` carries the constants and the inflow profile `χ_Θ`, with the source's conditions on
them. `HasWeakGradientOn` is the distributional gradient in the interior of the domain, and
`IsWeakSolution` the weak formulation of the system in space and time: the test functions are
not asked to vanish on the boundary, which is how the identity carries the Neumann condition,
and the solution is asked for the regularity the source's definition names, at almost every
positive time, with the integrability its integrals need. The initial data are asked only to be
integrable, as the source leaves them.

The wanted statements are the source's bounds: the solution stays between `0` and `1` in `u` and
nonnegative in `v`, a solution starting above `1` falls below it, the totals stay in the
trapezoid `Σ`, the `L²` norm of `v` stays bounded, and `v` is bounded by a finite `v_max`.

## References

Cordula Reisch and Dirk Langemann, "Longterm existence of solutions of a reaction diffusion
system with non-local terms modeling an immune response — an interpretation-orientated proof",
arXiv:2008.01435; published as Partial Differential Equations in Applied Mathematics 6 (2022),
article 100446, https://doi.org/10.1016/j.padiff.2022.100446. Section and result numbers cited
in this file are those of arXiv:2008.01435.
-/

@[expose] public section

namespace WantedExt.Biology.VirusTCellNonlocalInflowWanted

open Finset MeasureTheory

/-- A point of the domain, in `d` spatial dimensions.

Source: Reisch and Langemann, arXiv:2008.01435, Section 2. -/
abbrev Point (d : ℕ) := Fin d → ℝ

/-- The Euclidean pairing of two spatial vectors. -/
def pairing {d : ℕ} (a b : Point d) : ℝ := ∑ i, a i * b i

/-- `g` is a weak gradient of `u` on the set `Ω`: both are integrable on `Ω`, and `g` is the
distributional gradient of `u` in the interior, tested against functions supported compactly
there.

The gradient is taken in the interior: integrating by parts against a test function that does
not vanish on the boundary would leave a boundary term, and the homogeneous Neumann condition
belongs in the weak formulation of the system, where `IsWeakSolution` puts it.

Source: Reisch and Langemann, arXiv:2008.01435, Section 3.1, the weak solution. -/
def HasWeakGradientOn {d : ℕ} (Ω : Set (Point d)) (u : Point d → ℝ) (g : Point d → Point d) :
    Prop :=
  IntegrableOn u Ω ∧ (∀ i, IntegrableOn (fun z => g z i) Ω) ∧
    ∀ φ : Point d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ interior Ω →
      ∀ i, ∫ z, u z * fderiv ℝ φ z (Pi.single i 1) = -∫ z, g z i * φ z

/-- The constants and the inflow profile of the model, with the source's conditions: the domain
is an open, connected, bounded subset of `ℝ²` or `ℝ³` with a boundary of class `C²`, the
diffusion strengths `α, β`, the predation rate `γ`, the inflow strength `δ` and the decay rate
`η` are positive, the Allee threshold `u_min` lies in `(0, 1)`, the fitting parameter `κ` is
positive, and the inflow profile `χ_Θ` is nonnegative, bounded, supported in a subdomain and of
total mass one.

The boundary regularity and the dimension are the source's own: its proofs use a Neumann
Green's function, a bounded stationary solution of the Neumann problem and maximum points on
the boundary, which a general bounded open set does not support.

Source: Reisch and Langemann, arXiv:2008.01435, Section 2, equations (1), (2), (3) and (4),
where the domain is a subset of `ℝ^d` with `d ∈ {2, 3}` carrying the outward normal of the
Neumann condition, and Section 3.3, which uses that regularity. -/
structure Params (d : ℕ) where
  /-- The domain the virus and the T cells live on. -/
  Ω : Set (Point d)
  /-- The subdomain through which T cells enter. -/
  Θ : Set (Point d)
  /-- The profile of the inflow across the subdomain. -/
  χ : Point d → ℝ
  /-- The diffusion strength of the virus. -/
  α : ℝ
  /-- The diffusion strength of the T cells. -/
  β : ℝ
  /-- The rate at which T cells kill the virus. -/
  γ : ℝ
  /-- The strength of the inflow of T cells. -/
  δ : ℝ
  /-- The rate at which the immune response fades without virus. -/
  η : ℝ
  /-- The minimal virus density for survival, the Allee threshold. -/
  umin : ℝ
  /-- The parameter fitting the growth to a logistic one near the capacity. -/
  κ : ℝ
  /-- A defining function for the domain, whose zero set is its boundary. -/
  ρ : Point d → ℝ
  /-- The domain is open, connected and bounded with a boundary of class `C²`, as the source's
  is: its proofs use a Neumann Green's function with a bounded potential, a bounded stationary
  solution of the Neumann problem, and maximum points on the boundary, none of which a general
  bounded open set supports. -/
  domain : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ 0 < volume Ω ∧
    ContDiff ℝ 2 ρ ∧ Ω = {z | ρ z < 0} ∧ ∀ z, ρ z = 0 → fderiv ℝ ρ z ≠ 0
  /-- The domain sits in two or three dimensions, as the source's organ does. -/
  dim : d = 2 ∨ d = 3
  /-- The subdomain lies in the domain. -/
  sub : Θ ⊆ Ω
  /-- The constants are positive. -/
  pos : 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < η ∧ 0 < κ
  /-- The Allee threshold lies strictly between zero and the capacity. -/
  umin_mem : umin ∈ Set.Ioo (0 : ℝ) 1
  /-- The inflow profile is nonnegative. -/
  χ_nonneg : ∀ z, 0 ≤ χ z
  /-- The inflow profile is bounded. -/
  χ_bdd : ∃ M, ∀ z, χ z ≤ M
  /-- The inflow profile is supported in the subdomain. -/
  χ_support : ∀ z ∉ Θ, χ z = 0
  /-- The inflow profile has total mass one. -/
  χ_mass : ∫ z in Ω, χ z = 1

namespace Params

variable {d : ℕ} (p : Params d)

/-- The growth rate `w(u) = (1 - u)(u - u_min)/(u + κ)` of the virus: logistic with a strong
Allee effect, so that it vanishes at `u_min` and at the capacity `1` and is negative above it.

The model is used for nonnegative densities, where the denominator is positive; at the negative
value `-κ` this takes Lean's junk value `0`, which no statement here reaches.

Source: Reisch and Langemann, arXiv:2008.01435, Section 2, equation (2), and the remark
following it that the model is suitable only for `u ≤ 1`. -/
noncomputable def growth (u : ℝ) : ℝ := (1 - u) * (u - p.umin) / (u + p.κ)

/-- The total viral load `U(t) = ∫_Ω u`.

Source: Reisch and Langemann, arXiv:2008.01435, Section 2, equation (3). -/
noncomputable def totalVirus (u : Point d → ℝ) : ℝ := ∫ z in p.Ω, u z

/-- The total T-cell count `V(t) = ∫_Ω v`.

Source: Reisch and Langemann, arXiv:2008.01435, Section 2, equation (5). -/
noncomputable def totalCells (v : Point d → ℝ) : ℝ := ∫ z in p.Ω, v z

/-- The nonlocal inflow `j[u](x) = δ χ_Θ(x) ∫_Ω u` of T cells: produced outside the domain in
proportion to the total viral load, entering through the subdomain.

Source: Reisch and Langemann, arXiv:2008.01435, Section 2, equation (3). -/
noncomputable def inflow (u : Point d → ℝ) (z : Point d) : ℝ :=
  p.δ * p.χ z * p.totalVirus u

/-- The upper corner `V_up = (η + 1 + γδ/η)|Ω|/γ` of the trapezoid.

Source: Reisch and Langemann, arXiv:2008.01435, Section 3.2, Theorem 13. -/
noncomputable def vUp : ℝ :=
  (p.η + 1 + p.γ * p.δ / p.η) * (volume p.Ω).toReal / p.γ

/-- The trapezoid `Σ` the totals stay in.

Source: Reisch and Langemann, arXiv:2008.01435, Section 3.2, Theorem 13. -/
def trapezoid : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 ≤ (volume p.Ω).toReal ∧ 0 ≤ q.2 ∧ q.2 ≤ p.vUp - p.η / p.γ * q.1}

/-- `(u, v)` is a weak solution of the system on `[0, T)` started from `u₀` and `v₀`, with
spatial gradients `gu` and `gv`: each slice at almost every positive time has a weak gradient
on the domain and finite energy, every slice is square integrable, the solution and its
gradients are square integrable in space and time, as the source's definition asks, and the
two identities hold against every test
function `ζ(t) ψ(z)` whose time factor is continuously differentiable and compactly supported in
`(-∞, T)` and whose spatial factor has a weak gradient on the domain, each identity carrying the
initial datum as its boundary term at time zero.

The gradient is asked for at almost every positive time rather than at every time, as the
source's `L²([0, T); H¹(Ω))` asks: requiring it at time zero as well would force the initial
data into `H¹(Ω)`, through the identity, and the source takes them merely bounded, so an
initial datum as ordinary as the indicator of an infected subregion would be excluded.

The spatial test functions range over the functions with a weak gradient on the domain, which
is the source's `H¹(Ω)`, not over the restrictions of smooth functions: that is how the
identity carries the homogeneous Neumann condition. On a domain whose boundary is irregular the
restrictions of smooth functions do not span `H¹(Ω)`, and testing against them alone would ask
only that opposite fluxes cancel. The time factors do not vanish at time zero, which is how the
identity ties the solution to its initial data, as the source's definition does through the
continuity in `L²(Ω)` that its `H⁻¹` time derivative gives. That time regularity is asked for
here as the absolute continuity of each pairing `t ↦ ∫ u(t) ψ` with a derivative controlled, in
the source's `H⁻¹` norm, by a square-integrable function of time. The integrability clauses are
part of the definition, since a Bochner integral of a function that is not integrable is zero.

Source: Reisch and Langemann, arXiv:2008.01435, Section 3.1, Definition 5 of a weak solution of
equation (1), with the Neumann conditions and the initial conditions of (1). -/
def IsWeakSolution (T : ℝ) (u₀ v₀ : Point d → ℝ) (u v : ℝ → Point d → ℝ)
    (gu gv : ℝ → Point d → Point d) : Prop :=
  (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      (HasWeakGradientOn p.Ω (u t) (gu t) ∧ HasWeakGradientOn p.Ω (v t) (gv t)) ∧
      IntegrableOn (fun z => u t z ^ 2 + pairing (gu t z) (gu t z)) p.Ω ∧
      IntegrableOn (fun z => v t z ^ 2 + pairing (gv t z) (gv t z)) p.Ω) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) T,
      IntegrableOn (fun z => u t z ^ 2) p.Ω ∧ IntegrableOn (fun z => v t z ^ 2) p.Ω) ∧
    IntegrableOn (fun t => ∫ z in p.Ω, (u t z ^ 2 + pairing (gu t z) (gu t z) +
      v t z ^ 2 + pairing (gv t z) (gv t z))) (Set.Ico 0 T) ∧
    IntegrableOn u₀ p.Ω ∧ IntegrableOn v₀ p.Ω ∧
    (∃ g : ℝ → ℝ, IntegrableOn (fun t => g t ^ 2) (Set.Ico 0 T) ∧
      ∀ (ψ : Point d → ℝ) (gψ : Point d → Point d), HasWeakGradientOn p.Ω ψ gψ →
        IntegrableOn (fun z => ψ z ^ 2 + pairing (gψ z) (gψ z)) p.Ω →
        ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ t ∈ Set.Ico (0 : ℝ) T, s ≤ t →
          |(∫ z in p.Ω, u t z * ψ z) - ∫ z in p.Ω, u s z * ψ z| ≤
            (∫ r in Set.Ioo s t, |g r|) *
              Real.sqrt (∫ z in p.Ω, (ψ z ^ 2 + pairing (gψ z) (gψ z))) ∧
          |(∫ z in p.Ω, v t z * ψ z) - ∫ z in p.Ω, v s z * ψ z| ≤
            (∫ r in Set.Ioo s t, |g r|) *
              Real.sqrt (∫ z in p.Ω, (ψ z ^ 2 + pairing (gψ z) (gψ z)))) ∧
    ∀ (ζ : ℝ → ℝ) (ψ : Point d → ℝ) (gψ : Point d → Point d),
      ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ Set.Iio T →
      HasWeakGradientOn p.Ω ψ gψ →
      IntegrableOn (fun z => ψ z ^ 2 + pairing (gψ z) (gψ z)) p.Ω →
      IntegrableOn (fun q : ℝ × Point d => -(u q.1 q.2 * deriv ζ q.1 * ψ q.2) -
        (u q.1 q.2 * p.growth (u q.1 q.2) - p.γ * u q.1 q.2 * v q.1 q.2) * (ζ q.1 * ψ q.2) +
        p.α * ζ q.1 * pairing (gu q.1 q.2) (gψ q.2)) (Set.Ioo 0 T ×ˢ p.Ω) ∧
      IntegrableOn (fun q : ℝ × Point d => -(v q.1 q.2 * deriv ζ q.1 * ψ q.2) -
        (p.inflow (u q.1) q.2 - p.η * (1 - u q.1 q.2) * v q.1 q.2) * (ζ q.1 * ψ q.2) +
        p.β * ζ q.1 * pairing (gv q.1 q.2) (gψ q.2)) (Set.Ioo 0 T ×ˢ p.Ω) ∧
      ((∫ t in Set.Ioo 0 T, ∫ z in p.Ω, (-(u t z * deriv ζ t * ψ z) -
        (u t z * p.growth (u t z) - p.γ * u t z * v t z) * (ζ t * ψ z) +
        p.α * ζ t * pairing (gu t z) (gψ z))) = ζ 0 * ∫ z in p.Ω, u₀ z * ψ z) ∧
      ((∫ t in Set.Ioo 0 T, ∫ z in p.Ω, (-(v t z * deriv ζ t * ψ z) -
        (p.inflow (u t) z - p.η * (1 - u t z) * v t z) * (ζ t * ψ z) +
        p.β * ζ t * pairing (gv t z) (gψ z))) = ζ 0 * ∫ z in p.Ω, v₀ z * ψ z)

end Params

/-- **The virus stays between zero and its capacity and the immune response stays
nonnegative.** For a weak solution started from `0 ≤ u₀ ≤ 1` and `v₀ ≥ 0`, at almost every time
and almost every point of the domain `0 ≤ u ≤ 1` and `0 ≤ v`.

Source: Cordula Reisch and Dirk Langemann, "Longterm existence of solutions of a reaction
diffusion system with non-local terms modeling an immune response — an interpretation-orientated
proof", arXiv:2008.01435, published as Partial Differential Equations in Applied Mathematics 6
(2022), article 100446, https://doi.org/10.1016/j.padiff.2022.100446; Section 3.1, Lemma 7
(nonnegativity) and Lemma 8 (the bound on the virus). -/
theorem_wanted Params.bounds_of_weakSolution {d : ℕ} (p : Params d) (T : ℝ) (hT : 0 < T)
    (u₀ v₀ : Point d → ℝ) (u v : ℝ → Point d → ℝ) (gu gv : ℝ → Point d → Point d)
    (hsol : p.IsWeakSolution T u₀ v₀ u v gu gv)
    (hu₀ : ∀ᵐ z ∂volume.restrict p.Ω, u₀ z ∈ Set.Icc (0 : ℝ) 1)
    (hv₀ : ∀ᵐ z ∂volume.restrict p.Ω, 0 ≤ v₀ z) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ z ∂volume.restrict p.Ω,
      u t z ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ v t z

/-- **A virus above its capacity falls below it in finite time.** For a solution on every time
interval whose initial virus density is nonnegative and bounded and whose initial T-cell density
is nonnegative, there is a time after which the virus is at most its capacity at almost every
later time and almost every point of the domain. The time comes from the dynamics, so the
statement is for a solution defined on every interval.

Source: Cordula Reisch and Dirk Langemann, "Longterm existence of solutions of a reaction
diffusion system with non-local terms modeling an immune response — an interpretation-orientated
proof", arXiv:2008.01435, published as Partial Differential Equations in Applied Mathematics 6
(2022), article 100446, https://doi.org/10.1016/j.padiff.2022.100446; Section 3.1,
Corollary 9. -/
theorem_wanted Params.eventually_le_one {d : ℕ} (p : Params d)
    (u₀ v₀ : Point d → ℝ) (u v : ℝ → Point d → ℝ) (gu gv : ℝ → Point d → Point d)
    (hsol : ∀ T : ℝ, 0 < T → p.IsWeakSolution T u₀ v₀ u v gu gv)
    (hu₀ : ∃ M, ∀ᵐ z ∂volume.restrict p.Ω, u₀ z ∈ Set.Icc (0 : ℝ) M)
    (hv₀ : ∀ᵐ z ∂volume.restrict p.Ω, 0 ≤ v₀ z) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∀ᵐ t ∂volume.restrict (Set.Ioi t₁),
      ∀ᵐ z ∂volume.restrict p.Ω, u t z ≤ 1

/-- **The totals stay in the trapezoid.** For a weak solution started from `0 ≤ u₀ ≤ 1` and
`v₀ ≥ 0` whose initial totals already lie in the trapezoid
`Σ = {(U, V) : 0 ≤ U ≤ |Ω|, 0 ≤ V ≤ V_up - (η/γ) U}`, with
`V_up = (η + 1 + γδ/η)|Ω|/γ`, the pair of totals `(U(t), V(t))` lies in `Σ` at almost every
time; so neither the viral load nor the immune response blows up, despite the nonlocal
feedback.

The source states this for any initial totals with `0 ≤ U(0) ≤ |Ω|` and `0 ≤ V(0) < ∞`, but
with a trapezoid that depends on the data: its proof bounds `Φ = ηU + γV` by
`max {Φ(0), γ V_up}`, which is `γ V_up` only when the totals start in `Σ`. For an initial `V(0)`
above `V_up` the totals leave this fixed `Σ` at once, by the continuity of `V`. Hence the
hypothesis here.

Source: Cordula Reisch and Dirk Langemann, "Longterm existence of solutions of a reaction
diffusion system with non-local terms modeling an immune response — an interpretation-orientated
proof", arXiv:2008.01435, published as Partial Differential Equations in Applied Mathematics 6
(2022), article 100446, https://doi.org/10.1016/j.padiff.2022.100446; Section 3.2,
Theorem 13. -/
theorem_wanted Params.totals_mem_trapezoid {d : ℕ} (p : Params d) (T : ℝ) (hT : 0 < T)
    (u₀ v₀ : Point d → ℝ) (u v : ℝ → Point d → ℝ) (gu gv : ℝ → Point d → Point d)
    (hsol : p.IsWeakSolution T u₀ v₀ u v gu gv)
    (hu₀ : ∀ᵐ z ∂volume.restrict p.Ω, u₀ z ∈ Set.Icc (0 : ℝ) 1)
    (hv₀ : ∀ᵐ z ∂volume.restrict p.Ω, 0 ≤ v₀ z)
    (hstart : (p.totalVirus u₀, p.totalCells v₀) ∈ p.trapezoid) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      (p.totalVirus (u t), p.totalCells (v t)) ∈ p.trapezoid

/-- **The immune response stays bounded in the mean square.** For a solution on every time
interval started from `0 ≤ u₀ ≤ 1` and `v₀ ≥ 0`, the `L²` norm of the T-cell density over the
domain is bounded by one constant, uniformly in time. Nothing is assumed of the initial totals:
`u₀ ≤ 1` already bounds `U(0)` by `|Ω|`, and the energy estimate needs only the resulting `L¹`
bound on `v`.

Source: Cordula Reisch and Dirk Langemann, "Longterm existence of solutions of a reaction
diffusion system with non-local terms modeling an immune response — an interpretation-orientated
proof", arXiv:2008.01435, published as Partial Differential Equations in Applied Mathematics 6
(2022), article 100446, https://doi.org/10.1016/j.padiff.2022.100446; Section 3.2,
Theorem 16. -/
theorem_wanted Params.exists_l2_bound {d : ℕ} (p : Params d)
    (u₀ v₀ : Point d → ℝ) (u v : ℝ → Point d → ℝ) (gu gv : ℝ → Point d → Point d)
    (hsol : ∀ T : ℝ, 0 < T → p.IsWeakSolution T u₀ v₀ u v gu gv)
    (hu₀ : ∀ᵐ z ∂volume.restrict p.Ω, u₀ z ∈ Set.Icc (0 : ℝ) 1)
    (hv₀ : ∀ᵐ z ∂volume.restrict p.Ω, 0 ≤ v₀ z) :
    ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ∫ z in p.Ω, v t z ^ 2 ≤ C

/-- **The immune response stays bounded pointwise.** For a solution on every time interval
started from `0 ≤ u₀ ≤ 1` and a nonnegative, essentially bounded `v₀`, the T-cell density is
bounded by one finite `v_max` at almost every time and almost every point. With the bound on
the virus this is what the source's local existence theorem needs of a solution to continue, so
nothing blows up. Nothing is assumed of the initial totals, for the reason above.

Source: Cordula Reisch and Dirk Langemann, "Longterm existence of solutions of a reaction
diffusion system with non-local terms modeling an immune response — an interpretation-orientated
proof", arXiv:2008.01435, published as Partial Differential Equations in Applied Mathematics 6
(2022), article 100446, https://doi.org/10.1016/j.padiff.2022.100446; Section 3.3, Lemma 22 and
Theorem 23, which bound the solution by the maximum of the initial data plus a constant. -/
theorem_wanted Params.exists_linfty_bound {d : ℕ} (p : Params d)
    (u₀ v₀ : Point d → ℝ) (u v : ℝ → Point d → ℝ) (gu gv : ℝ → Point d → Point d)
    (hsol : ∀ T : ℝ, 0 < T → p.IsWeakSolution T u₀ v₀ u v gu gv)
    (hu₀ : ∀ᵐ z ∂volume.restrict p.Ω, u₀ z ∈ Set.Icc (0 : ℝ) 1)
    (hv₀ : ∀ᵐ z ∂volume.restrict p.Ω, 0 ≤ v₀ z)
    (hv₀bdd : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict p.Ω, v₀ z ≤ C) :
    ∃ vmax : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ z ∂volume.restrict p.Ω,
      v t z ≤ vmax

end WantedExt.Biology.VirusTCellNonlocalInflowWanted
