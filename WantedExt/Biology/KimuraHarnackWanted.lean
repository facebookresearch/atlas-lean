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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Parabolic Harnack inequality for generalized Kimura diffusions

A generalized Kimura diffusion operator on a manifold with corners takes, in adapted local
coordinates `(x; y)` on `ℝ₊ⁿ × ℝᵐ`, the degenerate elliptic form of the source's equation (3),
whose basic example is the Wright–Fisher generator on the simplex. Its weights are the
normalized transverse drift coefficients `bᵢ` on the boundary hypersurfaces `{xᵢ = 0}`, and they
define a measure with density `x₁^(b₁ - 1) ⋯ xₙ^(bₙ - 1)`; with the principal symbol they give a
Dirichlet form, whose operator `L_Q` is the diffusion.

Everything here is written in the square-root variables `wᵢ = √xᵢ`, as the source is from its
Section 3 on: the measure becomes `2ⁿ ∏ wᵢ^(2 bᵢ - 1) dw dy`, the form becomes a uniformly
elliptic form in the ordinary gradient, and the intrinsic metric of the form is then uniformly
equivalent to the Euclidean one.

`Setting` carries the weights `b` and the symbol `A` with the source's hypotheses on them;
`Setting.measure` is the weighted measure, `Setting.formOn` the Dirichlet form over a set,
`Setting.IsIntrinsicDistance` the metric dual to the symbol and `Setting.ball` its balls.
`HasWeakGradient` is the weak gradient in the interior and `Setting.IsWeakSolution` the weak
solution of `∂ₜu = (L_Q - V_X - c)u`, both written against compactly supported test functions.

The wanted statements are the metric-measure properties the proof rests on — the measure is
doubling and a scale-invariant Poincaré inequality holds — then the parabolic Harnack inequality
for non-negative weak solutions and the Hölder continuity it gives.

## References

C. L. Epstein and R. Mazzeo, "Harnack inequalities and heat-kernel estimates for degenerate
diffusion operators arising in population biology", Applied Mathematics Research eXpress 2016
(2016), 217–280, https://doi.org/10.1093/amrx/abw002; preprint arXiv:1406.1426v2,
https://doi.org/10.48550/arXiv.1406.1426. Section and result numbers cited in this file are
those of arXiv:1406.1426v2.
-/

@[expose] public section

namespace WantedExt.Biology.KimuraHarnackWanted

open Finset MeasureTheory

/-- A point `(w; y)` of the model space, in the square-root variables: `w` runs over the `n`
degenerate directions and `y` over the `m` transverse ones. Tangent vectors are points of the
same type.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 1 and Section 3. -/
abbrev Point (n m : ℕ) := (Fin n → ℝ) × (Fin m → ℝ)

/-- The Euclidean pairing of two tangent vectors.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 3. -/
def pairing {n m : ℕ} (v v' : Point n m) : ℝ :=
  (∑ i, v.1 i * v'.1 i) + ∑ l, v.2 l * v'.2 l

/-- The model space `S_{n,m}`, the points whose degenerate coordinates are all nonnegative.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 1. -/
def space (n m : ℕ) : Set (Point n m) := {z | ∀ i, 0 ≤ z.1 i}

/-- The open model space, the points whose degenerate coordinates are all positive.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 1. -/
def openSpace (n m : ℕ) : Set (Point n m) := {z | ∀ i, 0 < z.1 i}

/-- The gradient of a function of the model space, read off its derivative in the coordinate
directions.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 3. -/
noncomputable def gradOf {n m : ℕ} (φ : Point n m → ℝ) (z : Point n m) : Point n m :=
  (fun i => fderiv ℝ φ z (Pi.single i 1, 0), fun l => fderiv ℝ φ z (0, Pi.single l 1))

/-- `g` is a weak gradient of `u` on the relatively open subset `Ω` of the model space: both are
integrable on every compact subset of `Ω`, and `g` is the distributional gradient of `u` in the
interior, tested against functions supported compactly in `Ω` away from the boundary faces.

The gradient is taken in the interior on purpose. Integrating by parts over the space against a
test function that is nonzero on a face leaves a boundary term, so asking for the identity
there would force `u` to vanish on the face, excluding even the constants. The boundary
condition belongs in the variational identity of `IsWeakSolution`, where the source puts it.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 4, the local domain of the Dirichlet
form. -/
def HasWeakGradient {n m : ℕ} (Ω : Set (Point n m)) (u : Point n m → ℝ)
    (g : Point n m → Point n m) : Prop :=
  (∀ K ⊆ Ω, IsCompact K → IntegrableOn u K ∧
      ∀ v : Point n m, IntegrableOn (fun z => pairing (g z) v) K) ∧
    ∀ φ : Point n m → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω ∩ openSpace n m →
      ∀ v : Point n m, ∫ z, u z * fderiv ℝ φ z v = -∫ z, pairing (g z) v * φ z

/-- The data of a generalized Kimura diffusion operator in the square-root variables, with the
hypotheses the source's Harnack inequality makes: the weights `b` are continuously
differentiable, bounded below by a positive constant and constant outside a compact set, and the
symbol `A` is a symmetric, uniformly elliptic quadratic form whose coefficients are constant
outside a compact set.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 3, equations (34), (35) and (36), and
Section 4, Theorem 4.1. -/
structure Setting (n m : ℕ) where
  /-- The weights, the normalized transverse drift coefficients of the boundary hypersurfaces. -/
  b : Point n m → Fin n → ℝ
  /-- The principal symbol of the operator, as a quadratic form on tangent vectors. -/
  A : Point n m → Point n m → Point n m → ℝ
  /-- The lower bound on the weights. -/
  beta : ℝ
  /-- The lower ellipticity constant of the symbol. -/
  ellipticLower : ℝ
  /-- The upper ellipticity constant of the symbol. -/
  ellipticUpper : ℝ
  /-- The weights are continuously differentiable functions of the original variables `(x; y)`,
  where `xᵢ = wᵢ²`, as the source's Harnack inequality and its Hölder corollary assume; the
  doubling and Poincaré results need only that this gives them a logarithmic modulus of
  continuity in `(w; y)`. -/
  b_contDiff : ∃ b' : Point n m → Fin n → ℝ, (∀ i, ContDiff ℝ 1 fun z => b' z i) ∧
    ∀ z i, b z i = b' (fun j => z.1 j ^ 2, z.2) i
  /-- The weights are bounded below by a positive constant. -/
  b_lower : 0 < beta ∧ ∀ z i, beta ≤ b z i
  /-- The weights are constant outside a compact set. -/
  b_const : ∃ (K : Set (Point n m)) (b₀ : Fin n → ℝ), IsCompact K ∧ ∀ z ∉ K, b z = b₀
  /-- The symbol is a symmetric bilinear form in its two tangent arguments. -/
  A_symm : ∀ z v v', A z v v' = A z v' v
  /-- The symbol is bilinear in its first tangent argument. -/
  A_add : ∀ z v v' v'', A z (v + v') v'' = A z v v'' + A z v' v''
  /-- The symbol is homogeneous in its first tangent argument. -/
  A_smul : ∀ (z : Point n m) (c : ℝ) (v v' : Point n m), A z (c • v) v' = c * A z v v'
  /-- The symbol is uniformly elliptic. -/
  A_elliptic : 0 < ellipticLower ∧ ∀ z v, ellipticLower * pairing v v ≤ A z v v ∧
    A z v v ≤ ellipticUpper * pairing v v
  /-- The symbol is smooth in the square-root variables, as the source's coefficients are. -/
  A_smooth : ∀ v v' : Point n m, ContDiff ℝ (⊤ : ℕ∞) fun z => A z v v'
  /-- The symbol is constant outside a compact set. -/
  A_const : ∃ (K : Set (Point n m)) (A₀ : Point n m → Point n m → ℝ), IsCompact K ∧
    ∀ z ∉ K, A z = A₀

/-- The intrinsic ball of radius `r` about `z`, relatively open in the model space: it contains
the boundary points within reach, as the source's `B^i_r` does.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 3, `B^i_r`. -/
def intrinsicBall {n m : ℕ} (ρ : Point n m → Point n m → ℝ) (z : Point n m) (r : ℝ) :
    Set (Point n m) :=
  {z' ∈ space n m | ρ z z' < r}

namespace Setting

variable {n m : ℕ} (S : Setting n m)

/-- The density `2ⁿ ∏ wᵢ^(2 bᵢ - 1)` of the weighted measure in the square-root variables.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 3, the change of variables `wᵢ = √xᵢ` of
equation (5), giving equation (32). -/
noncomputable def density (z : Point n m) : ℝ :=
  2 ^ n * ∏ i, z.1 i ^ (2 * S.b z i - 1)

/-- The measure `dμ_b` the weights define on the model space.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 1, equation (5), in the square-root
variables of Section 3, equation (32). -/
noncomputable def measure : Measure (Point n m) :=
  (volume.restrict (openSpace n m)).withDensity fun z => ENNReal.ofReal (S.density z)

/-- The Dirichlet form `Q_B(u, v) = ∫_B ⟨A ∇u, ∇v⟩ dμ_b` over a set `B`, of two functions with
the weak gradients `gu` and `gv`.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 1, equation (8). -/
noncomputable def formOn (B : Set (Point n m)) (gu gv : Point n m → Point n m) : ℝ :=
  ∫ z in B, S.A z (gu z) (gv z) ∂S.measure

/-- `ρ` is the intrinsic distance of the Dirichlet form on the model space: at points of the
space, the supremum of `u z₁ - u z₂` over the continuous functions whose gradient is bounded by
one in the symbol. Continuity is what the source's class of functions has, and without it the
supremum does not exist, since a weak gradient does not see a null set; outside the space the
source defines no distance, and none is asked for here.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 3, the intrinsic metric `ρᵢ` and the
class `𝒰₁`. -/
def IsIntrinsicDistance (ρ : Point n m → Point n m → ℝ) : Prop :=
  ∀ z₁ ∈ space n m, ∀ z₂ ∈ space n m,
    IsLUB {d : ℝ | ∃ (u : Point n m → ℝ) (g : Point n m → Point n m),
      Continuous u ∧ HasWeakGradient (openSpace n m) u g ∧ (∀ z, S.A z (g z) (g z) ≤ 1) ∧
        d = u z₁ - u z₂} (ρ z₁ z₂)

/-- The mean of `u` over a set, for the weighted measure.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 3, Theorem 3.1. -/
noncomputable def mean (B : Set (Point n m)) (u : Point n m → ℝ) : ℝ :=
  (S.measure B).toReal⁻¹ * ∫ z in B, u z ∂S.measure

/-- `X` satisfies the source's integrability bound: the symbol of `X` grows at most like the
square of a power of the logarithms of the degenerate coordinates, on a bounded set, and `X`
vanishes outside a compact set.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 1, the bound on `⟨A X, X⟩`, which is
equation (125), and Section 4, Theorem 4.1. -/
def IsAdmissibleField (X : Point n m → Point n m) : Prop :=
  ContinuousOn X (openSpace n m) ∧ (∃ K : Set (Point n m), IsCompact K ∧ ∀ z ∉ K, X z = 0) ∧
    ∃ (M : ℝ) (k : ℕ) (B : Set (Point n m)), Bornology.IsBounded B ∧ ∀ z ∈ openSpace n m,
      S.A z (X z) (X z) ≤
        M * (B.indicator (fun z' : Point n m => ∑ i, |Real.log (z'.1 i)| ^ k) z + 1) ^ 2

/-- `u` is a weak solution of `∂ₜu = (L_Q - V_X - c)u` on the space-time set `W`: each slice has
a weak gradient and lies in the form domain, square-integrable with finite energy for the
weighted measure and square-integrable in time; every pairing below is integrable; and against
every continuously differentiable test function whose support meets the space in a compact
subset of `W` the time derivative of `u` pairs with the Dirichlet form, the first-order term
`V_X` defined by `X` and the zeroth-order term `c`.

The energy class is the source's `𝒟(Q_B)`, which its Moser iteration runs in; without it the
class would hold functions whose gradient is merely locally integrable, which the source's
theorem does not cover. The integrability is part of the definition too: a Bochner integral of
a function that is not integrable is zero, so without it the equation would hold for functions
that solve nothing. Test functions are not asked to vanish on the boundary faces `{wᵢ = 0}`,
which is how the identity carries the natural boundary condition.

Source: Epstein and Mazzeo, arXiv:1406.1426v2, Section 3, the form domain of `Q_B`, and
Section 4, the weak local solutions of `L_Q - V_X - c` and Theorem 4.1. -/
def IsWeakSolution (X : Point n m → Point n m) (c : Point n m → ℝ)
    (W : Set (ℝ × Point n m)) (u : ℝ → Point n m → ℝ) (g : ℝ → Point n m → Point n m) : Prop :=
  (∀ t, HasWeakGradient {z | (t, z) ∈ W} (u t) (g t)) ∧
    (∀ t, IntegrableOn (fun z => u t z ^ 2) {z | (t, z) ∈ W} S.measure ∧
      IntegrableOn (fun z => S.A z (g t z) (g t z)) {z | (t, z) ∈ W} S.measure) ∧
    Integrable (fun t => ∫ z in {z | (t, z) ∈ W}, (u t z ^ 2 + S.A z (g t z) (g t z))
      ∂S.measure) ∧
    ∀ φ : ℝ × Point n m → ℝ, ContDiff ℝ 1 φ →
      IsCompact (tsupport φ ∩ Set.univ ×ˢ space n m) →
      tsupport φ ∩ Set.univ ×ˢ space n m ⊆ W →
      (∀ t, Integrable (fun z => u t z * fderiv ℝ φ (t, z) (1, 0)) S.measure) ∧
      (∀ t, Integrable (fun z => S.A z (g t z) (gradOf (fun z' => φ (t, z')) z) +
        S.A z (g t z) (X z) * φ (t, z) + c z * u t z * φ (t, z)) S.measure) ∧
      Integrable (fun t => -∫ z, u t z * fderiv ℝ φ (t, z) (1, 0) ∂S.measure +
        ∫ z, (S.A z (g t z) (gradOf (fun z' => φ (t, z')) z) +
          S.A z (g t z) (X z) * φ (t, z) + c z * u t z * φ (t, z)) ∂S.measure) ∧
      ∫ t, (-∫ z, u t z * fderiv ℝ φ (t, z) (1, 0) ∂S.measure +
        ∫ z, (S.A z (g t z) (gradOf (fun z' => φ (t, z')) z) +
          S.A z (g t z) (X z) * φ (t, z) + c z * u t z * φ (t, z)) ∂S.measure) = 0

end Setting

/-- **The weighted measure of a generalized Kimura diffusion is doubling.** For weights that are
continuously differentiable, bounded below by a positive constant and constant outside a compact
set, there is a constant `D` with `μ_b(B_{2r}) ≤ 2^D μ_b(B_r)` for every intrinsic ball.

Source: C. L. Epstein and R. Mazzeo, "Harnack inequalities and heat-kernel estimates for
degenerate diffusion operators arising in population biology", Applied Mathematics Research
eXpress 2016 (2016), 217–280, https://doi.org/10.1093/amrx/abw002; arXiv:1406.1426v2,
Proposition 3.1. -/
theorem_wanted Setting.exists_doubling {n m : ℕ} (S : Setting n m)
    (ρ : Point n m → Point n m → ℝ) (hρ : S.IsIntrinsicDistance ρ) :
    ∃ D : ℝ, ∀ z ∈ space n m, ∀ (r : ℝ), 0 < r →
      S.measure (intrinsicBall ρ z (2 * r)) ≤
        ENNReal.ofReal (2 ^ D) * S.measure (intrinsicBall ρ z r)

/-- **Scale-invariant Poincaré inequality for a generalized Kimura diffusion.** Under the same
hypotheses on the weights there is a constant `C` with
`∫_{B_r} |u - u_{B_r}|² dμ_b ≤ C r² ∫_{B_r} ⟨A ∇u, ∇u⟩ dμ_b` for every intrinsic ball and every
function with a weak gradient there whose energy is integrable, as the functions of the source's
local form domain have.

Source: C. L. Epstein and R. Mazzeo, "Harnack inequalities and heat-kernel estimates for
degenerate diffusion operators arising in population biology", Applied Mathematics Research
eXpress 2016 (2016), 217–280, https://doi.org/10.1093/amrx/abw002; arXiv:1406.1426v2,
Theorem 3.1. -/
theorem_wanted Setting.exists_poincare {n m : ℕ} (S : Setting n m)
    (ρ : Point n m → Point n m → ℝ) (hρ : S.IsIntrinsicDistance ρ) :
    ∃ C : ℝ, ∀ z ∈ space n m, ∀ (r : ℝ), 0 < r →
      ∀ (u : Point n m → ℝ) (g : Point n m → Point n m),
        HasWeakGradient (intrinsicBall ρ z r) u g →
        IntegrableOn (fun z' => S.A z' (g z') (g z')) (intrinsicBall ρ z r) S.measure →
        IntegrableOn (fun z' => (u z' - S.mean (intrinsicBall ρ z r) u) ^ 2)
          (intrinsicBall ρ z r) S.measure →
        ∫ z' in intrinsicBall ρ z r, (u z' - S.mean (intrinsicBall ρ z r) u) ^ 2 ∂S.measure ≤
          C * r ^ 2 * S.formOn (intrinsicBall ρ z r) g g

/-- **Parabolic Harnack inequality for generalized Kimura diffusions.** For weights that are
continuously differentiable, bounded below by a positive constant and constant outside a compact
set, a vector field `X` meeting the source's integrability bound and a bounded measurable `c`
supported in a compact set, there is a constant `C` such that every non-negative weak solution
of `∂ₜu = (L_Q - V_X - c)u` on `W = (t - 4r², t) × B^i_{2r}(z)` satisfies
`sup_{W⁻} u ≤ C inf_{W⁺} u`, with `W⁺ = (t - r², t) × B^i_r(z)` and
`W⁻ = (t - 3r², t - 2r²) × B^i_r(z)`.

The supremum and the infimum are the essential ones, as they are in the source, since a weak
solution is determined only up to a null set: the bound is stated as `u s₁ z₁ ≤ C u s₂ z₂` for
almost every point of `W⁻` and almost every point of `W⁺`, which for a non-negative `u` says
exactly that.

Source: C. L. Epstein and R. Mazzeo, "Harnack inequalities and heat-kernel estimates for
degenerate diffusion operators arising in population biology", Applied Mathematics Research
eXpress 2016 (2016), 217–280, https://doi.org/10.1093/amrx/abw002; arXiv:1406.1426v2,
Theorem 4.1. -/
theorem_wanted Setting.exists_harnack {n m : ℕ} (S : Setting n m)
    (ρ : Point n m → Point n m → ℝ) (hρ : S.IsIntrinsicDistance ρ)
    (X : Point n m → Point n m) (hX : S.IsAdmissibleField X)
    (c : Point n m → ℝ) (hc : Measurable c) (hcb : ∃ M, ∀ z, |c z| ≤ M)
    (hcs : ∃ K : Set (Point n m), IsCompact K ∧ ∀ z ∉ K, c z = 0) :
    ∃ C : ℝ, ∀ (r : ℝ), 0 < r → ∀ z ∈ space n m, ∀ t : ℝ,
      ∀ (u : ℝ → Point n m → ℝ) (g : ℝ → Point n m → Point n m),
        S.IsWeakSolution X c (Set.Ioo (t - 4 * r ^ 2) t ×ˢ intrinsicBall ρ z (2 * r)) u g →
        (∀ s z', 0 ≤ u s z') →
        ∀ᵐ s₁ ∂volume.restrict (Set.Ioo (t - 3 * r ^ 2) (t - 2 * r ^ 2)),
        ∀ᵐ z₁ ∂S.measure.restrict (intrinsicBall ρ z r),
        ∀ᵐ s₂ ∂volume.restrict (Set.Ioo (t - r ^ 2) t),
        ∀ᵐ z₂ ∂S.measure.restrict (intrinsicBall ρ z r),
          u s₁ z₁ ≤ C * u s₂ z₂

/-- **Hölder continuity of weak solutions of a generalized Kimura diffusion.** Under the same
hypotheses with `c = 0`, there are `γ > 0` and `C` such that every weak solution of
`∂ₜu = (L_Q - V_X)u` on `W = (t - 4r², t) × B^i_{2r}(z)` satisfies
`|u(s₁, z₁) - u(s₂, z₂)| ≤ C sup_W |u| ((|s₁ - s₂|^{1/2} + ρ(z₁, z₂)) / r)^γ`
for points of `(t - r², t) × B^i_r(z)`. The source takes `c = 0`, since its proof needs the
constants to solve the equation.

A weak solution is determined only up to a null set, so the conclusion is that `u` has a
representative, equal to it at almost every point of `W`, which satisfies the bound everywhere
on the smaller box; that representative is the continuous one the source's estimate produces.

Source: C. L. Epstein and R. Mazzeo, "Harnack inequalities and heat-kernel estimates for
degenerate diffusion operators arising in population biology", Applied Mathematics Research
eXpress 2016 (2016), 217–280, https://doi.org/10.1093/amrx/abw002; arXiv:1406.1426v2,
Corollary 4.1. -/
theorem_wanted Setting.exists_holder {n m : ℕ} (S : Setting n m)
    (ρ : Point n m → Point n m → ℝ) (hρ : S.IsIntrinsicDistance ρ)
    (X : Point n m → Point n m) (hX : S.IsAdmissibleField X) :
    ∃ γ C : ℝ, 0 < γ ∧ ∀ (r : ℝ), 0 < r → ∀ z ∈ space n m, ∀ t : ℝ,
      ∀ (u : ℝ → Point n m → ℝ) (g : ℝ → Point n m → Point n m),
        S.IsWeakSolution X 0 (Set.Ioo (t - 4 * r ^ 2) t ×ˢ intrinsicBall ρ z (2 * r)) u g →
        ∀ (M : ℝ), (∀ s ∈ Set.Ioo (t - 4 * r ^ 2) t,
          ∀ z' ∈ intrinsicBall ρ z (2 * r), |u s z'| ≤ M) →
        ∃ v : ℝ → Point n m → ℝ,
          (∀ᵐ s ∂volume.restrict (Set.Ioo (t - 4 * r ^ 2) t),
            ∀ᵐ z' ∂S.measure.restrict (intrinsicBall ρ z (2 * r)), v s z' = u s z') ∧
          ∀ s₁ ∈ Set.Ioo (t - r ^ 2) t, ∀ z₁ ∈ intrinsicBall ρ z r,
          ∀ s₂ ∈ Set.Ioo (t - r ^ 2) t, ∀ z₂ ∈ intrinsicBall ρ z r,
            |v s₁ z₁ - v s₂ z₂| ≤
              C * M * ((|s₁ - s₂| ^ ((1 : ℝ) / 2) + ρ z₁ z₂) / r) ^ γ

end WantedExt.Biology.KimuraHarnackWanted
