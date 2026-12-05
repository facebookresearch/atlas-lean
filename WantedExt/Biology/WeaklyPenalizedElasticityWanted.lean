/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# Error estimate for the weakly penalized elasticity problem

Displacement-based finite element approximation of nearly incompressible linear elasticity, after
M. Hadjicharalambous, J. Lee, N. P. Smith and D. A. Nordsletten, *A displacement-based finite
element formulation for incompressible and nearly-incompressible cardiac mechanics*, Comput.
Methods Appl. Mech. Engrg. 274 (2014), 213–236, https://doi.org/10.1016/j.cma.2014.02.009,
Appendix B.

Displacement fields on a bounded Lipschitz domain `Ω ⊆ ℝᵈ` are `d`-tuples of functions
`Ω → ℝ`, and `X₀ = [H¹₀(Ω)]ᵈ` is described componentwise by `MemH10On`. Weak partial derivatives
are determined only almost everywhere, so `weakPartial` chooses one; every quantity below depends
only on its almost-everywhere class on `Ω`, and solutions are unique up to equality a.e. on `Ω`.
The elasticity tensor field is only constrained on `Ω`, where the problem lives.

The existence and uniqueness of the continuous solution is the Lax–Milgram argument packaged
abstractly in `MathlibExt.Analysis.PDE.WeakSolutions.existsUnique_weakSolution`.
-/

@[expose] public section

namespace WantedExt.Biology.WeaklyPenalizedElasticityWanted

open MeasureTheory
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH10On IsWeakPartialDerivOn)

/-- **Lipschitz domain.** An open set `Ω ⊆ ℝᵈ` whose boundary is locally the graph of a Lipschitz
function with `Ω` on one side: every boundary point `p` has a ball `B(p, r)`, a unit vector `e` and
a Lipschitz function `g` constant along `e` (a Lipschitz function on the hyperplane `e^⊥`) with
`Ω ∩ B(p, r) = {x ∈ B(p, r) : ⟪x, e⟫ < g x}` (as in P. Grisvard, *Elliptic Problems in Nonsmooth
Domains*, §1.2.1). -/
def IsLipschitzDomain {d : ℕ} (Ω : Set (E d)) : Prop :=
  IsOpen Ω ∧ ∀ p ∈ frontier Ω, ∃ r > (0 : ℝ), ∃ e : E d, ‖e‖ = 1 ∧
    ∃ g : E d → ℝ, (∃ K, LipschitzWith K g) ∧ (∀ x (t : ℝ), g (x + t • e) = g x) ∧
      Ω ∩ Metric.ball p r = {x ∈ Metric.ball p r | ⟪x, e⟫ < g x}

/-- A weak partial derivative `∂ⱼ u` on `Ω` lying in `L²(Ω)`, chosen when one exists and `0`
otherwise. On an open set it is determined almost everywhere on `Ω`. -/
noncomputable def weakPartial {d : ℕ} (Ω : Set (E d)) (j : Fin d) (u : E d → ℝ) : E d → ℝ :=
  open Classical in
  if h : ∃ g : E d → ℝ, MemLp g 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω j u g then
    h.choose
  else 0

/-- The displacement space `X₀ = [H¹₀(Ω)]ᵈ`: fields `v = (v₁, …, v_d)` with every component in
`H¹₀(Ω)`. -/
def displacementSpace {d : ℕ} (Ω : Set (E d)) : Set (Fin d → E d → ℝ) :=
  {v | ∀ i, MemH10On Ω (v i)}

/-- The inner product of `[H¹(Ω)]ᵈ`: `∑ᵢ ∫_Ω (vᵢ wᵢ + ∇vᵢ · ∇wᵢ)`. -/
noncomputable def h1Inner {d : ℕ} (Ω : Set (E d)) (v w : Fin d → E d → ℝ) : ℝ :=
  ∑ i, ∫ x in Ω, (v i x * w i x + ∑ j, weakPartial Ω j (v i) x * weakPartial Ω j (w i) x)

/-- The norm `‖v‖₁` of `[H¹(Ω)]ᵈ`. -/
noncomputable def h1Norm {d : ℕ} (Ω : Set (E d)) (v : Fin d → E d → ℝ) : ℝ :=
  √(h1Inner Ω v v)

/-- The `L²(Ω)` norm `‖g‖` of a scalar function. -/
noncomputable def l2Norm {d : ℕ} (Ω : Set (E d)) (g : E d → ℝ) : ℝ :=
  (eLpNorm g 2 (volume.restrict Ω)).toReal

/-- The weak divergence `∇ · v = ∑ᵢ ∂ᵢ vᵢ` on `Ω`. -/
noncomputable def weakDiv {d : ℕ} (Ω : Set (E d)) (v : Fin d → E d → ℝ) : E d → ℝ :=
  fun x => ∑ i, weakPartial Ω i (v i) x

/-- The symmetric gradient `D(v) = (∇v + (∇v)ᵀ) / 2`, with entries `(∂ⱼ vᵢ + ∂ᵢ vⱼ) / 2`. -/
noncomputable def symGrad {d : ℕ} (Ω : Set (E d)) (v : Fin d → E d → ℝ) (i j : Fin d) :
    E d → ℝ :=
  fun x => (weakPartial Ω j (v i) x + weakPartial Ω i (v j) x) / 2

/-- The elastic energy form `∫_Ω 𝔼 D v : D w = ∫_Ω ∑ 𝔼ᵢⱼₖₗ D(v)ₖₗ D(w)ᵢⱼ` of an elasticity tensor
field `𝔼`. -/
noncomputable def elasticForm {d : ℕ} (Ω : Set (E d))
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (v w : Fin d → E d → ℝ) : ℝ :=
  ∫ x in Ω, ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 x i j k l * symGrad Ω v k l x * symGrad Ω w i j x

/-- The load functional `∫_Ω f · w`. -/
noncomputable def loadForm {d : ℕ} (Ω : Set (E d)) (f w : Fin d → E d → ℝ) : ℝ :=
  ∫ x in Ω, ∑ i, f i x * w i x

/-- The `L²(Ω)`-orthogonal projection `π` onto a closed subspace `S ⊆ L²(Ω)`, applied to a function
`g` (its class if `g ∈ L²(Ω)`, else `0`) and read back as a function. -/
noncomputable def l2Proj {d : ℕ} {Ω : Set (E d)}
    (S : ClosedSubmodule ℝ (Lp ℝ 2 (volume.restrict Ω))) (g : E d → ℝ) : E d → ℝ :=
  open Classical in
  ⇑(S.toSubmodule.starProjection
    (if hg : MemLp g 2 (volume.restrict Ω) then hg.toLp g else 0))

/-- Equality almost everywhere on `Ω` of all components of two fields, that is, equality in
`[L²(Ω)]ᵈ` (and in `[H¹₀(Ω)]ᵈ` for members of `X₀`). -/
def AEEqOn {d : ℕ} (Ω : Set (E d)) (v w : Fin d → E d → ℝ) : Prop :=
  ∀ i, v i =ᵐ[volume.restrict Ω] w i

/-- `u` solves the weakly penalized problem: `u ∈ X₀` and
`∫ 𝔼 D u : D w + ∫ k (∇ · u)(∇ · w) = ∫ f · w` for all `w ∈ X₀`. -/
def IsWeaklyPenalizedSolution {d : ℕ} (Ω : Set (E d))
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (k : ℝ) (f u : Fin d → E d → ℝ) : Prop :=
  u ∈ displacementSpace Ω ∧ ∀ w ∈ displacementSpace Ω,
    elasticForm Ω 𝔼 u w + ∫ x in Ω, k * weakDiv Ω u x * weakDiv Ω w x = loadForm Ω f w

/-- `u` solves the discrete problem on `V ⊆ X₀` with projection onto `S`: `u ∈ V` and
`∫ 𝔼 D u : D w + ∫ k π(∇ · u)(∇ · w) = ∫ f · w` for all `w ∈ V`. -/
def IsDiscreteSolution {d : ℕ} (Ω : Set (E d))
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (k : ℝ) (f : Fin d → E d → ℝ)
    (V : Submodule ℝ (Fin d → E d → ℝ)) (S : ClosedSubmodule ℝ (Lp ℝ 2 (volume.restrict Ω)))
    (u : Fin d → E d → ℝ) : Prop :=
  u ∈ V ∧ ∀ w ∈ V,
    elasticForm Ω 𝔼 u w + ∫ x in Ω, k * l2Proj S (weakDiv Ω u) x * weakDiv Ω w x = loadForm Ω f w

/-- The divergence-free subspace `X₀,div = {v ∈ X₀ : ∇ · v = 0}`. -/
def divFreeSpace {d : ℕ} (Ω : Set (E d)) : Set (Fin d → E d → ℝ) :=
  {v | v ∈ displacementSpace Ω ∧ weakDiv Ω v =ᵐ[volume.restrict Ω] 0}

/-- The discrete projected null space `X^h₀,div = {v ∈ V : π(∇ · v) = 0}`. -/
def discreteDivFreeSpace {d : ℕ} (Ω : Set (E d)) (V : Submodule ℝ (Fin d → E d → ℝ))
    (S : ClosedSubmodule ℝ (Lp ℝ 2 (volume.restrict Ω))) : Set (Fin d → E d → ℝ) :=
  {v | v ∈ V ∧ l2Proj S (weakDiv Ω v) =ᵐ[volume.restrict Ω] 0}

/-- The orthogonal complement of `A` inside `X`, for the `[H¹(Ω)]ᵈ` inner product. -/
def h1OrthogonalIn {d : ℕ} (Ω : Set (E d)) (X A : Set (Fin d → E d → ℝ)) :
    Set (Fin d → E d → ℝ) :=
  {z | z ∈ X ∧ ∀ v ∈ A, h1Inner Ω z v = 0}

/-- **Error estimate for the weakly penalized elasticity problem.** Let `Ω ⊆ ℝᵈ` be a bounded
Lipschitz domain, `X₀ = [H¹₀(Ω)]ᵈ` with the `[H¹(Ω)]ᵈ` norm `‖·‖₁`, and `𝔼` an elasticity tensor
that is symmetric and positive definite on `Ω`, with `α ‖v‖₁² ≤ ∫ 𝔼 D v : D v` and
`∫ 𝔼 D v : D w ≤ γ ‖v‖₁ ‖w‖₁` on `X₀`, `0 < α ≤ γ`. Fix `k > 0` and `f ∈ [L²(Ω)]ᵈ`. Then the
weakly penalized problem `∫ 𝔼 D uₖ : D w + ∫ k (∇ · uₖ)(∇ · w) = ∫ f · w` (all `w ∈ X₀`) has
exactly one solution `uₖ ∈ X₀`; for every `h > 0`, a finite-dimensional `X₀ʰ ⊆ X₀`, a closed
`Sʰ ⊆ L²(Ω)` and the `L²`-orthogonal projection `πʰ` onto `Sʰ`, the discrete problem
`∫ 𝔼 D uʰ : D wʰ + ∫ k πʰ(∇ · uʰ)(∇ · wʰ) = ∫ f · wʰ` (all `wʰ ∈ X₀ʰ`) has exactly one solution
`uʰ ∈ X₀ʰ`; and, writing `uₖ = uₖ* + uₖ^⊥ / k` in `X₀` (equality a.e. on `Ω`) with `uₖ*`
divergence free and `uₖ^⊥` orthogonal to the divergence-free fields in `X₀`, there is `C > 0`
independent of `h` with
`‖uₖ - uʰ‖₁ ≤ C (‖πʰ(∇ · uₖ^⊥) - ∇ · uₖ^⊥‖ + ‖uₖ* - yʰ‖₁ + (1/k + 1) ‖uₖ^⊥ - zʰ‖₁)` for all
`yʰ ∈ X^h₀,div = {vʰ ∈ X₀ʰ : πʰ(∇ · vʰ) = 0}` and `zʰ` in its orthogonal complement in `X₀ʰ`;
since `C > 0`, this is the bound by `C` times the infimum over `yʰ, zʰ`. Uniqueness is up to
equality almost everywhere on `Ω`. With `Sʰ = L²(Ω)` (`S h = ⊤`) this is the penalty method:
the first term vanishes and `X^h₀,div = {vʰ ∈ X₀ʰ : ∇ · vʰ = 0}`.

M. Hadjicharalambous, J. Lee, N. P. Smith and D. A. Nordsletten, *A displacement-based finite
element formulation for incompressible and nearly-incompressible cardiac mechanics*, Comput.
Methods Appl. Mech. Engrg. 274 (2014), 213–236, Appendix B: problem (B.1), bounds (B.2) and
unique solvability by the Lax–Milgram lemma, decomposition (B.3), discrete problem (B.4)–(B.7),
Lemma 1, estimate (B.8) for `k = k_h`, and Corollary 2, (B.21). The Lipschitz regularity of `Ω`,
`X₀ = [H¹₀(Ω)]ᵈ`, the `[H¹(Ω)]ᵈ` inner product for the orthogonal complements, the closedness of
`Sʰ` and the finite dimension of `X₀ʰ` make the source's setting precise. -/
theorem_wanted weaklyPenalized_error_estimate {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsLipschitzDomain Ω) (hΩb : Bornology.IsBounded Ω)
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (h𝔼pos : ∀ x ∈ Ω, ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → M ≠ 0 →
      0 < ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 x i j k l * M k l * M i j)
    {α γ : ℝ} (hα : 0 < α) (hαγ : α ≤ γ)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    {k : ℝ} (hk : 0 < k) (f : Fin d → E d → ℝ) (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω))
    (V : ℝ → Submodule ℝ (Fin d → E d → ℝ))
    (hV : ∀ h, 0 < h → (V h : Set (Fin d → E d → ℝ)) ⊆ displacementSpace Ω)
    (hVfin : ∀ h, 0 < h → FiniteDimensional ℝ (V h))
    (S : ℝ → ClosedSubmodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :
    (∃ u, IsWeaklyPenalizedSolution Ω 𝔼 k f u ∧
      ∀ u', IsWeaklyPenalizedSolution Ω 𝔼 k f u' → AEEqOn Ω u' u) ∧
    (∀ h, 0 < h → ∃ u, IsDiscreteSolution Ω 𝔼 k f (V h) (S h) u ∧
      ∀ u', IsDiscreteSolution Ω 𝔼 k f (V h) (S h) u' → AEEqOn Ω u' u) ∧
    ∀ uk, IsWeaklyPenalizedSolution Ω 𝔼 k f uk →
    ∀ ustar ∈ divFreeSpace Ω, ∀ uperp ∈ h1OrthogonalIn Ω (displacementSpace Ω) (divFreeSpace Ω),
    AEEqOn Ω uk (ustar + (1 / k) • uperp) →
    ∃ C > (0 : ℝ), ∀ h, 0 < h → ∀ uh, IsDiscreteSolution Ω 𝔼 k f (V h) (S h) uh →
      ∀ y ∈ discreteDivFreeSpace Ω (V h) (S h),
      ∀ z ∈ h1OrthogonalIn Ω (V h) (discreteDivFreeSpace Ω (V h) (S h)),
        h1Norm Ω (uk - uh) ≤ C * (l2Norm Ω (l2Proj (S h) (weakDiv Ω uperp) - weakDiv Ω uperp) +
          h1Norm Ω (ustar - y) + (1 / k + 1) * h1Norm Ω (uperp - z))

end WantedExt.Biology.WeaklyPenalizedElasticityWanted
