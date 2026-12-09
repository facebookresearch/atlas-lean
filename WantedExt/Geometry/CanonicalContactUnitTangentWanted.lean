/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.Riemannian.GeodesicFlow
public import MathlibExt.Geometry.MetricCompatibilityShared
public import Mathlib

/-!
# Canonical contact structure on the unit tangent bundle

Statement-only module: the Sasaki metric and Liouville one-form on the unit tangent bundle.
-/

@[expose] public section

open MathlibExt.Geometry.MetricCompatibilityShared
open Bundle ContDiff Set VectorField
open scoped Manifold ContDiff Bundle Topology

noncomputable section

namespace MathlibExt.Geometry.CanonicalContactUnitTangentWanted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]

variable {E_SM : Type*} [NormedAddCommGroup E_SM] [NormedSpace ℝ E_SM]
    [FiniteDimensional ℝ E_SM] [CompleteSpace E_SM]
  {H_SM : Type*} [TopologicalSpace H_SM] {I_SM : ModelWithCorners ℝ E_SM H_SM}
  [ChartedSpace H_SM ↥(Manifold.unitTangentBundle I M)]
  [IsManifold I_SM ∞ ↥(Manifold.unitTangentBundle I M)]

-- Projection `π : SM → M` from the unit tangent bundle to its base manifold.
def smProj : ↥(Manifold.unitTangentBundle I M) → M :=
  fun p ↦ (p : TangentBundle I M).proj

-- The unit vector at a point of `SM`: the fiber component `v` of `(x, v) ∈ SM`.
def smVec (p : ↥(Manifold.unitTangentBundle I M)) :
    TangentSpace I (smProj p) :=
  (p : TangentBundle I M).snd

-- Inclusion of the unit tangent bundle `SM` into the tangent bundle `TM`.
def smIncl : ↥(Manifold.unitTangentBundle I M) → TangentBundle I M :=
  Subtype.val

-- Differential `dπ : T SM → TM` of the projection `π : SM → M`.
def smDProj (p : ↥(Manifold.unitTangentBundle I M)) :
    TangentSpace I_SM p →L[ℝ] TangentSpace I (smProj p) :=
  mfderiv I_SM I smProj p

-- Vertical space at `q ∈ SM`: `𝒱(q) = ker dπ_q`.
def smVert (q : ↥(Manifold.unitTangentBundle I M)) :
    Submodule ℝ (TangentSpace I_SM q) :=
  LinearMap.ker (smDProj (I_SM := I_SM) q).toLinearMap

-- Horizontal space at `q ∈ SM` for a connection map `K`: `ℋ(q) = ker K_q`.
def smHoriz (K : ∀ q : ↥(Manifold.unitTangentBundle I M),
      TangentSpace I_SM q →L[ℝ] TangentSpace I (smProj q))
    (q : ↥(Manifold.unitTangentBundle I M)) :
    Submodule ℝ (TangentSpace I_SM q) :=
  LinearMap.ker (K q).toLinearMap

/-- **Canonical contact structure on the unit tangent bundle.** Let $(M,g)$ be a smooth
Riemannian manifold without boundary of dimension $n \ge 2$ (Hausdorff, the usual manifold
convention; Mathlib does not bundle Hausdorffness into `IsManifold`), with unit tangent bundle
$SM = \{(x,v) \in TM : |v|_g = 1\}$ (`Manifold.unitTangentBundle`), projection $\pi : SM \to M$
and Levi-Civita connection $\nabla$ (smooth, torsion-free and metric-compatible; existence and
uniqueness on smooth fields is `levi_civita_exists_unique`). Equip $SM$ with its canonical smooth
structure as an embedded submanifold of $TM$ (without boundary): the inclusion
$SM \hookrightarrow TM$ is a smooth immersion. Then for $(x,v) \in SM$, with
$d\pi_{(x,v)} : T_{(x,v)} SM \to T_x M$ the differential of $\pi$, there are a connection map
$\mathcal{K}_{(x,v)} : T_{(x,v)} SM \to \{w \in T_x M : g_x(w,v) = 0\}$, characterized by the weak
along-curve identity $\frac{d}{dt}|_{0}\, g(V(t), W(c(t))) = g(\mathcal{K}\xi, W) +
g(v, \nabla_{d\pi\xi} W)$ for every curve $t \mapsto (c(t), V(t))$ in $SM$ with velocity $\xi$
and every vector field $W$ differentiable at $c(0)$; the Sasaki metric
$G(\xi,\eta) = g(d\pi\xi, d\pi\eta) + g(K\xi, K\eta)$; and the Liouville form
$\alpha(\xi) = g(v, d\pi\xi)$.

Sources: G. P. Paternain, *Geodesic Flows*, Progress in Mathematics 180, Birkhäuser, 1999, §1.3,
https://doi.org/10.1007/978-1-4612-1600-1; G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric
Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, §3.6,
https://doi.org/10.1017/9781009039901. -/
public def_wanted canonicalContactStructure
    [I.Boundaryless] [T2Space M] [I_SM.Boundaryless]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hι : ContMDiff I_SM I.tangent ∞ (smIncl (I := I) (M := M)))
    (hinj : ∀ p : ↥(Manifold.unitTangentBundle I M),
      Function.Injective (mfderiv I_SM I.tangent (smIncl (I := I) (M := M)) p))
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov) :
    {p : ((∀ p : ↥(Manifold.unitTangentBundle I M),
              TangentSpace I_SM p →L[ℝ] TangentSpace I (smProj p)) ×
            ContMDiffRiemannianMetric I_SM ∞ E_SM
              (fun p : ↥(Manifold.unitTangentBundle I M) ↦ TangentSpace I_SM p) ×
            Cₛ^∞⟮I_SM; E_SM →L[ℝ] ℝ,
              fun p : ↥(Manifold.unitTangentBundle I M) ↦
                TangentSpace I_SM p →L[ℝ] ℝ⟯) //
      let K := p.1
      let G := p.2.1
      let α := p.2.2
      (∀ (q : ↥(Manifold.unitTangentBundle I M)) (ξ : TangentSpace I_SM q),
        inner ℝ (K q ξ) (smVec q) = 0) ∧
      (∀ (c : ℝ → ↥(Manifold.unitTangentBundle I M))
        (ξ : TangentSpace I_SM (c 0))
        (W : ∀ x : M, TangentSpace I x),
        HasMFDerivAt 𝓘(ℝ, ℝ) I_SM c 0
          (ContinuousLinearMap.toSpanSingleton ℝ ξ) →
        MDiffAt (T% W) (smProj (c 0)) →
        HasDerivAt
          (fun t : ℝ ↦ inner ℝ (c t : TangentBundle I M).snd (W (smProj (c t))))
          (inner ℝ (K (c 0) ξ) (W (smProj (c 0))) +
            inner ℝ (smVec (c 0))
              (cov W (smProj (c 0)) (smDProj (c 0) ξ))) 0) ∧
      (∀ (q : ↥(Manifold.unitTangentBundle I M))
        (ξ η : TangentSpace I_SM q),
        G.inner q ξ η =
          inner ℝ (smDProj q ξ) (smDProj q η) +
            inner ℝ (K q ξ) (K q η)) ∧
      (∀ (q : ↥(Manifold.unitTangentBundle I M)) (ξ : TangentSpace I_SM q),
        α q ξ = inner ℝ (smVec q) (smDProj q ξ))}

/-- **Horizontal–vertical splitting of the unit tangent bundle.** In the setting of
`canonicalContactStructure`, let $\mathcal{K}$ be a connection map satisfying its two defining
clauses: $g(\mathcal{K}\xi, v) = 0$, and the weak along-curve identity
$\frac{d}{dt}|_{0}\, g(V(t), W(c(t))) = g(\mathcal{K}\xi, W) + g(v, \nabla_{d\pi\xi} W)$ for every
curve $t \mapsto (c(t), V(t))$ in $SM$ with velocity $\xi$ and every vector field $W$
differentiable at $c(0)$. Then the horizontal space $\mathcal{H}(x,v) = \ker \mathcal{K}_{(x,v)}$
and the vertical space $\mathcal{V}(x,v) = \ker d\pi_{(x,v)}$ are complementary subspaces of
$T_{(x,v)} SM$ at every $(x,v) \in SM$: $T_{(x,v)} SM = \mathcal{H}(x,v) \oplus \mathcal{V}(x,v)$.

Sources: G. P. Paternain, *Geodesic Flows*, Progress in Mathematics 180, Birkhäuser, 1999, §1.3,
https://doi.org/10.1007/978-1-4612-1600-1; G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric
Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, §3.5,
https://doi.org/10.1017/9781009039901. -/
public theorem_wanted horizontal_vertical_isCompl
    [I.Boundaryless] [T2Space M] [I_SM.Boundaryless]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hι : ContMDiff I_SM I.tangent ∞ (smIncl (I := I) (M := M)))
    (hinj : ∀ p : ↥(Manifold.unitTangentBundle I M),
      Function.Injective (mfderiv I_SM I.tangent (smIncl (I := I) (M := M)) p))
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (K : ∀ p : ↥(Manifold.unitTangentBundle I M),
      TangentSpace I_SM p →L[ℝ] TangentSpace I (smProj p))
    (hKv : ∀ (q : ↥(Manifold.unitTangentBundle I M)) (ξ : TangentSpace I_SM q),
      inner ℝ (K q ξ) (smVec q) = 0)
    (hKcurve : ∀ (c : ℝ → ↥(Manifold.unitTangentBundle I M))
      (ξ : TangentSpace I_SM (c 0))
      (W : ∀ x : M, TangentSpace I x),
      HasMFDerivAt 𝓘(ℝ, ℝ) I_SM c 0
        (ContinuousLinearMap.toSpanSingleton ℝ ξ) →
      MDiffAt (T% W) (smProj (c 0)) →
      HasDerivAt
        (fun t : ℝ ↦ inner ℝ (c t : TangentBundle I M).snd (W (smProj (c t))))
        (inner ℝ (K (c 0) ξ) (W (smProj (c 0))) +
          inner ℝ (smVec (c 0))
            (cov W (smProj (c 0)) (smDProj (c 0) ξ))) 0)
    (q : ↥(Manifold.unitTangentBundle I M)) :
    IsCompl (smHoriz K q) (smVert q)

end MathlibExt.Geometry.CanonicalContactUnitTangentWanted
