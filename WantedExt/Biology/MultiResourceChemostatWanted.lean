/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic

@[expose] public section

namespace WantedExt.Biology.MultiResourceChemostatWanted

open Filter
open scoped Topology

/-- The vector field of `CH(n; x₁, …, xₙ)` on consumer densities and resource concentrations. -/
noncomputable def vectorField {E : Type*} {n r : ℕ} (d : E → ℝ)
    (η : Fin r → E → ℝ) (g : Fin r → ℝ) (x : Fin n → E)
    (z : (Fin n → ℝ) × (Fin r → ℝ)) : (Fin n → ℝ) × (Fin r → ℝ) :=
  (fun i => z.1 i * (-d (x i) + ∑ k, η k (x i) * z.2 k),
    fun k => g k - z.2 k * (1 + ∑ j, η k (x j) * z.1 j))

/-- The resource concentrations after eliminating the resource equations at equilibrium. -/
noncomputable def equilibriumResources {E : Type*} {n r : ℕ}
    (η : Fin r → E → ℝ) (g : Fin r → ℝ) (x : Fin n → E)
    (u : Fin n → ℝ) (k : Fin r) : ℝ :=
  g k / (1 + ∑ j, η k (x j) * u j)

/-- **Global convergence of the multi-resource chemostat.** For positive C² death rates and
consumption efficiencies on a compact trait space, positive resource inflows, and assumptions
(A3) and (A4), every finite nonempty collection of distinct traits has a common nonnegative
equilibrium attracting every forward solution with strictly positive initial consumer densities
and nonnegative initial resources. It is the unique nonnegative equilibrium that is saturated:
each absent consumer has nonpositive growth. At every nonnegative equilibrium the resources
are `g_k / (1 + ∑_j η_k(x_j) u_j)`.

The compact trait space is represented by a subset `X` of a real normed vector space; C² means
`ContDiffOn ℝ 2` on `X`. Compactness, continuity and strict positivity give the positive lower
bounds in (2.6). Forward solutions use derivatives within `[0, ∞)`, including at time zero.

Source: Nicolas Champagnat, Pierre-Emmanuel Jabin and Sylvie Méléard,
"Adaptation in a stochastic multi-resources chemostat model", arXiv:1302.0552 (2013),
§2.4, §3.1 (A3–A4, Proposition 3.1, Theorem 3.2), and §3.2 (Step 1),
https://doi.org/10.48550/arXiv.1302.0552.
Published in Journal de Mathématiques Pures et Appliquées 101(6) (2014), 755–788,
https://doi.org/10.1016/j.matpur.2013.10.003; section locators refer to the arXiv version. -/
theorem_wanted exists_equilibrium_globalConvergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} (X : Set E) (hX : IsCompact X)
    (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (hd_smooth : ContDiffOn ℝ 2 d X) (hη_smooth : ∀ k, ContDiffOn ℝ 2 (η k) X)
    (hd_pos : ∀ y ∈ X, 0 < d y) (hη_pos : ∀ k y, y ∈ X → 0 < η k y)
    (hg_pos : ∀ k, 0 < g k)
    (hA3 : ∀ y ∈ X, d y < ∑ k, η k y * g k)
    (hA4 : ∀ (m : ℕ) (y : Fin m → E), (∀ i, y i ∈ X) → Function.Injective y →
      Set.Subsingleton {u : Fin m → ℝ | 0 ≤ u ∧
        ∀ i, d (y i) = ∑ k, η k (y i) * equilibriumResources η g y u k})
    (hn : 1 ≤ n) (x : Fin n → E) (hx : ∀ i, x i ∈ X)
    (hdistinct : Function.Injective x) :
    ∃ e : (Fin n → ℝ) × (Fin r → ℝ),
      0 ≤ e ∧ vectorField d η g x e = 0 ∧
      (∀ i, e.1 i = 0 → -d (x i) + ∑ k, η k (x i) * e.2 k ≤ 0) ∧
      (∀ e' : (Fin n → ℝ) × (Fin r → ℝ), 0 ≤ e' → vectorField d η g x e' = 0 →
        (∀ i, e'.1 i = 0 → -d (x i) + ∑ k, η k (x i) * e'.2 k ≤ 0) → e' = e) ∧
      (∀ z : ℝ → (Fin n → ℝ) × (Fin r → ℝ),
        IsIntegralCurveOn z (fun _ => vectorField d η g x) (Set.Ici 0) →
        (∀ i, 0 < (z 0).1 i) → 0 ≤ (z 0).2 → Tendsto z atTop (𝓝 e)) ∧
      ∀ e' : (Fin n → ℝ) × (Fin r → ℝ), 0 ≤ e' → vectorField d η g x e' = 0 →
        ∀ k, e'.2 k = equilibriumResources η g x e'.1 k

end WantedExt.Biology.MultiResourceChemostatWanted
