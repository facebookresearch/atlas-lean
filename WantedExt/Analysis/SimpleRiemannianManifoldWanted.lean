/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Manifold.Instances.Real
public import MathlibExt.Geometry.Manifold.Riemannian.GeodesicFlow
public import MathlibExt.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature
public import MathlibExt.Geometry.Manifold.Riemannian.Curvature
public import MathlibExt.Geometry.Manifold.Riemannian.JacobiField

/-!
# Simple Riemannian manifold
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace Manifold

/-- **Simple Riemannian manifold.** Let `M` be a compact, connected, Hausdorff,
second-countable smooth Riemannian manifold of dimension `m + 1 ≥ 2`, modelled on
the closed half-space, with nonempty boundary. Simplicity is the proposition
specified by the following three defining conditions.

* The boundary is strictly convex: for a smooth extension `ν` of its inward unit
  normal, `IIₓ(v,w) = -⟪∇ᵥν,w⟫ = ⟪∇ᵥ(-ν),w⟫`, and `IIₓ(v,v) > 0` for every
  nonzero boundary tangent vector. The boundary tangent space is the kernel of
  the differential of the first coordinate of a boundary chart; inward means
  that this differential is positive on `ν`.
* No geodesic segment contains conjugate points: every Jacobi field on a closed
  geodesic interval that vanishes at its two distinct endpoints is identically
  zero on that interval. The existing `HasNoConjugatePoints` condition for
  geodesics defined on all of `ℝ` is included as well.
* Every unit initial tangent vector has a maximal unit-speed geodesic on
  `[a,b]`, with `a ≤ 0 ≤ b`, boundary endpoints and interior base points on
  `(a,b)`. Thus the exit times `τ₋ = -a` and `τ₊ = b` are finite. Maximality means
  that no larger closed interval in `M` carries a unit-speed geodesic extending
  this velocity curve. Zero exit times are allowed at boundary initial points.

On a closed interval derivatives are taken within that interval, including
one-sided derivatives at its endpoints. The covariant derivative is specified
by metric compatibility against differentiable vector fields; the Jacobi
equation is `Dₜ²J + R(J,γ')γ' = 0`, with the existing `riemannCurvature`.
Velocity curves and the tangent-bundle lifts of Jacobi fields and their first
covariant derivatives are continuous on their intervals.

Sources: Paternain–Salo–Uhlmann, *Geometric Inverse Problems*, Definition 3.8.1
and Proposition 3.8.2, https://doi.org/10.1017/9781009039901;
Sharafutdinov, *Integral Geometry of Tensor Fields*, Chapter 1,
https://doi.org/10.1515/9783110900095. -/
public def_wanted SimpleRiemannianManifold (m : ℕ) (_hm : 2 ≤ Nat.succ m)
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace (Nat.succ m)) M]
    [hM : IsManifold (𝓡∂ (Nat.succ m)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (Nat.succ m)) x)]
    [hg : IsContMDiffRiemannianBundle (𝓡∂ (Nat.succ m)) ∞
      (EuclideanSpace ℝ (Fin (Nat.succ m)))
      (fun x : M ↦ TangentSpace (𝓡∂ (Nat.succ m)) x)]
    [Nonempty ((𝓡∂ (Nat.succ m)).boundary M)] :
    let I := 𝓡∂ (Nat.succ m)
    letI : IsManifold I ∞ M := hM
    letI : IsContMDiffRiemannianBundle I ∞
      (EuclideanSpace ℝ (Fin (Nat.succ m))) (fun x : M ↦ TangentSpace I x) := hg
    letI : IsContMDiffRiemannianBundle I 1
      (EuclideanSpace ℝ (Fin (Nat.succ m))) (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let connection := CovariantDerivative.leviCivitaConnection I M
    let δ := fun (x : M) (v : TangentSpace I x) ↦
      (mvfderiv I (extChartAt I x) x v) 0
    let covariantOn := fun (u : ℝ → TangentBundle I M)
      (V V' : (t : ℝ) → TangentSpace I (u t).proj) (S : Set ℝ) ↦
      ∀ t ∈ S,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s ↦ (u s).proj) S t
          (ContinuousLinearMap.toSpanSingleton ℝ (u t).snd) ∧
        ∀ W : (x : M) → TangentSpace I x, MDiffAt (T% W) (u t).proj →
          HasDerivWithinAt (fun s ↦ inner ℝ (V s) (W (u s).proj))
            (inner ℝ (V' t) (W (u t).proj) +
              inner ℝ (V t) (connection W (u t).proj (u t).snd)) S t
    let geodesicOn := fun (u : ℝ → TangentBundle I M) (S : Set ℝ) ↦
      ContinuousOn u S ∧ covariantOn u (fun t ↦ (u t).snd) (fun _ ↦ 0) S
    let jacobiOn := fun (u : ℝ → TangentBundle I M)
      (J : (t : ℝ) → TangentSpace I (u t).proj) (S : Set ℝ) ↦
      ∃ J' : (t : ℝ) → TangentSpace I (u t).proj,
        ContinuousOn (fun t ↦ (⟨(u t).proj, J t⟩ : TangentBundle I M)) S ∧
        ContinuousOn (fun t ↦ (⟨(u t).proj, J' t⟩ : TangentBundle I M)) S ∧
        covariantOn u J J' S ∧
        covariantOn u J'
          (fun t ↦ -riemannCurvature I (u t).proj (J t) (u t).snd (u t).snd) S
    let unitGeodesicOn := fun (u : ℝ → TangentBundle I M) (a b : ℝ) ↦
      geodesicOn u (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b, u t ∈ unitTangentBundle I M
    {simple : Prop // simple ↔
      (∃ ν : (x : M) → TangentSpace I x,
        (∀ x : M, I.IsBoundaryPoint x →
          ContMDiffAt I I.tangent ∞ (T% ν) x ∧ ‖ν x‖ = 1 ∧ 0 < δ x (ν x) ∧
            ∀ v : TangentSpace I x, δ x v = 0 → inner ℝ (ν x) v = 0) ∧
        (∀ x : M, I.IsBoundaryPoint x →
          ∀ v w : TangentSpace I x, δ x v = 0 → δ x w = 0 →
            -inner ℝ (connection ν x v) w = inner ℝ (connection (fun y ↦ -ν y) x v) w) ∧
        (∀ x : M, I.IsBoundaryPoint x →
          ∀ v : TangentSpace I x, δ x v = 0 → v ≠ 0 →
            0 < -inner ℝ (connection ν x v) v)) ∧
      HasNoConjugatePoints I M ∧
      (∀ (a b : ℝ) (u : ℝ → TangentBundle I M)
        (J : (t : ℝ) → TangentSpace I (u t).proj),
        a < b → geodesicOn u (Set.Icc a b) → jacobiOn u J (Set.Icc a b) →
          J a = 0 → J b = 0 → ∀ t ∈ Set.Icc a b, J t = 0) ∧
      (∀ p : unitTangentBundle I M,
        ∃ (a b : ℝ) (u : ℝ → TangentBundle I M),
          a ≤ 0 ∧ 0 ≤ b ∧ u 0 = (p : TangentBundle I M) ∧ unitGeodesicOn u a b ∧
          I.IsBoundaryPoint (u a).proj ∧ I.IsBoundaryPoint (u b).proj ∧
          (∀ t ∈ Set.Ioo a b, I.IsInteriorPoint (u t).proj) ∧
          (∀ (c d : ℝ) (w : ℝ → TangentBundle I M),
            c ≤ a → b ≤ d → unitGeodesicOn w c d →
              (∀ t ∈ Set.Icc a b, w t = u t) → c = a ∧ d = b))}

end Manifold
