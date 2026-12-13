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
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import MathlibExt.Analysis.Control.ControlBarrierFunction

/-! # High-order control barrier functions -/

open Set
open scoped NNReal Topology

namespace WantedExt.Physics

/-- Iterated Lie derivative of a scalar function along a vector field: `lieDerivPow f h 0 = h`
and `lieDerivPow f h (k + 1) = fun x => fderiv ℝ (lieDerivPow f h k) x (f x)`, i.e. `L_f^k h`.
Used to state the relative-degree hypothesis `L_g L_f^k h ≡ 0`. -/
public noncomputable def lieDerivPow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (h : E → ℝ) : ℕ → E → ℝ
  | 0 => h
  | k + 1 => fun x => fderiv ℝ (lieDerivPow f h k) x (f x)

/-- The high-order control barrier function chain, with 0-indexed class-`K` functions (`α j` is
the page's `α_{j+1}`): `ψ 0 = h` and
`ψ (k+1) = fun x => fderiv ℝ (ψ k) x (f x) + α k (ψ k x)`, i.e.
`ψ_{k+1} = L_f ψ_k + α_{k+1}(ψ_k)`. -/
public noncomputable def hocbfPsi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (h : E → ℝ) (α : ℕ → ℝ → ℝ) : ℕ → E → ℝ
  | 0 => h
  | k + 1 => fun x => fderiv ℝ (hocbfPsi f h α k) x (f x) + α k (hocbfPsi f h α k x)

/-- The affine-in-`u` `r`-th order barrier function
`ψ_r(x, u) = L_f ψ_{r-1}(x) + L_g ψ_{r-1}(x) u + α_{r-1}(ψ_{r-1}(x))`, where the page writes
`α_r` for the 0-indexed `α (r - 1)`. -/
public noncomputable def hocbfBarrier {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (α : ℕ → ℝ → ℝ) (r : ℕ) :
    E → U → ℝ :=
  fun x u =>
    let ψ := hocbfPsi f h α (r - 1)
    fderiv ℝ ψ x (f x) + ((fderiv ℝ ψ x).comp (g x)) u + α (r - 1) (ψ x)

/-- Individual high-order control barrier function set `C_{k+1} = {x | ψ_k(x) ≥ 0}`. -/
public def hocbfLevelSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (h : E → ℝ) (α : ℕ → ℝ → ℝ) (k : ℕ) : Set E :=
  {x | 0 ≤ hocbfPsi f h α k x}

/-- The high-order control barrier function safe set `C_HO = ⋂_{k < r} C_{k+1}`. -/
public def hocbfSafeSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (h : E → ℝ) (α : ℕ → ℝ → ℝ) (r : ℕ) : Set E :=
  ⋂ k : Fin r, hocbfLevelSet f h α k.val

/-- The high-order control barrier function admissible input set
`K_hocbf(x) = {u | ψ_r(x, u) ≥ 0}`. -/
public def hocbfAdmissibleSet {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (α : ℕ → ℝ → ℝ) (r : ℕ)
    (x : E) : Set U :=
  {u | 0 ≤ hocbfBarrier f g h α r x u}

/-- `h` is a high-order control barrier function of relative degree `r`: every state in the safe
set `C_HO` admits an input with `ψ_r(x, u) ≥ 0`. -/
public def IsHighOrderCBF {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (α : ℕ → ℝ → ℝ) (r : ℕ) : Prop :=
  ∀ x ∈ hocbfSafeSet f h α r, ∃ u : U, u ∈ hocbfAdmissibleSet f g h α r x

/-- **High-order control barrier functions render the intersection safe set forward invariant.**
Let `f : E → E` and `g : E → U →L[ℝ] E` be globally Lipschitz on finite-dimensional real
normed spaces, defining `ẋ = f(x) + g(x) u`, with `f ∈ C^{r-1}` (the standard smoothness behind
the source's Lie-derivative notation, so each `ψ_k` and `L_f^k h` in the chain is differentiable
where the next Lie derivative is taken), and let `h : E → ℝ` be `C^r` with absence of input
dependence below order `r ≥ 1`, i.e. `L_g L_f^k h ≡ 0` for `k < r - 1`, without claiming the
input first appears at order `r`. With class-`K` functions `α_0, …, α_{r-1}`, the chain
`ψ_0 = h`, `ψ_{k+1} = L_f ψ_k + α_k(ψ_k)` and the affine-in-`u` barrier `ψ_r(x, u)` above
define the sets `C_k` and the safe set `C_HO`. If `h` is a high-order control barrier function
of relative degree `r` and `x(t₀) ∈ C_HO`, then any Lipschitz continuous controller `u(t)` with
`u(t) ∈ K_hocbf(x(t))` for all `t ≥ t₀` keeps `x(t) ∈ C_HO` for all `t ≥ t₀`, and in particular
`h(x(t)) = ψ_0(x(t)) ≥ 0`.

Class-`K` functions are 0-indexed (`α j` is the page's `α_{j+1}`) and encoded in the extended
class-`K` convention on all of `ℝ`: globally defined, globally strictly monotone maps with
`α(0) = 0`, each Lipschitz continuous, `α_j ∈ C^{r-1-j}` for `j < r - 1` and `α_{r-1}`
differentiable. This strengthens the page's `[0, a)` domain so `ψ_k` and the admissible set are
well defined for arbitrary states and along the whole trajectory, matching the comparison lemma
in `MathlibExt.Analysis.Control.control_barrier_forward_invariant_and_filter`, which this result
applies once per chain level. Forward completeness is encoded by quantifying over trajectories
defined on all of `Ici t₀`, and the control set is all of `U`, as on the page.

Source: W. Xiao and C. Belta, *High-Order Control Barrier Functions*, IEEE Transactions on
Automatic Control 67(7) (2022), 3655–3662, the forward-invariance theorem for `C_HO`.
https://doi.org/10.1109/tac.2021.3105491 -/
public theorem_wanted highOrderCBF_forwardInvariant
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {r : ℕ} (hr : 1 ≤ r)
    {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} {α : ℕ → ℝ → ℝ}
    (hf : ∃ Lf : ℝ≥0, LipschitzWith Lf f)
    (hg : ∃ Lg : ℝ≥0, LipschitzWith Lg g)
    (hfsmooth : ContDiff ℝ (r - 1) f)
    (hh : ContDiff ℝ r h)
    (hrel : ∀ k, k < r - 1 → ∀ x : E, (fderiv ℝ (lieDerivPow f h k) x).comp (g x) = 0)
    (hαmono : ∀ j, j < r → StrictMono (α j))
    (hα0 : ∀ j, j < r → α j 0 = 0)
    (hαlip : ∀ j, j < r → ∃ L : ℝ≥0, LipschitzWith L (α j))
    (hαsmooth : ∀ j, j < r - 1 → ContDiff ℝ (r - 1 - j) (α j))
    (hαdiff : Differentiable ℝ (α (r - 1)))
    (hhocbf : IsHighOrderCBF f g h α r) :
    ∀ (t₀ : ℝ) (u : ℝ → U), (∃ Lu : ℝ≥0, LipschitzWith Lu u) →
      ∀ x : ℝ → E, IsIntegralCurveOn x (fun t y => f y + g y (u t)) (Ici t₀) →
        x t₀ ∈ hocbfSafeSet f h α r → (∀ t ∈ Ici t₀, u t ∈ hocbfAdmissibleSet f g h α r (x t)) →
          ∀ t ∈ Ici t₀, x t ∈ hocbfSafeSet f h α r ∧ 0 ≤ h (x t)

end WantedExt.Physics
