/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Analysis.ODE.VariationalEquation

/-!
# First variation of a nonautonomous differential equation in a Banach space

Let `E` be a real Banach space, `U` an open subset of `ℝ × E` and `f : U → E` continuous, with a
continuous partial derivative `∂₂f` in the state variable. The resolvent `R (s, t, x)`, the value
at time `s` of the maximal solution of `y' = f (r, y)` that takes the value `x` at time `t`, is
`C¹` on its open domain. Its derivative in the initial state is the solution operator of the
linear equation along the trajectory, its derivative in the observation time is the velocity at
the end, and its derivative in the starting time is minus the initial velocity transported to the
end.

## Main definitions

* `IsSolutionOn`: a solution of `y' = f (r, y)` on an open interval.
* `IsMaximalSolution`: a maximal solution that takes a given value at a given time.

## Main statements

* `resolvent_first_variation` (wanted): the open domain and `C¹` regularity of the resolvent, the
  solution operator of the linear equation along a trajectory as its maximal solution, the three
  partial derivatives of the resolvent, and the autonomous case.

## References

* [F. Paulin, *Topologie, analyse et calcul différentiel* (§§7.5–7.6)][paulin2009topologie]
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace MathlibExt.Analysis.ODE.FirstVariationWanted

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Solution of a differential equation on an open interval.** Let $F$ be a real normed space,
$U \subseteq \mathbb{R} \times F$ and $f : \mathbb{R} \times F \to F$. A map $u$ is a solution of
$y' = f(r, y)$ on $I$ if $I$ is an open interval of $\mathbb{R}$ (open and order-connected,
possibly unbounded), for every $r \in I$ the pair $(r, u(r))$ lies in $U$, and $u$ is an integral
curve on $I$ of the time-dependent field $(r, y) \mapsto f(r, y)$ (`IsIntegralCurveOn`): $u$ has
derivative $f(r, u(r))$ within $I$ at each $r \in I$, which for an open $I$ means that $u$ is
differentiable at $r$ with $u'(r) = f(r, u(r))$. Values of $u$ outside $I$ play no role.

Source: introduced here, for the solutions of the differential equation defined by $f$ in
[F. Paulin, *Topologie, analyse et calcul différentiel* (§7.5, p. 255)][paulin2009topologie],
which are maps defined on the open interval itself. -/
def IsSolutionOn (U : Set (ℝ × F)) (f : ℝ × F → F) (I : Set ℝ) (u : ℝ → F) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ (∀ r ∈ I, (r, u r) ∈ U) ∧
    IsIntegralCurveOn u (fun r y => f (r, y)) I

/-- **Maximal solution taking a given value at a given time.** Let $F$ be a real normed space,
$U \subseteq \mathbb{R} \times F$ and $f : \mathbb{R} \times F \to F$. A solution $u$ of
$y' = f(r, y)$ on an open interval $I$ (`IsSolutionOn`) is a maximal solution taking the value
$x$ at time $t$ if $t \in I$, $u(t) = x$, and there is no solution $v$ of the same equation on an
open interval $J$ strictly containing $I$ with $v = u$ on $I$.

Source: introduced here, for the maximal solutions of
[F. Paulin, *Topologie, analyse et calcul différentiel* (§7.5, p. 255)][paulin2009topologie]. -/
def IsMaximalSolution (U : Set (ℝ × F)) (f : ℝ × F → F) (t : ℝ) (x : F) (I : Set ℝ)
    (u : ℝ → F) : Prop :=
  IsSolutionOn U f I u ∧ t ∈ I ∧ u t = x ∧
    ∀ (J : Set ℝ) (v : ℝ → F), IsSolutionOn U f J v → I ⊂ J → ¬ EqOn v u I

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First variation of a nonautonomous differential equation in a Banach space.** Let $E$ be a
real Banach space, $U \subseteq \mathbb{R} \times E$ open and $f : U \to E$ continuous. Suppose
that the partial derivative $\partial_2 f$ of $f$ in the state variable exists at every point of
$U$ and is continuous from $U$ to $\mathcal{L}(E, E)$ with its operator norm; it is `f₂` here.
For $(t, x) \in U$ let $u_{t,x}$ be a maximal solution of $u'(r) = f(r, u(r))$, $u(t) = x$, on
the open interval $I_{t,x}$ (`IsMaximalSolution`), and put
$$D = \{(s, t, x) : (t, x) \in U,\ s \in I_{t,x}\}, \qquad R(s, t, x) = u_{t,x}(s).$$
For $(t, x) \in U$, let $Y_{t,x}$ be the solution operator, from time $t$, of the linear equation
$$Y'(\sigma) = \partial_2 f(\sigma, R(\sigma, t, x)) \circ Y(\sigma), \qquad
Y(t) = \mathrm{id}_E$$
(`ODE.linearSolutionOperator`, with the parameter $(t, x)$). Then:

1. $D$ is open and $R$ is $C^1$ on $D$.
2. For $(t, x) \in U$, $Y_{t,x}$ is a maximal solution of this linear equation on all of
   $I_{t,x}$, the interval on which its coefficient is defined, and every solution of it on an
   open interval with value $\mathrm{id}_E$ at time $t$ agrees with $Y_{t,x}$ there: $Y_{t,x}$ is
   its unique maximal solution.
3. At every $(s, t, x) \in D$, the partial derivatives of $R$ are
   $$\partial_1 R(s,t,x) = f(s, R(s,t,x)), \qquad \partial_3 R(s,t,x) = Y_{t,x}(s), \qquad
   \partial_2 R(s,t,x) = -\partial_3 R(s,t,x) \cdot f(t,x).$$
4. In the autonomous case $U = \mathbb{R} \times V$ and $f(r, y) = X(y)$ for $(r, y) \in U$ (then
   $V$ is open and $X$ is $C^1$ on $V$, by the hypotheses on $f$), write
   $\varphi_q(x) = R(q, 0, x)$. For $x \in V$: $s \in I_{t,x}$ exactly when $s - t \in I_{0,x}$,
   $R(s, t, x) = \varphi_{s-t}(x)$ for $s \in I_{t,x}$, and for $q \in I_{0,x}$ the derivative of
   $\varphi_q$ at $x$ maps $X(x)$ to $X(\varphi_q(x))$.

The statement holds for every family of maximal solutions; by Théorème 7.21(1) of the source,
the maximal solution through each point of $U$ exists and is unique. Values of `u p` outside
`I p`, of `f` and `f₂` outside $U$, and of $R$ outside $D$ play no role.

Source: [F. Paulin, *Topologie, analyse et calcul différentiel* (§7.5, Théorème 7.21(1),(3),
pp. 255–258; Lemme 7.29, pp. 268–270; §7.6, Théorème 7.30(3) and its proof,
pp. 273–274)][paulin2009topologie]. -/
theorem_wanted resolvent_first_variation [CompleteSpace E] (U : Set (ℝ × E)) (f : ℝ × E → E)
    (f₂ : ℝ × E → E →L[ℝ] E) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hf₂ : ∀ p ∈ U, HasFDerivAt (fun y => f (p.1, y)) (f₂ p) p.2)
    (hf₂_cont : ContinuousOn f₂ U) (I : ℝ × E → Set ℝ) (u : ℝ × E → ℝ → E)
    (hu : ∀ p ∈ U, IsMaximalSolution U f p.1 p.2 (I p) (u p)) :
    let D : Set (ℝ × ℝ × E) := {q | q.2 ∈ U ∧ q.1 ∈ I q.2}
    let R : ℝ × ℝ × E → E := fun q => u q.2 q.1
    let A : ℝ × ℝ × E → E →L[ℝ] E := fun q => f₂ (q.1, R q)
    let Y : ℝ × E → ℝ → E →L[ℝ] E := fun p σ => ODE.linearSolutionOperator A p.1 (σ, p)
    (IsOpen D ∧ ContDiffOn ℝ 1 R D) ∧
    (∀ p ∈ U,
      IsMaximalSolution (I p ×ˢ univ) (fun r => (A (r.1, p)).comp r.2) p.1
          (ContinuousLinearMap.id ℝ E) (I p) (Y p) ∧
        ∀ (J : Set ℝ) (Z : ℝ → E →L[ℝ] E),
          IsSolutionOn (I p ×ˢ univ) (fun r => (A (r.1, p)).comp r.2) J Z → p.1 ∈ J →
            Z p.1 = ContinuousLinearMap.id ℝ E → EqOn Z (Y p) J) ∧
    (∀ (s t : ℝ) (x : E), (t, x) ∈ U → s ∈ I (t, x) →
      HasDerivAt (fun σ => R (σ, t, x)) (f (s, R (s, t, x))) s ∧
        HasFDerivAt (fun y => R (s, t, y)) (Y (t, x) s) x ∧
        HasDerivAt (fun τ => R (s, τ, x)) (-(Y (t, x) s (f (t, x)))) t) ∧
    ∀ (V : Set E) (X : E → E), U = univ ×ˢ V → (∀ (r : ℝ), ∀ y ∈ V, f (r, y) = X y) →
      ∀ x ∈ V,
        (∀ t s : ℝ, s ∈ I (t, x) ↔ s - t ∈ I (0, x)) ∧
        (∀ t s : ℝ, s ∈ I (t, x) → R (s, t, x) = R (s - t, 0, x)) ∧
        ∀ q ∈ I (0, x), ∃ L : E →L[ℝ] E,
          HasFDerivAt (fun y => R (q, 0, y)) L x ∧ L (X x) = X (R (q, 0, x))

end MathlibExt.Analysis.ODE.FirstVariationWanted
