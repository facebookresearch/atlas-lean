/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Solving an implicit equation by its second block

When a linear equation has an invertible second block, its kernel is a graph over the first
factor. Applied to the derivative of a constant-level equation, this determines the derivative
of a given solution without requiring the solution to have been constructed in a particular way.
-/

public section

open Filter
open scoped Topology

namespace ImplicitGraph

section Linear

variable {R E F G : Type*} [Semiring R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]

/-- **Solving a block linear equation.** Let $E,F,G$ be modules over a semiring, each an abelian
group under addition, and let $A:E\times F\to G$ be linear. Suppose its second block
$y\mapsto A(0,y)$ is the linear isomorphism $B:F\to G$. For any $x\in E$, $y\in F$ and
$z\in G$, the equality $A(x,y)=z$ holds exactly when $y=B^{-1}(z-A(x,0))$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Proposition
8.5.5, p. 55. The source solves the zero-level equation in Euclidean spaces. Arbitrary right-hand
sides and the module form are derived here. -/
theorem apply_eq_iff_of_snd_block_equiv (A : E × F →ₗ[R] G) (B : F ≃ₗ[R] G)
    (hB : A.comp (LinearMap.inr R E F) = B.toLinearMap) (x : E) (y : F) (z : G) :
    A (x, y) = z ↔ y = B.symm (z - A (x, 0)) := by
  have h : A (0, y) = B y := DFunLike.congr_fun hB y
  have H : A (x, y) = A (x, 0) + B y := by
    rw [← h, ← map_add]; simp
  rw [H, B.eq_symm_apply, eq_sub_iff_add_eq, add_comm]

/-- **The kernel of a block equation as a graph.** Let $E,F,G$ be modules over a semiring with
abelian additive groups. If a linear map $A:E\times F\to G$ has second block $B:y\mapsto A(0,y)$
a linear isomorphism, then its kernel, as a submodule of $E\times F$, is the graph of the linear
map $x\mapsto-B^{-1}(A(x,0))$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Proposition
8.5.5, p. 55, treats the Euclidean zero-level equation. The submodule identity for general
modules follows here by solving the general block equation at right-hand side zero. -/
theorem ker_eq_graph_of_snd_block_equiv (A : E × F →ₗ[R] G) (B : F ≃ₗ[R] G)
    (hB : A.comp (LinearMap.inr R E F) = B.toLinearMap) :
    A.ker = (-(B.symm.toLinearMap.comp (A.comp (LinearMap.inl R E F)))).graph := by
  ext ⟨x, y⟩
  rw [LinearMap.mem_ker, LinearMap.mem_graph_iff, apply_eq_iff_of_snd_block_equiv A B hB]
  simp

end Linear

/-- **Derivative of a given implicit solution.** Let $E,F,G$ be real normed spaces. Suppose
$g:E\to F$ is differentiable at $x$ with derivative $T$, and $H:E\times F\to G$ is
differentiable at $(x,g(x))$ with derivative $A$. Assume $H(t,g(t))$ is constant near $x$.
If the second block $B:v\mapsto A(0,v)$ is a continuous linear isomorphism, then
$T=-B^{-1}\circ A_x$, where $A_x(u)=A(u,0)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Theorem 8.5.6
and Proposition 8.5.5, p. 55. The source constructs the local solution of a $C^1$ zero-level
equation in Euclidean spaces. The derivative identity for an already differentiable solution on
any locally constant level in real normed spaces is derived here. -/
theorem fderiv_eq_of_locally_constant_graph {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E × F → G} {g : E → F} {x : E} {z : G} {A : E × F →L[ℝ] G} {T : E →L[ℝ] F}
    (hH : HasFDerivAt H A (x, g x)) (hg : HasFDerivAt g T x)
    (hlevel : ∀ᶠ t in 𝓝 x, H (t, g t) = z) (B : F ≃L[ℝ] G)
    (hB : A ∘L ContinuousLinearMap.inr ℝ E F = B.toContinuousLinearMap) :
    T = -(B.symm.toContinuousLinearMap ∘L (A ∘L ContinuousLinearMap.inl ℝ E F)) := by
  have hcomp := hH.comp x ((hasFDerivAt_id x).prodMk hg)
  have hc : HasFDerivAt (fun t => H (t, g t)) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) z x).congr_of_eventuallyEq hlevel
  have heq := hcomp.unique hc
  ext u
  have hu : A (u, T u) = 0 := DFunLike.congr_fun heq u
  have hlin : A.toLinearMap.comp (LinearMap.inr ℝ E F) = B.toLinearMap :=
    LinearMap.ext fun v => DFunLike.congr_fun hB v
  have ht := (apply_eq_iff_of_snd_block_equiv A.toLinearMap B.toLinearEquiv hlin u (T u) 0).mp hu
  simpa using ht

end ImplicitGraph
