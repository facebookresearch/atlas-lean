/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Analysis.PDE.PoissonDirichlet

@[expose] public section

noncomputable section

namespace WantedExt.Analysis.CausalImpulseResponseWanted

open MeasureTheory
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

def iteratedDeriv (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x =>
    ((fun ψ : (Fin 1 → ℝ) → ℝ => MetaMathlibExt.partialDeriv ψ (0 : Fin 1))^[k]
      (φ ∘ WithLp.toLp 2)) (WithLp.ofLp x)

def IsCausalImpulseResponse (n : ℕ) (a : Fin (n + 1) → ℝ)
    (h : EuclideanSpace ℝ (Fin 1) → ℝ) : Prop :=
  LocallyIntegrable h volume ∧
    (∀ x, x (0 : Fin 1) < 0 → h x = 0) ∧
    ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsTestFunctionOn Set.univ φ →
        (∑ k : Fin (n + 1), (-1 : ℝ) ^ k.val * a k * ∫ x, h x * iteratedDeriv φ k.val x)
          = φ 0

/-- **Causal impulse response of a scalar differential equation.** Let
$L = a_n D^n + \cdots + a_1 D + a_0$ be a scalar constant-coefficient differential operator
with $n \ge 1$ and $a_n \ne 0$. A causal impulse response of $L$ is a locally integrable
function $h$ with $h(t) = 0$ for $t < 0$ solving $L h = \delta_0$ in the distributional sense:
$$\sum_{k=0}^{n}(-1)^k a_k\int h(t)\,\varphi^{(k)}(t)\,dt=\varphi(0)$$
for every smooth compactly supported test function $\varphi$. The zero initial data are taken
before the impulse ($t < 0$), not as a requirement on the right derivatives after it. The line
is formalized as $E_1$ (time $t$ is the coordinate $x_0$); test functions are
`IsTestFunctionOn` at $n = 1$ and $\varphi^{(k)}$ is $k$-fold iterated
`MetaMathlibExt.partialDeriv` along the single axis.

Source: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6,
version 6.11, §6.4.2–§6.4.3 (https://www.jirka.org/diffyqs/diffyqs.pdf). -/
def_wanted causalImpulseResponse (n : ℕ) (a : Fin (n + 1) → ℝ) (hn : 1 ≤ n)
    (han : a (Fin.last n) ≠ 0) :
    { P : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop // ∀ h, P h ↔ IsCausalImpulseResponse n a h }

end WantedExt.Analysis.CausalImpulseResponseWanted
