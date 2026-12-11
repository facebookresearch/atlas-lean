/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Order.Interval.Set.OrdConnectedLinear

/-! # Differentially flat control systems -/

namespace Cslib.Planning.MotionPlanning

open Set
open scoped ContDiff

/-- **Differential flatness.** Let $f$ be the right-hand side of $\dot x=f(x,u)$ with
$x\in\mathbb R^n$, $u\in\mathbb R^m$, and $m\le n$. A jet of order $k$ records the curve
and its time derivatives through order $k$, in that order. The system is flat if there are
orders $q,r\ge0$ and smooth maps $h,\Psi_x,\Psi_u$, each on an open domain of its arguments.
The operating domain is the nonempty open domain of $h$ in the space of state and order-$q$
input jets; $f$ is smooth on its state-and-input projection.

* On an open time interval, an admissible smooth pair $(x,u)$ solves the equation and stays in
  the operating domain. Its output $y=h(x,u,\dot u,\ldots,u^{(q)})$ has jets in both reconstruction
  domains, and $\Psi_x$ on the order-$r$ jet recovers $x$ while $\Psi_u$ on the order-$(r+1)$
  jet recovers $u$.
* Conversely take any smooth $\mathbb R^m$-valued curve on an open time interval with those jets
  in the reconstruction domains. The reconstructed pair stays in the operating domain, satisfies
  $\dot x=f(x,u)$, and its output under $h$ equals the given curve. The original curve is not
  required to come from a trajectory. All reconstruction is by evaluation of maps on finite jets.

Source: the flat-output notion of M. Fliess, J. Lévine, P. Martin and P. Rouchon, *Flatness and
Defect of Non-Linear Systems: Introductory Theory and Examples*, Int. J. Control 61(6) (1995),
1327–1361, <https://doi.org/10.1080/00207179508921959>, §3.2 of the authors' manuscript; the
finite-derivative reconstruction is as reported by S. M. LaValle, *Planning Algorithms* (2006),
§15.5.3, p. 922, Eqs. (15.163)–(15.165), <https://lavalle.pl/planning/ch15.pdf>. The source does
not prove an equivalence between its differential-algebraic definition and this local smooth
jet criterion. -/
public def_wanted differentiallyFlatControlSystem (n m : ℕ)
    (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) :
    let State := Fin n → ℝ
    let Control := Fin m → ℝ
    let Jet := fun k : ℕ ↦ Fin (k + 1) → Control
    let jet := fun (k : ℕ) (v : ℝ → Control) (t : ℝ) (j : Fin (k + 1)) ↦
      iteratedDeriv j.val v t
    {flat : Prop // flat ↔ m ≤ n ∧
      ∃ (q r : ℕ) (H : Set (State × Jet q)) (Uₓ : Set (Jet r)) (Uᵤ : Set (Jet (r + 1)))
        (h : State × Jet q → Control) (ψx : Jet r → State) (ψu : Jet (r + 1) → Control),
        IsOpen H ∧ H.Nonempty ∧ IsOpen Uₓ ∧ IsOpen Uᵤ ∧
        ContDiffOn ℝ ∞ f ((fun p : State × Jet q ↦ (p.1, p.2 0)) '' H) ∧
        ContDiffOn ℝ ∞ h H ∧ ContDiffOn ℝ ∞ ψx Uₓ ∧ ContDiffOn ℝ ∞ ψu Uᵤ ∧
        (∀ I : Set ℝ, IsOpen I → OrdConnected I →
          ∀ (x : ℝ → State) (u : ℝ → Control),
            ContDiffOn ℝ ∞ x I → ContDiffOn ℝ ∞ u I →
            (∀ t ∈ I, (x t, jet q u t) ∈ H ∧ HasDerivAt x (f (x t, u t)) t) →
            let y := fun t ↦ h (x t, jet q u t)
            ∀ t ∈ I, jet r y t ∈ Uₓ ∧ jet (r + 1) y t ∈ Uᵤ ∧
              ψx (jet r y t) = x t ∧ ψu (jet (r + 1) y t) = u t) ∧
        (∀ I : Set ℝ, IsOpen I → OrdConnected I →
          ∀ y : ℝ → Control, ContDiffOn ℝ ∞ y I →
            (∀ t ∈ I, jet r y t ∈ Uₓ ∧ jet (r + 1) y t ∈ Uᵤ) →
            let x := fun t ↦ ψx (jet r y t)
            let u := fun t ↦ ψu (jet (r + 1) y t)
            ∀ t ∈ I, (x t, jet q u t) ∈ H ∧
              HasDerivAt x (f (x t, u t)) t ∧ h (x t, jet q u t) = y t)}

end Cslib.Planning.MotionPlanning
