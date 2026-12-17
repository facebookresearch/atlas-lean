/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! # The Aumann–Shapley value of non-atomic games -/

set_option autoImplicit false

namespace WantedExt.GameTheory.AumannShapleyValueWanted

variable {I : Type*} [MeasurableSpace I]

-- Variation norm of a game: the supremum, over finite chains of measurable coalitions from the
-- empty set to the whole space, of the sum of absolute increments (an extended real).
private noncomputable def variationNorm (v : Set I → ℝ) : ENNReal :=
  ⨆ (k : ℕ) (S : Fin (k + 1) → Set I)
    (_ : Monotone S ∧ S 0 = ∅ ∧ S (Fin.last k) = Set.univ ∧ ∀ j, MeasurableSet (S j)),
    ENNReal.ofReal (∑ j : Fin k, |v (S j.succ) - v (S j.castSucc)|)

-- A finite measure without atoms.
private def IsNonatomicFinite (μ : MeasureTheory.Measure I) : Prop :=
  MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheory.NoAtoms μ

-- The space pNA: games vanishing on the empty set, of finite variation, that are limits in the
-- variation norm of linear combinations of positive integer powers of non-atomic finite
-- measures.
private def pNA (I : Type*) [MeasurableSpace I] : Set (Set I → ℝ) :=
  {v | v ∅ = 0 ∧ variationNorm v < ⊤ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (a : Fin k → ℝ) (μ : Fin k → MeasureTheory.Measure I) (p : Fin k → ℕ),
      (∀ j, IsNonatomicFinite (μ j) ∧ 1 ≤ p j) ∧
      variationNorm (fun S => v S - ∑ j, a j * (μ j S).toReal ^ p j) < ENNReal.ofReal ε}

-- Two games agree on every measurable coalition.
private def EqOnCoalitions (v w : Set I → ℝ) : Prop :=
  ∀ S, MeasurableSet S → v S = w S

-- The action of an automorphism on a game: the coalition S is sent to the value at its image.
private def pushGame (θ : MeasurableEquiv I I) (v : Set I → ℝ) : Set I → ℝ :=
  fun S => v (θ '' S)

-- Monotonic game: larger measurable coalitions have weakly larger worth.
private def IsMonotonicGame (v : Set I → ℝ) : Prop :=
  ∀ S T, MeasurableSet S → MeasurableSet T → S ⊆ T → v S ≤ v T

-- Bounded finitely additive game.
private def IsBoundedFinitelyAdditive (v : Set I → ℝ) : Prop :=
  v ∅ = 0 ∧ (∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T →
    v (S ∪ T) = v S + v T) ∧ ∃ B, ∀ S, MeasurableSet S → |v S| ≤ B

-- A value on pNA: bounded finitely additive images, linear, symmetric under automorphisms,
-- positive and efficient.
private def IsValue (φ : (Set I → ℝ) → Set I → ℝ) : Prop :=
  (∀ v ∈ pNA I, IsBoundedFinitelyAdditive (φ v)) ∧
    (∀ v ∈ pNA I, ∀ w ∈ pNA I, ∀ a b : ℝ,
      EqOnCoalitions (φ (fun S => a * v S + b * w S)) (fun S => a * φ v S + b * φ w S)) ∧
    (∀ θ : MeasurableEquiv I I, ∀ v ∈ pNA I,
      EqOnCoalitions (φ (pushGame θ v)) (pushGame θ (φ v))) ∧
    (∀ v ∈ pNA I, IsMonotonicGame v → IsMonotonicGame (φ v)) ∧
    ∀ v ∈ pNA I, φ v Set.univ = v Set.univ

/-- **Aumann–Shapley value of non-atomic games.**

Let $(I,\mathcal{C})$ be a measurable space isomorphic, as a measurable space, to the unit
interval $[0,1]$ with its Borel sets; the members of $\mathcal{C}$ are the coalitions. A game is
a real function $v$ on the subsets of $I$, and two games agree on coalitions if they take the
same value at every $S\in\mathcal{C}$. The variation norm $\lVert v\rVert\in[0,\infty]$ of a game
is the supremum of $\sum_{j=1}^{k}\lvert v(S_j)-v(S_{j-1})\rvert$ over all finite chains
$\emptyset=S_0\subseteq S_1\subseteq\dots\subseteq S_k=I$ in $\mathcal{C}$. Let $pNA$ be the set
of games $v$ with $v(\emptyset)=0$ and $\lVert v\rVert<\infty$ such that for every
$\varepsilon>0$ there are finitely many reals $a_j$, finite measures $\mu_j$ on
$(I,\mathcal{C})$ without atoms and integers $p_j\ge 1$ with
$\lVert v-\sum_j a_j\mu_j^{p_j}\rVert<\varepsilon$. A game $w$ is bounded finitely additive if
$w(\emptyset)=0$, $w(S\cup T)=w(S)+w(T)$ for disjoint $S,T\in\mathcal{C}$, and $\lvert w\rvert$
is bounded on $\mathcal{C}$; it is monotonic if $w(S)\le w(T)$ whenever $S\subseteq T$ are in
$\mathcal{C}$. An automorphism $\theta$ of $(I,\mathcal{C})$, a measurable bijection with
measurable inverse, acts on games by $(\theta_*v)(S)=v(\theta(S))$. A value on $pNA$ is a map
$\varphi$ from games to games such that for all $v,w\in pNA$: the game $\varphi v$ is bounded
finitely additive; $\varphi(av+bw)$ agrees on coalitions with $a\,\varphi v+b\,\varphi w$ for all
reals $a,b$; $\varphi(\theta_*v)$ agrees on coalitions with $\theta_*(\varphi v)$ for every
automorphism $\theta$; $\varphi v$ is monotonic whenever $v$ is; and $(\varphi v)(I)=v(I)$.

Aumann and Shapley (1974, Chapter I, Theorem A and Theorem B; not read; unverified) state that there
is a unique value on $pNA$ and that it is given by the diagonal formula.

The statement to prove here: there is a value $\varphi$ on $pNA$ with the following three
properties.

1. (Uniqueness.) For every value $\psi$ on $pNA$ and every $v\in pNA$, the games $\psi v$ and
   $\varphi v$ agree on coalitions.
2. (Range and norm.) For every $v\in pNA$ there are finite measures $\mu_1,\mu_2$ on
   $(I,\mathcal{C})$ without atoms such that $\varphi v$ agrees on coalitions with
   $S\mapsto\mu_1(S)-\mu_2(S)$, and $\lVert\varphi v\rVert\le\lVert v\rVert$.
3. (Diagonal formula.) Let $\mu_1,\dots,\mu_k$ be probability measures on $(I,\mathcal{C})$
   without atoms, and let $f\colon\mathbb{R}^k\to\mathbb{R}$ satisfy $f(0)=0$ and be
   continuously differentiable on an open set $U\subseteq\mathbb{R}^k$ that contains
   $(\mu_1(S),\dots,\mu_k(S))$ for every $S\in\mathcal{C}$. Then the game
   $v(S)=f(\mu_1(S),\dots,\mu_k(S))$ lies in $pNA$, and for every $S\in\mathcal{C}$
   $$(\varphi v)(S)=\int_0^1\sum_{j=1}^k\frac{\partial f}{\partial y_j}(t,\dots,t)\,
   \mu_j(S)\,dt.$$

Source: Robert J. Aumann and Lloyd S. Shapley, *Values of Non-Atomic Games*, Princeton
University Press, 1974, https://doi.org/10.1515/9781400867080, Chapter I, Theorem A (the unique
value on $pNA$) and Theorem B (the diagonal formula) (not read; unverified).
-/
public theorem_wanted aumann_shapley_value (I : Type*) [MeasurableSpace I] :
    Nonempty (MeasurableEquiv I (Set.Icc (0 : ℝ) 1)) →
    ∃ φ : (Set I → ℝ) → Set I → ℝ, IsValue φ ∧
      (∀ ψ : (Set I → ℝ) → Set I → ℝ, IsValue ψ → ∀ v ∈ pNA I, EqOnCoalitions (ψ v) (φ v)) ∧
      (∀ v ∈ pNA I, (∃ μ₁ μ₂ : MeasureTheory.Measure I, IsNonatomicFinite μ₁ ∧
          IsNonatomicFinite μ₂ ∧ EqOnCoalitions (φ v) (fun S => (μ₁ S).toReal - (μ₂ S).toReal)) ∧
        variationNorm (φ v) ≤ variationNorm v) ∧
      ∀ (k : ℕ) (μ : Fin k → MeasureTheory.Measure I) (f : (Fin k → ℝ) → ℝ),
        (∀ j, MeasureTheory.IsProbabilityMeasure (μ j) ∧ MeasureTheory.NoAtoms (μ j)) →
        (∃ U : Set (Fin k → ℝ), IsOpen U ∧
          (∀ S, MeasurableSet S → (fun j => (μ j S).toReal) ∈ U) ∧ ContDiffOn ℝ 1 f U) →
        f 0 = 0 →
        (fun S => f (fun j => (μ j S).toReal)) ∈ pNA I ∧
          ∀ S, MeasurableSet S → φ (fun S' => f (fun j => (μ j S').toReal)) S =
            intervalIntegral (fun t => ∑ j, fderiv ℝ f (fun _ => t) (Pi.single j 1) *
              (μ j S).toReal) 0 1 MeasureTheory.volume

end WantedExt.GameTheory.AumannShapleyValueWanted
