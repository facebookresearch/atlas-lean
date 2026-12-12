/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.Basic

@[expose] public section

namespace WantedExt.Economics.ModelIndependentArbitrageWanted

open MeasureTheory Filter

abbrev Path (T : ℕ) := Fin T → NNReal

def isAdmissibleMeasure (T : ℕ) (I : Type*) (φ : I → Path T → ℝ)
    (π : Measure (Path T)) : Prop :=
  IsProbabilityMeasure π ∧ ∀ i, Integrable (φ i) π ∧ ∫ x, φ i x ∂π ≤ 0

noncomputable def gains (T : ℕ) (S₀ : ℝ)
    (Δ : (t : Fin T) → (Fin t.val → NNReal) → ℝ)
    (x : Path T) : ℝ :=
  ∑ t : Fin T, Δ t (fun s => x ⟨s.val, lt_trans s.isLt t.isLt⟩) *
    ((x t : ℝ) - (if t.val = 0 then S₀ else (x ⟨t.val - 1,
      lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : ℝ)))

def isTradingStrategy (T : ℕ) (Δ : (t : Fin T) → (Fin t.val → NNReal) → ℝ) : Prop :=
  ∀ t, Measurable (Δ t)

def isAdmissibleGrowth (g : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici 0) g ∧ Tendsto (fun y => g y / y) atTop atTop

def isGAdmissible (T : ℕ) (S₀ : ℝ) (g : ℝ → ℝ)
    (Δ : (t : Fin T) → (Fin t.val → NNReal) → ℝ) : Prop :=
  (∀ t, Continuous (Δ t)) ∧
  ∃ c : ℝ, ∀ (t : Fin T) (x : Path T),
    |Δ t (fun s => x ⟨s.val, lt_trans s.isLt t.isLt⟩) *
      ((x t : ℝ) - (if t.val = 0 then S₀ else (x ⟨t.val - 1,
        lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : ℝ)))| ≤
      c * max 1 (∑ j : Fin (t.val + 1), g ((x ⟨j.val,
        lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt t.isLt)⟩ : ℝ)))

/-- **Model-independent arbitrage with traded options.** Fix a horizon $T \in \mathbb N$ and initial
price $S_0 > 0$.
Paths are points $x = (x_1, \dots, x_T)$ of $\mathbb R_+^T = [0, \infty)^T$ (as `Fin T → NNReal`),
the risky asset is the canonical process $S_t(x) = x_t$ with $x_0 := S_0$, and the riskless asset is
constant $1$.
Options with Borel payoff functions $\varphi_i : \mathbb R_+^T \to \mathbb R$, $i \in I$, for an
arbitrary index set $I$, can be bought at time $0$ at price $0$; an option that can be bought and
sold appears as both $\varphi$ and $-\varphi$.
A trading strategy $\Delta = (\Delta_t)_{t=0}^{T-1}$ consists of Borel functions $\Delta_t : \mathbb
R_+^t \to \mathbb R$ ($\Delta_0$ a constant), with gains $(\Delta \cdot x)_T = \sum_{t=0}^{T-1}
\Delta_t(x_1, \dots, x_t)(x_{t+1} - x_t)$.
There is model-independent arbitrage if there are $\Delta \in \mathcal H$, constants $a_1, \dots,
a_N \ge 0$ and indices $i_1, \dots, i_N \in I$ such that $\sum_{n=1}^N a_n \varphi_{i_n}(x) +
(\Delta \cdot x)_T > 0$ for every $x \in \mathbb R_+^T$.

Source: B. Acciaio, M. Beiglböck, F. Penkner and W. Schachermayer, "A model-free version of the fundamental theorem of asset pricing and the super-replication theorem", Mathematical Finance 26(2):233–251, 2016, https://doi.org/10.1111/mafi.12060, Section 1, (1.1), Definition 1.1, (1.2) and Definition 1.2; Section 2, Definition 2.2. -/
def_wanted modelIndependentArbitrage (T : ℕ) (S₀ : ℝ) (hS₀ : 0 < S₀)
    (I : Type*) (φ : I → Path T → ℝ) (hφ : ∀ i, Measurable (φ i)) :
  {arb : Prop // arb ↔ ∃ (Δ : (t : Fin T) → (Fin t.val → NNReal) → ℝ),
    isTradingStrategy T Δ ∧ ∃ (N : ℕ) (idx : Fin N → I) (a : Fin N → NNReal),
      ∀ x : Path T, 0 < (∑ n, ((a n : ℝ) * φ (idx n) x)) + gains T S₀ Δ x}

end WantedExt.Economics.ModelIndependentArbitrageWanted
