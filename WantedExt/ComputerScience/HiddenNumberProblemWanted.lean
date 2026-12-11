/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

namespace WantedExt.ComputerScience

open scoped BigOperators ENNReal

def IsMSBApproximation (p : ℕ) (k : ℝ) (x u : ℤ) : Prop :=
  |(x : ℝ) - (u : ℝ)| < (p : ℝ) / Real.rpow 2 (k + 1)

/-- **Hidden number problem.** Let $p$ be an odd prime, $k > 1$ a real number, and $n$ a
natural number. The multipliers have a joint probability mass function $\mu$ on
$(\mathbb{F}_p^*)^n$ with
$\mu(t) = \prod_{i=1}^n |\mathbb{F}_p^*|^{-1}$, expressing independent uniform sampling.
The hidden number problem is the input/output relation $R$ whose possible secrets for
observations $(t_i,u_i)$ are exactly
$R((t_i,u_i)_i) = \{\alpha \in \mathbb{F}_p^* :
\forall i,\ |\operatorname{rep}(\alpha t_i)-u_i| < p/2^{k+1}\}$.
Here $\operatorname{rep}$ is the representative in $\{0,\ldots,p-1\}$ and each $u_i$ is an
arbitrary integer satisfying the bound. The recovery objective is to determine the original
secret $\alpha$ from the observed pairs; this definition specifies admissible input/output
pairs without asserting that the observations determine a unique secret.

Source: S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University
Press, 2012, doi:10.1017/CBO9781139012843; extended and corrected version 2.0,
Section 21.7.1, Definition 21.7.2,
https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html. -/
def_wanted hiddenNumberProblem (p : ℕ) [Fact p.Prime] (hpOdd : Odd p)
    (k : ℝ) (hk : 1 < k) (n : ℕ) (μ : PMF (Fin n → (ZMod p)ˣ))
    (hμ : ∀ t, μ t = ∏ _i : Fin n, (Fintype.card (ZMod p)ˣ : ℝ≥0∞)⁻¹) :
    { R : (Fin n → (ZMod p)ˣ × ℤ) → Set (ZMod p)ˣ //
      ∀ (observations : Fin n → (ZMod p)ˣ × ℤ) (α : (ZMod p)ˣ),
        α ∈ R observations ↔
          ∀ i, IsMSBApproximation p k
            (((α : ZMod p) * ((observations i).1 : ZMod p)).val : ℤ)
            (observations i).2 }

end WantedExt.ComputerScience
