/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.OjaRuleTendstoOja
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace WantedExt.Biology.SynapticNormalizationWanted

open Matrix Filter Topology WantedExt.Biology.Neuroscience.OjaRuleWanted

/-- Subtractive normalization projects the Hebbian field onto the zero-sum subspace. -/
noncomputable def subtractiveField {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) : Fin n → ℝ :=
  Q *ᵥ w - ((∑ i, (Q *ᵥ w) i) / (n : ℝ)) • (fun _ => 1)

/-- `w` solves the subtractively normalized Hebbian ODE
$w'(t) = \tau^{-1} \cdot \mathrm{subtractiveField}(Q, w(t))$ at every time $t \ge 0$ (two-sided
derivative, also at $t = 0$), where
$\mathrm{subtractiveField}(Q, x) = Q x - \big((\sum_i (Q x)_i) / n\big) \cdot \mathbf{1}$. -/
def IsSubtractiveSolution {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (w : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt w (τ⁻¹ • subtractiveField Q (w t)) t

/-- Subtractive versus multiplicative synaptic weight normalization. For `n ≥ 2` and
`a, b, τ, S > 0`, the symmetric positive definite correlation matrix `Q = a I + b 11ᵀ`
has simple leading eigenvalue `a + n b` and uniform unit eigenvector `c = n⁻¹ᐟ² 1`;
the zero-sum subspace has eigenvalue `a < a + n b`.

Multiplicative normalization preserves `c`, and every solution with positive initial
coordinate sum converges to `c`. Here `IsOjaSolution (τ⁻¹ • Q) w` expresses exactly
`τ w' = ojaField Q w`. Subtractive normalization preserves the sum-`S` hyperplane,
has uniform equilibrium `e = (S/n) 1`, and on that hyperplane its field is `a (w - e)`.
Every solution there has deviation `exp ((a/τ) t) • (w(0) - e)`; every nonzero zero-sum
perturbation yields such a solution and grows exponentially at the positive rate `a/τ`.
The norm in the growth clause may be the usual product norm, since the scalar growth
identity holds for every norm.

Source: K. D. Miller and D. J. C. MacKay, "The role of constraints in Hebbian learning",
Neural Computation 6(1) (1994), 100–126, https://doi.org/10.1162/neco.1994.6.1.100,
§2.1 (equations 2.2 and 2.4: subtractive normalization with n = (1, …, 1)ᵀ conserves n · w),
§2.3.3 (zero-sum eigenvectors of C grow at their unconstrained rate) and §4.1
(the multiplicative rule with k = 1, for which it credits Oja (1982) with convergence
to the principal eigenvector). The source does not prove the clauses specific to
`Q = a I + b 11ᵀ` (its spectrum, the field `a (w - e)`, the explicit solution and the
norm growth) or the convergence of every solution with positive initial coordinate sum.

Source: P. Dayan and L. F. Abbott, Theoretical Neuroscience, MIT Press (2001),
Ch. 8, §8.2. -/
public theorem_wanted subtractive_vs_multiplicative_normalization
    (n : ℕ) (hn : 2 ≤ n) (a b τ S : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hS : 0 < S) :
    let u : Fin n → ℝ := fun _ => 1
    let Q : Matrix (Fin n) (Fin n) ℝ := a • 1 + b • vecMulVec u u
    let c : Fin n → ℝ := (Real.sqrt (n : ℝ))⁻¹ • u
    let e : Fin n → ℝ := (S / (n : ℝ)) • u
    (Qᵀ = Q ∧ Q.PosDef ∧ IsTopEigenvector Q (a + (n : ℝ) * b) c ∧
      a < a + (n : ℝ) * b ∧
      ∀ δ : Fin n → ℝ, u ⬝ᵥ δ = 0 → Q *ᵥ δ = a • δ) ∧
    (ojaField Q c = 0 ∧
      ∀ w : ℝ → Fin n → ℝ, IsOjaSolution (τ⁻¹ • Q) w →
        0 < u ⬝ᵥ w 0 → Tendsto w atTop (𝓝 c)) ∧
    ((∀ v : Fin n → ℝ, u ⬝ᵥ subtractiveField Q v = 0) ∧
      subtractiveField Q e = 0 ∧
      (∀ v : Fin n → ℝ, u ⬝ᵥ v = S → subtractiveField Q v = a • (v - e)) ∧
      ∀ w : ℝ → Fin n → ℝ, IsSubtractiveSolution Q τ w → u ⬝ᵥ w 0 = S →
        ∀ t : ℝ, 0 ≤ t → u ⬝ᵥ w t = S ∧
          w t - e = Real.exp ((a / τ) * t) • (w 0 - e)) ∧
    (0 < a / τ ∧
      ∀ δ : Fin n → ℝ, u ⬝ᵥ δ = 0 → δ ≠ 0 →
        IsSubtractiveSolution Q τ (fun t => e + Real.exp ((a / τ) * t) • δ) ∧
        ∀ t : ℝ, 0 ≤ t →
          ‖Real.exp ((a / τ) * t) • δ‖ = Real.exp ((a / τ) * t) * ‖δ‖ ∧
          (0 < t → ‖δ‖ < ‖Real.exp ((a / τ) * t) • δ‖))

end WantedExt.Biology.SynapticNormalizationWanted
