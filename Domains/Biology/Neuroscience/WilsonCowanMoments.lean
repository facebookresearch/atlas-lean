/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Wilson–Cowan vector field and its second-order moment model

The input currents and the vector field of the Wilson–Cowan rate equations for `M` neural
populations, and the infinite-size second-order moment model of Touboul and Ermentrout, with mean
activities and symmetric correlations as coordinates. They keep the namespace of the Wilson–Cowan
stability statement that introduced them, so that other statements can use them from a proved
library.

Source: J. D. Touboul and G. B. Ermentrout, "Finite-size and correlation-induced effects in
mean-field dynamics", Journal of Computational Neuroscience 31 (2011), 453–484,
https://doi.org/10.1007/s10827-011-0320-5.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace WantedExt.Biology.WilsonCowanStabilityWanted

open scoped BigOperators

noncomputable section

/-- Independent entries of a symmetric correlation matrix, including its diagonal. -/
abbrev CorrelationIndex (M : ℕ) := {p : Fin M × Fin M // p.1 ≤ p.2}

/-- Coordinates for mean activities and symmetric correlations. -/
abbrev MomentIndex (M : ℕ) := Fin M ⊕ CorrelationIndex M

/-- The total input current `s_i = Σ_j w_ij ν_j + I_i` to population `i` (Touboul and Ermentrout
(2011), eq. (5)). -/
def input (M : ℕ) (w : Matrix (Fin M) (Fin M) ℝ) (I ν : Fin M → ℝ) (i : Fin M) : ℝ :=
  (∑ j, w i j * ν j) + I i

/-- The Wilson–Cowan vector field `ν_i ↦ -α_i ν_i + f_i(Σ_j w_ij ν_j + I_i)`. Touboul and Ermentrout
(2011), eq. (1), write this field for relaxation rates `α_i > 0` and gains `f_i`, typically
sigmoidal. -/
def wcField (M : ℕ) (w : Matrix (Fin M) (Fin M) ℝ) (α I : Fin M → ℝ)
    (f : Fin M → ℝ → ℝ) (ν : Fin M → ℝ) (i : Fin M) : ℝ :=
  -α i * ν i + f i (input M w I ν i)

/-- The symmetric correlation matrix represented by the independent correlation coordinates. -/
def correlation (M : ℕ) (x : MomentIndex M → ℝ) (i j : Fin M) : ℝ :=
  if h : i ≤ j then x (.inr ⟨(i, j), h⟩)
  else x (.inr ⟨(j, i), le_of_lt (lt_of_not_ge h)⟩)

/-- The infinite-size second-order moment field, with symmetric correlations `Δ_ij = Δ_ji`: the mean
component is `-α_i ν_i + f_i(s_i) + ½ f_i''(s_i) Σ_k Σ_l w_ik w_il Δ_kl` and the correlation
component is `-(α_i + α_j) Δ_ij + Σ_k (f_i'(s_i) w_ik Δ_kj + f_j'(s_j) w_jk Δ_ki)`, with `s_i` the
input current. Touboul and Ermentrout (2011), eq. (7), for relaxation rates `α_i > 0` and
twice-differentiable, typically sigmoidal gains; here a gain's derivatives are taken as `0` where it
is not differentiable. -/
def momentField (M : ℕ) (w : Matrix (Fin M) (Fin M) ℝ) (α I : Fin M → ℝ)
    (f : Fin M → ℝ → ℝ) (x : MomentIndex M → ℝ) : MomentIndex M → ℝ
  | .inl i => wcField M w α I f (x ∘ Sum.inl) i +
      (1 / 2 : ℝ) * deriv (deriv (f i)) (input M w I (x ∘ Sum.inl) i) *
        ∑ k, ∑ l, w i k * w i l * correlation M x k l
  | .inr p =>
      let i := p.val.1
      let j := p.val.2
      (-(α i + α j) * correlation M x i j + ∑ k,
        (deriv (f i) (input M w I (x ∘ Sum.inl) i) * w i k * correlation M x k j +
          deriv (f j) (input M w I (x ∘ Sum.inl) j) * w j k * correlation M x k i))

end

end WantedExt.Biology.WilsonCowanStabilityWanted
