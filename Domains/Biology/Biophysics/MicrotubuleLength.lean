/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.ODE.ExistUnique
import MathlibExt.Analysis.ODE.RectangularInvariant

/-!
# Mean-field microtubule length regulation

`WantedExt.Biology.MicrotubuleLengthWanted.Parameters`,
`WantedExt.Biology.MicrotubuleLengthWanted.field`, and
`WantedExt.Biology.MicrotubuleLengthWanted.stateSpace` describe the scaled mean-field model.
`WantedExt.Biology.MicrotubuleLengthWanted.DimensionalModel.vectorField` is the vector field of
the model before scaling, with the conditions of Definitions 2.1 and 3.1 on its shape functions.

## Main results

`WantedExt.Biology.MicrotubuleLengthWanted.exists_unique_global_solution_and_equilibrium`
establishes global forward existence and uniqueness of solutions from each interior initial state,
forward invariance of the closed physical box on finite time intervals (also from boundary initial
states), and existence and uniqueness of an interior equilibrium.

Sources: Anna C. Nelson, Melissa M. Rolls, Maria-Veronica Ciocanel, Scott A.
McKinley, “Minimal Mechanisms of Microtubule Length Regulation in Living
Cells”, Bulletin of Mathematical Biology 86 (2024), 58,
https://doi.org/10.1007/s11538-024-01279-z; arXiv:2310.13666, Definitions 2.1,
3.1 and 3.2 and Proposition 3.3, https://doi.org/10.48550/arXiv.2310.13666.
-/

@[expose] public section

namespace WantedExt.Biology.MicrotubuleLengthWanted

open Filter Set
open scoped Topology

/-- Parameters after scaling length by `L₀` and time by `1 / λ⁺_{s→g}`. The indices `0` and `1`
denote plus and minus ends. Speeds are divided by `L₀ * λ⁺_{s→g}`; all rates are divided by
`λ⁺_{s→g}`. Thus `rescue 0 = 1`, `tubulin = T_tot / L₀`, `halfSaturation = F_{1/2} / L₀`, and
`strength = γ * L₀ / λ⁺_{s→g}`. The characteristic length is now `ℓ₀ = 1`, and the source's `η⁺` and
`η⁻` are `strength / catastrophe 0` and `strength / catastrophe 1`. `count` is the number `N` of
microtubules; at the end `i`, `growth i` and `shrink i` are the scaled growth and shrinkage speeds
`v_g` and `v_s`, and `rescue i` and `catastrophe i` the scaled rates `λ_{s→g}` and `λ_{g→s}`;
`minimumCatastrophe` is the scaled `λ_min`. The scaling follows Table 2 of Nelson, Rolls, Ciocanel
and McKinley, Bulletin of Mathematical Biology 86 (2024), 58. -/
structure Parameters where
  count : ℕ
  tubulin : ℝ
  halfSaturation : ℝ
  growth : Fin 2 → ℝ
  shrink : Fin 2 → ℝ
  rescue : Fin 2 → ℝ
  catastrophe : Fin 2 → ℝ
  minimumCatastrophe : ℝ
  strength : ℝ

/-- The nondimensional mean-field vector field. A state is `(ℓ, g)` with `g 0 = g⁺` and `g 1 = g⁻`;
the field sends it to `(ℓ', g')` with
`ℓ' = (growth 0 * g 0 + growth 1 * g 1) * (tubulin - count * ℓ) / (halfSaturation + tubulin - count * ℓ) - (shrink 0 * (1 - g 0) + shrink 1 * (1 - g 1)) * ψ (max ℓ 0 / (shrink 0 * log 2))`
and
`g' i = (1 - g i) * rescue i - g i * max minimumCatastrophe (catastrophe i + strength * φ (max ℓ 0))`.
The critical length is `shrink 0 * log 2`, since `rescue 0 = 1`. Clamping shape-function arguments
at zero extends their nonnegative domains to the ambient real state space. On the physical box this
is exactly the system (5) of Definition 3.2 of Nelson, Rolls, Ciocanel and McKinley, Bulletin of
Mathematical Biology 86 (2024), 58, after the scaling described for `Parameters`. The common
catastrophe floor is scaled by the plus-end rescue rate; the minus-end rescue rate remains in its
equation. -/
noncomputable def field (p : Parameters) (φ ψ : ℝ → ℝ)
    (x : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) :=
  ((p.growth 0 * x.2 0 + p.growth 1 * x.2 1) *
      (p.tubulin - p.count * x.1) / (p.halfSaturation + p.tubulin - p.count * x.1) -
    (p.shrink 0 * (1 - x.2 0) + p.shrink 1 * (1 - x.2 1)) *
      ψ (max x.1 0 / (p.shrink 0 * Real.log 2)),
    fun i => (1 - x.2 i) * p.rescue i - x.2 i *
      max p.minimumCatastrophe (p.catastrophe i + p.strength * φ (max x.1 0)))

/-- The open physical box `(0, T̃ / N) × (0, 1) × (0, 1)`. -/
def stateSpace (p : Parameters) : Set (ℝ × (Fin 2 → ℝ)) :=
  {x | x.1 ∈ Ioo 0 (p.tubulin / p.count) ∧ ∀ i, x.2 i ∈ Ioo 0 1}

-- The dimensional model of Definitions 2.1, 3.1 and 3.2 of Nelson, Rolls, Ciocanel and McKinley,
-- with exactly the conditions those definitions and the text on page 13 state. Index `0` is the
-- plus end and `1` the minus end. `count` is `N`, `tubulin` is `T_tot`, `halfSaturation` is
-- `F_{1/2}`; `growth`, `shrink`, `rescue` and `catastrophe` are `v_g`, `v_s`, `λ_{s→g}` and
-- `λ_{g→s}`; `minimumCatastrophe` is `λ_min`, `strength` is `γ`, `characteristicLength` is `L₀`,
-- `shape` is `φ` and `activeProportion` is `ψ_α`.
structure DimensionalModel where
  count : ℕ
  tubulin : ℝ
  halfSaturation : ℝ
  growth : Fin 2 → ℝ
  shrink : Fin 2 → ℝ
  rescue : Fin 2 → ℝ
  catastrophe : Fin 2 → ℝ
  minimumCatastrophe : ℝ
  strength : ℝ
  characteristicLength : ℝ
  shape : ℝ → ℝ
  activeProportion : ℝ → ℝ
  characteristicLength_pos : 0 < characteristicLength
  minimumCatastrophe_pos : 0 < minimumCatastrophe
  minimumCatastrophe_lt : ∀ i, minimumCatastrophe < catastrophe i
  strength_nonneg : 0 ≤ strength
  shape_continuousOn : ContinuousOn shape (Ici 0)
  shape_monotoneOn : MonotoneOn shape (Ici 0)
  shape_zero : shape 0 = -1
  shape_one : shape 1 = 0
  shape_hasDerivAt : HasDerivAt shape 1 1
  activeProportion_contDiffOn : ContDiffOn ℝ 1 activeProportion (Ici 0)
  activeProportion_strictMonoOn : StrictMonoOn activeProportion (Ici 0)
  activeProportion_mem : ∀ u ∈ Ici (0 : ℝ), activeProportion u ∈ Icc 0 1
  activeProportion_zero : activeProportion 0 = 0
  activeProportion_tendsto : Tendsto activeProportion atTop (𝓝 1)

/-- **Mean-field microtubule length model with length-dependent catastrophe.** A model has $N$
microtubules sharing a total tubulin amount $T_{\mathrm{tot}}$, a half-saturation constant
$F_{1/2}$, growth speeds $v_g^\pm$, shrinking speeds $v_s^\pm$, rescue rates
$\lambda_{s\to g}^\pm$, catastrophe rates $\lambda_{g\to s}^\pm$ at a characteristic length
$L_0 > 0$, a minimum catastrophe rate $\lambda_{\min}$ with
$0 < \lambda_{\min} < \lambda_{g\to s}^\pm$, a strength $\gamma \ge 0$ of the length dependence,
a shape function $\phi$, continuous and non-decreasing on $[0, \infty)$, with $\phi(0) = -1$,
$\phi(1) = 0$ and $\phi'(1) = 1$, and an active microtubule proportion function $\psi$ that on
$[0, \infty)$ is continuously differentiable, strictly increasing and $[0, 1]$-valued, with
$\psi(0) = 0$ and $\psi(x) \to 1$ as $x \to \infty$. Superscripts $+$ and $-$ refer to the plus
and minus ends. In the Lean, index `0` is the plus end and `1` the minus end. With
$L_{\mathrm{crit}} = v_s^+ \ln 2 / \lambda_{s\to g}^+$, the vector field of the model sends a
state $(L, g^+, g^-)$, a mean microtubule length and the fractions of plus and minus ends in the
growing state, to $(\dot L, \dot g^+, \dot g^-)$, where
$$
\dot L = \left(v_g^+ g^+ + v_g^- g^-\right)
\frac{T_{\mathrm{tot}} - N L}{F_{1/2} + T_{\mathrm{tot}} - N L} -
\left(v_s^+ (1 - g^+) + v_s^- (1 - g^-)\right)
\psi\left(\frac{\max(L, 0)}{L_{\mathrm{crit}}}\right)
$$
and
$$
\dot g^\pm = (1 - g^\pm) \lambda_{s\to g}^\pm - g^\pm \max\left(\lambda_{\min},
\lambda_{g\to s}^\pm + \gamma L_0 \phi\left(\frac{\max(L, 0)}{L_0}\right)\right).
$$
For $L \ge 0$ these are the equations of the source; $\max(L, 0)$ extends them to every real $L$.
The source indexes $\psi$ by a shape parameter $\alpha \ge 1$, which enters the model only
through $\psi$.

Source: Anna C. Nelson, Melissa M. Rolls, Maria-Veronica Ciocanel, Scott A. McKinley,
“Minimal Mechanisms of Microtubule Length Regulation in Living Cells”, arXiv:2310.13666v3,
https://arxiv.org/abs/2310.13666v3: Definition 2.1 with (1) and (2), p. 8; Table 1, p. 11;
Definitions 3.1 and 3.2 with (3) and (5), p. 12; p. 13 (the values of $\psi$ lie in $[0, 1]$);
(10), p. 14 ($L_{\mathrm{crit}}$). The extension to negative lengths is introduced here. -/
noncomputable def DimensionalModel.vectorField (q : DimensionalModel)
    (x : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) :=
  ((q.growth 0 * x.2 0 + q.growth 1 * x.2 1) *
      (q.tubulin - q.count * x.1) / (q.halfSaturation + q.tubulin - q.count * x.1) -
    (q.shrink 0 * (1 - x.2 0) + q.shrink 1 * (1 - x.2 1)) *
      q.activeProportion (max x.1 0 / (q.shrink 0 * Real.log 2 / q.rescue 0)),
    fun i => (1 - x.2 i) * q.rescue i - x.2 i *
      max q.minimumCatastrophe (q.catastrophe i +
        q.strength * q.characteristicLength * q.shape (max x.1 0 / q.characteristicLength)))


private lemma closure_stateSpace (p : Parameters) (hcount : 0 < p.count)
    (htubulin : (p.count : ℝ) < p.tubulin) :
    closure (stateSpace p) =
      {x | x.1 ∈ Icc 0 (p.tubulin / p.count) ∧ ∀ i, x.2 i ∈ Icc 0 1} := by
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hT : 0 < p.tubulin := hn.trans htubulin
  have hL : 0 < p.tubulin / p.count := div_pos hT hn
  have hbox : stateSpace p = Ioo 0 (p.tubulin / p.count) ×ˢ
      Set.pi Set.univ (fun _ : Fin 2 => Ioo (0 : ℝ) 1) := by
    ext x
    simp [stateSpace]
  rw [hbox, closure_prod_eq, closure_pi_set, closure_Ioo hL.ne,
    closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  ext x
  simp only [mem_prod, mem_Icc, Set.mem_pi, mem_univ, forall_true_left, mem_ofPred_eq]

private noncomputable def rate (p : Parameters) (φ : ℝ → ℝ) (l : ℝ) (i : Fin 2) : ℝ :=
  max p.minimumCatastrophe (p.catastrophe i + p.strength * φ l)

private noncomputable def growing (p : Parameters) (φ : ℝ → ℝ) (l : ℝ) (i : Fin 2) : ℝ :=
  p.rescue i / (p.rescue i + rate p φ l i)

private lemma rate_pos (p : Parameters) (φ : ℝ → ℝ) (hminimum : 0 < p.minimumCatastrophe)
    (l : ℝ) (i : Fin 2) : 0 < rate p φ l i :=
  hminimum.trans_le (le_max_left _ _)

private lemma growing_mem (p : Parameters) (φ : ℝ → ℝ)
    (hrescue : ∀ i, 0 < p.rescue i) (hminimum : 0 < p.minimumCatastrophe)
    (l : ℝ) (i : Fin 2) : growing p φ l i ∈ Ioo 0 1 := by
  have hc := rate_pos p φ hminimum l i
  have hd : 0 < p.rescue i + rate p φ l i := add_pos (hrescue i) hc
  exact ⟨div_pos (hrescue i) hd, (div_lt_one hd).mpr (lt_add_of_pos_right _ hc)⟩

private lemma growing_stationary (p : Parameters) (φ : ℝ → ℝ)
    (hrescue : ∀ i, 0 < p.rescue i) (hminimum : 0 < p.minimumCatastrophe)
    (l : ℝ) (i : Fin 2) :
    (1 - growing p φ l i) * p.rescue i - growing p φ l i * rate p φ l i = 0 := by
  have hd : p.rescue i + rate p φ l i ≠ 0 :=
    (add_pos (hrescue i) (rate_pos p φ hminimum l i)).ne'
  dsimp [growing]
  field_simp
  ring

private lemma stationary_growing (p : Parameters) (φ : ℝ → ℝ)
    (hrescue : ∀ i, 0 < p.rescue i) (hminimum : 0 < p.minimumCatastrophe)
    (l g : ℝ) (i : Fin 2)
    (h : (1 - g) * p.rescue i - g * rate p φ l i = 0) : g = growing p φ l i := by
  have hd : p.rescue i + rate p φ l i ≠ 0 :=
    (add_pos (hrescue i) (rate_pos p φ hminimum l i)).ne'
  apply (eq_div_iff hd).mpr
  nlinarith

private lemma rate_mono (p : Parameters) (φ : ℝ → ℝ) (hstrength : 0 ≤ p.strength)
    (hφmono : MonotoneOn φ (Ici 0)) (i : Fin 2) :
    MonotoneOn (fun l => rate p φ l i) (Ici 0) := by
  intro a ha b hb hab
  exact max_le_max le_rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hφmono ha hb hab) hstrength))

private lemma growing_anti (p : Parameters) (φ : ℝ → ℝ)
    (hrescue : ∀ i, 0 < p.rescue i) (hminimum : 0 < p.minimumCatastrophe)
    (hstrength : 0 ≤ p.strength) (hφmono : MonotoneOn φ (Ici 0)) (i : Fin 2) :
    AntitoneOn (fun l => growing p φ l i) (Ici 0) := by
  intro a ha b hb hab
  have hc := rate_mono p φ hstrength hφmono i ha hb hab
  apply (div_le_div_iff₀
    (add_pos (hrescue i) (rate_pos p φ hminimum b i))
    (add_pos (hrescue i) (rate_pos p φ hminimum a i))).mpr
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (hrescue i).le

private lemma field_length_lower (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (htubulin : (p.count : ℝ) < p.tubulin)
    (hhalf : 0 < p.halfSaturation) (hgrowth : ∀ i, 0 < p.growth i)
    (hψzero : ψ 0 = 0) (g : Fin 2 → ℝ) (hg : ∀ i, g i ∈ Icc 0 1) :
    0 ≤ (field p φ ψ (0, g)).1 := by
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hT : 0 < p.tubulin := hn.trans htubulin
  simp only [field, mul_zero, sub_zero, max_self, zero_div, hψzero]
  exact div_nonneg
    (mul_nonneg (add_nonneg (mul_nonneg (hgrowth 0).le (hg 0).1)
      (mul_nonneg (hgrowth 1).le (hg 1).1)) hT.le) (add_pos hhalf hT).le

private lemma field_length_upper (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count)
    (hshrink : ∀ i, 0 < p.shrink i)
    (hψrange : ∀ u ∈ Ici 0, ψ u ∈ Icc 0 1)
    (g : Fin 2 → ℝ) (hg : ∀ i, g i ∈ Icc 0 1) :
    (field p φ ψ (p.tubulin / p.count, g)).1 ≤ 0 := by
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hcancel : (p.count : ℝ) * (p.tubulin / p.count) = p.tubulin :=
    mul_div_cancel₀ _ hn.ne'
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg : 0 ≤ max (p.tubulin / p.count) 0 / (p.shrink 0 * Real.log 2) :=
    div_nonneg (le_max_right _ _) (mul_pos (hshrink 0) hlog).le
  simp only [field, hcancel, sub_self, mul_zero, zero_div, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg
    (add_nonneg (mul_nonneg (hshrink 0).le (sub_nonneg.mpr (hg 0).2))
      (mul_nonneg (hshrink 1).le (sub_nonneg.mpr (hg 1).2))) (hψrange _ harg).1)

private lemma field_fraction_lower (p : Parameters) (φ ψ : ℝ → ℝ)
    (hrescue : ∀ i, 0 < p.rescue i) (x : ℝ × (Fin 2 → ℝ)) (i : Fin 2)
    (hi : x.2 i = 0) : 0 ≤ (field p φ ψ x).2 i := by
  simpa [field, hi] using (hrescue i).le

private lemma field_fraction_upper (p : Parameters) (φ ψ : ℝ → ℝ)
    (hminimum : 0 < p.minimumCatastrophe) (x : ℝ × (Fin 2 → ℝ)) (i : Fin 2)
    (hi : x.2 i = 1) : (field p φ ψ x).2 i ≤ 0 := by
  simp only [field, hi, sub_self, zero_mul, one_mul, zero_sub]
  exact neg_nonpos.mpr (hminimum.le.trans (le_max_left _ _))

private noncomputable def balance (p : Parameters) (φ ψ : ℝ → ℝ) (l : ℝ) : ℝ :=
  (p.growth 0 * growing p φ l 0 + p.growth 1 * growing p φ l 1) *
      (p.tubulin - p.count * l) / (p.halfSaturation + p.tubulin - p.count * l) -
    (p.shrink 0 * (1 - growing p φ l 0) + p.shrink 1 * (1 - growing p φ l 1)) *
      ψ (l / (p.shrink 0 * Real.log 2))

private lemma balance_strictAnti (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (hhalf : 0 < p.halfSaturation)
    (hgrowth : ∀ i, 0 < p.growth i) (hshrink : ∀ i, 0 < p.shrink i)
    (hrescue : ∀ i, 0 < p.rescue i) (hminimum : 0 < p.minimumCatastrophe)
    (hstrength : 0 ≤ p.strength) (hφmono : MonotoneOn φ (Ici 0))
    (hψmono : StrictMonoOn ψ (Ici 0)) (hψrange : ∀ u ∈ Ici 0, ψ u ∈ Icc 0 1) :
    StrictAntiOn (balance p φ ψ) (Icc 0 (p.tubulin / p.count)) := by
  intro a ha b hb hab
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hlog : 0 < p.shrink 0 * Real.log 2 :=
    mul_pos (hshrink 0) (Real.log_pos (by norm_num))
  have hfree (l : ℝ) (hl : l ≤ p.tubulin / p.count) :
      0 ≤ p.tubulin - p.count * l := by
    have := (le_div_iff₀ hn).mp hl
    nlinarith
  have hden (l : ℝ) (hl : l ≤ p.tubulin / p.count) :
      0 < p.halfSaturation + p.tubulin - p.count * l := by
    linarith [hfree l hl]
  have hga (i : Fin 2) := growing_mem p φ hrescue hminimum a i
  have hgb (i : Fin 2) := growing_mem p φ hrescue hminimum b i
  have hg (i : Fin 2) : growing p φ b i ≤ growing p φ a i :=
    growing_anti p φ hrescue hminimum hstrength hφmono i ha.1 hb.1 hab.le
  let A := fun l => p.growth 0 * growing p φ l 0 + p.growth 1 * growing p φ l 1
  let B := fun l => p.shrink 0 * (1 - growing p φ l 0) +
    p.shrink 1 * (1 - growing p φ l 1)
  let q := fun l => (p.tubulin - p.count * l) /
    (p.halfSaturation + p.tubulin - p.count * l)
  have hA : A b ≤ A a := add_le_add
    (mul_le_mul_of_nonneg_left (hg 0) (hgrowth 0).le)
    (mul_le_mul_of_nonneg_left (hg 1) (hgrowth 1).le)
  have hAa : 0 ≤ A a := add_nonneg (mul_pos (hgrowth 0) (hga 0).1).le
    (mul_pos (hgrowth 1) (hga 1).1).le
  have hB : B a ≤ B b := add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (hg 0) 1) (hshrink 0).le)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (hg 1) 1) (hshrink 1).le)
  have hBa : 0 < B a := add_pos
    (mul_pos (hshrink 0) (sub_pos.mpr (hga 0).2))
    (mul_pos (hshrink 1) (sub_pos.mpr (hga 1).2))
  have hq : q b ≤ q a := by
    apply (div_le_div_iff₀ (hden b hb.2) (hden a ha.2)).mpr
    have hmul : (p.count : ℝ) * a ≤ p.count * b :=
      mul_le_mul_of_nonneg_left hab.le hn.le
    nlinarith
  have hqb : 0 ≤ q b := div_nonneg (hfree b hb.2) (hden b hb.2).le
  have hψa : 0 ≤ ψ (a / (p.shrink 0 * Real.log 2)) :=
    (hψrange _ (div_nonneg ha.1 hlog.le)).1
  have hψ : ψ (a / (p.shrink 0 * Real.log 2)) <
      ψ (b / (p.shrink 0 * Real.log 2)) :=
    hψmono (div_nonneg ha.1 hlog.le) (div_nonneg hb.1 hlog.le)
      ((div_lt_div_iff_of_pos_right hlog).mpr hab)
  have hfirst : A b * q b ≤ A a * q a :=
    mul_le_mul hA hq hqb hAa
  have hsecond : B a * ψ (a / (p.shrink 0 * Real.log 2)) <
      B b * ψ (b / (p.shrink 0 * Real.log 2)) := by
    calc
      B a * ψ (a / (p.shrink 0 * Real.log 2)) <
          B a * ψ (b / (p.shrink 0 * Real.log 2)) :=
        mul_lt_mul_of_pos_left hψ hBa
      _ ≤ B b * ψ (b / (p.shrink 0 * Real.log 2)) :=
        mul_le_mul_of_nonneg_right hB (hψa.trans hψ.le)
  dsimp [A, B, q] at hfirst hsecond
  dsimp [balance]
  rw [mul_div_assoc, mul_div_assoc]
  linarith

private lemma field_at_growing (p : Parameters) (φ ψ : ℝ → ℝ)
    (hrescue : ∀ i, 0 < p.rescue i) (hminimum : 0 < p.minimumCatastrophe)
    (l : ℝ) (hl : 0 ≤ l) :
    field p φ ψ (l, growing p φ l) = (balance p φ ψ l, 0) := by
  apply Prod.ext
  · simp only [field, balance, max_eq_left hl]
  · funext i
    simpa only [field, max_eq_left hl, Pi.zero_apply, rate] using
      growing_stationary p φ hrescue hminimum l i

private lemma balance_continuous (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (hhalf : 0 < p.halfSaturation)
    (hrescue : ∀ i, 0 < p.rescue i) (hminimum : 0 < p.minimumCatastrophe)
    (hφ : ContinuousOn φ (Ici 0)) (hψ : ContinuousOn ψ (Ici 0))
    (hshrink : ∀ i, 0 < p.shrink i) :
    ContinuousOn (balance p φ ψ) (Icc 0 (p.tubulin / p.count)) := by
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hlog : 0 < p.shrink 0 * Real.log 2 :=
    mul_pos (hshrink 0) (Real.log_pos (by norm_num))
  have hc (i : Fin 2) : ContinuousOn (fun l => rate p φ l i) (Ici 0) :=
    continuousOn_const.sup (continuousOn_const.add (continuousOn_const.mul hφ))
  have hg (i : Fin 2) : ContinuousOn (fun l => growing p φ l i) (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add (hc i))
      (fun l _ => (add_pos (hrescue i) (rate_pos p φ hminimum l i)).ne')
  have hg' (i : Fin 2) : ContinuousOn (fun l => growing p φ l i)
      (Icc 0 (p.tubulin / p.count)) := (hg i).mono Icc_subset_Ici_self
  have hq : ContinuousOn (fun l : ℝ => (p.tubulin - p.count * l) /
      (p.halfSaturation + p.tubulin - p.count * l)) (Icc 0 (p.tubulin / p.count)) := by
    apply (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    intro l hl
    have := (le_div_iff₀ hn).mp hl.2
    have hd : 0 < p.halfSaturation + p.tubulin - p.count * l := by nlinarith
    exact hd.ne'
  have hψ' : ContinuousOn (fun l => ψ (l / (p.shrink 0 * Real.log 2)))
      (Icc 0 (p.tubulin / p.count)) :=
    hψ.comp (continuousOn_id.div_const _) (fun l hl => div_nonneg hl.1 hlog.le)
  have hA : ContinuousOn (fun l => p.growth 0 * growing p φ l 0 +
      p.growth 1 * growing p φ l 1) (Icc 0 (p.tubulin / p.count)) :=
    (continuousOn_const.mul (hg' 0)).add (continuousOn_const.mul (hg' 1))
  have hB : ContinuousOn (fun l => p.shrink 0 * (1 - growing p φ l 0) +
      p.shrink 1 * (1 - growing p φ l 1)) (Icc 0 (p.tubulin / p.count)) :=
    (continuousOn_const.mul (continuousOn_const.sub (hg' 0))).add
      (continuousOn_const.mul (continuousOn_const.sub (hg' 1)))
  apply ((hA.mul hq).sub (hB.mul hψ')).congr
  intro l _
  simp only [balance, Pi.mul_apply, Pi.sub_apply, mul_div_assoc]

private lemma balance_zero_pos (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (htubulin : (p.count : ℝ) < p.tubulin)
    (hhalf : 0 < p.halfSaturation) (hgrowth : ∀ i, 0 < p.growth i)
    (hrescue : ∀ i, 0 < p.rescue i) (hminimum : 0 < p.minimumCatastrophe)
    (hψzero : ψ 0 = 0) : 0 < balance p φ ψ 0 := by
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hT : 0 < p.tubulin := hn.trans htubulin
  simp only [balance, mul_zero, sub_zero, zero_div, hψzero]
  exact div_pos (mul_pos
    (add_pos (mul_pos (hgrowth 0) (growing_mem p φ hrescue hminimum 0 0).1)
      (mul_pos (hgrowth 1) (growing_mem p φ hrescue hminimum 0 1).1)) hT)
    (add_pos hhalf hT)

private lemma balance_upper_neg (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (htubulin : (p.count : ℝ) < p.tubulin)
    (hshrink : ∀ i, 0 < p.shrink i) (hrescue : ∀ i, 0 < p.rescue i)
    (hminimum : 0 < p.minimumCatastrophe) (hψmono : StrictMonoOn ψ (Ici 0))
    (hψzero : ψ 0 = 0) : balance p φ ψ (p.tubulin / p.count) < 0 := by
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hL : 0 < p.tubulin / p.count := div_pos (hn.trans htubulin) hn
  have hlog : 0 < p.shrink 0 * Real.log 2 :=
    mul_pos (hshrink 0) (Real.log_pos (by norm_num))
  have harg : 0 < (p.tubulin / p.count) / (p.shrink 0 * Real.log 2) := div_pos hL hlog
  have hψ : 0 < ψ ((p.tubulin / p.count) / (p.shrink 0 * Real.log 2)) := by
    simpa only [hψzero] using hψmono (mem_Ici.mpr le_rfl) harg.le harg
  have hcancel : (p.count : ℝ) * (p.tubulin / p.count) = p.tubulin :=
    mul_div_cancel₀ _ hn.ne'
  simp only [balance, hcancel, sub_self, mul_zero, zero_div, zero_sub]
  exact neg_neg_of_pos (mul_pos
    (add_pos
      (mul_pos (hshrink 0) (sub_pos.mpr
        (growing_mem p φ hrescue hminimum (p.tubulin / p.count) 0).2))
      (mul_pos (hshrink 1) (sub_pos.mpr
        (growing_mem p φ hrescue hminimum (p.tubulin / p.count) 1).2))) hψ)

private lemma unique_equilibrium (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (htubulin : (p.count : ℝ) < p.tubulin)
    (hhalf : 0 < p.halfSaturation) (hgrowth : ∀ i, 0 < p.growth i)
    (hshrink : ∀ i, 0 < p.shrink i) (hrescue : ∀ i, 0 < p.rescue i)
    (hminimum : 0 < p.minimumCatastrophe) (hstrength : 0 ≤ p.strength)
    (hφcontinuous : ContinuousOn φ (Ici 0)) (hφmono : MonotoneOn φ (Ici 0))
    (hψcontinuous : ContinuousOn ψ (Ici 0)) (hψmono : StrictMonoOn ψ (Ici 0))
    (hψrange : ∀ u ∈ Ici 0, ψ u ∈ Icc 0 1) (hψzero : ψ 0 = 0) :
    ∃! x : ℝ × (Fin 2 → ℝ), x ∈ stateSpace p ∧ field p φ ψ x = 0 := by
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hL : 0 < p.tubulin / p.count := div_pos (hn.trans htubulin) hn
  have hz := balance_zero_pos p φ ψ hcount htubulin hhalf hgrowth hrescue hminimum hψzero
  have hu := balance_upper_neg p φ ψ hcount htubulin hshrink hrescue hminimum hψmono hψzero
  have hc := balance_continuous p φ ψ hcount hhalf hrescue hminimum
    hφcontinuous hψcontinuous hshrink
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc' hL.le hc ⟨hu.le, hz.le⟩
  have he' : balance p φ ψ l = 0 := he
  have hl0 : 0 < l := by
    apply lt_of_le_of_ne hl.1
    intro h
    subst l
    exact hz.ne' he'
  have hlL : l < p.tubulin / p.count := by
    apply lt_of_le_of_ne hl.2
    intro h
    rw [h] at he'
    exact hu.ne he'
  have hfield := field_at_growing p φ ψ hrescue hminimum l hl.1
  refine ⟨(l, growing p φ l), ⟨⟨⟨hl0, hlL⟩, growing_mem p φ hrescue hminimum l⟩,
    ?_⟩, ?_⟩
  · simpa only [he', Prod.zero_eq_mk] using hfield
  intro x hx
  have hxg : x.2 = growing p φ x.1 := by
    funext i
    have hi := congrArg (fun y : ℝ × (Fin 2 → ℝ) => y.2 i) hx.2
    simp only [field, Pi.zero_apply, Prod.snd_zero, max_eq_left hx.1.1.1.le] at hi
    exact stationary_growing p φ hrescue hminimum x.1 (x.2 i) i hi
  have hxl : balance p φ ψ x.1 = 0 := by
    have hxfield := field_at_growing p φ ψ hrescue hminimum x.1 hx.1.1.1.le
    have hxpair : x = (x.1, growing p φ x.1) := Prod.ext rfl hxg
    rw [← hxpair, hx.2] at hxfield
    exact (congrArg Prod.fst hxfield).symm
  have hanti := balance_strictAnti p φ ψ hcount hhalf hgrowth hshrink hrescue hminimum
    hstrength hφmono hψmono hψrange
  have hlen : x.1 = l := hanti.injOn ⟨hx.1.1.1.le, hx.1.1.2.le⟩ hl (hxl.trans he'.symm)
  exact Prod.ext hlen (hxg.trans (congrArg (growing p φ) hlen))

private lemma locallyLipschitz_clamp (f : ℝ → ℝ) (a : ℝ)
    (hf : LocallyLipschitzOn (Ici a) f) : LocallyLipschitz (fun u => f (max u a)) :=
  hf.restrict.comp (((LipschitzWith.id.max_const a).subtype_mk
    (fun u => le_max_right u a)).locallyLipschitz)

private lemma locallyLipschitz_mul
    (f g : (ℝ × (Fin 2 → ℝ)) → ℝ) (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x * g x) :=
  (ContDiff.locallyLipschitz (contDiff_fst.mul contDiff_snd :
    ContDiff ℝ 1 (fun x : ℝ × ℝ => x.1 * x.2))).comp (hf.prodMk hg)

private noncomputable def safeField (p : Parameters) (φ ψ : ℝ → ℝ)
    (x : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) :=
  ((p.growth 0 * x.2 0 + p.growth 1 * x.2 1) *
      (p.tubulin - p.count * x.1) /
        max (p.halfSaturation + p.tubulin - p.count * x.1) (p.halfSaturation / 2) -
    (p.shrink 0 * (1 - x.2 0) + p.shrink 1 * (1 - x.2 1)) *
      ψ (max x.1 0 / (p.shrink 0 * Real.log 2)),
    fun i => (1 - x.2 i) * p.rescue i - x.2 i *
      max p.minimumCatastrophe (p.catastrophe i + p.strength * φ (max x.1 0)))

private lemma safeField_lip (p : Parameters) (φ ψ : ℝ → ℝ)
    (hhalf : 0 < p.halfSaturation) (hshrink : ∀ i, 0 < p.shrink i)
    (hφ : LocallyLipschitzOn (Ici 0) φ) (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) :
    LocallyLipschitz (safeField p φ ψ) := by
  have hx : LocallyLipschitz (fun x : ℝ × (Fin 2 → ℝ) => x.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hg (i : Fin 2) : LocallyLipschitz (fun x : ℝ × (Fin 2 → ℝ) => x.2 i) :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp
      LipschitzWith.prod_snd.locallyLipschitz
  have hc (a : ℝ) : LocallyLipschitz (fun _ : ℝ × (Fin 2 → ℝ) => a) :=
    LocallyLipschitz.const a
  have hfree : LocallyLipschitz (fun x : ℝ × (Fin 2 → ℝ) => p.tubulin - p.count * x.1) :=
    (hc _).sub (locallyLipschitz_mul _ _ (hc _) hx)
  have hden : LocallyLipschitz
      (fun x : ℝ × (Fin 2 → ℝ) => p.halfSaturation + p.tubulin - p.count * x.1) :=
    (hc _).sub (locallyLipschitz_mul _ _ (hc _) hx)
  have hinv : LocallyLipschitzOn (Ici (p.halfSaturation / 2)) (fun u : ℝ => u⁻¹) :=
    (contDiffOn_id.inv (fun u hu => (lt_of_lt_of_le (half_pos hhalf) hu).ne')).locallyLipschitzOn
      (convex_Ici _)
  have hdeninv := (locallyLipschitz_clamp _ _ hinv).comp hden
  have hlog : 0 < p.shrink 0 * Real.log 2 :=
    mul_pos (hshrink 0) (Real.log_pos (by norm_num))
  have harg := ((ContinuousLinearMap.id ℝ ℝ).smulRight
    ((p.shrink 0 * Real.log 2)⁻¹)).lipschitzWith.comp
      ((LipschitzWith.prod_fst (α := ℝ) (β := Fin 2 → ℝ)).max_const 0)
  have hψ' := (hψ.locallyLipschitzOn (convex_Ici _)).restrict.comp
    ((harg.subtype_mk (fun x => by
      change 0 ≤ max x.1 0 * (p.shrink 0 * Real.log 2)⁻¹
      exact mul_nonneg (le_max_right x.1 0) (inv_nonneg.mpr hlog.le))).locallyLipschitz)
  have hφ' := (locallyLipschitz_clamp φ 0 hφ).comp hx
  have hr (i : Fin 2) : LocallyLipschitz (fun x : ℝ × (Fin 2 → ℝ) =>
      (1 - x.2 i) * p.rescue i - x.2 i *
        max p.minimumCatastrophe (p.catastrophe i + p.strength * φ (max x.1 0))) := by
    have hmax : LocallyLipschitz (fun x : ℝ × (Fin 2 → ℝ) =>
        max p.minimumCatastrophe (p.catastrophe i + p.strength * φ (max x.1 0))) :=
      lipschitzWith_max.locallyLipschitz.comp
        ((hc _).prodMk ((hc _).add (locallyLipschitz_mul _ _ (hc _) hφ')))
    exact (locallyLipschitz_mul _ _ ((hc _).sub (hg i)) (hc _)).sub
      (locallyLipschitz_mul _ _ (hg i) hmax)
  have hfractions := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearMap
    |>.lipschitzWith.locallyLipschitz.comp ((hr 0).prodMk (hr 1))
  have hA := (locallyLipschitz_mul _ _ (hc (p.growth 0)) (hg 0)).add
    (locallyLipschitz_mul _ _ (hc (p.growth 1)) (hg 1))
  have hB := (locallyLipschitz_mul _ _ (hc (p.shrink 0)) ((hc 1).sub (hg 0))).add
    (locallyLipschitz_mul _ _ (hc (p.shrink 1)) ((hc 1).sub (hg 1)))
  have hlength := (locallyLipschitz_mul _ _
    (locallyLipschitz_mul _ _ hA hfree) hdeninv).sub (locallyLipschitz_mul _ _ hB hψ')
  convert hlength.prodMk hfractions using 1
  funext x
  apply Prod.ext
  · simp [safeField, div_eq_mul_inv, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  · funext i
    fin_cases i <;> rfl

private lemma scalar_nonneg {u v : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn u (Icc a b))
    (hd : ∀ s ∈ Ico a b, HasDerivWithinAt u (v s) (Ici s) s)
    (ha : 0 ≤ u a) (hv : ∀ s ∈ Ico a b, u s ≤ 0 → 0 ≤ v s) :
    ∀ t ∈ Icc a b, 0 ≤ u t := by
  intro t ht
  by_contra h
  have hut : u t < 0 := lt_of_not_ge h
  have hab : 0 < b - a + 1 := by linarith [ht.1, ht.2]
  let ε := -u t / (2 * (b - a + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hut) (mul_pos (by norm_num) hab)
  have heq : ε * (2 * (b - a + 1)) = -u t := div_mul_cancel₀ _ (by positivity)
  have hh := image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun s => -u s - ε * (s - a + 1)) (f' := fun s => -v s - ε)
    (a := a) (b := b) (B := fun _ => 0) (B' := fun _ => 0)
    (hc.neg.sub (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).add
      continuousOn_const)))
    (fun s hs => by
      simpa only [Pi.neg_def, Pi.sub_def, Pi.mul_apply, id_eq, mul_one] using
        (hd s hs).neg.sub ((((hasDerivWithinAt_id s (Ici s)).sub_const a).add_const 1).const_mul ε))
    (by simp only [sub_self, zero_add]; linarith)
    continuousOn_const (fun s _ => hasDerivWithinAt_const s (Ici s) 0) (by
      intro s hs he
      have hu : u s ≤ 0 := by nlinarith [mul_nonneg hε.le (by linarith [hs.1] : 0 ≤ s - a + 1)]
      have := hv s hs hu
      linarith) ht
  have hsmall : ε * (t - a + 1) ≤ ε * (b - a + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [ht.2]) hε.le
  nlinarith

private lemma curve_length {p : Parameters} {φ ψ : ℝ → ℝ}
    {x : ℝ → ℝ × (Fin 2 → ℝ)} {a b t : ℝ}
    (hx : IsIntegralCurveOn x (fun _ => field p φ ψ) (Icc a b)) (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun s => (x s).1) (field p φ ψ (x t)).1 (Ici t) t := by
  have hd := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
    (hx t (Ico_subset_Icc_self ht))
  exact hd.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

private lemma curve_fraction {p : Parameters} {φ ψ : ℝ → ℝ}
    {x : ℝ → ℝ × (Fin 2 → ℝ)} {a b t : ℝ}
    (hx : IsIntegralCurveOn x (fun _ => field p φ ψ) (Icc a b)) (ht : t ∈ Ico a b)
    (i : Fin 2) :
    HasDerivWithinAt (fun s => (x s).2 i) ((field p φ ψ (x t)).2 i) (Ici t) t := by
  have hd := ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t
      (hx t (Ico_subset_Icc_self ht))
  exact hd.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

private lemma fractions_invariant (p : Parameters) (φ ψ : ℝ → ℝ)
    (hrescue : ∀ i, 0 < p.rescue i) (hminimum : 0 < p.minimumCatastrophe)
    {a b : ℝ} {x : ℝ → ℝ × (Fin 2 → ℝ)}
    (hx : IsIntegralCurveOn x (fun _ => field p φ ψ) (Icc a b))
    (hx₀ : ∀ i, (x a).2 i ∈ Icc 0 1) : ∀ t ∈ Icc a b, ∀ i, (x t).2 i ∈ Icc 0 1 := by
  intro t ht i
  have hc : ContinuousOn (fun s => (x s).2 i) (Icc a b) :=
    ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn hx.continuousOn))
  constructor
  · apply scalar_nonneg hc (fun s hs => curve_fraction hx hs i) (hx₀ i).1 _ t ht
    intro s _ hs
    change 0 ≤ (1 - (x s).2 i) * p.rescue i - (x s).2 i *
      max p.minimumCatastrophe (p.catastrophe i + p.strength * φ (max (x s).1 0))
    exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg hs
      (hminimum.le.trans (le_max_left _ _)))
      (mul_nonneg (by linarith) (hrescue i).le))
  · have hh := scalar_nonneg (continuousOn_const.sub hc)
      (fun s hs => (curve_fraction hx hs i).const_sub 1) (sub_nonneg.mpr (hx₀ i).2) (by
        intro s _ hs
        have hg : 1 ≤ (x s).2 i := sub_nonpos.mp hs
        change 0 ≤ -((1 - (x s).2 i) * p.rescue i - (x s).2 i *
          max p.minimumCatastrophe (p.catastrophe i + p.strength * φ (max (x s).1 0)))
        apply neg_nonneg.mpr
        exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hg) (hrescue i).le)
          (mul_nonneg (by linarith) (hminimum.le.trans (le_max_left _ _))))) t ht
    exact sub_nonneg.mp hh

private lemma length_invariant (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (htubulin : (p.count : ℝ) < p.tubulin)
    (hhalf : 0 < p.halfSaturation) (hgrowth : ∀ i, 0 < p.growth i)
    (hshrink : ∀ i, 0 < p.shrink i) (hrescue : ∀ i, 0 < p.rescue i)
    (hminimum : 0 < p.minimumCatastrophe)
    (hψrange : ∀ u ∈ Ici 0, ψ u ∈ Icc 0 1) (hψzero : ψ 0 = 0)
    {b : ℝ} {x : ℝ → ℝ × (Fin 2 → ℝ)}
    (hx : IsIntegralCurveOn x (fun _ => field p φ ψ) (Icc 0 b))
    (hx₀ : (x 0).1 ∈ Icc 0 (p.tubulin / p.count))
    (hxg : ∀ i, (x 0).2 i ∈ Icc 0 1) :
    ∀ t ∈ Icc 0 b, (x t).1 ∈ Icc 0 (p.tubulin / p.count) := by
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hT : 0 < p.tubulin := hn.trans htubulin
  have hlog : 0 < p.shrink 0 * Real.log 2 :=
    mul_pos (hshrink 0) (Real.log_pos (by norm_num))
  have hg := fractions_invariant p φ ψ hrescue hminimum hx hxg
  have hc := hx.continuousOn.fst
  have hlower : ∀ t ∈ Icc 0 b, 0 ≤ (x t).1 := by
    apply scalar_nonneg hc (fun t ht => curve_length hx ht) hx₀.1
    intro t ht hl
    have hfree : 0 ≤ p.tubulin - p.count * (x t).1 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hn.le hl]
    have hd : 0 < p.halfSaturation + p.tubulin - p.count * (x t).1 := by linarith
    simp only [field, max_eq_right hl, zero_div, hψzero, mul_zero, sub_zero]
    exact div_nonneg (mul_nonneg
      (add_nonneg (mul_nonneg (hgrowth 0).le (hg t (Ico_subset_Icc_self ht) 0).1)
        (mul_nonneg (hgrowth 1).le (hg t (Ico_subset_Icc_self ht) 1).1)) hfree) hd.le
  let S : Set ℝ := {t | (x t).1 ≤ p.tubulin / p.count}
  have hS : IsClosed (S ∩ Icc 0 b) := by
    convert hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic : IsClosed (Iic (p.tubulin / p.count))) using 1
    ext t
    simp only [S, mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, and_comm]
  have hupper : Icc 0 b ⊆ S := by
    apply hS.Icc_subset_of_forall_mem_nhdsWithin hx₀.2
    intro t ht
    have hmargin : 0 < p.halfSaturation / (2 * p.count) := div_pos hhalf (by positivity)
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp
      (hc t ⟨ht.2.1, ht.2.2.le⟩) _ hmargin
    let c := min b (t + δ / 2)
    have htc : t < c := lt_min ht.2.2 (by linarith)
    have hcb : c ≤ b := min_le_left _ _
    have hsub : Icc t c ⊆ Icc 0 b := Icc_subset_Icc ht.2.1 hcb
    have hden : ∀ s ∈ Icc t c,
        0 < p.halfSaturation + p.tubulin - p.count * (x s).1 := by
      intro s hs
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have hsδ : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
        linarith
      have hclose := hnear (hsub hs) hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hclose
      have hbound : (x s).1 < p.tubulin / p.count + p.halfSaturation / (2 * p.count) := by
        have hxt : (x t).1 ≤ p.tubulin / p.count := ht.1
        linarith [hclose.1]
      have hmul := mul_lt_mul_of_pos_right hbound hn
      have heq : (p.tubulin / p.count + p.halfSaturation / (2 * p.count)) * p.count =
          p.tubulin + p.halfSaturation / 2 := by field_simp [hn.ne']
      rw [heq] at hmul
      linarith
    have hbar := scalar_nonneg (continuousOn_const.sub (hc.mono hsub))
      (fun s hs => (curve_length (hx.mono hsub) hs).const_sub (p.tubulin / p.count))
      (sub_nonneg.mpr ht.1) (by
        intro s hs hu
        have hlen : p.tubulin / p.count ≤ (x s).1 := sub_nonpos.mp hu
        have hfree : p.tubulin - p.count * (x s).1 ≤ 0 := by
          have := (div_le_iff₀ hn).mp hlen
          nlinarith
        have hAs : 0 ≤ p.growth 0 * (x s).2 0 + p.growth 1 * (x s).2 1 :=
          add_nonneg (mul_nonneg (hgrowth 0).le (hg s (hsub (Ico_subset_Icc_self hs)) 0).1)
            (mul_nonneg (hgrowth 1).le (hg s (hsub (Ico_subset_Icc_self hs)) 1).1)
        have hBs : 0 ≤ p.shrink 0 * (1 - (x s).2 0) + p.shrink 1 * (1 - (x s).2 1) :=
          add_nonneg
            (mul_nonneg (hshrink 0).le (sub_nonneg.mpr (hg s (hsub (Ico_subset_Icc_self hs)) 0).2))
            (mul_nonneg (hshrink 1).le (sub_nonneg.mpr (hg s (hsub (Ico_subset_Icc_self hs)) 1).2))
        have hψs := (hψrange (max (x s).1 0 / (p.shrink 0 * Real.log 2))
          (div_nonneg (le_max_right _ _) hlog.le)).1
        apply neg_nonneg.mpr
        change _ / _ - _ * _ ≤ 0
        exact sub_nonpos.mpr (le_trans
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hAs hfree)
            (hden s (Ico_subset_Icc_self hs)).le) (mul_nonneg hBs hψs)))
    apply Filter.mem_of_superset (Ioo_mem_nhdsGT htc)
    intro s hs
    exact sub_nonneg.mp (hbar s (Ioo_subset_Icc_self hs))
  intro t ht
  exact ⟨hlower t ht, hupper ht⟩

private lemma box_invariant (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (htubulin : (p.count : ℝ) < p.tubulin)
    (hhalf : 0 < p.halfSaturation) (hgrowth : ∀ i, 0 < p.growth i)
    (hshrink : ∀ i, 0 < p.shrink i) (hrescue : ∀ i, 0 < p.rescue i)
    (hminimum : 0 < p.minimumCatastrophe)
    (hψrange : ∀ u ∈ Ici 0, ψ u ∈ Icc 0 1) (hψzero : ψ 0 = 0) :
    ∀ b : ℝ, 0 ≤ b → ∀ x : ℝ → ℝ × (Fin 2 → ℝ),
      IsIntegralCurveOn x (fun _ => field p φ ψ) (Icc 0 b) →
      x 0 ∈ closure (stateSpace p) → ∀ t ∈ Icc 0 b, x t ∈ closure (stateSpace p) := by
  intro b _hb x hx hx₀
  rw [closure_stateSpace p hcount htubulin] at hx₀ ⊢
  intro t ht
  exact ⟨length_invariant p φ ψ hcount htubulin hhalf hgrowth hshrink hrescue hminimum
    hψrange hψzero hx hx₀.1 hx₀.2 t ht,
    fractions_invariant p φ ψ hrescue hminimum hx hx₀.2 t ht⟩

private lemma safeField_eq (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (hhalf : 0 < p.halfSaturation)
    (x : ℝ × (Fin 2 → ℝ)) (hx : x.1 ≤ p.tubulin / p.count) :
    safeField p φ ψ x = field p φ ψ x := by
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hbound := (le_div_iff₀ hn).mp hx
  have hd : p.halfSaturation / 2 ≤ p.halfSaturation + p.tubulin - p.count * x.1 := by
    nlinarith
  simp only [safeField, field, max_eq_left hd]

private lemma forward_solution (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (htubulin : (p.count : ℝ) < p.tubulin)
    (hhalf : 0 < p.halfSaturation) (hgrowth : ∀ i, 0 < p.growth i)
    (hshrink : ∀ i, 0 < p.shrink i) (hrescue : ∀ i, 0 < p.rescue i)
    (hminimum : 0 < p.minimumCatastrophe)
    (hφ : LocallyLipschitzOn (Ici 0) φ) (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    (hψrange : ∀ u ∈ Ici 0, ψ u ∈ Icc 0 1) (hψzero : ψ 0 = 0)
    (x₀ : ℝ × (Fin 2 → ℝ)) (hx₀ : x₀ ∈ stateSpace p) :
    ∃ x : ℝ → ℝ × (Fin 2 → ℝ), x 0 = x₀ ∧
      IsIntegralCurveOn x (fun _ => field p φ ψ) (Ici 0) ∧
      ∀ t ∈ Ici 0, x t ∈ closure (stateSpace p) := by
  let e : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] (Fin 3 → ℝ) := Fin.consEquivL ℝ (fun _ => ℝ)
  let lo : Fin 3 → ℝ := fun _ => 0
  let hi : Fin 3 → ℝ := Fin.cons (p.tubulin / p.count) (fun _ => 1)
  let F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => e (safeField p φ ψ (e.symm y))
  have hn : (0 : ℝ) < p.count := Nat.cast_pos.mpr hcount
  have hL : 0 < p.tubulin / p.count := div_pos (hn.trans htubulin) hn
  have hlohi : lo ≤ hi := by
    intro i
    refine Fin.cases hL.le (fun _ => zero_le_one) i
  have hbox (y : Fin 3 → ℝ) (hy : y ∈ Icc lo hi) :
      (e.symm y).1 ∈ Icc 0 (p.tubulin / p.count) ∧
      ∀ i, (e.symm y).2 i ∈ Icc 0 1 := by
    exact ⟨⟨hy.1 0, hy.2 0⟩, fun i => ⟨hy.1 i.succ, hy.2 i.succ⟩⟩
  have hF : LocallyLipschitz F :=
    e.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
      ((safeField_lip p φ ψ hhalf hshrink hφ hψ).comp
        e.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz)
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hin : ∀ y ∈ Icc lo hi, ∀ i,
      (y i = lo i → 0 ≤ F y i) ∧ (y i = hi i → F y i ≤ 0) := by
    intro y hy i
    have hybox := hbox y hy
    have heq := safeField_eq p φ ψ hcount hhalf (e.symm y) hybox.1.2
    refine Fin.cases ?_ (fun j => ?_) i
    · constructor
      · intro h
        change (e.symm y).1 = 0 at h
        change 0 ≤ (safeField p φ ψ (e.symm y)).1
        rw [heq]
        have hxpair : e.symm y = (0, (e.symm y).2) := Prod.ext h rfl
        rw [hxpair]
        exact field_length_lower p φ ψ hcount htubulin hhalf hgrowth hψzero _ hybox.2
      · intro h
        change (e.symm y).1 = p.tubulin / p.count at h
        change (safeField p φ ψ (e.symm y)).1 ≤ 0
        rw [heq]
        have hxpair : e.symm y = (p.tubulin / p.count, (e.symm y).2) := Prod.ext h rfl
        rw [hxpair]
        exact field_length_upper p φ ψ hcount hshrink hψrange _ hybox.2
    · constructor
      · intro h
        change (e.symm y).2 j = 0 at h
        change 0 ≤ (safeField p φ ψ (e.symm y)).2 j
        rw [heq]
        exact field_fraction_lower p φ ψ hrescue _ j h
      · intro h
        change (e.symm y).2 j = 1 at h
        change (safeField p φ ψ (e.symm y)).2 j ≤ 0
        rw [heq]
        exact field_fraction_upper p φ ψ hminimum _ j h
  have hxbox : e x₀ ∈ Icc lo hi := by
    constructor <;> intro i
    · exact Fin.cases hx₀.1.1.le (fun j => (hx₀.2 j).1.le) i
    · exact Fin.cases hx₀.1.2.le (fun j => (hx₀.2 j).2.le) i
  obtain ⟨z, hz₀, hzbox, hz⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    hlohi hK hin 0 hxbox
  refine ⟨fun t => e.symm (z t), ?_, ?_, ?_⟩
  · simp only [hz₀, e.symm_apply_apply]
  · intro t ht
    have hd := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hz t ht)
    have heq := safeField_eq p φ ψ hcount hhalf (e.symm (z t)) (hbox _ (hzbox t ht)).1.2
    simpa only [ContinuousLinearEquiv.coe_coe, Function.comp_def, F, e.symm_apply_apply, heq]
      using hd.hasDerivWithinAt (s := Ici 0)
  · intro t ht
    rw [closure_stateSpace p hcount htubulin]
    exact hbox _ (hzbox t ht)

/-- The mean-field microtubule model has a unique global forward solution for
each interior initial state, its closed physical box is forward invariant
(also for boundary initial states and solutions on finite time intervals),
and it has exactly one interior equilibrium.

The parameters satisfy `0 < count`, `count < tubulin` (the source's `T̃ > N ℓ₀` with `ℓ₀ = 1`),
`0 < halfSaturation`, `0 < growth i`, `0 < shrink i` and `0 < rescue i` for both ends,
`rescue 0 = 1`, `0 < minimumCatastrophe < catastrophe i` for both ends, and `0 ≤ strength`.

The shape function `φ` is continuous and non-decreasing, and locally Lipschitz on [0, ∞), with
`φ 0 = -1`, `φ 1 = 0`, and derivative `1` at `1`. The remaining assumptions on `φ` and `ψ` are those
of Definitions 2.1 and 3.1. Here “increasing” for `ψ` is read strictly, as in the positive-shrinkage
argument of Proposition 3.3. The local Lipschitz condition on `φ` is an assumption of this
statement; Definition 2.1 does not include it. No Weibull specialization is imposed.

Sources: Anna C. Nelson, Melissa M. Rolls, Maria-Veronica Ciocanel, Scott A.
McKinley, “Minimal Mechanisms of Microtubule Length Regulation in Living
Cells”, Bulletin of Mathematical Biology 86 (2024), 58,
https://doi.org/10.1007/s11538-024-01279-z; arXiv:2310.13666, Definitions 2.1,
3.1 and 3.2 and Proposition 3.3, https://doi.org/10.48550/arXiv.2310.13666. -/
public theorem exists_unique_global_solution_and_equilibrium
    (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (htubulin : (p.count : ℝ) < p.tubulin)
    (hhalfSaturation : 0 < p.halfSaturation)
    (hgrowth : ∀ i, 0 < p.growth i) (hshrink : ∀ i, 0 < p.shrink i)
    (hrescue : ∀ i, 0 < p.rescue i) (hrescuePlus : p.rescue 0 = 1)
    (hminimum : 0 < p.minimumCatastrophe)
    (hcatastrophe : ∀ i, p.minimumCatastrophe < p.catastrophe i)
    (hstrength : 0 ≤ p.strength)
    (hφcontinuous : ContinuousOn φ (Ici 0)) (hφmono : MonotoneOn φ (Ici 0))
    (hφzero : φ 0 = -1) (hφone : φ 1 = 0) (hφderiv : HasDerivAt φ 1 1)
    (hφlip : LocallyLipschitzOn (Ici 0) φ)
    (hψsmooth : ContDiffOn ℝ 1 ψ (Ici 0)) (hψmono : StrictMonoOn ψ (Ici 0))
    (hψrange : ∀ u ∈ Ici 0, ψ u ∈ Icc 0 1) (hψzero : ψ 0 = 0)
    (hψlimit : Tendsto ψ atTop (𝓝 1)) :
    (∀ x₀ ∈ stateSpace p, ∃ x : ℝ → ℝ × (Fin 2 → ℝ),
      x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ => field p φ ψ) (Ici 0) ∧
      ∀ y : ℝ → ℝ × (Fin 2 → ℝ), y 0 = x₀ →
        IsIntegralCurveOn y (fun _ => field p φ ψ) (Ici 0) → EqOn y x (Ici 0)) ∧
    (∀ b : ℝ, 0 ≤ b → ∀ x : ℝ → ℝ × (Fin 2 → ℝ),
      IsIntegralCurveOn x (fun _ => field p φ ψ) (Icc 0 b) →
      x 0 ∈ closure (stateSpace p) → ∀ t ∈ Icc 0 b, x t ∈ closure (stateSpace p)) ∧
    (∃! x : ℝ × (Fin 2 → ℝ), x ∈ stateSpace p ∧ field p φ ψ x = 0)
    := by
  have _ := hrescuePlus
  have _ := hcatastrophe
  have _ := hφzero
  have _ := hφone
  have _ := hφderiv
  have _ := hψlimit
  have hInv := box_invariant p φ ψ hcount htubulin hhalfSaturation hgrowth hshrink hrescue
    hminimum hψrange hψzero
  refine ⟨?_, hInv, unique_equilibrium p φ ψ hcount htubulin hhalfSaturation hgrowth hshrink
    hrescue hminimum hstrength hφcontinuous hφmono hψsmooth.continuousOn hψmono hψrange hψzero⟩
  intro x₀ hx₀
  obtain ⟨x, hxinit, hx, hxbox⟩ := forward_solution p φ ψ hcount htubulin hhalfSaturation
    hgrowth hshrink hrescue hminimum hφlip hψsmooth hψrange hψzero x₀ hx₀
  refine ⟨x, hxinit, hx, ?_⟩
  intro y hyinit hy t ht
  have hybox := hInv t ht y (hy.mono Icc_subset_Ici_self) (by
    rw [hyinit]
    exact subset_closure hx₀)
  have hxc : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono Icc_subset_Ici_self
  have hyc : ContinuousOn y (Icc 0 t) := hy.continuousOn.mono Icc_subset_Ici_self
  let S := x '' Icc 0 t ∪ y '' Icc 0 t
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hxc).union (isCompact_Icc.image_of_continuousOn hyc)
  obtain ⟨K, hK⟩ := (safeField_lip p φ ψ hhalfSaturation hshrink hφlip hψsmooth)
    |>.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  have hEq : ∀ z ∈ S, safeField p φ ψ z = field p φ ψ z := by
    intro z hz
    have hzbox : z ∈ closure (stateSpace p) := by
      rcases hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact hxbox s hs.1
      · exact hybox s hs
    rw [closure_stateSpace p hcount htubulin] at hzbox
    exact safeField_eq p φ ψ hcount hhalfSaturation z hzbox.1.2
  have hField : LipschitzOnWith K (field p φ ψ) S := by
    intro z hz w hw
    rw [← hEq z hz, ← hEq w hw]
    exact hK hz hw
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field p φ ψ) (s := fun _ => S)
    (fun _ _ => hField) hyc
    (fun s hs => (hy s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs => Or.inr ⟨s, Ico_subset_Icc_self hs, rfl⟩) hxc
    (fun s hs => (hx s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs => Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩)
    (hyinit.trans hxinit.symm) ⟨ht, le_rfl⟩

end WantedExt.Biology.MicrotubuleLengthWanted
