/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.Approximation.UniversalApproximation

/-! # Quasi-static approximation by single-layer recurrent neural chemical reaction networks

The executive coordinates share one bank of hidden units. The uniform approximation is for the
reduced field, not for trajectories of the full system. A separate boundary result records an
obstruction to exact confinement in the same closed box.
-/

@[expose] public section

open scoped BigOperators NNReal Topology
open Set Filter

namespace RecurrentNeuralCRN

/-- The chemical activation is $\sigma_\gamma(z)=(z+\sqrt{z^2+4\gamma})/2$.
It is defined here for all real $\gamma,z$. Lean's `Real.sqrt` returns zero on negative arguments;
in the paper's model $\gamma>0$, so the radicand is strictly positive.

Sources:
Dack, Qureshi, Ouldridge and Plesa, *Recurrent neural chemical reaction networks that approximate
arbitrary dynamics*, arXiv:2406.03456v2, equation (4). -/
noncomputable def activation (γ z : ℝ) : ℝ := (z + √(z ^ 2 + 4 * γ)) / 2

private theorem activation_root {γ : ℝ} (hγ : 0 < γ) (z : ℝ) :
    activation γ z * (activation γ z - z) = γ := by
  unfold activation
  have h := Real.sq_sqrt (show 0 ≤ z ^ 2 + 4 * γ by positivity)
  nlinarith only [h]

private theorem activation_nonpoly {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ p : Polynomial ℝ, ∀ t, activation γ t = p.eval t := by
  rintro ⟨p, hp⟩
  have hprod : p * (p - Polynomial.X) = Polynomial.C γ := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ← hp t] using activation_root hγ t
  have hn : p * (p - Polynomial.X) ≠ 0 := by
    rw [hprod, ne_eq, Polynomial.C_eq_zero]
    exact hγ.ne'
  obtain ⟨hp₀, hq₀⟩ := mul_ne_zero_iff.mp hn
  have hd := congrArg Polynomial.natDegree hprod
  rw [Polynomial.natDegree_mul hp₀ hq₀, Polynomial.natDegree_C] at hd
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, p = Polynomial.C c :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
  simp only [Polynomial.eval_C] at hp
  have h₀ := activation_root hγ 0
  have h₁ := activation_root hγ 1
  rw [hp 0] at h₀
  rw [hp 1] at h₁
  have hc : c = 0 := by nlinarith
  rw [hc] at h₀
  linarith

/-- For $n$ executive coordinates and $m$ hidden units the reduced field at $x$ has coordinate
$g_i(x)=\beta_i+x_i\sum_j\alpha_{ij}\sigma_\gamma(\langle w_j,x\rangle+b_j)$, using real
output weights, input vectors and biases. The basal rates are nonnegative. The formula permits
any real $\gamma$; the approximation theorem assumes $\gamma>0$.

Sources:
Dack, Qureshi, Ouldridge and Plesa, *Recurrent neural chemical reaction networks that approximate
arbitrary dynamics*, arXiv:2406.03456v2, equation (15). -/
noncomputable def reducedField {n m : ℕ} (β : Fin n → ℝ≥0) (γ : ℝ)
    (α : Fin n → Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  β i + x i * ∑ j, α i j * activation γ (inner ℝ (w j) x + b j)

/-- On any compact set $K$ of strictly positive executive coordinates, fix nonnegative basal
rates $\beta$, positive $\gamma$ and a target field $f$ Lipschitz on $K$. For every $\varepsilon>0$
and every sufficiently large width $M$, one shared collection of $M$ input vectors and biases,
with coordinate-specific output weights, gives $|g_i(x)-f_i(x)|\le\varepsilon$ for every $x\in K$
and every coordinate $i$. The paper states the compact-product case; the extension to arbitrary
positive compact sets is derived here.

Sources:
Dack, Qureshi, Ouldridge and Plesa, *Recurrent neural chemical reaction networks that approximate
arbitrary dynamics*, arXiv:2406.03456v2, Theorem A.1(i), equations (15), (16), and (18). -/
theorem exists_quasiStaticApproximation {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hpos : ∀ x ∈ K, ∀ i, 0 < x i) (β : Fin n → ℝ≥0)
    {γ : ℝ} (hγ : 0 < γ) {f : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ M ≥ m₀, ∃ (α : Fin n → Fin M → ℝ) (w : Fin M → EuclideanSpace ℝ (Fin n))
      (b : Fin M → ℝ), ∀ x ∈ K, ∀ i, |reducedField β γ α w b x i - f x i| ≤ ε := by
  classical
  have hσ : Continuous (activation γ) := by unfold activation; fun_prop
  have one (i : Fin n) : ∃ (m : ℕ) (c : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n))
      (b : Fin m → ℝ), ∀ x ∈ K,
      |(β i : ℝ) + x i * ∑ j, c j * activation γ (inner ℝ (w j) x + b j) - f x i| ≤ ε := by
    have hxcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) := by fun_prop
    obtain ⟨B, hB⟩ := hK.bddAbove_image hxcont.continuousOn
    let D : ℝ := max B 0 + 1
    have hD : 0 < D := by dsimp [D]; positivity
    have hh : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (f x i - β i) / x i) K :=
      (((continuous_apply i).comp_continuousOn hf.continuousOn).sub continuousOn_const).div
        hxcont.continuousOn (fun x hx ↦ (hpos x hx i).ne')
    obtain ⟨m, c, w, b, hnet⟩ := MetaMathlibExt.universal_approximation hK hσ
      (activation_nonpoly hγ) hh (div_pos hε hD)
    refine ⟨m, c, w, b, fun x hx ↦ ?_⟩
    have hxi := hpos x hx i
    have hxD : |x i| ≤ D := by
      rw [abs_of_pos hxi]
      have hb : x i ≤ B := hB ⟨x, hx, rfl⟩
      dsimp [D]
      linarith [le_max_left B 0]
    let s := ∑ j, c j * activation γ (inner ℝ (w j) x + b j)
    change |(β i : ℝ) + x i * s - f x i| ≤ ε
    calc
      _ = |x i| * |(f x i - β i) / x i - s| := by
        rw [← abs_mul, abs_sub_comm]
        congr 1
        field_simp [hxi.ne']
        ring
      _ ≤ D * (ε / D) := mul_le_mul hxD (hnet x hx).le (abs_nonneg _) hD.le
      _ = ε := by field_simp
  choose m c w b herr using one
  let S := (i : Fin n) × Fin (m i)
  refine ⟨Fintype.card S, fun M hM ↦ ?_⟩
  let P := S ⊕ Fin (M - Fintype.card S)
  let e : Fin M ≃ P := Fintype.equivOfCardEq (by
    change Fintype.card (Fin M) = Fintype.card (S ⊕ Fin (M - Fintype.card S))
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
    omega)
  let A (i : Fin n) : P → ℝ := Sum.elim (fun s : S ↦ if s.1 = i then c s.1 s.2 else 0) (fun _ ↦ 0)
  let W : P → EuclideanSpace ℝ (Fin n) := Sum.elim (fun s : S ↦ w s.1 s.2) (fun _ ↦ 0)
  let B : P → ℝ := Sum.elim (fun s : S ↦ b s.1 s.2) (fun _ ↦ 0)
  refine ⟨fun i j ↦ A i (e j), fun j ↦ W (e j), fun j ↦ B (e j), fun x hx i ↦ ?_⟩
  let v (s : P) := A i s * activation γ (inner ℝ (W s) x + B s)
  have hv : ∑ s, v s = ∑ j, c i j * activation γ (inner ℝ (w i j) x + b i j) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [v, A, W, B, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · simp
  unfold reducedField
  change |(β i : ℝ) + x i * (∑ j, v (e j)) - f x i| ≤ ε
  rw [e.sum_comp v, hv]
  exact herr i x hx

/-- With one executive coordinate initially $2$, basal rate $1$, and every hidden concentration
initially zero, no trajectory satisfying the executive equation even at time zero stays in
$[1,2]$ throughout $[0,1]$, regardless of the width and the output weights. The time derivative
at zero need only be the right derivative within $[0,1]$.

Sources:
Derived here from Dack, Qureshi, Ouldridge and Plesa, *Recurrent neural chemical reaction
networks that approximate arbitrary dynamics*, arXiv:2406.03456v2, equation (6). -/
theorem not_confined_of_zero_initial_hidden {M : ℕ} (α : Fin M → ℝ)
    {x : ℝ → ℝ} {y : ℝ → Fin M → ℝ} (hx : x 0 = 2) (hy : ∀ j, y 0 j = 0)
    (hd : HasDerivWithinAt x (1 + x 0 * ∑ j, α j * y 0 j) (Icc 0 1) 0) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Icc 1 2 := by
  intro hin
  have hder : HasDerivWithinAt x 1 (Icc 0 1) 0 := by simpa [hy] using hd
  have ha := uniqueDiffWithinAt_iff_accPt.mp (uniqueDiffOn_Icc_zero_one 0 (by simp))
  have : (𝓝[Icc (0 : ℝ) 1 \ {0}] 0).NeBot := accPt_principal_iff_nhdsWithin.mp ha
  have hle : (1 : ℝ) ≤ 0 := by
    apply le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hder)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by simpa only [hx] using (hin t ht.1).2))
      (sub_nonneg.mpr ht.1.1)
  norm_num at hle

end RecurrentNeuralCRN
