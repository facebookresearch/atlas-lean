/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Synaptic balancing in recurrent rate networks

For a finite network with positive relaxation time and a scalar activation homogeneous of
degree one under positive scalings, a fixed positive diagonal change of hidden coordinates
transports solutions on a closed time interval and leaves their readouts unchanged. The
coordinate change is fixed throughout the neural trajectory, not a change of neural time.

For nonnegative edge coefficients and a positive real power, the sum of power-law costs
of the rescaled recurrent weights is convex in the logarithmic coordinates. At a given
configuration, equality of incoming and outgoing costs at each neuron characterizes a global
minimum on this orbit; the characterization does not assert that a minimum exists.

## Reference

* C. H. Stock, S. E. Harvey, S. A. Ocko and S. Ganguli, *Synaptic balancing*, PLoS Comput.
  Biol. (2022), Eqs. (1)–(5), (12)–(17), (21)–(23), and S1 Appendix, §§1–2.
  <https://doi.org/10.1371/journal.pcbi.1010418>
-/

namespace Domains.Biology.Neuroscience.SynapticBalancing

open Matrix Set

/-- Real weights of a rate network with `m` inputs, `n` hidden units and `o` readouts.
The recurrent entry in row `i`, column `j` sends activity from `j` to `i`. -/
public structure Weights (m n o : ℕ) where
  /-- Input-to-hidden weights. -/
  input : Matrix (Fin n) (Fin m) ℝ
  /-- Hidden-to-hidden weights. -/
  recurrent : Matrix (Fin n) (Fin n) ℝ
  /-- Hidden-to-output weights. -/
  output : Matrix (Fin o) (Fin n) ℝ

/-- Positive diagonal matrix with logarithmic gains `h`. -/
@[expose] public noncomputable def gain {n : ℕ} (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (Real.exp ∘ h)

/-- Fixed change of hidden coordinates: inverse gains on receiving rows, gains on sending
columns. The input coordinates and the readout coordinates do not change. -/
@[expose] public noncomputable def Weights.rescale {m n o : ℕ} (W : Weights m n o) (h : Fin n → ℝ) :
    Weights m n o :=
  ⟨gain (-h) * W.input, gain (-h) * W.recurrent * gain h, W.output * gain h⟩

/-- Rate field for scalar activation `φ`, hidden activity `x`, and instantaneous input `u`,
before division by the relaxation time. -/
@[expose] public noncomputable def Weights.field {m n o : ℕ} (W : Weights m n o) (φ : ℝ → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  -x + W.recurrent *ᵥ (φ ∘ x) + W.input *ᵥ u

/-- A zero-initial solution for relaxation time `τ > 0` on `[0,T]`, with `T > 0` and
prescribed input `u`. At both endpoints the derivative is taken within the interval. -/
@[expose] public def Weights.IsSolution {m n o : ℕ} (W : Weights m n o) (φ : ℝ → ℝ)
    (τ T : {r : ℝ // 0 < r}) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  x 0 = 0 ∧ ∀ t ∈ Icc 0 T.val, HasDerivWithinAt x (τ.val⁻¹ • W.field φ (x t) (u t))
    (Icc 0 T.val) t

private theorem gain_apply {n : ℕ} (h x : Fin n → ℝ) (i : Fin n) :
    (gain h *ᵥ x) i = Real.exp (h i) * x i := mulVec_diagonal ..

private theorem gain_cancel {n : ℕ} (h : Fin n → ℝ) : gain h * gain (-h) = 1 := by
  rw [gain, gain, diagonal_mul_diagonal]
  simp [Real.exp_neg]

private theorem rescale_cancel {m n o : ℕ} (W : Weights m n o) (h : Fin n → ℝ) :
    (W.rescale h).rescale (-h) = W := by
  cases W
  simp [Weights.rescale, ← Matrix.mul_assoc, gain_cancel]
  simp [Matrix.mul_assoc, gain_cancel]

private theorem field_rescale {m n o : ℕ} (W : Weights m n o) (h : Fin n → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ a > 0, ∀ z, φ (a * z) = a * φ z) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (W.rescale h).field φ (gain (-h) *ᵥ x) u = gain (-h) *ᵥ W.field φ x u := by
  have act : φ ∘ (gain (-h) *ᵥ x) = gain (-h) *ᵥ (φ ∘ x) := by
    funext i
    simp only [Function.comp_apply, gain_apply, hφ _ (Real.exp_pos _)]
  simp only [Weights.field, Weights.rescale, act, mulVec_add, mulVec_neg, mulVec_mulVec,
    Matrix.mul_assoc, gain_cancel, Matrix.mul_one]

private theorem gain_deriv {n : ℕ} (h : Fin n → ℝ) {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun r ↦ gain h *ᵥ x r) (gain h *ᵥ v) s t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  simpa only [gain_apply] using ((hasDerivWithinAt_pi.mp hx i).const_mul (Real.exp (h i)))

private theorem transport {m n o : ℕ} (W : Weights m n o) (h : Fin n → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ a > 0, ∀ z, φ (a * z) = a * φ z) {τ T u x} (hx : W.IsSolution φ τ T u x) :
    (W.rescale h).IsSolution φ τ T u (fun r ↦ gain (-h) *ᵥ x r) := by
  refine ⟨by simp [hx.1], fun t ht ↦ ?_⟩
  rw [field_rescale W h hφ, ← mulVec_smul]
  exact gain_deriv _ (hx.2 t ht)

/-- With positive time scale and horizon, fixed logarithmic gains and a scalar activation
homogeneous of degree one under positive scalings, inverse diagonal scaling bijects the
zero-initial solutions for any common input. The inverse uses the opposite logarithmic gains. -/
public noncomputable def solutionEquiv {m n o : ℕ} (W : Weights m n o) (h : Fin n → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ a > 0, ∀ z, φ (a * z) = a * φ z) (τ T : {r : ℝ // 0 < r}) (u : ℝ → Fin m → ℝ) :
    {x // W.IsSolution φ τ T u x} ≃ {x // (W.rescale h).IsSolution φ τ T u x} where
  toFun x := ⟨_, transport W h hφ x.property⟩
  invFun y := ⟨fun r ↦ gain h *ᵥ y.val r, by
    simpa only [neg_neg, rescale_cancel] using transport (W.rescale h) (-h) hφ y.property⟩
  left_inv x := Subtype.ext (funext fun t ↦ by simp only [mulVec_mulVec, gain_cancel, one_mulVec])
  right_inv y := Subtype.ext (funext fun t ↦ by
    have inv := gain_cancel (-h)
    rw [neg_neg] at inv
    simp only [mulVec_mulVec, inv, one_mulVec])

/-- The image of a zero-initial solution under a fixed rescaling is the original trajectory
multiplied by the inverse diagonal gain, for any input, positive time scale and horizon,
and degree-one positively homogeneous activation. -/
public theorem solutionEquiv_apply {m n o : ℕ} (W : Weights m n o) (h : Fin n → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ a > 0, ∀ z, φ (a * z) = a * φ z) (τ T u) (x : {x // W.IsSolution φ τ T u x})
    (t : ℝ) : (solutionEquiv W h hφ τ T u x).val t = gain (-h) *ᵥ x.val t := by
  unfold solutionEquiv
  rfl

/-- For a fixed rescaling, the inverse solution correspondence multiplies hidden activity
by the forward diagonal gain. It uses the same input and positive time parameters and requires
only positive degree-one homogeneity of the scalar activation. -/
public theorem solutionEquiv_symm_apply {m n o : ℕ} (W : Weights m n o) (h : Fin n → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ a > 0, ∀ z, φ (a * z) = a * φ z) (τ T u)
    (y : {y // (W.rescale h).IsSolution φ τ T u y}) (t : ℝ) :
    ((solutionEquiv W h hφ τ T u).symm y).val t = gain h *ᵥ y.val t := by
  unfold solutionEquiv
  rfl

/-- For a fixed rescaling, each matched pair of solutions with a common input, positive time
scale and horizon, and degree-one positively homogeneous activation has identical readout. -/
public theorem solutionEquiv_readout {m n o : ℕ} (W : Weights m n o) (h : Fin n → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ a > 0, ∀ z, φ (a * z) = a * φ z) (τ T u) (x : {x // W.IsSolution φ τ T u x})
    (t : ℝ) : (W.rescale h).output *ᵥ (solutionEquiv W h hφ τ T u x).val t =
      W.output *ᵥ x.val t := by
  rw [solutionEquiv_apply W h hφ τ T u x t]
  simp only [Weights.rescale, mulVec_mulVec, Matrix.mul_assoc, gain_cancel, Matrix.mul_one]

section Cost

/-- Power-law cost on edge `j → i`, calculated from the recurrent weight after rescaling.
Synaptic costs use nonnegative `α` and positive `p`; the formula itself is real-valued. -/
@[expose] public noncomputable def edgeCost {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (h : Fin n → ℝ) (i j : Fin n) : ℝ :=
  α i j * |(gain (-h) * J * gain h) i j| ^ p

/-- The total power-law cost of all recurrent weights on the logarithmic scaling orbit.
Nonnegative coefficients and a positive exponent give the synaptic cost model. -/
@[expose] public noncomputable def totalCost {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (h : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, edgeCost J α p h i j

/-- Incoming minus outgoing power-law cost at each neuron (postsynaptic row convention). -/
@[expose] public noncomputable def imbalance {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (h : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, edgeCost J α p h i j) - ∑ j, edgeCost J α p h j i

/-- The edge cost from the rescaled recurrent matrix is its original coefficient times
an exponential of the log-gain difference, including for zero or negative recurrent weights. -/
public theorem edgeCost_eq {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (h : Fin n → ℝ) (i j : Fin n) :
    edgeCost J α p h i j = α i j * |J i j| ^ p * Real.exp (p * (h j - h i)) := by
  simp only [edgeCost, gain, mul_diagonal, diagonal_mul, Function.comp_apply, Pi.neg_apply]
  rw [show Real.exp (-h i) * J i j * Real.exp (h j) = J i j * Real.exp (h j - h i) by
    rw [sub_eq_add_neg, Real.exp_add]; ring]
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.mul_rpow (abs_nonneg _) (Real.exp_nonneg _),
    ← Real.exp_mul, mul_comm (h j - h i) p, mul_assoc]

/-- Total imbalance vanishes at every logarithmic configuration: every edge cost occurs in
one incoming sum and one outgoing sum. -/
public theorem sum_imbalance {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (h : Fin n → ℝ) : ∑ i, imbalance J α p h i = 0 := by
  simp only [imbalance, Finset.sum_sub_distrib, sub_eq_zero]
  exact Finset.sum_comm

private theorem collect_edges {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (h v : Fin n → ℝ) :
    (∑ i, ∑ j, edgeCost J α p h i j * (p * (v j - v i))) =
      -p * ∑ i, imbalance J α p h i * v i := by
  let c := edgeCost J α p h
  change (∑ i, ∑ j, c i j * (p * (v j - v i))) =
    -p * ∑ i, ((∑ j, c i j) - ∑ j, c j i) * v i
  simp_rw [show ∀ i j, c i j * (p * (v j - v i)) = p * (c i j * v j - c i j * v i) by
    intros; ring]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j ↦ c i j * v j)]
  ring

/-- Along any path with derivative `v` within a time set, the derivative of the actual
orbit cost is the pairing of `v` with minus the exponent times the imbalance. -/
public theorem totalCost_hasDerivWithinAt {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    {h : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {s : Set ℝ} {t : ℝ} (dh : HasDerivWithinAt h v s t) :
    HasDerivWithinAt (fun r ↦ totalCost J α p (h r))
      (-p * ∑ i, imbalance J α p (h t) i * v i) s t := by
  rw [← collect_edges]
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro j _
  simp only [edgeCost_eq, mul_assoc]
  have d := (((hasDerivWithinAt_pi.mp dh j).sub (hasDerivWithinAt_pi.mp dh i)).const_mul p).exp
  simpa only [Pi.sub_apply, mul_assoc] using d.const_mul (α i j * |J i j| ^ p)

/-- On any supplied balancing path, the cost derivative is minus the exponent times the sum
of squared imbalances. For positive exponent this gives dissipation, also at time endpoints. -/
public theorem balancing_dissipation {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    {h : ℝ → Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (dh : HasDerivWithinAt h (imbalance J α p (h t)) s t) :
    HasDerivWithinAt (fun r ↦ totalCost J α p (h r))
      (-p * ∑ i, (imbalance J α p (h t) i) ^ 2) s t := by
  simpa only [sq] using totalCost_hasDerivWithinAt J α p dh

/-- Along a supplied solution of the balancing equation on a nontrivial closed interval,
the sum of the logarithmic gains at any time equals its initial value. -/
public theorem balancing_sum_eq {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    {a b : ℝ} (hab : a < b) {h : ℝ → Fin n → ℝ}
    (dh : ∀ r ∈ Icc a b, HasDerivWithinAt h (imbalance J α p (h r)) (Icc a b) r)
    {t : ℝ} (ht : t ∈ Icc a b) : ∑ i, h t i = ∑ i, h a i := by
  let f := fun r ↦ ∑ i, h r i
  have df (r) (hr : r ∈ Icc a b) : HasDerivWithinAt f 0 (Icc a b) r := by
    rw [← sum_imbalance J α p (h r)]
    exact HasDerivWithinAt.fun_sum fun i _ ↦ hasDerivWithinAt_pi.mp (dh r hr) i
  apply (convex_Icc a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun r hr ↦ (df r hr).differentiableWithinAt) _ ht (left_mem_Icc.mpr hab.le)
  intro r hr
  rw [← toSpanSingleton_derivWithin, (df r hr).derivWithin (uniqueDiffOn_Icc hab r hr)]
  simp

/-- Nonnegative coefficients make the power-law cost convex in the logarithmic gains:
each rescaled edge contributes a nonnegative multiple of an exponential of a linear form. -/
public theorem convexOn_totalCost {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (hα : ∀ i j, 0 ≤ α i j) :
    ConvexOn ℝ univ (totalCost J α p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [totalCost, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  let c := α i j * |J i j| ^ p
  have hc : 0 ≤ c := mul_nonneg (hα i j) (Real.rpow_nonneg (abs_nonneg _) _)
  have bound := convexOn_exp.2 (x := p * (x j - x i)) (y := p * (y j - y i))
    (mem_univ _) (mem_univ _) ha hb hab
  simp only [edgeCost_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  convert mul_le_mul_of_nonneg_left bound hc using 1 <;> dsimp [c] <;> ring_nf

private theorem along_segment {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (x y : Fin n → ℝ) :
    HasDerivAt (totalCost J α p ∘ AffineMap.lineMap (k := ℝ) x y)
      (-p * ∑ i, imbalance J α p x i * (y - x) i) 0 := by
  have d := totalCost_hasDerivWithinAt J α p
    (AffineMap.hasDerivWithinAt_lineMap (a := x) (b := y) (s := univ) (x := (0 : ℝ)))
  simpa only [hasDerivWithinAt_univ, AffineMap.lineMap_apply_zero, Function.comp_def] using d

/-- Varying the log gain of neuron `i` at unit speed gives a cost derivative of the
exponent times the difference (outgoing cost minus incoming cost), at the original configuration. -/
public theorem coordinate_cost_derivative {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (totalCost J α p ∘ AffineMap.lineMap (k := ℝ) x (x + Pi.single i 1))
      (-p * imbalance J α p x i) 0 := by
  have d := along_segment J α p x (x + Pi.single i 1)
  rw [add_sub_cancel_left] at d
  simpa [Pi.single_apply, mul_ite] using d

/-- For nonnegative edge coefficients and a positive real exponent, costs balance at every
neuron exactly when this logarithmic configuration globally minimizes the total cost over
all diagonal rescalings. This is a test at a given configuration, not an existence result. -/
public theorem balanced_iff_minimizes {n : ℕ} (J α : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (hα : ∀ i j, 0 ≤ α i j) (hp : 0 < p) (x : Fin n → ℝ) :
    (∀ i, imbalance J α p x i = 0) ↔ ∀ y, totalCost J α p x ≤ totalCost J α p y := by
  constructor
  · intro hz y
    have hc := (convexOn_totalCost J α p hα).comp_affineMap (AffineMap.lineMap (k := ℝ) x y)
    have bd := hc.le_slope_of_hasDerivAt (x := 0) (y := 1) (mem_univ _) (mem_univ _)
      zero_lt_one (along_segment J α p x y)
    simpa [hz, slope_def_field] using bd
  · intro hmin i
    let y := x + Pi.single i (1 : ℝ)
    have hm : IsLocalMin (totalCost J α p ∘ AffineMap.lineMap (k := ℝ) x y) 0 := by
      apply Filter.Eventually.of_forall
      intro r
      simpa only [Function.comp_apply, AffineMap.lineMap_apply_zero] using
        hmin (AffineMap.lineMap (k := ℝ) x y r)
    simpa [hp.ne'] using hm.hasDerivAt_eq_zero (coordinate_cost_derivative J α p x i)

end Cost

end Domains.Biology.Neuroscience.SynapticBalancing
