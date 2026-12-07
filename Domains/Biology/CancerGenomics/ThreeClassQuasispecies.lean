/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Quasispecies
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Three-class quasispecies: equilibria and their linearizations

Castillo, Lázaro and Sardanyés, *Dynamics and bifurcations in a simple quasispecies model of
tumorigenesis*, [arXiv:1411.6531v1](https://arxiv.org/abs/1411.6531v1), §§2–3.
In the model, `f` gives three positive replication rates in inverse time, and `q, r ∈ (0,1)`
are the copying fidelities of classes 0 and 1. An offspring either stays in the parent's class
or passes to the next class. The class frequencies `x` are nonnegative and sum to one;
for these states, `Φ(x) = f ⬝ᵥ x` is the population mean fitness. On arbitrary real vectors,
`Φ` is a linear dilution coefficient. The characteristic polynomials describe linearizations,
not nonlinear stability or a bifurcation at a repeated or zero root.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.ThreeClassQuasispecies

open Matrix Polynomial
open MathlibExt.Biology.Dynamics.Quasispecies (masterField masterEquilibrium)

variable (f : Fin 3 → ℝ) (q r : ℝ)

local notation "A₀" => f 0 * q
local notation "A₁" => f 1 * r
local notation "A₂" => f 2
local notation "h₀" => (f 0 - A₀)
local notation "h₁" => (f 1 - A₁)

/-- The three-class production matrix, with parents in columns and offspring in rows.
It is defined for arbitrary real rates and fidelities; in the model the three rates are
positive and both fidelities are strictly between zero and one. -/
def production : Matrix (Fin 3) (Fin 3) ℝ := !![A₀, 0, 0; h₀, A₁, 0; 0, h₁, A₂]

/-- For arbitrary real fitnesses, fidelities and state `x`, the field is production minus
`Φ(x) • x`, with linear dilution coefficient `Φ(x) = f ⬝ᵥ x`. When `x` is nonnegative and
has sum one, `Φ(x)` is the population mean fitness. For such states, positive fitnesses and
both fidelities in `(0,1)`, the field gives the rates of change of the class frequencies. -/
def field (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (production f q r).mulVec x - (f ⬝ᵥ x) • x

private theorem components (x : Fin 3 → ℝ) : field f q r x =
    ![(A₀ - f ⬝ᵥ x) * x 0, h₀ * x 0 + (A₁ - f ⬝ᵥ x) * x 1,
      h₁ * x 1 + (A₂ - f ⬝ᵥ x) * x 2] := by
  funext i
  fin_cases i <;> simp [field, production, dotProduct, Fin.sum_univ_three] <;> ring

/-- For any real fitnesses, fidelities and state `x`, the sum of the field is
`Φ(x) * (1 - ∑ i, x i)`, where `Φ(x) = f ⬝ᵥ x` is the linear dilution coefficient.
Unit mass makes the field sum zero, even for signed coordinates. The population-mean
interpretation of `Φ(x)` requires nonnegative coordinates summing to one. -/
theorem sum_field (x : Fin 3 → ℝ) :
    ∑ i, field f q r x i = (f ⬝ᵥ x) * (1 - ∑ i, x i) := by
  rw [components]
  simp [Fin.sum_univ_three, dotProduct]
  ring

/-- The two-class candidate on the face where class 0 is absent. This real formula is
total (division by zero gives zero); for positive fitnesses and fidelities strictly in `(0,1)`,
it represents coexistence of classes 1 and 2 exactly when `f 2 < f 1 * r`. -/
def facePoint : Fin 3 → ℝ := ![0, (A₁ - A₂) / (f 1 - A₂), h₁ / (f 1 - A₂)]

/-- The unnormalized full-coexistence weights. They are polynomials for all real inputs;
for positive fitnesses and fidelities in `(0,1)` they are all positive when class 0's
retained rate exceeds both other diagonal rates. -/
def weights : Fin 3 → ℝ := ![(A₀ - A₁) * (A₀ - A₂), h₀ * (A₀ - A₂), h₀ * h₁]

/-- The candidate obtained by dividing each full-coexistence weight by their sum. At a
zero sum this is the zero vector by totalized division. With positive fitnesses and both
fidelities in `(0,1)`, it describes full coexistence when `f 0 * q > max (f 1 * r) (f 2)`. -/
def interiorPoint (i : Fin 3) : ℝ := weights f q r i / ∑ k, weights f q r k

/-- On the affine line `(0,u,1-u)` containing the class-1/class-2 face, the class-1 velocity
is class 2's rate times the single-master field with relative fitness `f 1 / f 2` and fidelity `r`,
provided `f 2 ≠ 0`.
The identity holds for arbitrary real `q,r,u` and does not require `u ∈ [0,1]`. -/
theorem face_field_eq_masterField (hc : f 2 ≠ 0) (u : ℝ) :
    field f q r ![0, u, 1 - u] 1 = f 2 * masterField (f 1 / f 2) r u := by
  rw [components]
  unfold masterField
  simp [dotProduct, Fin.sum_univ_three]
  field_simp

/-- If `0 < f 2 < f 1`, class 1's face formula equals the single-master equilibrium
at relative fitness `f 1 / f 2`, for any real fidelity `r`; positivity of that coordinate
is not asserted. -/
theorem facePoint_eq_masterEquilibrium (hc : 0 < f 2) (hfc : f 2 < f 1) :
    facePoint f r 1 = masterEquilibrium (f 1 / f 2) r := by
  simp [facePoint, masterEquilibrium]
  field_simp [hc.ne', sub_ne_zero.mpr hfc.ne']

private theorem stationary_iff (x : Fin 3 → ℝ) (mass : x 0 + x 1 + x 2 = 1) :
    field f q r x = 0 ↔ ∃ L : ℝ, (A₀ - L) * x 0 = 0 ∧
      h₀ * x 0 = (L - A₁) * x 1 ∧ h₁ * x 1 = (L - A₂) * x 2 := by
  rw [components]
  constructor
  · intro e
    refine ⟨f ⬝ᵥ x, congrFun e 0, ?_, ?_⟩
    · have h : h₀ * x 0 + (A₁ - f ⬝ᵥ x) * x 1 = 0 := congrFun e 1
      linarith
    · have h : h₁ * x 1 + (A₂ - f ⬝ᵥ x) * x 2 = 0 := congrFun e 2
      linarith
  · rintro ⟨L, u, v, w⟩
    have hL : f ⬝ᵥ x = L := by
      rw [dotProduct, Fin.sum_univ_three]
      linear_combination u + v + w + L * mass
    rw [hL]
    funext i
    fin_cases i
    · exact u
    · change h₀ * x 0 + (A₁ - L) * x 1 = 0
      linear_combination v
    · change h₁ * x 1 + (A₂ - L) * x 2 = 0
      linear_combination w

private theorem recover_weights {d e h j u v w : ℝ} (mass : u + v + w = 1)
    (p : h * u = d * v) (s : j * v = e * w) :
    u * (d*e + h*e + h*j) = d*e ∧ v * (d*e + h*e + h*j) = h*e ∧
      w * (d*e + h*e + h*j) = h*j := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination d * e * mass + (e+j) * p + d * s
  · linear_combination h * e * mass - e * p + h * s
  · linear_combination h * j * mass - j * p - (h+d) * s

private theorem pos_factors {a b u v : ℝ} (h : 0 < a) (hu : 0 < u) (hv : 0 ≤ v)
    (e : a * u = b * v) : 0 < b ∧ 0 < v := by
  have hh : 0 < b * v := e ▸ mul_pos h hu
  exact (mul_pos_iff.mp hh).resolve_right fun z ↦ hv.not_gt z.2

private theorem weights_pos (h : 0 < h₀) (j : 0 < h₁) (ab : A₁ < A₀) (ac : A₂ < A₀)
    (i : Fin 3) : 0 < weights f q r i := by
  fin_cases i
  · exact mul_pos (sub_pos.mpr ab) (sub_pos.mpr ac)
  · exact mul_pos h (sub_pos.mpr ac)
  · exact mul_pos h j

local notation "Δ₃" =>
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦
    (Convexity.StdSimplex.weights t : Fin 3 → ℝ))

private theorem mem_simplex (x : Fin 3 → ℝ) :
    x ∈ Δ₃ ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp

/-- If both forward productions are positive and `f 0 * q` exceeds both `f 1 * r` and `f 2`,
the sum of the full-coexistence weights is positive. -/
private theorem weights_sum_pos (h : 0 < h₀) (j : 0 < h₁) (ab : A₁ < A₀) (ac : A₂ < A₀) :
    0 < ∑ k, weights f q r k :=
  Finset.sum_pos (fun i _ ↦ weights_pos f q r h j ab ac i) Finset.univ_nonempty

private theorem interior_data (h : 0 < h₀) (j : 0 < h₁) (ab : A₁ < A₀) (ac : A₂ < A₀) :
    interiorPoint f q r ∈ Δ₃ ∧ field f q r (interiorPoint f q r) = 0 := by
  have hp := weights_pos f q r h j ab ac
  have hd := weights_sum_pos f q r h j ab ac
  have hm : ∑ i, interiorPoint f q r i = 1 := by
    simp only [interiorPoint, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hd.ne']
  rw [mem_simplex]
  refine ⟨⟨fun i ↦ (div_pos (hp i) hd).le, hm⟩, ?_⟩
  rw [stationary_iff f q r _ ((Fin.sum_univ_three (interiorPoint f q r)).symm.trans hm)]
  refine ⟨A₀, by simp, ?_, ?_⟩ <;>
    simp [interiorPoint, weights, Fin.sum_univ_three, ← mul_div_assoc] <;> ring

private theorem face_data (j : 0 < h₁) (bc : A₂ < A₁) :
    facePoint f r ∈ Δ₃ ∧ field f q r (facePoint f r) = 0 := by
  have hd : 0 < f 1 - A₂ := by linarith
  have mass : facePoint f r 0 + facePoint f r 1 + facePoint f r 2 = 1 := by
    simp [facePoint, ← add_div, hd.ne']
  rw [mem_simplex]
  refine ⟨⟨?_, (Fin.sum_univ_three _).trans mass⟩, ?_⟩
  · intro i
    fin_cases i
    · exact le_rfl
    · exact (div_pos (sub_pos.mpr bc) hd).le
    · exact (div_pos j hd).le
  · apply (stationary_iff f q r _ mass).2
    refine ⟨A₁, by simp [facePoint], by simp [facePoint], ?_⟩
    simp [facePoint]
    ring

private theorem identify_interior {x : Fin 3 → ℝ} (hm : x 0 + x 1 + x 2 = 1)
    (h : 0 < h₀) (j : 0 < h₁) (ab : A₁ < A₀) (ac : A₂ < A₀)
    (v : h₀ * x 0 = (A₀ - A₁) * x 1) (w : h₁ * x 1 = (A₀ - A₂) * x 2) :
    x = interiorPoint f q r := by
  obtain ⟨e₀, e₁, e₂⟩ := recover_weights hm v w
  funext i
  apply (eq_div_iff (weights_sum_pos f q r h j ab ac).ne').2
  rw [Fin.sum_univ_three]
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂

/-- For three strictly positive fitnesses and copying fidelities `q,r ∈ (0,1)`, a real
state is nonnegative, has mass one and has zero field exactly in the following cases:
the class-2 vertex; the class-1/class-2 face point when `f 1 * r > f 2`; or the normalized
interior weights when `f 0 * q` exceeds both `f 1 * r` and `f 2` strictly. These are all
equilibria, not a selection of a single attracting one. -/
theorem equilibrium_iff (hf : ∀ i, 0 < f i) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x : Fin 3 → ℝ) : x ∈ Δ₃ ∧ field f q r x = 0 ↔
      x = ![0, 0, 1] ∨ (A₂ < A₁ ∧ x = facePoint f r) ∨
      (A₁ < A₀ ∧ A₂ < A₀ ∧ x = interiorPoint f q r) := by
  have h : 0 < h₀ := sub_pos.mpr (mul_lt_of_lt_one_right (hf 0) hq.2)
  have j : 0 < h₁ := sub_pos.mpr (mul_lt_of_lt_one_right (hf 1) hr.2)
  constructor
  · rintro ⟨hx, eqn⟩
    obtain ⟨nonneg, mass⟩ := (mem_simplex x).1 hx
    rw [Fin.sum_univ_three] at mass
    obtain ⟨L, u, v, w⟩ := (stationary_iff f q r x mass).1 eqn
    by_cases x₀ : x 0 = 0
    · by_cases x₁ : x 1 = 0
      · left
        have x₂ : x 2 = 1 := by linarith
        funext i
        fin_cases i <;> assumption
      · have l : L = A₁ := by
          rw [x₀, mul_zero, eq_comm, mul_eq_zero] at v
          exact sub_eq_zero.mp (v.resolve_right x₁)
        subst L
        have bc := (pos_factors j (lt_of_le_of_ne (nonneg 1) (Ne.symm x₁)) (nonneg 2) w).1
        have hd : f 1 - A₂ ≠ 0 := by linarith
        refine Or.inr (Or.inl ⟨by linarith, ?_⟩)
        funext i
        fin_cases i
        · exact x₀
        · apply (eq_div_iff hd).2
          change x 1 * (f 1 - A₂) = A₁ - A₂
          linear_combination w + (A₁ - A₂) * (mass - x₀)
        · apply (eq_div_iff hd).2
          change x 2 * (f 1 - A₂) = h₁
          linear_combination -w + h₁ * (mass - x₀)
    · have l : A₀ = L := sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right x₀)
      subst L
      obtain ⟨ab, x₁⟩ := pos_factors h (lt_of_le_of_ne (nonneg 0) (Ne.symm x₀)) (nonneg 1) v
      have ac := (pos_factors j x₁ (nonneg 2) w).1
      exact Or.inr (Or.inr ⟨sub_pos.mp ab, sub_pos.mp ac,
        identify_interior f q r mass h j (sub_pos.mp ab) (sub_pos.mp ac) v w⟩)
  · rintro (rfl | ⟨bc, rfl⟩ | ⟨ab, ac, rfl⟩)
    · rw [mem_simplex, components]
      refine ⟨⟨?_, by simp [Fin.sum_univ_three]⟩, ?_⟩
      · intro i
        fin_cases i <;> norm_num
      · funext i
        fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
    · exact face_data f q r j bc
    · exact interior_data f q r h j ab ac

private theorem interior_positive (h : 0 < h₀) (j : 0 < h₁) (ab : A₁ < A₀) (ac : A₂ < A₀)
    (i : Fin 3) : 0 < interiorPoint f q r i := by
  exact div_pos (weights_pos f q r h j ab ac i) (weights_sum_pos f q r h j ab ac)

/-- With three positive fitnesses and both fidelities strictly between zero and one, a
unit-mass nonnegative equilibrium supported exactly on classes 1 and 2 exists if and only
if the class-1 retained rate exceeds the class-2 rate. In particular equality is excluded. -/
theorem face_exists_iff (hf : ∀ i, 0 < f i) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1) :
    (∃ x ∈ Δ₃, field f q r x = 0 ∧ x 0 = 0 ∧ 0 < x 1 ∧ 0 < x 2) ↔ A₂ < A₁ := by
  have h := sub_pos.mpr (mul_lt_of_lt_one_right (hf 0) hq.2)
  have j := sub_pos.mpr (mul_lt_of_lt_one_right (hf 1) hr.2)
  constructor
  · rintro ⟨x, mem, eqn, e, pos, _⟩
    rcases (equilibrium_iff f q r hf hq hr x).1 ⟨mem, eqn⟩ with rfl | ⟨bc, _⟩ | ⟨ab, ac, rfl⟩
    · exact False.elim (lt_irrefl 0 pos)
    · exact bc
    · exact False.elim ((interior_positive f q r h j ab ac 0).ne' e)
  · intro bc
    have d : 0 < f 1 - A₂ := by linarith
    obtain ⟨mem, eqn⟩ := face_data f q r j bc
    exact ⟨_, mem, eqn, rfl, div_pos (sub_pos.mpr bc) d, div_pos j d⟩

/-- With three positive fitnesses and copying fidelities strictly between zero and one,
a strictly positive equilibrium of mass one exists if and only if the class-0 retained rate
exceeds both other diagonal rates strictly, even when those two rates coincide. -/
theorem interior_exists_iff (hf : ∀ i, 0 < f i) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1) :
    (∃ x ∈ Δ₃, field f q r x = 0 ∧ ∀ i, 0 < x i) ↔ A₁ < A₀ ∧ A₂ < A₀ := by
  constructor
  · rintro ⟨x, mem, eqn, pos⟩
    rcases (equilibrium_iff f q r hf hq hr x).1 ⟨mem, eqn⟩ with rfl | ⟨_, rfl⟩ | ⟨ab, ac, _⟩
    · exact False.elim (lt_irrefl 0 (pos 0))
    · exact False.elim (lt_irrefl 0 (pos 0))
    · exact ⟨ab, ac⟩
  · rintro ⟨ab, ac⟩
    have h := sub_pos.mpr (mul_lt_of_lt_one_right (hf 0) hq.2)
    have j := sub_pos.mpr (mul_lt_of_lt_one_right (hf 1) hr.2)
    obtain ⟨mem, eqn⟩ := interior_data f q r h j ab ac
    exact ⟨_, mem, eqn, interior_positive f q r h j ab ac⟩

/-- The ambient Jacobian is the matrix of the Fréchet derivative of the three-class field
in the standard coordinate basis, at any real state and for arbitrary real parameters. -/
def jacobian (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (field f q r) x).toLinearMap

private theorem derivative_data (x : Fin 3 → ℝ) : DifferentiableAt ℝ (field f q r) x ∧
    jacobian f q r x = production f q r - (f ⬝ᵥ x) • 1 - vecMulVec x f := by
  let H := production f q r
  let D := LinearMap.toContinuousLinearMap H.mulVecLin
  let m : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ i, f i • ContinuousLinearMap.proj i
  have hm (v : Fin 3 → ℝ) : m v = f ⬝ᵥ v := by simp [m, dotProduct]
  have deriv := D.hasFDerivAt (x := x) |>.sub
    (m.hasFDerivAt.smul (hasFDerivAt_id x))
  have he : HasFDerivAt (field f q r)
      (D - (m x • ContinuousLinearMap.id ℝ _ + m.smulRight x)) x := by
    have hfun : field f q r = (⇑D - ⇑m • id) := by
      funext v
      change H.mulVec v - (f ⬝ᵥ v) • v = H.mulVec v - m v • v
      rw [hm]
    rw [hfun]
    exact deriv
  refine ⟨he.differentiableAt, ?_⟩
  rw [jacobian, he.fderiv]
  ext i k
  simp [LinearMap.toMatrix'_apply, D, H, hm, vecMulVec, dotProduct, Matrix.one_apply,
    Pi.single_apply, mul_ite]
  split_ifs <;> simp_all <;> ring

/-- For arbitrary real fitnesses, fidelities and state `x`, the Jacobian equals the production
matrix minus `Φ(x)` times the identity minus the outer product of `x` and `f`, where
`Φ(x) = f ⬝ᵥ x` is the linear dilution coefficient (equation (7) of arXiv:1411.6531v1). -/
theorem jacobian_eq (x : Fin 3 → ℝ) : jacobian f q r x =
    production f q r - (f ⬝ᵥ x) • 1 - vecMulVec x f := by
  exact (derivative_data f q r x).2

/-- For all real fitnesses, fidelities and states `x`, the Fréchet derivative is represented by
`H - Φ(x) I - x fᵀ`, where `H` is the production matrix and `Φ(x) = f ⬝ᵥ x` is the linear
dilution coefficient. No equilibrium, sign or normalization hypothesis is needed. -/
theorem field_hasFDerivAt (x : Fin 3 → ℝ) : HasFDerivAt (field f q r)
    (LinearMap.toContinuousLinearMap (Matrix.toLin'
      (production f q r - (f ⬝ᵥ x) • 1 - vecMulVec x f))) x := by
  rw [← jacobian_eq, jacobian, Matrix.toLin'_toMatrix']
  exact (derivative_data f q r x).1.hasFDerivAt

/-- At an arbitrary real state and arbitrary real parameters, take the first two output
coordinates of the ambient derivative on inputs `(u,v,-u-v)`. At unit mass this is the
matrix of the restriction to the mass-zero tangent plane in its first-two-coordinate chart. -/
def tangentMatrix (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i k ↦ jacobian f q r x i.castSucc k.castSucc - jacobian f q r x i.castSucc 2

/-- For any real parameters and any state `x` with coordinate sum one, the Jacobian multiplies
a perturbation's coordinate sum by `-Φ(x)`, where `Φ(x) = f ⬝ᵥ x` is the linear dilution
coefficient. No sign assumption is needed: the zero-sum tangent plane is invariant under the
derivative, and its quotient multiplier is `-Φ(x)`. This is not a statement about trajectories. -/
theorem sum_jacobian_mulVec (x v : Fin 3 → ℝ) (mass : ∑ i, x i = 1) :
    ∑ i, (jacobian f q r x).mulVec v i = -(f ⬝ᵥ x) * ∑ i, v i := by
  rw [jacobian_eq]
  rw [Fin.sum_univ_three] at mass
  simp [production, mulVec, dotProduct, Fin.sum_univ_three, vecMulVec, Matrix.one_apply]
  linear_combination -(f 0 * v 0 + f 1 * v 1 + f 2 * v 2) * mass

private theorem ambient_factor (J : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ)
    (cols : ∀ k, J 0 k + J 1 k + J 2 k = s) :
    J.charpoly = (X - C s) * Matrix.charpoly (Matrix.of fun i k : Fin 2 ↦
      J i.castSucc k.castSucc - J i.castSucc 2) := by
  apply Polynomial.funext
  intro t
  have e (k : Fin 3) : J 2 k = s - J 0 k - J 1 k := by linarith [cols k]
  simp [Matrix.eval_charpoly, det_fin_three, det_fin_two, Matrix.scalar_apply, e]
  ring

/-- For any real parameters and any state `x` of mass one, the ambient characteristic
polynomial equals the tangent characteristic polynomial times `X + Φ(x)`, where
`Φ(x) = f ⬝ᵥ x` is the linear dilution coefficient. This transverse factor describes the
quotient by the tangent plane, not necessarily the Euclidean perpendicular line. The identity
also holds for signed coordinates of sum one. -/
theorem charpoly_eq_normal_mul_tangent (x : Fin 3 → ℝ) (mass : ∑ i, x i = 1) :
    (jacobian f q r x).charpoly = (X - C (-(f ⬝ᵥ x))) * (tangentMatrix f q r x).charpoly := by
  apply ambient_factor
  intro k
  simpa [Fin.sum_univ_three] using sum_jacobian_mulVec f q r x (Pi.single k 1) mass

/-- For any real parameters and state, the tangent chart matrix applied to `(u,v)` gives
the first two components of the ambient Jacobian on `(u,v,-u-v)`. At unit mass the output's
third component is determined by the first two, by `sum_jacobian_mulVec`. -/
theorem tangentMatrix_mulVec (x : Fin 3 → ℝ) (u v : ℝ) (i : Fin 2) :
    (tangentMatrix f q r x).mulVec ![u, v] i =
      (jacobian f q r x).mulVec ![u, v, -u-v] i.castSucc := by
  simp [tangentMatrix, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

private theorem tangent_eval (x : Fin 3 → ℝ) (L t : ℝ) (mean : f ⬝ᵥ x = L)
    (mass : ∑ i, x i = 1) :
    (tangentMatrix f q r x).charpoly.eval t =
      (t - (A₀ - L)) * (t - (A₁ - L)) + (t - (A₁ - L)) * (L - A₂) +
      ((A₁ - A₀) * x 1 + h₀ * x 0) * (f 1 - A₂) := by
  rw [Fin.sum_univ_three] at mass
  have m : f 0 * x 0 + f 1 * x 1 + f 2 * x 2 = L := by
    simpa [dotProduct, Fin.sum_univ_three] using mean
  simp [Matrix.eval_charpoly, det_fin_two, Matrix.scalar_apply, tangentMatrix, jacobian_eq,
    mean, vecMulVec, production]
  linear_combination (t - (A₁ - L)) * (m - A₂ * mass)

/-- Let `x` have coordinate sum one and `f ⬝ᵥ x = L`. If the tangent characteristic
polynomial and `p` agree at every real input, then the tangent characteristic polynomial is
`p` and the ambient one is `(X - C (-L)) * p`. -/
private theorem charpolys_of_eval {x : Fin 3 → ℝ} {L : ℝ} {p : ℝ[X]}
    (mean : f ⬝ᵥ x = L) (mass : ∑ i, x i = 1)
    (eval_eq : ∀ t, (tangentMatrix f q r x).charpoly.eval t = p.eval t) :
    (tangentMatrix f q r x).charpoly = p ∧
      (jacobian f q r x).charpoly = (X - C (-L)) * p := by
  have hp : (tangentMatrix f q r x).charpoly = p := Polynomial.funext eval_eq
  exact ⟨hp, by rw [charpoly_eq_normal_mul_tangent f q r x mass, mean, hp]⟩

/-- For arbitrary real fitnesses and fidelities, the class-2 vertex has tangent roots
`f 0 * q - f 2` and `f 1 * r - f 2` with multiplicity; its ambient polynomial has the
additional transverse root `-f 2` (equation (8) of arXiv:1411.6531v1). -/
theorem vertex_charpolys :
    let x : Fin 3 → ℝ := ![0, 0, 1]
    let p : ℝ[X] := (X - C (A₀ - A₂)) * (X - C (A₁ - A₂))
    (tangentMatrix f q r x).charpoly = p ∧
      (jacobian f q r x).charpoly = (X - C (-A₂)) * p := by
  have mass : ∑ i, (![0, 0, 1] : Fin 3 → ℝ) i = 1 := by simp [Fin.sum_univ_three]
  have mean : f ⬝ᵥ ![0, 0, 1] = A₂ := by simp [dotProduct, Fin.sum_univ_three]
  exact charpolys_of_eval f q r mean mass fun t ↦ by simp [tangent_eval f q r _ A₂ t mean mass]

/-- If the class-1 retained rate `B = f 1 * r` strictly exceeds `f 2` and the forward
production `f 1 - B` is strictly positive, the face equilibrium has tangent roots
`f 0 * q - B`, `f 2 - B` and additional ambient root `-B`, counted with multiplicity.
No class-0 parameter restriction is required. These factors correct equation (9) of
arXiv:1411.6531v1. -/
theorem face_charpolys (j : 0 < h₁) (bc : A₂ < A₁) :
    let x := facePoint f r
    let p : ℝ[X] := (X - C (A₀ - A₁)) * (X - C (A₂ - A₁))
    (tangentMatrix f q r x).charpoly = p ∧
      (jacobian f q r x).charpoly = (X - C (-A₁)) * p := by
  have mass := ((mem_simplex _).1 (face_data f q r j bc).1).2
  have hd : f 1 - A₂ ≠ 0 := by linarith
  have mean : f ⬝ᵥ facePoint f r = A₁ := by
    simp [dotProduct, Fin.sum_univ_three, facePoint]
    field_simp
    ring
  refine charpolys_of_eval f q r mean mass fun t ↦ ?_
  rw [tangent_eval f q r _ A₁ t mean mass]
  simp [facePoint]
  field_simp
  ring

/-- When both forward productions `f 0 - A`, `f 1 - B` are positive and the retained
rate `A = f 0 * q` exceeds both `B = f 1 * r` and `f 2`, the normalized interior equilibrium
has tangent roots `B - A` and `f 2 - A` and additional ambient root `-A`, with multiplicity.
No ordering of `B` and `f 2` is needed. -/
theorem interior_charpolys (h : 0 < h₀) (j : 0 < h₁) (ab : A₁ < A₀) (ac : A₂ < A₀) :
    let x := interiorPoint f q r
    let p : ℝ[X] := (X - C (A₁ - A₀)) * (X - C (A₂ - A₀))
    (tangentMatrix f q r x).charpoly = p ∧
      (jacobian f q r x).charpoly = (X - C (-A₀)) * p := by
  let x := interiorPoint f q r
  obtain ⟨mem, eqn⟩ := interior_data f q r h j ab ac
  have mass := ((mem_simplex _).1 mem).2
  have x₀ : 0 < x 0 := interior_positive f q r h j ab ac 0
  rw [components] at eqn
  have e : (A₀ - f ⬝ᵥ x) * x 0 = 0 := congrFun eqn 0
  have mean := (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right x₀.ne')).symm
  have v : h₀ * x 0 + (A₁ - f ⬝ᵥ x) * x 1 = 0 := congrFun eqn 1
  rw [mean, add_comm] at v
  refine charpolys_of_eval f q r mean mass fun t ↦ ?_
  rw [tangent_eval f q r x A₀ t mean mass, v]
  simp
  ring

end Domains.Biology.CancerGenomics.ThreeClassQuasispecies
