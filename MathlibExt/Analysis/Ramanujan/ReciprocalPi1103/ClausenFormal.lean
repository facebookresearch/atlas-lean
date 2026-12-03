/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.HypergeometricCoefficients
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clausen's relation for `₂F₁(1/4, 3/4; 1; ·)` as an identity of formal power series

Let `f = ∑ aₙ Xⁿ` with `aₙ = (1/4)ₙ (3/4)ₙ / (n!)²` (Mathlib's
`ordinaryHypergeometricCoefficient (1/4) (3/4) 1`) and `G = ∑ cₙ Xⁿ` with
`cₙ = (1/2)ₙ (1/4)ₙ (3/4)ₙ / (n!)³` (`generalizedHypergeometricCoefficient {1/2, 1/4, 3/4} {1, 1}`).
`powerSeries_clausen` proves `f² = G(4X(1 - X))` in `ℝ⟦X⟧`.

The proof works with the Euler operator `θ = X · d/dX`. The series `f` satisfies
`θ² f = X (θ + 1/4)(θ + 3/4) f` and `G` satisfies `θ³ G = X (θ + 1/4)(θ + 1/2)(θ + 3/4) G`.
A third order operator `T` with triple indicial root `0` at `X = 0` annihilates `f²` (symmetric
square of the equation for `f`) and `G(4X(1 - X))` (chain rule for substitution), and a power
series annihilated by `T` is determined by its constant coefficient.
-/

@[expose] public section

open PowerSeries Nat MetaMathlibExt.GeneralizedHypergeometric
namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

open scoped Ramanujan1103

namespace Clausen1103

noncomputable section

/- The Euler operator `θ = X · d/dX` on `ℝ⟦X⟧`. -/
private def th (f : ℝ⟦X⟧) : ℝ⟦X⟧ := PowerSeries.X * PowerSeries.derivative f

local notation "Xp" => (PowerSeries.X : ℝ⟦X⟧)

private lemma th_add (f g : ℝ⟦X⟧) : th (f + g) = th f + th g := by
  simp [th, mul_add]

private lemma th_sub (f g : ℝ⟦X⟧) : th (f - g) = th f - th g := by
  simp [th, mul_sub]

private lemma th_neg (f : ℝ⟦X⟧) : th (-f) = -th f := by
  simp [th]

private lemma th_mul (f g : ℝ⟦X⟧) : th (f * g) = th f * g + f * th g := by
  simp only [th, Derivation.leibniz, smul_eq_mul]; ring

private lemma th_C_mul (r : ℝ) (f : ℝ⟦X⟧) : th (PowerSeries.C r * f) = PowerSeries.C r * th f := by
  rw [th_mul]; simp [th]

private lemma th_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : ℝ⟦X⟧) :
    th ((no_index (OfNat.ofNat k : ℝ⟦X⟧)) * f) = (OfNat.ofNat k : ℝ⟦X⟧) * th f := by
  rw [← map_ofNat (PowerSeries.C (R := ℝ)) k, th_C_mul]


private lemma th_one : th 1 = 0 := by simp [th]

private lemma th_X : th Xp = Xp := by simp [th]

private lemma th_X_mul (f : ℝ⟦X⟧) : th (Xp * f) = Xp * f + Xp * th f := by
  rw [th_mul, th_X]

private lemma th_ofNat (k : ℕ) [k.AtLeastTwo] : th (no_index (OfNat.ofNat k : ℝ⟦X⟧)) = 0 := by
  have := th_ofNat_mul k 1
  rwa [mul_one, th_one, mul_zero] at this

private lemma coeff_th (f : ℝ⟦X⟧) (n : ℕ) : coeff n (th f) = (n : ℝ) * coeff n f := by
  cases n with
  | zero => simp [th]
  | succ m =>
    simp only [th, coeff_succ_X_mul, coeff_derivative]
    push_cast; ring

private lemma coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (n : ℕ) (f : ℝ⟦X⟧) :
    coeff n ((no_index (OfNat.ofNat k : ℝ⟦X⟧)) * f) = (OfNat.ofNat k : ℝ) * coeff n f := by
  rw [← map_ofNat (PowerSeries.C (R := ℝ)) k, coeff_C_mul]

/-! ### The two series -/

/- The power series of `₂F₁(1/4, 3/4; 1; ·)`. -/
private def fSer : ℝ⟦X⟧ := PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1)

/- The power series `∑ cₙ Xⁿ` of `₃F₂(1/2, 1/4, 3/4; 1, 1; ·)`. -/
private def GSer : ℝ⟦X⟧ := PowerSeries.mk ramanujanCoeff

private lemma A_succ (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 (n + 1) * ((n : ℝ) + 1) ^ 2 =
      ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n *
        (((n : ℝ) + 1 / 4) * ((n : ℝ) + 3 / 4)) := by
  have h1 : (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
    rw [ascPochhammer_eval_one]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, h1,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma c_succ (n : ℕ) :
    ramanujanCoeff (n + 1) * ((n : ℝ) + 1) ^ 3 =
      ramanujanCoeff n * (((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 4) * ((n : ℝ) + 3 / 4)) := by
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  rw [Ramanujan1103.ramanujanCoeff_eq, Ramanujan1103.ramanujanCoeff_eq]
  simp only [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/- The hypergeometric equation, scaled to integer coefficients:
`16 θ² f = X (16 θ² f + 16 θ f + 3 f)`. -/
private theorem fSer_ode :
    16 * th (th fSer) = Xp * (16 * th (th fSer) + 16 * th fSer + 3 * fSer) := by
  ext n
  cases n with
  | zero => simp [coeff_th]
  | succ m =>
    simp only [coeff_succ_X_mul, coeff_ofNat_mul, coeff_th, map_add, fSer, coeff_mk]
    have := A_succ m
    push_cast
    linear_combination 16 * this

/- The `₃F₂` equation, scaled to integer coefficients:
`32 θ³ G = X (32 θ³ G + 48 θ² G + 22 θ G + 3 G)`. -/
private theorem GSer_ode :
    32 * th (th (th GSer)) =
      Xp * (32 * th (th (th GSer)) + 48 * th (th GSer) + 22 * th GSer + 3 * GSer) := by
  ext n
  cases n with
  | zero => simp [coeff_th]
  | succ m =>
    simp only [coeff_succ_X_mul, coeff_ofNat_mul, coeff_th, map_add, GSer, coeff_mk]
    have := c_succ m
    push_cast
    linear_combination 32 * this

/-! ### The third order operator and uniqueness -/

/- Eight times the operator `θ³ - X (2θ³ + 3θ² + 7/4 θ + 3/8) + X² (θ³ + 3θ² + 11/4 θ + 3/4)`.
On coefficients it reads `8 n³ wₙ - (lower order terms in wₙ₋₁, wₙ₋₂)`, so its indicial roots
at `X = 0` are `0, 0, 0`. -/
private def T (w : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  8 * th (th (th w)) -
    Xp * (16 * th (th (th w)) + 24 * th (th w) + 14 * th w + 3 * w) +
    Xp * (Xp * (8 * th (th (th w)) + 24 * th (th w) + 22 * th w + 6 * w))

private lemma T_sub (a b : ℝ⟦X⟧) : T (a - b) = T a - T b := by
  simp only [T, th_sub]; ring

/- A power series annihilated by `T` with zero constant term vanishes. -/
private theorem eq_zero_of_T (w : ℝ⟦X⟧) (h : T w = 0) (h0 : coeff 0 w = 0) : w = 0 := by
  have key : ∀ n, coeff n w = 0 ∧ coeff (n + 1) w = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨h0, ?_⟩
      have := congrArg (coeff 1) h
      simp only [T, map_add, map_sub, coeff_ofNat_mul, coeff_th, coeff_succ_X_mul,
        coeff_zero_X_mul, map_zero, h0] at this
      push_cast at this
      linarith
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have := congrArg (coeff (m + 2)) h
      simp only [T, map_add, map_sub, coeff_ofNat_mul, coeff_th, coeff_succ_X_mul,
        map_zero, ih.1, ih.2] at this
      push_cast at this
      have hm : ((m : ℝ) + 2) ^ 3 ≠ 0 := by positivity
      have : coeff (m + 2) w * (8 * ((m : ℝ) + 2) ^ 3) = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' (by positivity)
  ext n
  simpa using (key n).1

/-! ### `T` kills `f²` -/

private theorem T_fSer_sq : T (fSer * fSer) = 0 := by
  set f := fSer with hf
  have E1 := fSer_ode
  rw [← hf] at E1
  have E2 := congrArg th E1
  simp only [th_ofNat_mul, th_X_mul, th_add] at E2
  have g1 : th (f * f) = 2 * f * th f := by rw [th_mul]; ring
  have g2 : th (th (f * f)) = 2 * th f * th f + 2 * f * th (th f) := by
    rw [g1]; simp only [th_mul, th_ofNat]; ring
  have g3 : th (th (th (f * f))) = 6 * th f * th (th f) + 2 * f * th (th (th f)) := by
    rw [g2]; simp only [th_add, th_mul, th_ofNat]; ring
  simp only [T]
  rw [g3, g2, g1]
  linear_combination f * (1 - Xp) * E2 - (Xp * f + 3 * Xp * th f - 3 * th f) * E1

/-! ### `T` kills `G ∘ (4X(1-X))` -/

/- The substituted polynomial `y = 4X - 4X²`. -/
private def ySer : ℝ⟦X⟧ := 4 * Xp - 4 * Xp ^ 2

private lemma hasSubst_y : HasSubst ySer :=
  HasSubst.of_constantCoeff_zero' (by simp [ySer])

/- The pulled back series `V = G(4X - 4X²)`. -/
private def VSer : ℝ⟦X⟧ := GSer.subst ySer

private lemma derivative_y : PowerSeries.derivative ySer = 4 - 8 * Xp := by
  have h4 : PowerSeries.derivative (4 : ℝ⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ℝ)) 4]; simp
  simp only [ySer, map_sub, Derivation.leibniz, smul_eq_mul, h4, derivative_X, pow_two]
  ring

private lemma subst_y_X : (Xp).subst ySer = ySer := subst_X hasSubst_y

/- Chain rule for `θ` along `y = 4X(1 - X)`: `(1 - X) θ (H ∘ y) = (1 - 2X) (θ H) ∘ y`. -/
private lemma th_subst_aux (H : ℝ⟦X⟧) :
    (1 - Xp) * th (H.subst ySer) = (1 - 2 * Xp) * (th H).subst ySer := by
  have hc := derivative_subst (f := H) hasSubst_y
  rw [th, th, hc, derivative_y, subst_mul hasSubst_y, subst_y_X]
  simp only [ySer]
  ring

private lemma one_sub_X_ne : (1 - Xp) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  simp at this

private lemma constantCoeff_one_sub_X : PowerSeries.constantCoeff (1 - Xp) ≠ 0 := by simp

/- `ρ = (1 - 2X)/(1 - X)`. -/
private def rho : ℝ⟦X⟧ := (1 - 2 * Xp) * (1 - Xp)⁻¹

private lemma rho_spec : (1 - Xp) * rho = 1 - 2 * Xp := by
  rw [rho, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ constantCoeff_one_sub_X, mul_one]

private lemma th_subst (H : ℝ⟦X⟧) : th (H.subst ySer) = rho * (th H).subst ySer := by
  apply mul_left_cancel₀ one_sub_X_ne
  rw [th_subst_aux, ← mul_assoc, rho_spec]

private theorem T_VSer : T VSer = 0 := by
  set W0 := GSer.subst ySer
  set W1 := (th GSer).subst ySer
  set W2 := (th (th GSer)).subst ySer
  set W3 := (th (th (th GSer))).subst ySer
  set r0 := rho
  set r1 := th rho
  set r2 := th (th rho)
  have d0 : th W0 = r0 * W1 := th_subst _
  have d1 : th W1 = r0 * W2 := th_subst _
  have d2 : th W2 = r0 * W3 := th_subst _
  have hS0 : (1 - Xp) * r0 = 1 - 2 * Xp := rho_spec
  have hS1' := congrArg th hS0
  simp only [th_mul, th_sub, th_one, th_X, th_ofNat] at hS1'
  have hS1 : -(Xp * r0) + (1 - Xp) * r1 = -(2 * Xp) := by linear_combination hS1'
  have hS2' := congrArg th hS1
  simp only [th_mul, th_sub, th_one, th_X, th_ofNat, th_add, th_neg] at hS2'
  have hS2 : -(Xp * r0) - 2 * Xp * r1 + (1 - Xp) * r2 = -(2 * Xp) := by
    linear_combination hS2'
  have hGO' := congrArg (substAlgHom hasSubst_y) GSer_ode
  simp only [map_mul, map_add, map_ofNat, coe_substAlgHom, subst_y_X] at hGO'
  have hGO : 32 * W3 = ySer * (32 * W3 + 48 * W2 + 22 * W1 + 3 * W0) := hGO'
  have hy : ySer = 4 * Xp - 4 * Xp ^ 2 := rfl
  rw [hy] at hGO
  have hV1 : th VSer = r0 * W1 := d0
  have hV2 : th (th VSer) = r1 * W1 + r0 ^ 2 * W2 := by
    rw [hV1, th_mul, d1]; ring
  have hV3 : th (th (th VSer)) = r2 * W1 + 3 * r0 * r1 * W2 + r0 ^ 3 * W3 := by
    rw [hV2, th_add, th_mul, th_mul, d1, pow_two, th_mul, d2]; ring
  have hne : (1 - Xp) ^ 5 * (32 * (1 - 2 * Xp) ^ 2) ≠ 0 := by
    intro h
    rw [show (32 : ℝ⟦X⟧) = PowerSeries.C 32 from (map_ofNat _ 32).symm] at h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  apply (_root_.mul_eq_zero.1 ?_).resolve_left hne
  simp only [T]
  rw [hV3, hV2, hV1]
  have hW0 : VSer = W0 := rfl
  rw [hW0]
  linear_combination (-8 * r0 ^ 3 * (Xp - 1) ^ 7) * hGO
    + (256 * W1 * (Xp - 1) ^ 6 * (2 * Xp - 1) ^ 2) * hS2
    + (256 * (Xp - 1) ^ 5 * (2 * Xp - 1) ^ 2 * (W1 * Xp + 3 * W2 * Xp * r0 - 3 * W2 * r0)) * hS1
    + (-32 * Xp * (Xp - 1) ^ 5 * (3 * W0 * Xp ^ 2 * r0 ^ 2 + 6 * W0 * Xp ^ 2 * r0 + 12 * W0 * Xp ^ 2
        - 6 * W0 * Xp * r0 ^ 2 - 9 * W0 * Xp * r0 - 12 * W0 * Xp + 3 * W0 * r0 ^ 2 + 3 * W0 * r0
        + 3 * W0 + 22 * W1 * Xp ^ 2 * r0 ^ 2 + 44 * W1 * Xp ^ 2 * r0 + 64 * W1 * Xp ^ 2
        - 44 * W1 * Xp * r0 ^ 2 - 66 * W1 * Xp * r0 - 64 * W1 * Xp + 22 * W1 * r0 ^ 2
        + 22 * W1 * r0 + 16 * W1 + 48 * W2 * Xp ^ 2 * r0 ^ 2 + 96 * W2 * Xp ^ 2 * r0
        - 96 * W2 * Xp * r0 ^ 2 - 144 * W2 * Xp * r0 + 48 * W2 * r0 ^ 2 + 48 * W2 * r0)) * hS0

/-! ### The formal Clausen identity -/

/- `f² = G(4X - 4X²)` in `ℝ⟦X⟧`. -/
private theorem fSer_sq_eq : fSer * fSer = VSer := by
  have h := eq_zero_of_T (fSer * fSer - VSer) (by rw [T_sub, T_fSer_sq, T_VSer, sub_zero]) ?_
  · exact sub_eq_zero.1 h
  · have hv : coeff 0 VSer = 1 := by
      rw [VSer, coeff_subst' hasSubst_y, finsum_eq_single _ 0]
      · simp [GSer]
      · intro d hd
        simp [coeff_zero_eq_constantCoeff_apply, ySer, zero_pow hd]
    rw [map_sub, hv]
    simp [coeff_mul, fSer, ordinaryHypergeometricCoefficient]

/- **Clausen's relation for $_2F_1(1/4, 3/4; 1)$ as formal power series.** Let
$$
f = \sum_{n \ge 0} \frac{(1/4)_n (3/4)_n}{(n!)^2} X^n, \qquad
G = \sum_{n \ge 0} \frac{(1/2)_n (1/4)_n (3/4)_n}{(n!)^3} X^n
$$
in $\mathbb{R}[[X]]$, where $(x)_n = x(x+1)\cdots(x+n-1)$ is the rising factorial; these are the
coefficient series of ${}_2F_1(\tfrac14, \tfrac34; 1; \cdot)$ and
${}_3F_2(\tfrac12, \tfrac14, \tfrac34; 1, 1; \cdot)$. Then
$$
f^2 = G\bigl(4X(1 - X)\bigr),
$$
where the right side is the substitution of the power series $4X(1-X)$, which has zero constant
term, into $G$.

Source: J. Guillera, "The fastest series for 1/π due to Ramanujan. Proofs from modular
polynomials", arXiv:1911.03968v13, §1.2 (Clausen's relation, case $s = 4$). -/
theorem powerSeries_clausen :
    PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1) ^ 2 =
      (PowerSeries.mk (generalizedHypergeometricCoefficient
        ({1 / 2, 1 / 4, 3 / 4} : Multiset ℝ) ({1, 1} : Multiset ℝ))).subst
        ((4 : ℝ⟦X⟧) * PowerSeries.X * (1 - PowerSeries.X)) := by
  have hy : (4 : ℝ⟦X⟧) * PowerSeries.X * (1 - PowerSeries.X) = ySer := by
    simp only [ySer]; ring
  rw [hy, sq]
  exact fSer_sq_eq

end

end Clausen1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
