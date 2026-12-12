/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import MathlibExt.Analysis.Convex.EllPosition.TrigClass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hilbert-space bound on the complex Mehler pairing

For trigonometric polynomials `ψ` and `G`, the entire function `TrigPoly.pair ψ G` is the
complex extension of the pairing of `ψ` with the Mehler averages of `G`. In a Hilbert space the
Mehler operators with complex parameter `z`, `‖z‖ ≤ 1`, are contractions. We prove this in the
form needed: `‖pair ψ G z‖ ≤ ‖ψ‖_{L²} ‖G‖_{L²}` for `‖z‖ ≤ 1`, by expanding `pair ψ G` in a
power series whose `k`-th coefficient is an inner product of `k`-fold tensors.

## References

* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University
  Press, 1989, Chapter 2.
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open Module
open scoped RealInnerProductSpace Nat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An elementary inequality: if `X ≤ (λ a + λ⁻¹ b) / 2` for every `λ > 0`, then
`X ≤ √a √b`. -/
theorem _root_.Real.le_sqrt_mul_sqrt_of_forall {X a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → X ≤ (l * a + l⁻¹ * b) / 2) : X ≤ √a * √b := by
  have hsa := Real.sqrt_nonneg a
  have hsb := Real.sqrt_nonneg b
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set δ := ε / (√a + √b + 1) with hδ
  have hden : 0 < √a + √b + 1 := by positivity
  have hδpos : 0 < δ := div_pos hε hden
  have ha' : a / (√a + δ) ≤ √a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.mul_self_sqrt ha, mul_nonneg hsa hδpos.le]
  have hb' : b / (√b + δ) ≤ √b := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.mul_self_sqrt hb, mul_nonneg hsb hδpos.le]
  have hl : 0 < (√b + δ) / (√a + δ) := by positivity
  have h1 : (√b + δ) / (√a + δ) * a ≤ √a * (√b + δ) := by
    rw [show (√b + δ) / (√a + δ) * a = a / (√a + δ) * (√b + δ) by ring]
    exact mul_le_mul_of_nonneg_right ha' (by positivity)
  have h2 : ((√b + δ) / (√a + δ))⁻¹ * b ≤ √b * (√a + δ) := by
    rw [show ((√b + δ) / (√a + δ))⁻¹ * b = b / (√b + δ) * (√a + δ) by rw [inv_div]; ring]
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have hε' : δ * (√a + √b) < ε := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  calc X ≤ ((√b + δ) / (√a + δ) * a + ((√b + δ) / (√a + δ))⁻¹ * b) / 2 := h _ hl
    _ ≤ (√a * (√b + δ) + √b * (√a + δ)) / 2 := by linarith
    _ = √a * √b + δ * (√a + √b) / 2 := by ring
    _ < √a * √b + ε := by nlinarith

namespace TrigPoly

/-- The `k`-th coefficient vector: the cosine coefficient for even `k`, the sine coefficient for
odd `k`. -/
noncomputable def coefK (G : TrigPoly E) (k : ℕ) (j : Fin G.m) : E :=
  if Even k then G.cosCoef j else G.sinCoef j

/-- The `k`-th tensor of `G`, in coordinates of the standard orthonormal basis `e`:
`(i₀, ι) ↦ ∑ⱼ wⱼ ⟪e_{i₀}, cⱼ⟫ ∏ₘ ⟪e_{ι m}, tⱼ⟫`. -/
noncomputable def tens (G : TrigPoly E) (k : ℕ)
    (p : Fin (finrank ℝ E) × (Fin k → Fin (finrank ℝ E))) : ℝ :=
  ∑ j, G.wt j * ⟪stdOrthonormalBasis ℝ E p.1, G.coefK k j⟫ *
    ∏ m, ⟪stdOrthonormalBasis ℝ E (p.2 m), G.freq j⟫

/-- The `k`-th coefficient of the power series of `pair ψ G` (times `k!`). -/
noncomputable def coefT (ψ G : TrigPoly E) (k : ℕ) : ℝ :=
  ∑ l, ∑ j, ψ.wt l * G.wt j * (⟪ψ.coefK k l, G.coefK k j⟫ * ⟪ψ.freq l, G.freq j⟫ ^ k)

omit [FiniteDimensional ℝ E] in
/-- In an orthonormal basis `b`, `∑_ι ∏ₘ ⟪b (ι m), s⟫ ⟪b (ι m), t⟫ = ⟪s, t⟫ ^ k`, the sum over all
`ι : Fin k → Fin n`. -/
theorem sum_prod_inner_pow (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (s t : E) (k : ℕ) :
    ∑ ι : Fin k → Fin (finrank ℝ E), ∏ m, (⟪b (ι m), s⟫ * ⟪b (ι m), t⟫) = ⟪s, t⟫ ^ k := by
  have h1 : ∑ i, ⟪b i, s⟫ * ⟪b i, t⟫ = ⟪s, t⟫ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) s]
  calc ∑ ι : Fin k → Fin (finrank ℝ E), ∏ m, (⟪b (ι m), s⟫ * ⟪b (ι m), t⟫)
      = ∑ ι ∈ Fintype.piFinset (fun _ : Fin k ↦ (Finset.univ : Finset (Fin (finrank ℝ E)))),
          ∏ m, (⟪b (ι m), s⟫ * ⟪b (ι m), t⟫) := by rw [Fintype.piFinset_univ]
    _ = ∏ _m : Fin k, ∑ i, ⟪b i, s⟫ * ⟪b i, t⟫ :=
        (Finset.prod_univ_sum (fun _ ↦ Finset.univ) (fun _ i ↦ ⟪b i, s⟫ * ⟪b i, t⟫)).symm
    _ = ⟪s, t⟫ ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]

/-- The coordinate inner product of the `k`-th tensors of `ψ` and `G` is `coefT ψ G k`. -/
theorem sum_tens_mul_tens (ψ G : TrigPoly E) (k : ℕ) :
    ∑ p, ψ.tens k p * G.tens k p = coefT ψ G k := by
  unfold tens coefT
  set b := stdOrthonormalBasis ℝ E
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∑ i, ⟪b i, ψ.coefK k l⟫ * ⟪b i, G.coefK k j⟫ = ⟪ψ.coefK k l, G.coefK k j⟫ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) (ψ.coefK k l)]
  have h2 := sum_prod_inner_pow b (ψ.freq l) (G.freq j) k
  rw [Fintype.sum_prod_type]
  dsimp only
  calc _ = ψ.wt l * G.wt j * ((∑ i, ⟪b i, ψ.coefK k l⟫ * ⟪b i, G.coefK k j⟫) *
          ∑ ι : Fin k → Fin (finrank ℝ E), ∏ m, (⟪b (ι m), ψ.freq l⟫ * ⟪b (ι m), G.freq j⟫)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ι _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        ring
    _ = _ := by rw [h1, h2]

/-- `coefT G G k ≥ 0`. -/
theorem coefT_self_nonneg (G : TrigPoly E) (k : ℕ) : 0 ≤ coefT G G k := by
  rw [← sum_tens_mul_tens]
  exact Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _

/-- `|coefT ψ G k| ≤ (λ coefT ψ ψ k + λ⁻¹ coefT G G k) / 2`. -/
theorem abs_coefT_le (ψ G : TrigPoly E) (k : ℕ) {l : ℝ} (hl : 0 < l) :
    |coefT ψ G k| ≤ (l * coefT ψ ψ k + l⁻¹ * coefT G G k) / 2 := by
  rw [← sum_tens_mul_tens, ← sum_tens_mul_tens, ← sum_tens_mul_tens, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  have hll : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
  have : 0 ≤ l⁻¹ * (l * |ψ.tens k p| - |G.tens k p|) ^ 2 := by positivity
  have key : l⁻¹ * (l * |ψ.tens k p| - |G.tens k p|) ^ 2 = l * (ψ.tens k p * ψ.tens k p) -
      2 * (|ψ.tens k p| * |G.tens k p|) + l⁻¹ * (G.tens k p * G.tens k p) := by
    have h1 : |ψ.tens k p| ^ 2 = ψ.tens k p * ψ.tens k p := by rw [sq_abs, sq]
    have h2 : |G.tens k p| ^ 2 = G.tens k p * G.tens k p := by rw [sq_abs, sq]
    rw [← h1, ← h2]
    field_simp
    ring
  rw [abs_mul]
  linarith [key, this]

omit [FiniteDimensional ℝ E] in
/-- `pair ψ G 1` is the `L²` pairing `inner2 ψ G`. -/
theorem pair_one (ψ G : TrigPoly E) : pair ψ G 1 = (inner2 ψ G : ℂ) := by
  simp [pair, inner2, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]

omit [FiniteDimensional ℝ E] in
/-- The power series of `pair ψ G`. -/
theorem hasSum_pair (ψ G : TrigPoly E) (z : ℂ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k ! : ℂ) * (coefT ψ G k : ℂ)) (pair ψ G z) := by
  have hterm : ∀ l j, HasSum (fun k : ℕ ↦ z ^ k / (k ! : ℂ) *
      ((ψ.wt l * G.wt j * (⟪ψ.coefK k l, G.coefK k j⟫ * ⟪ψ.freq l, G.freq j⟫ ^ k) : ℝ) : ℂ))
      (((ψ.wt l * G.wt j : ℝ) : ℂ) *
        ((⟪ψ.cosCoef l, G.cosCoef j⟫ : ℂ) * Complex.cosh (z * ⟪ψ.freq l, G.freq j⟫) +
          (⟪ψ.sinCoef l, G.sinCoef j⟫ : ℂ) * Complex.sinh (z * ⟪ψ.freq l, G.freq j⟫))) := by
    intro l j
    set u : ℂ := ((⟪ψ.freq l, G.freq j⟫ : ℝ) : ℂ)
    set w : ℂ := ((ψ.wt l * G.wt j : ℝ) : ℂ)
    have he := (Complex.hasSum_cosh (z * u)).mul_left (w * ⟪ψ.cosCoef l, G.cosCoef j⟫)
    have ho := (Complex.hasSum_sinh (z * u)).mul_left (w * ⟪ψ.sinCoef l, G.sinCoef j⟫)
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    refine HasSum.even_add_odd ?_ ?_
    · convert he using 1
      funext k
      simp only [coefK, even_two_mul, ite_true, u, w]
      push_cast
      ring
    · convert ho using 1
      funext k
      simp only [coefK, Nat.not_even_two_mul_add_one, ite_false, u, w]
      push_cast
      ring
  have hs := hasSum_sum (s := Finset.univ) fun l _ ↦
    hasSum_sum (s := Finset.univ) fun j _ ↦ hterm l j
  unfold pair
  convert hs using 1
  funext k
  simp only [coefT, Complex.ofReal_sum, Finset.mul_sum]

omit [FiniteDimensional ℝ E] in
/-- `∑ₖ coefT G G k / k! = inner2 G G`. -/
theorem hasSum_coefT_self (G : TrigPoly E) :
    HasSum (fun k : ℕ ↦ coefT G G k / (k ! : ℝ)) (inner2 G G) := by
  have h := hasSum_pair G G 1
  rw [pair_one] at h
  refine Complex.hasSum_ofReal.1 ?_
  convert h using 1
  funext k
  push_cast
  ring

/-- **Hilbert-space bound.** For `‖z‖ ≤ 1`, `‖pair ψ G z‖ ≤ √(inner2 ψ ψ) √(inner2 G G)`. -/
theorem norm_pair_le (ψ G : TrigPoly E) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖pair ψ G z‖ ≤ √(inner2 ψ ψ) * √(inner2 G G) := by
  have hψ := hasSum_coefT_self ψ
  have hG := hasSum_coefT_self G
  have hψ0 : 0 ≤ inner2 ψ ψ :=
    hasSum_le (fun k ↦ div_nonneg (coefT_self_nonneg ψ k) (Nat.cast_nonneg _)) hasSum_zero hψ
  have hG0 : 0 ≤ inner2 G G :=
    hasSum_le (fun k ↦ div_nonneg (coefT_self_nonneg G k) (Nat.cast_nonneg _)) hasSum_zero hG
  refine Real.le_sqrt_mul_sqrt_of_forall hψ0 hG0 fun l hl ↦ ?_
  have hg : HasSum (fun k : ℕ ↦ (l * coefT ψ ψ k + l⁻¹ * coefT G G k) / 2 / (k ! : ℝ))
      ((l * inner2 ψ ψ + l⁻¹ * inner2 G G) / 2) := by
    convert ((hψ.mul_left l).add (hG.mul_left l⁻¹)).div_const 2 using 1
    funext k
    ring
  refine (hasSum_pair ψ G z).norm_le_of_bounded hg fun k ↦ ?_
  have hk : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  calc ‖z‖ ^ k / (k ! : ℝ) * |coefT ψ G k| ≤ 1 / (k ! : ℝ) * |coefT ψ G k| := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hz
    _ ≤ 1 / (k ! : ℝ) * ((l * coefT ψ ψ k + l⁻¹ * coefT G G k) / 2) := by
        gcongr
        exact abs_coefT_le ψ G k hl
    _ = _ := by ring

end TrigPoly

end MathlibExt.ConvexGeometry
