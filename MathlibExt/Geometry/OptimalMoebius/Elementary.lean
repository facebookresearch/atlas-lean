/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OptimalMoebius.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Paper Moebius bands: elementary estimates

Elementary consequences of the hypotheses `MoebiusHyp a f` used in Lemma G of Schwartz's proof
that a smooth embedded paper Moebius band has aspect ratio greater than $\sqrt{3}$
(R. E. Schwartz, *The optimal paper Moebius band*, Ann. of Math. 201 (2025)):

* `MoebiusHyp.norm_sub_le`: the map is `1`-Lipschitz on the strip;
* `MoebiusHyp.norm_ruling_sq`: the image of the ruling from $(0, y_0)$ to $(1, y_1)$ has length
  $\sqrt{1 + (y_1 - y_0)^2}$;
* `MoebiusHyp.exists_int_of_apply_eq`: two points of the strip with the same image differ by a
  power of the glide reflection;
* `norm_add_norm_sq_ge`: Lemma 2.3 of the paper, with its strict case;
* `sqrt_three_lt_of_far`: the final estimate of Lemma G.
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open ContDiff Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Coordinates in the plane -/

namespace Coord

@[simp] lemma vec_zero (x y : ℝ) : (!₂[x, y] : ℝ²) 0 = x := by simp

@[simp] lemma vec_one (x y : ℝ) : (!₂[x, y] : ℝ²) 1 = y := by simp

lemma eq_vec (p : ℝ²) : p = !₂[p 0, p 1] := by
  ext i
  fin_cases i <;> simp

lemma vec_mem_strip {x : ℝ} (y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : (!₂[x, y] : ℝ²) ∈ strip := by
  simpa [strip] using hx

lemma vec_mem_fundDomain {a x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Ico 0 a) :
    (!₂[x, y] : ℝ²) ∈ fundDomain a := by
  exact ⟨by simpa using hx, by simpa using hy⟩

lemma glide_vec (a x y : ℝ) : glide a !₂[x, y] = !₂[1 - x, y + a] := by
  simp [glide]

lemma lineMap_vec (y₀ y₁ t : ℝ) :
    AffineMap.lineMap (!₂[0, y₀] : ℝ²) !₂[1, y₁] t = !₂[t, y₀ + t * (y₁ - y₀)] := by
  ext i
  fin_cases i
  · simp [AffineMap.lineMap_apply_module']
  · simp [AffineMap.lineMap_apply_module']
    ring

lemma norm_vec_sub_vec_sq (x y x' y' : ℝ) :
    ‖(!₂[x, y] : ℝ²) - !₂[x', y']‖ ^ 2 = (x - x') ^ 2 + (y - y') ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

lemma norm_vec_sub_vec_same (x y y' : ℝ) : ‖(!₂[x, y] : ℝ²) - !₂[x, y']‖ = |y - y'| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_vec_sub_vec_sq, sub_self, sq, zero_mul, zero_add,
    Real.sqrt_sq_eq_abs]

lemma convex_strip : Convex ℝ strip := by
  intro p hp q hq s t hs ht hst
  have hp' : p 0 ∈ Set.Icc (0 : ℝ) 1 := hp
  have hq' : q 0 ∈ Set.Icc (0 : ℝ) 1 := hq
  change (s • p + t • q) 0 ∈ Set.Icc (0 : ℝ) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at hp' hq' ⊢
  constructor <;> nlinarith [hp'.1, hp'.2, hq'.1, hq'.2]

lemma strip_mem_nhds {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : strip ∈ 𝓝 (!₂[x, y] : ℝ²) := by
  have ho : IsOpen {p : ℝ² | p 0 ∈ Set.Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage (by fun_prop)
  exact Filter.mem_of_superset (ho.mem_nhds (by simpa using hx))
    fun p hp => Set.Ioo_subset_Icc_self hp

end Coord

open Coord

/-! ### Consequences of the Moebius hypotheses -/

section Moebius

variable {a : ℝ} {f : ℝ² → ℝ³}

lemma MoebiusHyp.norm_fderivWithin_le (hf : MoebiusHyp a f) {p : ℝ²} (hp : p ∈ strip) :
    ‖fderivWithin ℝ f strip p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [(AddMonoidHomClass.isometry_iff_norm _).1 (hf.isometry p hp) v, one_mul]

/-- The map is `1`-Lipschitz on the strip. -/
lemma MoebiusHyp.norm_sub_le (hf : MoebiusHyp a f) {p q : ℝ²} (hp : p ∈ strip)
    (hq : q ∈ strip) : ‖f q - f p‖ ≤ ‖q - p‖ := by
  simpa using convex_strip.norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ)
    (hf.smooth.differentiableOn (by simp)) (fun x hx => hf.norm_fderivWithin_le hx) hp hq

lemma MoebiusHyp.norm_sub_vert (hf : MoebiusHyp a f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (y y' : ℝ) : ‖f !₂[x, y] - f !₂[x, y']‖ ≤ |y - y'| := by
  have := hf.norm_sub_le (vec_mem_strip y' hx) (vec_mem_strip y hx)
  rwa [norm_vec_sub_vec_same] at this

/-- The image of a ruling from `(0, y₀)` to `(1, y₁)` has length `√(1 + (y₁ - y₀)²)`. -/
lemma MoebiusHyp.norm_ruling_sq (hf : MoebiusHyp a f) {y₀ y₁ : ℝ} (hT : IsRuling f y₀ y₁) :
    ‖f !₂[1, y₁] - f !₂[0, y₀]‖ ^ 2 = 1 + (y₁ - y₀) ^ 2 := by
  set A : ℝ² := !₂[0, y₀] with hA
  set B : ℝ² := !₂[1, y₁] with hB
  set γ : ℝ → ℝ² := ⇑(AffineMap.lineMap (k := ℝ) A B) with hγ
  have hN : strip ∈ 𝓝 (γ (1 / 2)) := by
    rw [hγ, hA, hB, lineMap_vec]
    exact strip_mem_nhds (by norm_num)
  have hdiff : DifferentiableAt ℝ f (γ (1 / 2)) :=
    (hf.smooth.contDiffAt hN).differentiableAt (by simp)
  have h₁ : HasDerivAt (f ∘ γ)
      (fderiv ℝ f (γ (1 / 2)) (B - A)) (1 / 2) :=
    hdiff.hasFDerivAt.comp_hasDerivAt _ AffineMap.hasDerivAt_lineMap
  have h₂ : HasDerivAt (f ∘ γ) (f B - f A) (1 / 2) := by
    refine AffineMap.hasDerivAt_lineMap.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht
    exact hT t ht
  have hiso := (AddMonoidHomClass.isometry_iff_norm _).1 (hf.isometry _ (mem_of_mem_nhds hN))
  rw [fderivWithin_of_mem_nhds hN] at hiso
  rw [h₂.unique h₁, hiso, hA, hB, norm_vec_sub_vec_sq]
  ring

lemma MoebiusHyp.apply_vec_add_int_mul (hf : MoebiusHyp a f) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (n : ℤ) : f !₂[x, y + n * (2 * a)] = f !₂[x, y] := by
  have hper : Function.Periodic (fun y : ℝ => f !₂[x, y]) (2 * a) := fun y => by
    have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h₁ := hf.periodic _ (vec_mem_strip y hx)
    have h₂ := hf.periodic _ (vec_mem_strip (y + a) hx')
    rw [glide_vec] at h₁ h₂
    rw [sub_sub_cancel, add_assoc, ← two_mul] at h₂
    exact h₂.trans h₁
  exact hper.int_mul n y

lemma MoebiusHyp.exists_mem_fundDomain (hf : MoebiusHyp a f) (ha : 0 < a) {p : ℝ²}
    (hp : p ∈ strip) :
    ∃ q ∈ fundDomain a, f q = f p ∧ ∃ m : ℤ,
      (q 0 = p 0 ∧ q 1 = p 1 + m * (2 * a)) ∨ (q 0 = 1 - p 0 ∧ q 1 = p 1 + m * (2 * a) + a) := by
  have hx : p 0 ∈ Set.Icc (0 : ℝ) 1 := hp
  have h2a : 0 < 2 * a := by linarith
  set n := ⌊p 1 / (2 * a)⌋ with hn
  have hn₁ : (n : ℝ) * (2 * a) ≤ p 1 := (le_div_iff₀ h2a).1 (Int.floor_le _)
  have hn₂ : p 1 < ((n : ℝ) + 1) * (2 * a) := (div_lt_iff₀ h2a).1 (Int.lt_floor_add_one _)
  have hfy : f !₂[p 0, p 1 + ((-n : ℤ) : ℝ) * (2 * a)] = f p := by
    rw [hf.apply_vec_add_int_mul hx]
    conv_rhs => rw [eq_vec p]
  by_cases hlt : p 1 + ((-n : ℤ) : ℝ) * (2 * a) < a
  · refine ⟨_, vec_mem_fundDomain hx ⟨?_, hlt⟩, hfy, -n, Or.inl ⟨vec_zero _ _, vec_one _ _⟩⟩
    push_cast
    linarith
  · have hx' : 1 - p 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine ⟨!₂[1 - p 0, p 1 + ((-n : ℤ) : ℝ) * (2 * a) - a], vec_mem_fundDomain hx' ⟨?_, ?_⟩,
      ?_, -n - 1, Or.inr ⟨vec_zero _ _, ?_⟩⟩
    · linarith
    · push_cast at hlt ⊢
      linarith
    · have := hf.periodic _ (vec_mem_strip (p 1 + ((-n : ℤ) : ℝ) * (2 * a) - a) hx')
      rw [glide_vec, sub_sub_cancel, sub_add_cancel, hfy] at this
      exact this.symm
    · rw [vec_one]
      push_cast
      ring

/-- Two points of the strip with the same image differ by a power of the glide reflection. -/
theorem MoebiusHyp.exists_int_of_apply_eq (hf : MoebiusHyp a f) (ha : 0 < a) {p q : ℝ²}
    (hp : p ∈ strip) (hq : q ∈ strip) (h : f p = f q) :
    ∃ m : ℤ,
      (q 0 = p 0 ∧ q 1 = p 1 + m * (2 * a)) ∨ (q 0 = 1 - p 0 ∧ q 1 = p 1 + m * (2 * a) + a) := by
  obtain ⟨p', hp', hfp, mp, hmp⟩ := hf.exists_mem_fundDomain ha hp
  obtain ⟨q', hq', hfq, mq, hmq⟩ := hf.exists_mem_fundDomain ha hq
  have hpq : p' = q' := hf.injOn hp' hq' (by rw [hfp, hfq, h])
  subst hpq
  rcases hmp with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rcases hmq with ⟨h₀', h₁'⟩ | ⟨h₀', h₁'⟩
  · exact ⟨mp - mq, Or.inl ⟨by linarith, by push_cast; linarith⟩⟩
  · exact ⟨mp - mq - 1, Or.inr ⟨by linarith, by push_cast; linarith⟩⟩
  · exact ⟨mp - mq, Or.inr ⟨by linarith, by push_cast; linarith⟩⟩
  · exact ⟨mp - mq, Or.inl ⟨by linarith, by push_cast; linarith⟩⟩

lemma MoebiusHyp.coord_zero_of_apply_eq (hf : MoebiusHyp a f) (ha : 0 < a) {p q : ℝ²}
    (hp : p ∈ strip) (hq : q ∈ strip) (h : f p = f q) : q 0 = p 0 ∨ q 0 = 1 - p 0 := by
  obtain ⟨m, ⟨h₀, -⟩ | ⟨h₀, -⟩⟩ := hf.exists_int_of_apply_eq ha hp hq h
  · exact Or.inl h₀
  · exact Or.inr h₀

end Moebius

/-! ### Lemma 2.3 and the final inequality -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sq_add_four_mul_sq_le {d₁ d₂ L h ρ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h₁ : d₁ ^ 2 = ρ ^ 2 * L ^ 2 + h ^ 2) (h₂ : d₂ ^ 2 = (1 - ρ) ^ 2 * L ^ 2 + h ^ 2) :
    L ^ 2 + 4 * h ^ 2 ≤ (d₁ + d₂) ^ 2 ∧
      (h ≠ 0 → L ≠ 0 → ρ ≠ 1 / 2 → L ^ 2 + 4 * h ^ 2 < (d₁ + d₂) ^ 2) := by
  set K := ρ * (1 - ρ) * L ^ 2 + h ^ 2 with hK
  have key : (d₁ * d₂) ^ 2 = K ^ 2 + (h * L * (2 * ρ - 1)) ^ 2 := by
    rw [mul_pow, h₁, h₂, hK]
    ring
  have hsum : (d₁ + d₂) ^ 2 = L ^ 2 + 4 * h ^ 2 + 2 * (d₁ * d₂ - K) := by
    rw [hK]
    linear_combination h₁ + h₂
  have hP : 0 ≤ d₁ * d₂ := mul_nonneg hd₁ hd₂
  refine ⟨?_, fun hh hL hρ => ?_⟩
  · have : K ≤ d₁ * d₂ := by
      by_contra hlt
      rw [not_le] at hlt
      have := pow_lt_pow_left₀ hlt hP two_ne_zero
      nlinarith [sq_nonneg (h * L * (2 * ρ - 1))]
    linarith
  · have hne : h * L * (2 * ρ - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hh hL) fun e => hρ (by linarith)
    have hpos : 0 < (h * L * (2 * ρ - 1)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
    have : K < d₁ * d₂ := by
      by_contra hle
      rw [not_lt] at hle
      have := pow_le_pow_left₀ hP hle 2
      linarith
    linarith

/-- **Lemma 2.3** (Schwartz), in an arbitrary real inner product space: if `P` is the foot of
`u` on the line through `w` and `x`, then `‖w - u‖ + ‖u - x‖ ≥ √(‖x - w‖² + 4‖u - P‖²)`, strictly
unless `u = P`, `w = x`, or `P` is the midpoint of `w` and `x`. -/
lemma norm_add_norm_sq_ge {w x u : E} {ρ : ℝ}
    (hfoot : inner ℝ (u - AffineMap.lineMap w x ρ) (x - w) = 0) :
    ‖x - w‖ ^ 2 + 4 * ‖u - AffineMap.lineMap w x ρ‖ ^ 2 ≤ (‖w - u‖ + ‖u - x‖) ^ 2 ∧
      (u ≠ AffineMap.lineMap w x ρ → x ≠ w → ρ ≠ 1 / 2 →
        ‖x - w‖ ^ 2 + 4 * ‖u - AffineMap.lineMap w x ρ‖ ^ 2 < (‖w - u‖ + ‖u - x‖) ^ 2) := by
  rw [AffineMap.lineMap_apply_module'] at hfoot ⊢
  set d := u - (ρ • (x - w) + w) with hd
  have hfoot' : inner ℝ (x - w) d = 0 := by rw [real_inner_comm]; exact hfoot
  have h₁ : ‖w - u‖ ^ 2 = ρ ^ 2 * ‖x - w‖ ^ 2 + ‖d‖ ^ 2 := by
    have : w - u = -(ρ • (x - w)) - d := by rw [hd]; abel
    rw [this, norm_sub_sq_real, norm_neg, norm_smul, inner_neg_left, real_inner_smul_left,
      hfoot', Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h₂ : ‖u - x‖ ^ 2 = (1 - ρ) ^ 2 * ‖x - w‖ ^ 2 + ‖d‖ ^ 2 := by
    have : u - x = d - (1 - ρ) • (x - w) := by rw [hd]; module
    rw [this, norm_sub_sq_real, norm_smul, real_inner_smul_right, hfoot, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  obtain ⟨hle, hlt⟩ := sq_add_four_mul_sq_le (norm_nonneg _) (norm_nonneg _) h₁ h₂
  refine ⟨hle, fun hu hx hρ => hlt ?_ ?_ hρ⟩
  · rw [hd, norm_ne_zero_iff, sub_ne_zero]
    exact hu
  · rw [norm_ne_zero_iff, sub_ne_zero]
    exact hx

/-- The final step of Lemma G: a point `u` at distance at least `1` from the line of a segment
`[w, x]` of length `√(1 + s²)`, with the two broken paths bounded by `a + s` and `a - s`, forces
`a > √3`, provided one of the two inequalities in Lemma 2.3 or in the height is strict. -/
theorem sqrt_three_lt_of_far {w x u : E} {a s ρ : ℝ} (hL : ‖x - w‖ ^ 2 = 1 + s ^ 2)
    (hu : ‖w - u‖ + ‖u - x‖ ≤ a + s) (hv : ‖x - w‖ ≤ a - s)
    (hfoot : inner ℝ (u - AffineMap.lineMap w x ρ) (x - w) = 0)
    (hh : 1 ≤ ‖u - AffineMap.lineMap w x ρ‖)
    (hstrict : 1 < ‖u - AffineMap.lineMap w x ρ‖ ∨ ρ ≠ 1 / 2) : √3 < a := by
  obtain ⟨hle, hlt⟩ := norm_add_norm_sq_ge hfoot
  have hxw : x ≠ w := by
    intro h
    rw [h, sub_self, norm_zero] at hL
    nlinarith [sq_nonneg s]
  have hup : u ≠ AffineMap.lineMap w x ρ := by
    intro h
    rw [h, sub_self, norm_zero] at hh
    linarith
  have h5 : 5 + s ^ 2 < (‖w - u‖ + ‖u - x‖) ^ 2 := by
    rcases hstrict with h1 | h1
    · nlinarith
    · have := hlt hup hxw h1
      nlinarith
  have hs₁ : 0 ≤ ‖w - u‖ + ‖u - x‖ := by positivity
  have hA : 5 + s ^ 2 < (a + s) ^ 2 := lt_of_lt_of_le h5 (pow_le_pow_left₀ hs₁ hu 2)
  have hB : 1 + s ^ 2 ≤ (a - s) ^ 2 := hL ▸ pow_le_pow_left₀ (norm_nonneg _) hv 2
  have ha₀ : 0 ≤ a := by linarith [norm_nonneg (x - w)]
  have ha₃ : 3 < a ^ 2 := by nlinarith
  have ha : 0 < a := lt_of_le_of_ne ha₀ (by rintro rfl; norm_num at ha₃)
  rw [Real.sqrt_lt' ha]
  exact ha₃

end Euclidean

end MathlibExt.Geometry.OptimalMoebius
