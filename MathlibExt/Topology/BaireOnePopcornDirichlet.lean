/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.BaireOneContinuityPoints
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The popcorn and Dirichlet functions as pointwise limits

On the unit interval the popcorn function is a pointwise limit of continuous functions: take
the maximum of finitely many narrow tents, one over each fraction with a bounded denominator.
The Dirichlet function is a pointwise limit of such limits, built from powers of
$1-\sin^2(\pi\,m!\,x)$, but it is not itself a pointwise limit of continuous functions on the
unit interval, because it is continuous nowhere.
-/

public section

open Filter Set Topology

namespace Real

/-- The tent of height `1 / q` over `p / q`, of half-width `1 / n ^ 3`. -/
private noncomputable def tent (n p q : ℕ) (x : ℝ) : ℝ :=
  (1 / (q : ℝ)) * max 0 (1 - (n : ℝ) ^ 3 * |x - p / q|)

private theorem continuous_tent (n p q : ℕ) : Continuous (tent n p q) := by
  unfold tent; fun_prop

private theorem tent_nonneg (n p q : ℕ) (x : ℝ) : 0 ≤ tent n p q x :=
  mul_nonneg (by positivity) (le_max_left _ _)

private theorem tent_le (n p q : ℕ) (x : ℝ) : tent n p q x ≤ 1 / (q : ℝ) := by
  unfold tent
  have h0 : 0 ≤ (n : ℝ) ^ 3 * |x - p / q| := by positivity
  have h : max 0 (1 - (n : ℝ) ^ 3 * |x - p / q|) ≤ 1 := max_le zero_le_one (by linarith)
  calc (1 / (q : ℝ)) * max 0 (1 - (n : ℝ) ^ 3 * |x - p / q|) ≤ (1 / (q : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / q := mul_one _

private theorem tent_eq_zero {n p q : ℕ} {x : ℝ} (h : 1 ≤ (n : ℝ) ^ 3 * |x - p / q|) :
    tent n p q x = 0 := by
  unfold tent
  rw [max_eq_left (by linarith), mul_zero]

/-- The fractions `p / q` with `p ≤ n + 1` and `1 ≤ q ≤ n + 1`. -/
private def fracs (n : ℕ) : Finset (ℕ × ℕ) := Finset.range (n + 2) ×ˢ Finset.Icc 1 (n + 1)

private theorem fracs_nonempty (n : ℕ) : (fracs n).Nonempty := ⟨(0, 1), by simp [fracs]⟩

/-- The `n`-th continuous approximation of the popcorn function. -/
private noncomputable def popcornApprox (n : ℕ) (x : ℝ) : ℝ :=
  (fracs n).sup' (fracs_nonempty n) fun pq ↦ tent (n + 1) pq.1 pq.2 x

private theorem continuous_popcornApprox (n : ℕ) : Continuous (popcornApprox n) :=
  Continuous.finset_sup'_apply (fracs_nonempty n) fun _ _ ↦ continuous_tent _ _ _

private theorem popcornApprox_nonneg (n : ℕ) (x : ℝ) : 0 ≤ popcornApprox n x :=
  (tent_nonneg (n + 1) 0 1 x).trans
    (Finset.le_sup' (fun pq : ℕ × ℕ ↦ tent (n + 1) pq.1 pq.2 x) (b := (0, 1)) (by simp [fracs]))

/-- At a rational point of the unit interval the approximations are eventually equal to the
reciprocal of the reduced denominator. -/
private theorem popcornApprox_rat {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∀ᶠ n in atTop, popcornApprox n r = 1 / (r.den : ℝ) := by
  filter_upwards [eventually_ge_atTop r.den] with n hn
  have hq0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hp0 : (0 : ℤ) ≤ r.num := Rat.num_nonneg.mpr h0
  have hnum : r.num ≤ r.den := by
    have h := Rat.mul_den_eq_num r
    have hd : (0 : ℚ) ≤ r.den := by positivity
    have : (r.num : ℚ) ≤ r.den := by rw [← h]; nlinarith
    exact_mod_cast this
  set p0 := r.num.toNat with hp0def
  have hp0eq : (p0 : ℤ) = r.num := Int.toNat_of_nonneg hp0
  have hp0le : p0 ≤ r.den := by omega
  have hr : (r : ℝ) = (p0 : ℝ) / r.den := by
    conv_lhs => rw [← Rat.num_div_den r]
    push_cast
    rw [← hp0eq]
    push_cast
    ring
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨p, q⟩ hpq
    simp only [fracs, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hpq
    obtain ⟨-, hq1, hqn⟩ := hpq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    by_cases heq : (r : ℝ) = p / q
    · -- the same point, written with a multiple of the reduced denominator
      have hrq : r = (p : ℚ) / (q : ℚ) := by
        have : ((r : ℚ) : ℝ) = (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) := by push_cast; exact heq
        exact_mod_cast this
      have hdvd : (r.den : ℤ) ∣ q := by
        have h := Rat.den_dvd (p : ℤ) (q : ℤ)
        rw [Rat.divInt_eq_div] at h
        push_cast at h
        rwa [← hrq] at h
      have hle : r.den ≤ q := Nat.le_of_dvd (by omega) (by exact_mod_cast hdvd)
      calc tent (n + 1) p q r ≤ 1 / (q : ℝ) := tent_le _ _ _ _
        _ ≤ 1 / (r.den : ℝ) := one_div_le_one_div_of_le hq0 (by exact_mod_cast hle)
    · -- a different fraction lies at distance at least `1 / (r.den * q)`
      rw [tent_eq_zero]
      · positivity
      set k : ℤ := (p0 : ℤ) * q - p * r.den with hkdef
      have hk : k ≠ 0 := by
        intro hk
        apply heq
        rw [hr, div_eq_div_iff hq0.ne' hqpos.ne']
        exact_mod_cast (by omega : (p0 : ℤ) * q = p * r.den)
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk
      have hdist : |(r : ℝ) - p / q| = |(k : ℝ)| / (r.den * q) := by
        rw [hr, div_sub_div _ _ hq0.ne' hqpos.ne', abs_div, abs_of_pos (mul_pos hq0 hqpos)]
        congr 2
        rw [hkdef]
        push_cast
        ring
      have hN : (r.den : ℝ) * q ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by
        have h1 : (r.den : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : r.den ≤ n + 1)
        have h2 : (q : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hqn
        have h3 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        calc (r.den : ℝ) * q ≤ (n + 1 : ℕ) * (n + 1 : ℕ) := by gcongr
          _ = (n + 1 : ℕ) * (n + 1 : ℕ) * 1 := (mul_one _).symm
          _ ≤ (n + 1 : ℕ) * (n + 1 : ℕ) * (n + 1 : ℕ) := by gcongr
          _ = ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
      rw [hdist, mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
      calc (r.den : ℝ) * q ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := hN
        _ = ((n + 1 : ℕ) : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * |(k : ℝ)| := by gcongr
  · have hmem : (p0, r.den) ∈ fracs n := by
      simp only [fracs, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by omega, r.den_pos, by omega⟩
    refine le_trans (le_of_eq ?_) (Finset.le_sup' (f := fun pq : ℕ × ℕ ↦ tent (n + 1) pq.1 pq.2 r)
      hmem)
    simp only [tent, hr, sub_self, abs_zero, mul_zero, sub_zero]
    rw [max_eq_right zero_le_one, mul_one]

/-- At an irrational point of the unit interval the approximations tend to zero. -/
private theorem popcornApprox_irrational {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hirr : Irrational x) :
    Tendsto (fun n ↦ popcornApprox n x) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (popcornApprox_nonneg n x), fun ε hε ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := exists_nat_one_div_lt hε
  -- the finitely many fractions with denominator at most `Q` that could be close to `x`
  let T : Finset (ℕ × ℕ) := Finset.range (2 * Q + 1) ×ˢ Finset.Icc 1 Q
  have hev : ∀ pq ∈ T, ∀ᶠ n : ℕ in atTop,
      1 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * |x - pq.1 / pq.2| := by
    intro pq _
    have hd : 0 < |x - pq.1 / pq.2| := by
      rw [abs_pos, sub_ne_zero]
      intro h
      exact hirr.ne_rat (pq.1 / pq.2 : ℚ) (by push_cast; exact h)
    filter_upwards [eventually_ge_atTop ⌈1 / |x - pq.1 / pq.2|⌉₊] with n hn
    have h1 : 1 / |x - pq.1 / pq.2| ≤ ((n + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / |x - pq.1 / pq.2|⌉₊ ≤ n + 1))
    have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    have h3 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by
      calc ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ h2 (by norm_num)
    rw [div_le_iff₀ hd] at h1
    nlinarith
  filter_upwards [(Filter.eventually_all_finset T).2 hev] with n hn
  refine lt_of_le_of_lt ?_ hQ
  apply Finset.sup'_le
  rintro ⟨p, q⟩ hpq
  simp only [fracs, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hpq
  obtain ⟨-, hq1, -⟩ := hpq
  by_cases hqQ : Q + 1 ≤ q
  · calc tent (n + 1) p q x ≤ 1 / (q : ℝ) := tent_le _ _ _ _
      _ ≤ 1 / ((Q : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hqQ)
  · rw [tent_eq_zero]
    · positivity
    by_cases hp : p ≤ 2 * Q
    · exact hn (p, q) (by
        simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]; omega)
    · -- such a fraction is at least `2`, hence at distance at least `1` from `x`
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
      have hpq2 : (2 : ℝ) ≤ p / q := by
        rw [le_div_iff₀ hqpos]
        exact_mod_cast (by omega : 2 * q ≤ p)
      have habs : 1 ≤ |x - p / q| := by
        rw [abs_sub_comm]
        exact le_trans (by linarith [hx.2]) (le_abs_self _)
      have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega))
      nlinarith

/-- **The popcorn function is a pointwise limit of continuous functions.** Let
$f:[0,1]\to\mathbb R$ be the popcorn function: $f(r)=1/q$ when $r=p/q$ is rational, written in
lowest terms with $q\ge1$ (so $f(0)=f(1)=1$), and $f(x)=0$ when $x$ is irrational. Then there
are continuous functions $f_n:[0,1]\to\mathbb R$ with $f_n(x)\to f(x)$ for every
$x\in[0,1]$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.16, p. 244, https://www.jirka.org/ra/. -/
theorem isBaireOne_popcorn_Icc (f : ℝ → ℝ)
    (hrat : ∀ r : ℚ, 0 ≤ r → r ≤ 1 → f r = 1 / r.den)
    (hirr : ∀ x ∈ Icc (0 : ℝ) 1, Irrational x → f x = 0) :
    IsBaireOne (fun x : Icc (0 : ℝ) 1 ↦ f x) := by
  refine ⟨fun n x ↦ popcornApprox n x,
    fun n ↦ (continuous_popcornApprox n).comp continuous_subtype_val, fun x ↦ ?_⟩
  change Tendsto (fun n ↦ popcornApprox n x) atTop (𝓝 (f x))
  by_cases hx : Irrational (x : ℝ)
  · rw [hirr x x.2 hx]
    exact popcornApprox_irrational x.2 hx
  · obtain ⟨r, hr⟩ : (x : ℝ) ∈ range ((↑) : ℚ → ℝ) := not_not.mp hx
    have h0 : 0 ≤ r := by exact_mod_cast hr.symm ▸ x.2.1
    have h1 : r ≤ 1 := by exact_mod_cast hr.symm ▸ x.2.2
    rw [← hr, hrat r h0 h1]
    exact tendsto_const_nhds.congr'
      (show (fun n ↦ popcornApprox n r) =ᶠ[atTop] fun _ ↦ 1 / (r.den : ℝ) from
        popcornApprox_rat h0 h1).symm

/-- Points `x` with `m! * x` an integer. -/
private abbrev factorialMultiples (m : ℕ) : Set ℝ := {x | ∃ k : ℤ, (m.factorial : ℝ) * x = k}

private theorem isBaireOne_indicator_factorialMultiples (m : ℕ) :
    IsBaireOne ((factorialMultiples m).indicator (1 : ℝ → ℝ)) := by
  refine ⟨fun n x ↦ (1 - sin (π * ((m.factorial : ℝ) * x)) ^ 2) ^ n, fun n ↦ by fun_prop,
    fun x ↦ ?_⟩
  change Tendsto (fun n ↦ (1 - sin (π * ((m.factorial : ℝ) * x)) ^ 2) ^ n) atTop
    (𝓝 ((factorialMultiples m).indicator (1 : ℝ → ℝ) x))
  by_cases hx : x ∈ factorialMultiples m
  · obtain ⟨k, hk⟩ := hx
    rw [indicator_of_mem (s := factorialMultiples m) ⟨k, hk⟩, hk,
      show π * (k : ℝ) = k * π by ring, sin_int_mul_pi]
    simp
  · rw [indicator_of_notMem hx]
    have hs : sin (π * ((m.factorial : ℝ) * x)) ≠ 0 := by
      rw [Ne, sin_eq_zero_iff]
      rintro ⟨k, hk⟩
      exact hx ⟨k, by
        have := pi_pos
        field_simp at hk
        linarith⟩
    have hsq : 0 < sin (π * ((m.factorial : ℝ) * x)) ^ 2 := by positivity
    exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (by linarith [sin_sq_le_one (π * ((m.factorial : ℝ) * x))]) (by linarith)

/-- **The Dirichlet function is an iterated pointwise limit of continuous functions.**
Let $f:\mathbb R\to\mathbb R$ be $1$ at rational and $0$ at irrational points.
There are functions $g_m:\mathbb R\to\mathbb R$, each a pointwise limit of continuous functions
on $\mathbb R$, with $g_m(x)\to f(x)$ for every $x$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.17, p. 245, https://www.jirka.org/ra/; the exercise is on $[0,1]$, and the version on the
whole real line is derived here. -/
theorem exists_isBaireOne_tendsto_indicator_rat :
    ∃ g : ℕ → ℝ → ℝ, (∀ m, IsBaireOne (g m)) ∧
      ∀ x, Tendsto (fun m ↦ g m x) atTop (𝓝 ((range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ) x)) := by
  refine ⟨fun m ↦ (factorialMultiples m).indicator (1 : ℝ → ℝ),
    isBaireOne_indicator_factorialMultiples,
    fun x ↦ ?_⟩
  by_cases hx : x ∈ range ((↑) : ℚ → ℝ)
  · obtain ⟨r, rfl⟩ := hx
    rw [indicator_of_mem (mem_range_self r)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop r.den] with m hm
    obtain ⟨c, hc⟩ := Nat.dvd_factorial r.den_pos hm
    refine (indicator_of_mem (s := factorialMultiples m) (show ∃ k : ℤ, _ from ⟨c * r.num, ?_⟩)
      (1 : ℝ → ℝ)).symm
    have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    conv_lhs => rw [← Rat.num_div_den r]
    rw [hc]
    push_cast
    field_simp
  · rw [indicator_of_notMem hx]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
    refine (indicator_of_notMem ?_ _).symm
    rintro ⟨k, hk⟩
    have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    exact hx ⟨(k / m.factorial : ℚ), by push_cast; field_simp; linarith⟩

/-- **The Dirichlet function is not a pointwise limit of continuous functions.** Let
$f:[0,1]\to\mathbb R$ be $1$ at rational and $0$ at irrational points. There is no sequence of
continuous functions $f_n:[0,1]\to\mathbb R$ with $f_n(x)\to f(x)$ for every $x\in[0,1]$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.2.17, p. 245, https://www.jirka.org/ra/.
This is stated in the exercise as background, not posed there as a problem to prove. The proof is
supplied here. -/
theorem not_isBaireOne_indicator_rat_Icc :
    ¬ IsBaireOne (fun x : Icc (0 : ℝ) 1 ↦ (range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ) (x : ℝ)) := by
  intro h
  have hd := h.dense_isGdelta_setOf_continuousAt.1
  have hempty : {x : Icc (0 : ℝ) 1 | ContinuousAt
      (fun x : Icc (0 : ℝ) 1 ↦ (range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ) (x : ℝ)) x} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hc
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hδ'⟩ := hc (1 / 2) (by norm_num)
    have hab : max ((x : ℝ) - δ) 0 < min ((x : ℝ) + δ) 1 :=
      max_lt (lt_min (by linarith) (by linarith [x.2.2])) (lt_min (by linarith [x.2.1]) one_pos)
    have mem : ∀ z : ℝ, max ((x : ℝ) - δ) 0 < z → z < min ((x : ℝ) + δ) 1 →
        z ∈ Icc (0 : ℝ) 1 ∧ dist z x < δ := by
      intro z hz1 hz2
      rw [max_lt_iff] at hz1
      rw [lt_min_iff] at hz2
      refine ⟨⟨hz1.2.le, hz2.2.le⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
    obtain ⟨y, hy, hy1, hy2⟩ := exists_irrational_btwn hab
    have h1 := hδ' (x := ⟨r, (mem r hr1 hr2).1⟩) (mem r hr1 hr2).2
    have h2 := hδ' (x := ⟨y, (mem y hy1 hy2).1⟩) (mem y hy1 hy2).2
    rw [indicator_of_mem (mem_range_self r)] at h1
    rw [indicator_of_notMem hy] at h2
    have := dist_triangle_right (1 : ℝ) 0
      ((range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ) (x : ℝ))
    simp only [Pi.one_apply, dist_zero_left, Real.dist_eq] at h1 h2 this ⊢
    norm_num at this
    rw [Real.norm_eq_abs] at h2
    linarith
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  simpa [hempty] using hd.nonempty

end Real
