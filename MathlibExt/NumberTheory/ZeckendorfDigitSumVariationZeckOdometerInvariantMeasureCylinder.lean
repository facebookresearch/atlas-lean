/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.NumberTheory.ZeckendorfOdometer
import MathlibExt.NumberTheory.ZeckendorfRenewal
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mass of a cylinder under the invariant measure of the Zeckendorf odometer

The theorem `zeckOdometer_invariant_measure_cylinder` computes the mass of the cylinder of
the digits `y_ℓ ⋯ y_2` of a Zeckendorf-adic integer `y` under any probability measure `μ` on
`ℕ → Bool` that is carried by the Zeckendorf-adic integers and preserved by the Zeckendorf
odometer `T`: it is `1 / φ ^ ℓ` if `y_ℓ = 1` and `1 / φ ^ (ℓ - 1)` if `y_ℓ = 0`.

The proof first determines `β = μ {x | x_2 = 1}`. Invariance under `T` gives
`μ {x | x_2 = 0, x_3 = 0} = β` and `μ {x | x_2 = 0, x_3 = 1} = μ {x | x_2 = 1, x_3 = 0, x_4 = 0}`,
and the renewal law `zeckOdometer_invariant_measure_renewal` gives
`μ {x | x_2 = 1, x_3 = 0, x_4 = 1} = β ^ 2`. Hence `β ^ 2 - 3 β + 1 = 0`, so `β = φ⁻²`.
An induction on `ℓ` then splits the cylinder of `y_ℓ ⋯ y_2` according to the digit `x_{ℓ+1}`:
after a digit `1` the next digit vanishes almost surely, and after a digit `0` the renewal
law shows that the next digit is `1` with conditional probability `β`.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, Proposition 15.
-/

namespace MetaMathlibExt

open MeasureTheory

namespace zeckOdometer_invariant_measure_cylinder

open scoped goldenRatio

private abbrev digit (i : ℕ) (b : Bool) : Set (ℕ → Bool) := {x | x i = b}

private abbrev cyl (ℓ : ℕ) (y : ℕ → Bool) : Set (ℕ → Bool) :=
  {x | ∀ i, 2 ≤ i → i ≤ ℓ → x i = y i}

private lemma measurableSet_digit (i : ℕ) (b : Bool) : MeasurableSet (digit i b) :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

private lemma measurableSet_cyl (ℓ : ℕ) (y : ℕ → Bool) : MeasurableSet (cyl ℓ y) := by
  simp only [cyl, Set.ofPred_forall]
  exact .iInter fun i => .iInter fun _ => .iInter fun _ => measurableSet_digit i (y i)

private lemma digit_two (P : ℕ → Prop) : (∀ i, 2 ≤ i → i ≤ 2 → P i) ↔ P 2 :=
  ⟨fun h => h 2 le_rfl le_rfl, fun h _ hi hi' => le_antisymm hi' hi ▸ h⟩

private def oneDigit (i : ℕ) : Bool := decide (i = 2)

private lemma oneDigit_mem : oneDigit ∈ zeckAdic := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  simp [oneDigit]
  omega

private lemma odometer_two_eq_true {x : ℕ → Bool} :
    zeckOdometer x 2 = true ↔ x 2 = false ∧ x 3 = false := by
  rw [zeckOdometer_apply_eq_true_iff]
  constructor
  · rintro (⟨⟨-, h⟩, -⟩ | ⟨-, i, hi, hi', -⟩)
    · exact h
    · omega
  · exact fun h => Or.inl ⟨⟨le_rfl, h⟩, fun i hi hi' => by omega⟩

private lemma odometer_three_eq_true {x : ℕ → Bool} :
    zeckOdometer x 3 = true ↔ (x 3 = false ∧ x 4 = false ∧ ¬(x 2 = false ∧ x 3 = false)) ∨
      (x 3 = true ∧ x 2 = false ∧ x 3 = false) := by
  rw [zeckOdometer_apply_eq_true_iff]
  constructor
  · rintro (⟨⟨-, h, h'⟩, hm⟩ | ⟨h, i, hi, hi', hq⟩)
    · exact Or.inl ⟨h, h', fun hq => hm 2 (by omega) ⟨le_rfl, hq⟩⟩
    · obtain rfl : i = 2 := by omega
      exact Or.inr ⟨h, hq⟩
  · rintro (⟨h, h', hn⟩ | ⟨h, hq⟩)
    · refine Or.inl ⟨⟨by omega, h, h'⟩, fun i hi hq => ?_⟩
      obtain rfl : i = 2 := by omega
      exact hn hq.2
    · exact Or.inr ⟨h, 2, by omega, le_rfl, hq⟩

-- The odometer moves `x_2 x_3 = 00` to `x_2 = 1`, and `x_2 x_3 x_4 = 100` to `x_2 x_3 = 01`.
private lemma preimage_digit_two :
    zeckOdometer ⁻¹' digit 2 true = digit 2 false ∩ digit 3 false := by
  ext x
  exact odometer_two_eq_true

private lemma preimage_digits_two_three :
    zeckOdometer ⁻¹' (digit 2 false ∩ digit 3 true) =
      digit 2 true ∩ digit 3 false ∩ digit 4 false := by
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have h2 := @odometer_two_eq_true x
  have h3 := @odometer_three_eq_true x
  revert h2 h3
  cases zeckOdometer x 2 <;> cases zeckOdometer x 3 <;> cases x 2 <;> cases x 3 <;>
    cases x 4 <;> simp

variable {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]

private lemma split (s : Set (ℕ → Bool)) (j : ℕ) :
    μ.real (s ∩ digit j false) + μ.real (s ∩ digit j true) = μ.real s := by
  have hs : s \ digit j true = s ∩ digit j false := by
    ext x
    simp
  rw [← hs]
  exact measureReal_sdiff_add_inter (measurableSet_digit j true)

private lemma null_of_notMem (hX : μ zeckAdicᶜ = 0) {s : Set (ℕ → Bool)}
    (h : ∀ x ∈ s, x ∉ zeckAdic) : μ.real s = 0 :=
  measureReal_mono_null (s₂ := zeckAdicᶜ) (fun x hx => h x hx) (by simp [Measure.real, hX])

-- The renewal law after a prefix ending in a zero, applied to the single digit `1`.
private lemma renewal_step (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {k : ℕ} (hk : 2 ≤ k) {y : ℕ → Bool} (hy : y ∈ zeckAdic) :
    μ.real ({x | x (k + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ k → x i = y i} ∩ digit (k + 2) true) =
      μ.real {x | x (k + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ k → x i = y i} *
        μ.real (digit 2 true) := by
  have h := (zeckOdometer_invariant_measure_renewal μ hX hT (ℓ₀ := 2) hk hy oneDigit_mem).1
  simp only [digit_two, oneDigit, decide_true] at h
  have hE : MeasurableSet
      {x : ℕ → Bool | x (k + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ k → x i = y i} :=
    (measurableSet_digit _ _).inter (measurableSet_cyl k y)
  have hm := ProbabilityTheory.cond_mul_eq_inter hE {x | x (2 + k) = true} μ
  rw [h] at hm
  have hd : digit (k + 2) true = {x | x (2 + k) = true} := by rw [Nat.add_comm]
  rw [hd, measureReal_def, measureReal_def, measureReal_def, ← hm, ENNReal.toReal_mul]
  exact mul_comm _ _

private lemma inv_goldenRatio_eq : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

private lemma inv_goldenRatio_add_sq : φ⁻¹ + φ⁻¹ ^ 2 = 1 := by
  rw [inv_goldenRatio_eq]
  linear_combination Real.goldenRatio_sq

private lemma base (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    μ.real (digit 2 true) = φ⁻¹ ^ 2 ∧ μ.real (digit 2 false) = φ⁻¹ ∧
      μ.real (digit 2 false ∩ digit 3 true) = φ⁻¹ ^ 3 := by
  have hcompl : μ.real (digit 2 true) + μ.real (digit 2 false) = 1 := by
    have h := measureReal_add_measureReal_compl (μ := μ) (measurableSet_digit 2 true)
    rwa [probReal_univ, show (digit 2 true)ᶜ = digit 2 false by ext; simp] at h
  have hT1 : μ.real (digit 2 false ∩ digit 3 false) = μ.real (digit 2 true) := by
    rw [← preimage_digit_two,
      hT.measureReal_preimage (measurableSet_digit 2 true).nullMeasurableSet]
  have hT2 : μ.real (digit 2 true ∩ digit 3 false ∩ digit 4 false) =
      μ.real (digit 2 false ∩ digit 3 true) := by
    rw [← preimage_digits_two_three, hT.measureReal_preimage
      ((measurableSet_digit 2 false).inter (measurableSet_digit 3 true)).nullMeasurableSet]
  have h3 := split (μ := μ) (digit 2 false) 3
  have h5 := split (μ := μ) (digit 2 true) 3
  have h5' : μ.real (digit 2 true ∩ digit 3 true) = 0 := null_of_notMem hX fun x hx hx' => by
    have := hx'.2.2 2
    simp_all
  have h6 := split (μ := μ) (digit 2 true ∩ digit 3 false) 4
  have h7 := renewal_step hX hT (k := 2) le_rfl oneDigit_mem
  have hE : {x : ℕ → Bool | x (2 + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ 2 → x i = oneDigit i} =
      digit 2 true ∩ digit 3 false := by
    ext x
    simp [digit_two, oneDigit, and_comm]
  rw [hE] at h7
  rw [h5', add_zero] at h5
  rw [h5] at h7 h6
  set β := μ.real (digit 2 true)
  have h7' : μ.real (digit 2 true ∩ digit 3 false ∩ digit 4 true) = β * β := h7
  have hβ : β ^ 2 - 3 * β + 1 = 0 := by
    linear_combination -h7' + h6 - hT2 - h3 + hT1 - hcompl
  have hβ' : β = φ⁻¹ ^ 2 := by
    have hφ := Real.goldenRatio_sq
    have h1 := Real.one_lt_goldenRatio
    have hle : β ≤ 1 := measureReal_le_one
    rw [inv_goldenRatio_eq]
    have hprod : (β - (φ - 1) ^ 2) * (β - φ ^ 2) = 0 := by
      linear_combination hβ + (φ ^ 2 - φ + 1 - 2 * β) * hφ
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · nlinarith
  have hq := inv_goldenRatio_add_sq
  refine ⟨hβ', by linarith, ?_⟩
  rw [← hT2]
  linear_combination h6 - h7' + (1 - β - φ⁻¹ ^ 2) * hβ' - φ⁻¹ ^ 2 * hq

-- After a prefix ending in a zero, the next digit is one with probability `φ⁻²`.
private lemma upper_one (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {y : ℕ → Bool} (hy : y ∈ zeckAdic) (hyℓ : y ℓ = false)
    (hC : μ.real (cyl ℓ y) = φ⁻¹ ^ (ℓ - 1)) :
    μ.real (cyl ℓ y ∩ digit (ℓ + 1) true) = φ⁻¹ ^ (ℓ + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk
  · have hc : cyl (1 + 1) y = digit 2 false := by
      ext x
      simp only [Nat.reduceAdd, digit_two, Set.mem_ofPred_eq] at hyℓ ⊢
      rw [hyℓ]
    rw [hc]
    exact (base hX hT).2.2
  · have hE : cyl (k + 1) y = {x | x (k + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ k → x i = y i} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨(h (k + 1) (by omega) le_rfl).trans hyℓ, fun i hi hi' => h i hi (by omega)⟩
      · rintro ⟨h0, h⟩ i hi hi'
        rcases (show i ≤ k ∨ i = k + 1 by omega) with hi' | rfl
        · exact h i hi hi'
        · rw [h0, hyℓ]
    rw [hE, renewal_step hX hT hk hy, ← hE, hC, (base hX hT).1, Nat.add_sub_cancel, ← pow_add]

private lemma cyl_mass (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∀ y ∈ zeckAdic, μ.real (cyl ℓ y) = φ⁻¹ ^ (if y ℓ = true then ℓ else ℓ - 1) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    intro y _
    have hc : cyl 2 y = digit 2 (y 2) := by
      ext x
      simp [digit_two]
    rw [hc]
    cases y 2
    · simpa using (base hX hT).2.1
    · simpa using (base hX hT).1
  | succ ℓ hℓ ih =>
    intro y hy
    have hsplit : cyl (ℓ + 1) y = cyl ℓ y ∩ digit (ℓ + 1) (y (ℓ + 1)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · exact fun h => ⟨fun i hi hi' => h i hi (by omega), h (ℓ + 1) (by omega) le_rfl⟩
      · rintro ⟨h, h'⟩ i hi hi'
        rcases (show i ≤ ℓ ∨ i = ℓ + 1 by omega) with hi' | rfl
        · exact h i hi hi'
        · exact h'
    have hC := ih y hy
    have hs := split (μ := μ) (cyl ℓ y) (ℓ + 1)
    cases h1 : y (ℓ + 1)
    · rw [hsplit, h1, ite_eq_right (by simp), Nat.add_sub_cancel]
      cases h0 : y ℓ
      · rw [h0, ite_eq_right (by simp)] at hC
        rw [upper_one hX hT hℓ hy h0 hC, hC] at hs
        obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
        rw [Nat.add_sub_cancel] at hs
        linear_combination hs - φ⁻¹ ^ m * inv_goldenRatio_add_sq
      · have hn : μ.real (cyl ℓ y ∩ digit (ℓ + 1) true) = 0 :=
          null_of_notMem hX fun x hx hxX => by
            have h := hxX.2.2 ℓ
            have hxl := hx.1 ℓ hℓ le_rfl
            simp_all
        rw [h0, ite_eq_left rfl] at hC
        rw [hn, hC, add_zero] at hs
        exact hs
    · have h0 : y ℓ = false := (hy.2.2 ℓ).resolve_right (by simp [h1])
      rw [h0, ite_eq_right (by simp)] at hC
      rw [hsplit, h1, ite_eq_left rfl, upper_one hX hT hℓ hy h0 hC]

end zeckOdometer_invariant_measure_cylinder

open zeckOdometer_invariant_measure_cylinder in
/-- **Mass of a cylinder under the invariant measure.** Let
$\mathbb{X} \subseteq \{0,1\}^{\mathbb{N}}$ be the set of Zeckendorf-adic integers (sequences
with $x_0 = x_1 = 0$ and no two consecutive ones), let $T$ be the Zeckendorf odometer, and let
$\varphi$ be the golden ratio. Let $\mu$ be a probability measure on $\{0,1\}^{\mathbb{N}}$ with
$\mu(\mathbb{X}^c) = 0$ that is preserved by $T$. Let $\ell \ge 2$ and $y \in \mathbb{X}$, and let
$C = \{x : x_i = y_i \text{ for } 2 \le i \le \ell\}$ be the cylinder of the digits
$y_\ell \cdots y_2$. Then $\mu(C) = 1/\varphi^\ell$ if $y_\ell = 1$, and
$\mu(C) = 1/\varphi^{\ell - 1}$ if $y_\ell = 0$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 15 (`jis-2024-24.3.2-prop-15`), cylinder formula. -/
public theorem zeckOdometer_invariant_measure_cylinder (μ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {y : ℕ → Bool} (hy : y ∈ zeckAdic) :
    μ {x | ∀ i, 2 ≤ i → i ≤ ℓ → x i = y i} =
      ENNReal.ofReal (1 / Real.goldenRatio ^ (if y ℓ = true then ℓ else ℓ - 1)) := by
  have h : μ.real {x | ∀ i, 2 ≤ i → i ≤ ℓ → x i = y i} =
      Real.goldenRatio⁻¹ ^ (if y ℓ = true then ℓ else ℓ - 1) := cyl_mass hX hT hℓ y hy
  rw [← ofReal_measureReal, h, one_div, inv_pow]

end MetaMathlibExt
