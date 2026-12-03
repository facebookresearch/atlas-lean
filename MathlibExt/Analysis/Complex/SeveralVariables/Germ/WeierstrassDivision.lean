/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.DivisionSeries

/-!
# The Weierstrass division theorem for convergent power series germs

A power series `Φ` in `(z₁, w) ∈ ℂ × ℂⁿ` is *regular of order `k` in `z₁`* if `Φ(z₁, 0)` has a
zero of order exactly `k` at `z₁ = 0`: the coefficients of `z₁ʲ w⁰` vanish for `j < k` and the
coefficient of `z₁ᵏ w⁰` does not.

**Weierstrass division theorem.** Let `g ∈ 𝒪_{ℂⁿ⁺¹,0}` be regular of order `k` in `z₁`. Every
`f ∈ 𝒪_{ℂⁿ⁺¹,0}` can be written uniquely as `f = q g + r` with `q, r ∈ 𝒪_{ℂⁿ⁺¹,0}` and `r` a
polynomial in `z₁` of degree `< k` whose coefficients are convergent germs in `w`.

The remainder condition is stated on Taylor series: the coefficient of `z₁ʲ` of the Taylor series
of `r` vanishes for `j ≥ k`. The remaining coefficients are themselves Taylor series of convergent
germs in `w` (`holomorphicGerms.exists_taylorMap_eq_z1Coeff`).

The proof runs the contraction argument of `exists_division_of_l1Norm_lt` after normalising `g` to
`z₁ᵏ - L` and shrinking the polyradius, first in the `z₁`-direction and then in the
`w`-directions, until `L` is small (`exists_polyradius_l1Norm_lt`).

## Main declarations

* `MathlibExt.SeveralComplexVariables.IsRegularInZ1` and `holomorphicGerms.IsRegularInZ1`.
* `MathlibExt.SeveralComplexVariables.exists_polyradius_l1Norm_lt`.
* `MathlibExt.SeveralComplexVariables.exists_division_of_isRegularInZ1` and
  `MathlibExt.SeveralComplexVariables.eq_zero_of_mul_eq_of_isRegularInZ1`: division of power
  series with finite weighted norm, and its uniqueness.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.exists_weierstrass_division`,
  `holomorphicGerms.weierstrass_division_unique` and
  `holomorphicGerms.existsUnique_weierstrass_division`.

## References

* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Chapter 2, §1.
* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public noncomputable section

open Filter Topology MvPowerSeries

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-- A power series in `(z₁, w)` is regular of order `k` in `z₁` if the coefficients of `z₁ʲ w⁰`
vanish for `j < k` and the coefficient of `z₁ᵏ w⁰` does not. -/
def IsRegularInZ1 (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (k : ℕ) : Prop :=
  (∀ j < k, coeff (Finsupp.cons j 0) Φ = 0) ∧ coeff (Finsupp.cons k 0) Φ ≠ 0

private theorem coeff_cons_zero_X_zero_pow (j k : ℕ) :
    coeff (Finsupp.cons j 0) ((X 0 : MvPowerSeries (Fin (n + 1)) ℂ) ^ k) =
      if j = k then 1 else 0 := by
  rw [← coeff_z1Coeff, z1Coeff_X_zero_pow]
  split_ifs <;> simp

/-- Let `R₀` be a polyradius with positive entries and suppose `L` has finite weighted `ℓ¹` norm at
`R₀`. If the coefficients of `z₁ʲ w⁰` of `L` vanish for all `j ≤ k`, there is a polyradius `R ≤ R₀`
with positive entries and `l1Norm R L < (R 0) ^ k`, where `R 0` is the first radius after
shrinking: `L` becomes small compared with `z₁ᵏ` on a small enough polydisc. -/
theorem exists_polyradius_l1Norm_lt {R₀ : Fin (n + 1) → ℝ} (hR₀ : ∀ i, 0 < R₀ i)
    {L : MvPowerSeries (Fin (n + 1)) ℂ} (hL : HasL1Bound R₀ L) {k : ℕ}
    (hc : ∀ j ≤ k, coeff (Finsupp.cons j 0) L = 0) :
    ∃ R : Fin (n + 1) → ℝ, (∀ i, 0 < R i) ∧ (∀ i, R i ≤ R₀ i) ∧ l1Norm R L < R 0 ^ k := by
  classical
  have hr0 : ∀ i, 0 ≤ R₀ i := fun i => (hR₀ i).le
  -- the part of `L` consisting of pure powers of `z₁`
  set P : MvPowerSeries (Fin (n + 1)) ℂ := fun m => if Finsupp.tail m = 0 then coeff m L else 0
  have hcoeffP : ∀ m, coeff m P = if Finsupp.tail m = 0 then coeff m L else 0 := fun m => rfl
  have hPle : ∀ R : Fin (n + 1) → ℝ, (∀ i, 0 ≤ R i) → HasL1Bound R L →
      HasL1Bound R P ∧ l1Norm R P ≤ l1Norm R L := by
    intro R hR hLR
    have hterm : ∀ m, ‖coeff m P‖ * polyradiusWeight R m ≤ ‖coeff m L‖ * polyradiusWeight R m :=
      fun m => by
        rw [hcoeffP]
        split_ifs
        · exact le_rfl
        · rw [norm_zero, zero_mul]
          exact mul_nonneg (norm_nonneg _) (polyradiusWeight_nonneg hR m)
    have hP : HasL1Bound R P := Summable.of_nonneg_of_le
      (fun m => mul_nonneg (norm_nonneg _) (polyradiusWeight_nonneg hR m)) hterm hLR
    exact ⟨hP, Summable.tsum_le_tsum hterm hP hLR⟩
  have hsuppP : ∀ m, coeff m P ≠ 0 → k + 1 ≤ m 0 := by
    intro m hm
    rw [hcoeffP] at hm
    split_ifs at hm with h
    · by_contra hlt
      refine hm ?_
      rw [← Finsupp.cons_tail m, h, hc _ (by omega)]
    · exact absurd rfl hm
  have hsuppLP : ∀ m, coeff m (L - P) ≠ 0 → Finsupp.tail m ≠ 0 := by
    intro m hm htail
    rw [map_sub, hcoeffP, ite_eq_left htail, sub_self] at hm
    exact hm rfl
  set N : ℝ := l1Norm R₀ L
  have hN : 0 ≤ N := l1Norm_nonneg hr0 L
  set M : ℝ := N + 1
  have hM : 0 < M := by positivity
  set σ : ℝ := min (1 / 2) (R₀ 0 ^ k / (4 * M))
  have hσ0 : 0 < σ := lt_min (by norm_num) (by have := pow_pos (hR₀ 0) k; positivity)
  have hσ1 : σ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hσM : σ ≤ R₀ 0 ^ k / (4 * M) := min_le_right _ _
  set a : ℝ := (σ * R₀ 0) ^ k
  have ha : 0 < a := pow_pos (mul_pos hσ0 (hR₀ 0)) k
  set θ : ℝ := min (1 / 2) (a / (4 * M))
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hθM : θ ≤ a / (4 * M) := min_le_right _ _
  -- the polyradius shrunk in the `z₁`-direction, then in the `w`-directions
  set Rh : Fin (n + 1) → ℝ := Fin.cons (σ * R₀ 0) (Fin.tail R₀)
  set Rs : Fin (n + 1) → ℝ := Fin.cons (Rh 0) fun i => θ * Rh i.succ
  have hRh : ∀ i, 0 < Rh i := fun i => Fin.cases (mul_pos hσ0 (hR₀ 0)) (fun j => hR₀ _) i
  have hRhle : ∀ i, Rh i ≤ R₀ i := fun i => Fin.cases (mul_le_of_le_one_left (hr0 0) hσ1)
    (fun j => le_rfl) i
  have hRs : ∀ i, 0 < Rs i := fun i => Fin.cases (hRh 0) (fun j => mul_pos hθ0 (hRh _)) i
  have hRsle : ∀ i, Rs i ≤ Rh i := fun i => Fin.cases le_rfl
    (fun j => mul_le_of_le_one_left (hRh _).le hθ1) i
  have hRh0 : Rh 0 = σ * R₀ 0 := rfl
  have hRs0 : Rs 0 = σ * R₀ 0 := rfl
  have hRhs : ∀ i, 0 ≤ Rh i := fun i => (hRh i).le
  have hRss : ∀ i, 0 ≤ Rs i := fun i => (hRs i).le
  obtain ⟨hP₀, hP₀le⟩ := hPle R₀ hr0 hL
  have hLP₀ : HasL1Bound R₀ (L - P) := hL.sub hr0 hP₀
  -- the pure part gains `σ ^ (k + 1)`
  have hPh := hasL1Bound_shrink_head hr0 hP₀ hσ0.le hσ1 hsuppP
  have hPh' := l1Norm_shrink_head_le hr0 hP₀ hσ0.le hσ1 hsuppP
  have hPs : l1Norm Rs P ≤ σ ^ (k + 1) * N :=
    (l1Norm_le_of_le hRss hRsle hPh).trans (hPh'.trans
      (mul_le_mul_of_nonneg_left hP₀le (pow_nonneg hσ0.le _)))
  -- the rest gains `θ`
  have hLPh : HasL1Bound Rh (L - P) := hLP₀.mono hRhs hRhle
  have hLPs := hasL1Bound_shrink_tail hRhs hLPh hθ0.le hθ1 hsuppLP
  have hLPs' := l1Norm_shrink_tail_le hRhs hLPh hθ0.le hθ1 hsuppLP
  have hLPle : l1Norm Rh (L - P) ≤ 2 * N := by
    refine (l1Norm_le_of_le hRhs hRhle hLP₀).trans ?_
    rw [sub_eq_add_neg]
    refine (l1Norm_add_le hr0 hL hP₀.neg).trans ?_
    rw [l1Norm_neg]
    linarith
  have hLs : l1Norm Rs L ≤ θ * (2 * N) + σ ^ (k + 1) * N := by
    have hdecomp : L = (L - P) + P := (sub_add_cancel L P).symm
    rw [hdecomp]
    exact (l1Norm_add_le hRss hLPs (hPh.mono hRss hRsle)).trans
      (add_le_add (hLPs'.trans (mul_le_mul_of_nonneg_left hLPle hθ0.le)) hPs)
  refine ⟨Rs, hRs, fun i => (hRsle i).trans (hRhle i), ?_⟩
  rw [hRs0]
  refine lt_of_le_of_lt hLs ?_
  have h1 : θ * (2 * N) ≤ a / (4 * M) * (2 * N) := mul_le_mul_of_nonneg_right hθM (by positivity)
  have h2 : σ ^ (k + 1) * N ≤ a / (4 * M) * N := by
    have : σ ^ (k + 1) ≤ a / (4 * M) := by
      calc σ ^ (k + 1) = σ ^ k * σ := pow_succ σ k
        _ ≤ σ ^ k * (R₀ 0 ^ k / (4 * M)) := mul_le_mul_of_nonneg_left hσM (by positivity)
        _ = a / (4 * M) := by simp only [a, mul_pow]; ring
    exact mul_le_mul_of_nonneg_right this hN
  have h3 : a / (4 * M) * (2 * N) + a / (4 * M) * N < a := by
    have hNM : N < M := by simp [M]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem coeff_cons_zero_sub_C_mul {k : ℕ} {F : MvPowerSeries (Fin (n + 1)) ℂ}
    (hreg : IsRegularInZ1 F k) (j : ℕ) (hj : j ≤ k) :
    coeff (Finsupp.cons j 0)
      (X 0 ^ k - C (coeff (Finsupp.cons k 0) F)⁻¹ * F : MvPowerSeries (Fin (n + 1)) ℂ) = 0 := by
  rw [map_sub, coeff_cons_zero_X_zero_pow, coeff_C_mul]
  rcases hj.lt_or_eq with hj | rfl
  · rw [ite_eq_right hj.ne, hreg.1 j hj, mul_zero, sub_zero]
  · rw [ite_eq_left rfl, inv_mul_cancel₀ hreg.2, sub_self]

private theorem C_mul_X_pow_sub {k : ℕ} {F : MvPowerSeries (Fin (n + 1)) ℂ}
    (hreg : IsRegularInZ1 F k) :
    C (coeff (Finsupp.cons k 0) F) *
      (X 0 ^ k - (X 0 ^ k - C (coeff (Finsupp.cons k 0) F)⁻¹ * F)) = F := by
  rw [sub_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hreg.2, map_one, one_mul]

/-- **Weierstrass division for power series with finite weighted norm.** If `F` is regular of
order `k` in `z₁` and `F`, `G` have finite norm for the polyradius `R₀`, then on a smaller
polydisc `G = Q F + r` with `Q`, `r` of finite norm and `r` of degree `< k` in `z₁`. -/
theorem exists_division_of_isRegularInZ1 {R₀ : Fin (n + 1) → ℝ} (hR₀ : ∀ i, 0 < R₀ i)
    {F G : MvPowerSeries (Fin (n + 1)) ℂ} (hF : HasL1Bound R₀ F) (hG : HasL1Bound R₀ G) {k : ℕ}
    (hreg : IsRegularInZ1 F k) :
    ∃ R : Fin (n + 1) → ℝ, (∀ i, 0 < R i) ∧ (∀ i, R i ≤ R₀ i) ∧
      ∃ Q r : MvPowerSeries (Fin (n + 1)) ℂ, HasL1Bound R Q ∧ HasL1Bound R r ∧
        (∀ j, k ≤ j → z1Coeff r j = 0) ∧ G = Q * F + r := by
  have hr0 : ∀ i, 0 ≤ R₀ i := fun i => (hR₀ i).le
  set c := coeff (Finsupp.cons k 0) F
  set L : MvPowerSeries (Fin (n + 1)) ℂ := X 0 ^ k - C c⁻¹ * F
  have hL : HasL1Bound R₀ L :=
    (hasL1Bound_X_zero_pow R₀ k).sub hr0 ((hasL1Bound_C _ R₀).mul hr0 hF)
  obtain ⟨R, hR, hRle, hsmall⟩ :=
    exists_polyradius_l1Norm_lt hR₀ hL (coeff_cons_zero_sub_C_mul hreg)
  have hRs : ∀ i, 0 ≤ R i := fun i => (hR i).le
  obtain ⟨Q, r, hQ, hr, hrdeg, hdiv⟩ :=
    exists_division_of_l1Norm_lt hR (hG.mono hRs hRle) (hL.mono hRs hRle) hsmall
  refine ⟨R, hR, hRle, Q * C c⁻¹, r, hQ.mul hRs (hasL1Bound_C _ R), hr, hrdeg, ?_⟩
  rw [hdiv]
  congr 1
  simp only [L, sub_sub_cancel]
  ring

/-- **Uniqueness in Weierstrass division for power series with finite weighted norm.** If `F` is
regular of order `k` in `z₁`, `F` and `A` have finite norm and `A F` has degree `< k` in `z₁`,
then `A = 0`. -/
theorem eq_zero_of_mul_eq_of_isRegularInZ1 {R₀ : Fin (n + 1) → ℝ} (hR₀ : ∀ i, 0 < R₀ i)
    {F A B : MvPowerSeries (Fin (n + 1)) ℂ} (hF : HasL1Bound R₀ F) (hA : HasL1Bound R₀ A)
    {k : ℕ} (hreg : IsRegularInZ1 F k) (hB : ∀ j, k ≤ j → z1Coeff B j = 0) (h : A * F = B) :
    A = 0 := by
  have hr0 : ∀ i, 0 ≤ R₀ i := fun i => (hR₀ i).le
  set c := coeff (Finsupp.cons k 0) F
  set L : MvPowerSeries (Fin (n + 1)) ℂ := X 0 ^ k - C c⁻¹ * F
  have hL : HasL1Bound R₀ L :=
    (hasL1Bound_X_zero_pow R₀ k).sub hr0 ((hasL1Bound_C _ R₀).mul hr0 hF)
  obtain ⟨R, hR, hRle, hsmall⟩ :=
    exists_polyradius_l1Norm_lt hR₀ hL (coeff_cons_zero_sub_C_mul hreg)
  have hRs : ∀ i, 0 ≤ R i := fun i => (hR i).le
  have hAc : A * C c = 0 := by
    refine eq_zero_of_mul_X_pow_sub_eq hR (hL.mono hRs hRle) hsmall
      ((hA.mono hRs hRle).mul hRs (hasL1Bound_C _ R)) hB ?_
    rw [mul_assoc, C_mul_X_pow_sub hreg, h]
  calc A = A * C c * C c⁻¹ := by
        rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hreg.2, map_one, mul_one]
    _ = 0 := by rw [hAc, zero_mul]

namespace holomorphicGerms

/-- A convergent germ at the origin of `ℂⁿ⁺¹` is regular of order `k` in `z₁` if its Taylor series
is. -/
def IsRegularInZ1 (g : holomorphicGerms (n + 1)) (k : ℕ) : Prop :=
  SeveralComplexVariables.IsRegularInZ1 (taylorMap g) k

/-- The coefficients in `z₁` of the Taylor series of a convergent germ are Taylor series of
convergent germs in the remaining variables. -/
theorem exists_taylorMap_eq_z1Coeff (g : holomorphicGerms (n + 1)) (j : ℕ) :
    ∃ a : holomorphicGerms n, taylorMap a = z1Coeff (taylorMap g) j := by
  obtain ⟨R, hR, hg⟩ := mem_range_taylorMap_iff_exists_hasL1Bound.1 ⟨g, rfl⟩
  exact mem_range_taylorMap_iff_exists_hasL1Bound.2
    ⟨Fin.tail R, fun i => hR _, (HasL1Bound.z1Coeff hR hg j)⟩

private theorem exists_common_polyradius (f g : holomorphicGerms (n + 1)) :
    ∃ R : Fin (n + 1) → ℝ, (∀ i, 0 < R i) ∧ HasL1Bound R (taylorMap f) ∧
      HasL1Bound R (taylorMap g) := by
  obtain ⟨R₁, hR₁, hf⟩ := mem_range_taylorMap_iff_exists_hasL1Bound.1 ⟨f, rfl⟩
  obtain ⟨R₂, hR₂, hg⟩ := mem_range_taylorMap_iff_exists_hasL1Bound.1 ⟨g, rfl⟩
  have hR : ∀ i, 0 < min (R₁ i) (R₂ i) := fun i => lt_min (hR₁ i) (hR₂ i)
  exact ⟨fun i => min (R₁ i) (R₂ i), hR,
    hf.mono (fun i => (hR i).le) fun i => min_le_left _ _,
    hg.mono (fun i => (hR i).le) fun i => min_le_right _ _⟩

/-- **Weierstrass division theorem, existence.** If `g` is regular of order `k` in `z₁`, every
convergent germ `f` can be written as `f = q g + r` with `r` of degree `< k` in `z₁`. -/
theorem exists_weierstrass_division {g : holomorphicGerms (n + 1)} {k : ℕ}
    (hg : IsRegularInZ1 g k) (f : holomorphicGerms (n + 1)) :
    ∃ q r : holomorphicGerms (n + 1), (∀ j, k ≤ j → z1Coeff (taylorMap r) j = 0) ∧
      f = q * g + r := by
  obtain ⟨R₀, hR₀, hf, hg'⟩ := exists_common_polyradius f g
  obtain ⟨R, hR, -, Q, r, hQ, hr, hrdeg, hdiv⟩ := exists_division_of_isRegularInZ1 hR₀ hg' hf hg
  obtain ⟨q, rfl⟩ := mem_range_taylorMap_iff_exists_hasL1Bound.2 ⟨R, hR, hQ⟩
  obtain ⟨r', rfl⟩ := mem_range_taylorMap_iff_exists_hasL1Bound.2 ⟨R, hR, hr⟩
  refine ⟨q, r', hrdeg, taylorMap_injective ?_⟩
  rw [map_add, map_mul]
  exact hdiv

/-- **Weierstrass division theorem, uniqueness.** If `g` is regular of order `k` in `z₁` and
`q g + r = q' g + r'` with `r`, `r'` of degree `< k` in `z₁`, then `q = q'` and `r = r'`. -/
theorem weierstrass_division_unique {g : holomorphicGerms (n + 1)} {k : ℕ}
    (hg : IsRegularInZ1 g k) {q r q' r' : holomorphicGerms (n + 1)}
    (hr : ∀ j, k ≤ j → z1Coeff (taylorMap r) j = 0)
    (hr' : ∀ j, k ≤ j → z1Coeff (taylorMap r') j = 0) (h : q * g + r = q' * g + r') :
    q = q' ∧ r = r' := by
  obtain ⟨R₀, hR₀, hA, hg'⟩ := exists_common_polyradius (q - q') g
  have hqq : q - q' = 0 := by
    refine taylorMap_injective ?_
    rw [map_zero]
    refine eq_zero_of_mul_eq_of_isRegularInZ1 hR₀ hg' hA hg
      (B := taylorMap (r' - r)) (fun j hj => by rw [map_sub, z1Coeff_sub, hr j hj, hr' j hj,
        sub_self]) ?_
    rw [← map_mul]
    congr 1
    linear_combination h
  have hq : q = q' := sub_eq_zero.1 hqq
  subst hq
  exact ⟨rfl, add_left_cancel h⟩

/-- **Weierstrass division theorem.** If `g` is regular of order `k` in `z₁`, every convergent
germ `f` is `q g + r` for a unique pair `(q, r)` with `r` of degree `< k` in `z₁`. -/
theorem existsUnique_weierstrass_division {g : holomorphicGerms (n + 1)} {k : ℕ}
    (hg : IsRegularInZ1 g k) (f : holomorphicGerms (n + 1)) :
    ∃! qr : holomorphicGerms (n + 1) × holomorphicGerms (n + 1),
      (∀ j, k ≤ j → z1Coeff (taylorMap qr.2) j = 0) ∧ f = qr.1 * g + qr.2 := by
  obtain ⟨q, r, hr, hf⟩ := exists_weierstrass_division hg f
  refine ⟨(q, r), ⟨hr, hf⟩, fun ⟨q', r'⟩ ⟨hr', hf'⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ := weierstrass_division_unique hg hr' hr (hf'.symm.trans hf)
  rfl

end holomorphicGerms

end MathlibExt.SeveralComplexVariables
