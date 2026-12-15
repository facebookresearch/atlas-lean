/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.DifferentRamificationTower
public import MathlibExt.NumberTheory.Padics.ZpExtensionDifferent

/-!
# The different of the layers in Tate's trace theorem

Let `K_∞ / K` be a totally ramified Galois extension with group `Γ ≅ ℤ_p`, with layers `K_n`, and
let `L_0 / K` be a finite Galois extension with `Gal(L_0/K)^v = 1` for `v ≥ h`, and `L_n = L_0 K_n`.
The proof of Fontaine–Ouyang's Proposition 1.95 (Tate's trace theorem) bounds the different of
`L_n / K_n` by (1.55):

`v_K(𝔇_{L_n/K_n}) = ∫_{-1}^{∞} (|Gal(K_n/K)^v|⁻¹ - |Gal(L_n/K)^v|⁻¹) dv`,

which is at most `∫_{-1}^{h} |Gal(K_n/K)^v|⁻¹ dv` as `Gal(L_n/K)^v = Gal(K_n/K)^v` for `v ≥ h`,
and the latter tends to `0` as `n → ∞` by (1.68). This file proves these two steps and their
combination.

## Main results

* `IsDiscreteValuationRing.toNat_emultiplicity_differentIdeal_tower_div_le_integral_Ioc`: the
  bound, for `L ⊇ M ⊇ K` finite Galois over `K` whose upper ramification groups have the same
  orders from `h` on.
* `tendsto_integral_Ioc_inv_upperJumps_zero`: the limit, for real-valued jump data as in (1.68).
* `IsDiscreteValuationRing.tendsto_toNat_emultiplicity_differentIdeal_layers_div_zero`:
  `v_K(𝔇_{L_n/K_n}) → 0` for a family of towers `L n ⊇ M n ⊇ K` whose groups `Gal(M n/K)` have
  the upper ramification groups of (1.68).

## Scope

The orders (1.68) of the upper ramification groups of the layers and the equality of the orders
from `h` on are hypotheses. The reduction to `L = L_0 K_∞` and the passage from the different to
the trace (Corollary 1.79) are not part of this file, so Proposition 1.95 itself, a statement over
`K_∞`, does not follow from it alone.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.2,
  p. 37, formula (1.68), Proposition 1.95 and its proof; §1.3.5, p. 32, Corollary 1.83,
  formula (1.55).
-/

@[expose] public section

open IsLocalRing MeasureTheory Filter Topology

attribute [local instance] FractionRing.liftAlgebra

section Computation

-- A point of `(v 0, v n]` lies in `(v i, v (i + 1)]` for some `i < n`.
private theorem exists_mem_Ioc_jump {v : ℕ → ℝ} {u : ℝ} :
    ∀ {n : ℕ}, u ∈ Set.Ioc (v 0) (v n) → ∃ i < n, u ∈ Set.Ioc (v i) (v (i + 1))
  | 0, hu => absurd (hu.1.trans_le hu.2) (lt_irrefl _)
  | n + 1, hu => by
    by_cases h : u ≤ v n
    · obtain ⟨i, hi, hiu⟩ := exists_mem_Ioc_jump (n := n) ⟨hu.1, h⟩
      exact ⟨i, hi.trans (Nat.lt_succ_self n), hiu⟩
    · exact ⟨n, Nat.lt_succ_self n, not_le.mp h, hu.2⟩

-- With steps `v (i + 1) = v i + e` from `n₁` on and `e > 0`, the jumps pass every real number.
private theorem exists_le_jump {e : ℝ} (he : 0 < e) {v : ℕ → ℝ} {n₁ : ℕ}
    (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e) (h : ℝ) : ∃ N, h ≤ v N := by
  have hlin : ∀ m : ℕ, v (n₁ + m) = v n₁ + e * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, hstep _ (Nat.le_add_right n₁ m), ih]
      push_cast
      ring
  obtain ⟨m, hm⟩ := exists_nat_ge ((h - v n₁) / e)
  refine ⟨n₁ + m, ?_⟩
  rw [hlin m]
  have := (div_le_iff₀ he).mp hm
  linarith

/-- **The integral in the proof of Tate's trace theorem tends to zero** (Fontaine–Ouyang, proof of
Proposition 1.95, from (1.68)). For the layers `K_n / K` of a totally ramified ℤ_p-extension,
Fontaine–Ouyang use `∫_{-1}^{h} |Gal(K_n/K)^v|⁻¹ dv → 0` as `n → ∞`, with
`g n v = |Gal(K_n/K)^v|` given by (1.68). This theorem is that limit for arbitrary real jump data.
Let `p > 1` and `e > 0` be real numbers, and `v : ℕ → ℝ` a sequence with `v 0 = -1` and
`v (i + 1) = v i + e` for `i ≥ n₁`. For each `n : ℕ` let `g n : ℝ → ℝ` take the value
`p ^ (n - i)` on `(v i, v (i + 1)]` for `i < n`, and the value `1` on `(v n, ∞)`. Then for every
real `h`,

`∫_{-1}^{h} (g n u)⁻¹ du → 0` as `n → ∞`,

the integral being over `(-1, h]`. -/
theorem tendsto_integral_Ioc_inv_upperJumps_zero {p e : ℝ} (hp : 1 < p) (he : 0 < e)
    {v : ℕ → ℝ} (hv0 : v 0 = -1) {n₁ : ℕ} (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e)
    {g : ℕ → ℝ → ℝ}
    (hg : ∀ n i, i < n → ∀ u ∈ Set.Ioc (v i) (v (i + 1)), g n u = p ^ (n - i))
    (hg_top : ∀ n u, v n < u → g n u = 1) (h : ℝ) :
    Tendsto (fun n : ℕ => ∫ u in Set.Ioc (-1 : ℝ) h, (g n u)⁻¹) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨N, hN⟩ := exists_le_jump he hstep h
  -- the integrand is nonnegative on `(-1, h]`
  have hnonneg : ∀ n, ∀ u ∈ Set.Ioc (-1 : ℝ) h, 0 ≤ (g n u)⁻¹ := by
    intro n u hu
    rcases le_or_gt u (v n) with hun | hun
    · obtain ⟨i, hi, hiu⟩ := exists_mem_Ioc_jump (v := v) (n := n) ⟨by rw [hv0]; exact hu.1, hun⟩
      rw [hg n i hi u hiu]
      positivity
    · rw [hg_top n u hun, inv_one]
      exact zero_le_one
  -- for `n ≥ N` it is at most `p ^ (N - n)` on `(-1, h]`
  have hbound : ∀ n, N ≤ n → ∀ u ∈ Set.Ioc (-1 : ℝ) h, (g n u)⁻¹ ≤ (p ^ (n - N))⁻¹ := by
    intro n hn u hu
    obtain ⟨i, hi, hiu⟩ :=
      exists_mem_Ioc_jump (v := v) (n := N) ⟨by rw [hv0]; exact hu.1, hu.2.trans hN⟩
    rw [hg n i (hi.trans_le hn) u hiu]
    exact inv_anti₀ (pow_pos hp0 _) (pow_le_pow_right₀ hp.le (by omega))
  have hlim : Tendsto (fun n : ℕ => volume.real (Set.Ioc (-1 : ℝ) h) * (p ^ (n - N))⁻¹)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (p ^ (n - N))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp)).comp
        (tendsto_sub_atTop_nat N)
    have h2 := h1.const_mul (volume.real (Set.Ioc (-1 : ℝ) h))
    rwa [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => setIntegral_nonneg measurableSet_Ioc (hnonneg n)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  calc ∫ u in Set.Ioc (-1 : ℝ) h, (g n u)⁻¹
      ≤ ∫ _ in Set.Ioc (-1 : ℝ) h, (p ^ (n - N))⁻¹ :=
        integral_mono_of_nonneg
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (hnonneg n)))
          (integrableOn_const measure_Ioc_lt_top.ne)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (hbound n hn)))
    _ = volume.real (Set.Ioc (-1 : ℝ) h) * (p ^ (n - N))⁻¹ := by
        rw [setIntegral_const, smul_eq_mul]

end Computation

namespace IsDiscreteValuationRing

section Tower

variable {A C B : Type*} (K M L : Type*) [CommRing A] [CommRing C] [CommRing B] [Field K]
  [Field M] [Field L] [Algebra A K] [Algebra A C] [Algebra A B] [Algebra C B] [Algebra A M]
  [Algebra A L] [Algebra C M] [Algebra B L] [Algebra K M] [Algebra K L]
  [IsScalarTower A C B] [IsScalarTower A K M] [IsScalarTower A C M] [IsScalarTower A K L]
  [IsScalarTower A B L] [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K]
  [FiniteDimensional K M] [Algebra.IsSeparable K M] [IsIntegralClosure C A M]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsDomain C] [IsDiscreteValuationRing C] [Module.IsTorsionFree A C]
  [IsLocalHom (algebraMap A C)] [Module.Finite A C]
  [Algebra.HasSeparableResidueFieldsAt A C (maximalIdeal A)]
  [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B]
  [IsLocalHom (algebraMap A B)] [Module.Finite A B]
  [Algebra.HasSeparableResidueFieldsAt A B (maximalIdeal A)]
  [Module.IsTorsionFree C B] [IsLocalHom (algebraMap C B)] [Module.Finite C B]
  (G Q : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
  [Group Q] [Finite Q] [MulSemiringAction Q C] [IsGaloisGroup Q A C]

include K M L in
/-- **The bound on the different in the proof of Tate's trace theorem** (Fontaine–Ouyang, proof
of Proposition 1.95, from (1.55)). In the setting of
`toNat_emultiplicity_differentIdeal_tower_div_eq_integral`, let `L ⊇ M ⊇ K` be finite Galois
over `K` with groups `G` and `Q`, and suppose that the upper ramification groups
`Gal(L/K)^v = upperRamificationGroup G 𝔪_B v` and `Gal(M/K)^v = upperRamificationGroup Q 𝔪_C v`
have the same order for every `v ≥ h`. Then

`v_K(𝔇_{L/M}) ≤ ∫_{-1}^{h} |Gal(M/K)^v|⁻¹ dv`,

the integral being over `(-1, h]`, where `v_K(𝔇_{L/M})` is the exponent of `𝔪_B` in the
different of `B` over `C` divided by the ramification index `e_{L/K}` of `B` over `A`.

For a totally ramified `ℤ_p`-extension `K_∞` of a `p`-adic field `K` with layers `K_n`,
Fontaine–Ouyang apply this bound with `M = K_n` and `L = L_0 K_n`: after replacing `K` by some
`K_n` if necessary, they write the given finite extension of `K_∞` as `L_0 K_∞` with `L_0/K`
finite, Galois and linearly disjoint from `K_∞` over `K`, and take `h` such that
`Gal(L_0/K)^v = 1` for `v ≥ h`. -/
theorem toNat_emultiplicity_differentIdeal_tower_div_le_integral_Ioc {h : ℝ}
    (heq : ∀ v, h ≤ v → Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) =
      Nat.card (Ideal.upperRamificationGroup Q (maximalIdeal C) v)) :
    ((emultiplicity (maximalIdeal B) (differentIdeal C B)).toNat : ℝ) /
        (maximalIdeal B).ramificationIdx A ≤
      ∫ v in Set.Ioc (-1 : ℝ) h,
        (Nat.card (Ideal.upperRamificationGroup Q (maximalIdeal C) v) : ℝ)⁻¹ := by
  rw [toNat_emultiplicity_differentIdeal_tower_div_eq_integral K M L G Q]
  have : FaithfulSMul G B := IsGaloisGroup.faithful A
  have : FaithfulSMul Q C := IsGaloisGroup.faithful A
  -- the two inverse orders are integrable on `(-1, h]`
  have hq : IntegrableOn
      (fun v => (Nat.card (Ideal.upperRamificationGroup Q (maximalIdeal C) v) : ℝ)⁻¹)
      (Set.Ioc (-1 : ℝ) h) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).sub
      ((integrableOn_one_sub_inv_card_upperRamificationGroup (B := C) Q).mono_set
        Set.Ioc_subset_Ioi_self)).congr_fun (fun v _ => sub_sub_cancel _ _) measurableSet_Ioc
  have hg : IntegrableOn
      (fun v => (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹)
      (Set.Ioc (-1 : ℝ) h) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).sub
      ((integrableOn_one_sub_inv_card_upperRamificationGroup (B := B) G).mono_set
        Set.Ioc_subset_Ioi_self)).congr_fun (fun v _ => sub_sub_cancel _ _) measurableSet_Ioc
  -- the integrand vanishes beyond `h`
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
    (fun v hv => by
      have hhv : h ≤ v := by
        by_contra hc
        exact hv.2 ⟨hv.1, (not_le.mp hc).le⟩
      rw [heq v hhv, sub_self])]
  exact setIntegral_mono_on (hq.sub hg) hq measurableSet_Ioc
    (fun v _ => sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _)))

end Tower

/-- **The different of the layers in Tate's trace theorem tends to zero** (Fontaine–Ouyang, proof
of Proposition 1.95, from (1.55) and (1.68)). For a totally ramified ℤ_p-extension `K_∞ / K` with
layers `K_n` and a finite Galois extension `L_0 / K` with `Gal(L_0/K)^v = 1` for `v ≥ h`,
Fontaine–Ouyang obtain `v_K(𝔇_{L_n/K_n}) → 0` for `L_n = L_0 K_n`. This theorem gives the same
conclusion for any family of towers `L n ⊇ M n ⊇ K`, finite Galois over `K` in the setting of
`toNat_emultiplicity_differentIdeal_tower_div_eq_integral`, with groups `G n` and `Q n`. Let `p > 1`
be a natural number, `e > 0` a real number, and `v : ℕ → ℝ` a sequence with `v 0 = -1` and
`v (i + 1) = v i + e` for `i ≥ n₁`. Suppose that the upper ramification groups `(Q n)^u` at
`𝔪_{C n}` have order `p ^ (n - i)` for `v i < u ≤ v (i + 1)`, `i < n`, and order `1` for `u > v n`,
as (1.68) gives for `Gal(K_n/K)`, and that `(G n)^u` at `𝔪_{B n}` has the order of `(Q n)^u` for
every `u ≥ h`. Then

`v_K(𝔇_{L n/M n}) → 0` as `n → ∞`,

where `v_K(𝔇_{L n/M n})` is the exponent of `𝔪_{B n}` in the different of `B n` over `C n` divided
by the ramification index `(𝔪_{B n}).ramificationIdx A`. -/
theorem tendsto_toNat_emultiplicity_differentIdeal_layers_div_zero
    {A : Type*} (K : Type*) (M L : ℕ → Type*) {C B G Q : ℕ → Type*}
    [CommRing A] [Field K] [Algebra A K] [IsDomain A] [IsDiscreteValuationRing A]
    [IsFractionRing A K]
    [∀ n, CommRing (C n)] [∀ n, CommRing (B n)] [∀ n, Field (M n)] [∀ n, Field (L n)]
    [∀ n, Algebra A (C n)] [∀ n, Algebra A (B n)] [∀ n, Algebra (C n) (B n)]
    [∀ n, Algebra A (M n)] [∀ n, Algebra A (L n)] [∀ n, Algebra (C n) (M n)]
    [∀ n, Algebra (B n) (L n)] [∀ n, Algebra K (M n)] [∀ n, Algebra K (L n)]
    [∀ n, IsScalarTower A (C n) (B n)] [∀ n, IsScalarTower A K (M n)]
    [∀ n, IsScalarTower A (C n) (M n)] [∀ n, IsScalarTower A K (L n)]
    [∀ n, IsScalarTower A (B n) (L n)]
    [∀ n, FiniteDimensional K (M n)] [∀ n, Algebra.IsSeparable K (M n)]
    [∀ n, IsIntegralClosure (C n) A (M n)]
    [∀ n, FiniteDimensional K (L n)] [∀ n, Algebra.IsSeparable K (L n)]
    [∀ n, IsIntegralClosure (B n) A (L n)]
    [∀ n, IsDomain (C n)] [∀ n, IsDiscreteValuationRing (C n)] [∀ n, Module.IsTorsionFree A (C n)]
    [∀ n, IsLocalHom (algebraMap A (C n))] [∀ n, Module.Finite A (C n)]
    [∀ n, Algebra.HasSeparableResidueFieldsAt A (C n) (maximalIdeal A)]
    [∀ n, IsDomain (B n)] [∀ n, IsDiscreteValuationRing (B n)] [∀ n, Module.IsTorsionFree A (B n)]
    [∀ n, IsLocalHom (algebraMap A (B n))] [∀ n, Module.Finite A (B n)]
    [∀ n, Algebra.HasSeparableResidueFieldsAt A (B n) (maximalIdeal A)]
    [∀ n, Module.IsTorsionFree (C n) (B n)] [∀ n, IsLocalHom (algebraMap (C n) (B n))]
    [∀ n, Module.Finite (C n) (B n)]
    [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, MulSemiringAction (G n) (B n)]
    [∀ n, IsGaloisGroup (G n) A (B n)]
    [∀ n, Group (Q n)] [∀ n, Finite (Q n)] [∀ n, MulSemiringAction (Q n) (C n)]
    [∀ n, IsGaloisGroup (Q n) A (C n)]
    {p : ℕ} (hp : 1 < p) {e : ℝ} (he : 0 < e) {v : ℕ → ℝ} (hv0 : v 0 = -1) {n₁ : ℕ}
    (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e)
    (hQ : ∀ n i, i < n → ∀ u ∈ Set.Ioc (v i) (v (i + 1)),
      Nat.card (Ideal.upperRamificationGroup (Q n) (maximalIdeal (C n)) u) = p ^ (n - i))
    (hQ_top : ∀ n u, v n < u →
      Nat.card (Ideal.upperRamificationGroup (Q n) (maximalIdeal (C n)) u) = 1)
    {h : ℝ} (heq : ∀ n u, h ≤ u →
      Nat.card (Ideal.upperRamificationGroup (G n) (maximalIdeal (B n)) u) =
        Nat.card (Ideal.upperRamificationGroup (Q n) (maximalIdeal (C n)) u)) :
    Tendsto (fun n =>
      ((emultiplicity (maximalIdeal (B n)) (differentIdeal (C n) (B n))).toNat : ℝ) /
        (maximalIdeal (B n)).ramificationIdx A) atTop (𝓝 0) := by
  have hlim := tendsto_integral_Ioc_inv_upperJumps_zero (p := (p : ℝ)) (Nat.one_lt_cast.mpr hp) he
    hv0 hstep
    (g := fun n u => (Nat.card (Ideal.upperRamificationGroup (Q n) (maximalIdeal (C n)) u) : ℝ))
    (fun n i hi u hu => by simp only [hQ n i hi u hu, Nat.cast_pow])
    (fun n u hu => by simp only [hQ_top n u hu, Nat.cast_one]) h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
  exact toNat_emultiplicity_differentIdeal_tower_div_le_integral_Ioc K (M n) (L n) (G n) (Q n)
    (heq n)

end IsDiscreteValuationRing
