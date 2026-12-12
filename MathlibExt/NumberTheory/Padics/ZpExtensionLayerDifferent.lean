/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.ZpExtensionDifferent
public import MathlibExt.RingTheory.RamificationInertia.DifferentRamificationTower

/-!
# The different of consecutive layers of a totally ramified ℤ_p-extension

Let `K_∞ / K` be a totally ramified Galois extension with group `Γ ≅ ℤ_p`, with layers `K_n`, and
let `Γ^v = Γ_n` for `v_n < v ≤ v_{n+1}`, with `v_{n+1} = v_n + e` for large `n`. The proof of
Fontaine–Ouyang, *Theory of p-adic Galois Representations*, Corollary 1.99, begins with

`v_K(𝔇_{K_{n+1}/K_n}) = e + p⁻ⁿ b_n` with `(b_n)` bounded,

obtained from Proposition 1.98, (1.70). This file proves that step from (1.55), the different in a
tower through the upper numbering, and the computation of the integral of (1.70).

## Main results

* `exists_integral_upperJumps_succ_sub_eq_add_bounded`: for the jump data of
  `exists_integral_upperJumps_eq_linear_add_bounded`,
  `∫_{-1}^{∞} ((g n u)⁻¹ - (g (n + 1) u)⁻¹) du = e + p⁻ⁿ b n` with `b` bounded.
* `IsDiscreteValuationRing.exists_different_layer_succ_eq_add_bounded`: the different of
  `L (n + 1) / L n` for a family of finite Galois extensions `L n / K` whose upper ramification
  groups have the orders of (1.68), through (1.55)
  (`toNat_emultiplicity_differentIdeal_tower_div_eq_integral`).

## Scope

As in `MathlibExt.NumberTheory.Padics.ZpExtensionDifferent`, the orders of the upper ramification
groups, (1.68), and the eventual step `v_{i+1} = v_i + e` are hypotheses, and the lowest break is
normalized to `v 0 = -1`. As in (1.55), `v_K(𝔇_{L (n+1)/L n})` is the exponent of `𝔪_{B (n+1)}` in
the different of `B (n + 1)` over `B n` divided by the ramification index
`e_{L (n+1)/K} = (𝔪_{B (n+1)}).ramificationIdx A`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.2,
  p. 38, Corollary 1.99, the first sentence of its proof; p. 38, Proposition 1.98, formula (1.70);
  p. 37, formula (1.68); §1.3.5, p. 32, Corollary 1.83, formula (1.55).
-/

@[expose] public section

open IsLocalRing MeasureTheory

section Computation

-- A function that is constant on each `(v i, v (i + 1)]`, `i < n`, and vanishes beyond `v n` is
-- integrable on `(-1, ∞)`.
private theorem integrableOn_Ioi_of_jumps {v : ℕ → ℝ} (hv : Monotone v) (hv0 : v 0 = -1)
    {n : ℕ} {f : ℝ → ℝ} {b : ℕ → ℝ}
    (hf : ∀ i, i < n → ∀ u ∈ Set.Ioc (v i) (v (i + 1)), f u = b i)
    (hf_top : ∀ u, v n < u → f u = 0) :
    IntegrableOn f (Set.Ioi (-1 : ℝ)) := by
  have hle : ∀ i, v i ≤ v (i + 1) := fun i => hv (Nat.le_succ i)
  have hn : -1 ≤ v n := hv0 ▸ hv (Nat.zero_le n)
  have hint : ∀ i, i < n → IntervalIntegrable f volume (v i) (v (i + 1)) := by
    intro i hi
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (hle i)).mpr ?_
    exact (integrableOn_const measure_Ioc_lt_top.ne).congr_fun
      (fun u hu => (hf i hi u hu).symm) measurableSet_Ioc
  have hIoc : IntegrableOn f (Set.Ioc (-1) (v n)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hn, ← hv0]
    exact IntervalIntegrable.trans_iterate hint
  have hIoi : IntegrableOn f (Set.Ioi (v n)) :=
    integrableOn_zero.congr_fun (fun u hu => (hf_top u hu).symm) measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi hn]
  exact hIoc.union hIoi

/-- **The integral for the different of consecutive layers** (Fontaine–Ouyang, proof of
Corollary 1.99, from Proposition 1.98 and (1.55)). For the layers `K_n` of a totally ramified
ℤ_p-extension of a `p`-adic field `K`, Fontaine–Ouyang obtain `v_K(𝔇_{K_{n+1}/K_n}) = e + p⁻ⁿ b_n`
with `(b_n)` bounded; by (1.55) the left side is the integral below with
`g n u = |Gal(K_n/K)^u|`. This theorem is that computation for arbitrary real jump data. Let
`p > 1` and `e` be real numbers, and `v : ℕ → ℝ` a monotone sequence with `v 0 = -1` and
`v (i + 1) = v i + e` for `i ≥ n₁`. For each `n : ℕ` let `g n : ℝ → ℝ` take the value
`p ^ (n - i)` on `(v i, v (i + 1)]` for `i < n`, and the value `1` on `(v n, ∞)`. Then there is a
bounded sequence `(b n)` with

`∫_{-1}^{∞} ((g n u)⁻¹ - (g (n + 1) u)⁻¹) du = e + p⁻ⁿ b n`

for all `n`, the integral being over `(-1, ∞)`. -/
theorem exists_integral_upperJumps_succ_sub_eq_add_bounded {p e : ℝ} (hp : 1 < p)
    {v : ℕ → ℝ} (hv : Monotone v) (hv0 : v 0 = -1) {n₁ : ℕ}
    (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e) {g : ℕ → ℝ → ℝ}
    (hg : ∀ n i, i < n → ∀ u ∈ Set.Ioc (v i) (v (i + 1)), g n u = p ^ (n - i))
    (hg_top : ∀ n u, v n < u → g n u = 1) :
    ∃ b : ℕ → ℝ, (∃ C, ∀ n, |b n| ≤ C) ∧ ∀ n : ℕ,
      ∫ u in Set.Ioi (-1 : ℝ), ((g n u)⁻¹ - (g (n + 1) u)⁻¹) = e + (p ^ n)⁻¹ * b n := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨c, a, ⟨C, hC⟩, h⟩ :=
    exists_integral_upperJumps_eq_linear_add_bounded hp hv hv0 hstep hg hg_top
  have hint : ∀ n, IntegrableOn (fun u => 1 - (g n u)⁻¹) (Set.Ioi (-1 : ℝ)) := fun n =>
    integrableOn_Ioi_of_jumps hv hv0 (b := fun i => 1 - (p ^ (n - i))⁻¹)
      (fun i hi u hu => by rw [hg n i hi u hu])
      (fun u hu => by rw [hg_top n u hu, inv_one, sub_self])
  refine ⟨fun n => a (n + 1) / p - a n, ⟨C / p + C, fun n => ?_⟩, fun n => ?_⟩
  · calc |a (n + 1) / p - a n| ≤ |a (n + 1) / p| + |a n| := abs_sub _ _
      _ = |a (n + 1)| / p + |a n| := by rw [abs_div, abs_of_pos hp0]
      _ ≤ C / p + C := by gcongr <;> exact hC _
  · have hsub := integral_sub (hint (n + 1)) (hint n)
    have hcongr : ∫ u in Set.Ioi (-1 : ℝ), ((g n u)⁻¹ - (g (n + 1) u)⁻¹) =
        ∫ u in Set.Ioi (-1 : ℝ), ((1 - (g (n + 1) u)⁻¹) - (1 - (g n u)⁻¹)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
    rw [hcongr, hsub, h (n + 1), h n]
    have hpn : p ^ n ≠ 0 := pow_ne_zero n hp0.ne'
    push_cast
    field_simp
    ring

end Computation

namespace IsDiscreteValuationRing

/-- **Different of consecutive layers of a totally ramified ℤ_p-extension, from the upper
ramification jumps** (Fontaine–Ouyang, proof of Corollary 1.99, from Proposition 1.98 and (1.55)).
For the layers `K_n` of a totally ramified ℤ_p-extension of a `p`-adic field `K`, Fontaine–Ouyang
obtain `v_K(𝔇_{K_{n+1}/K_n}) = e + p⁻ⁿ b_n` with `(b_n)` bounded. This theorem gives the same
conclusion for any family of finite Galois extensions `L n / K` with `B n ⊆ B (n + 1)`, whose upper
ramification groups have the orders that (1.68) gives for the layers. Let `A` be a discrete
valuation ring with fraction field `K`, and for each `n : ℕ` let `L n / K` be a finite Galois
extension in the setting of `different_ramification_properties_of_separable_residueField`: `B n`
the integral closure of `A` in `L n`, a discrete valuation ring and a finite flat `A`-module with
separable residue field extension and local structure map, and `G n` a finite Galois group of
`B n` over `A`. Let `B (n + 1)` be a finite flat `B n`-algebra with local structure map, compatibly
with `A`. Let `p > 1` be a natural number, `e` a real number, and `v : ℕ → ℝ` a monotone sequence
with `v 0 = -1` and `v (i + 1) = v i + e` for `i ≥ n₁`. Suppose that the upper ramification groups
`(G n)^u` at `𝔪_{B n}` have order `p ^ (n - i)` for `v i < u ≤ v (i + 1)`, `i < n`, and order `1`
for `u > v n`, as (1.68) gives for the layers `K_n / K`. Then there is a bounded sequence `(b n)`
with

`v_K(𝔇_{L (n+1)/L n}) = e + p⁻ⁿ b n`

for all `n`, where `v_K(𝔇_{L (n+1)/L n})` is the exponent of `𝔪_{B (n+1)}` in the different of
`B (n + 1)` over `B n` divided by the ramification index `(𝔪_{B (n+1)}).ramificationIdx A`. -/
theorem exists_different_layer_succ_eq_add_bounded
    {A : Type*} (K : Type*) (L : ℕ → Type*) {B G : ℕ → Type*}
    [CommRing A] [Field K] [Algebra A K] [IsDomain A]
    [IsDiscreteValuationRing A] [IsFractionRing A K]
    [∀ n, CommRing (B n)] [∀ n, Field (L n)] [∀ n, Algebra (B n) (L n)] [∀ n, Algebra A (B n)]
    [∀ n, Algebra K (L n)] [∀ n, Algebra A (L n)] [∀ n, IsScalarTower A K (L n)]
    [∀ n, IsScalarTower A (B n) (L n)] [∀ n, FiniteDimensional K (L n)]
    [∀ n, Algebra.IsSeparable K (L n)] [∀ n, IsIntegralClosure (B n) A (L n)]
    [∀ n, IsDomain (B n)] [∀ n, IsDiscreteValuationRing (B n)]
    [∀ n, Module.IsTorsionFree A (B n)]
    [∀ n, IsLocalHom (algebraMap A (B n))] [∀ n, Module.Finite A (B n)]
    [∀ n, Algebra.HasSeparableResidueFieldsAt A (B n) (maximalIdeal A)]
    [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, MulSemiringAction (G n) (B n)]
    [∀ n, IsGaloisGroup (G n) A (B n)]
    [∀ n, Algebra (B n) (B (n + 1))] [∀ n, IsScalarTower A (B n) (B (n + 1))]
    [∀ n, Module.IsTorsionFree (B n) (B (n + 1))]
    [∀ n, IsLocalHom (algebraMap (B n) (B (n + 1)))] [∀ n, Module.Finite (B n) (B (n + 1))]
    {p : ℕ} (hp : 1 < p) {e : ℝ} {v : ℕ → ℝ} (hv : Monotone v) (hv0 : v 0 = -1) {n₁ : ℕ}
    (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e)
    (hG : ∀ n i, i < n → ∀ u ∈ Set.Ioc (v i) (v (i + 1)),
      Nat.card (Ideal.upperRamificationGroup (G n) (maximalIdeal (B n)) u) = p ^ (n - i))
    (hG_top : ∀ n u, v n < u →
      Nat.card (Ideal.upperRamificationGroup (G n) (maximalIdeal (B n)) u) = 1) :
    ∃ b : ℕ → ℝ, (∃ C, ∀ n, |b n| ≤ C) ∧ ∀ n : ℕ,
      ((emultiplicity (maximalIdeal (B (n + 1))) (differentIdeal (B n) (B (n + 1)))).toNat : ℝ) /
          (maximalIdeal (B (n + 1))).ramificationIdx A = e + ((p : ℝ) ^ n)⁻¹ * b n := by
  obtain ⟨b, hb, h⟩ := exists_integral_upperJumps_succ_sub_eq_add_bounded
    (p := (p : ℝ)) (Nat.one_lt_cast.mpr hp) hv hv0 hstep
    (g := fun n u => (Nat.card (Ideal.upperRamificationGroup (G n) (maximalIdeal (B n)) u) : ℝ))
    (fun n i hi u hu => by simp only [hG n i hi u hu, Nat.cast_pow])
    (fun n u hu => by simp only [hG_top n u hu, Nat.cast_one])
  refine ⟨b, hb, fun n => ?_⟩
  rw [toNat_emultiplicity_differentIdeal_tower_div_eq_integral K (L n) (L (n + 1)) (G (n + 1))
    (G n)]
  exact h n

end IsDiscreteValuationRing
