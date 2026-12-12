/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import Mathlib.Tactic.FieldSimp
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianExpEulerianEGFPrimitive

/-!
# Iterated derivatives of the excedance series with separated first points

For the excedance generating function `A(x, u)` of all permutations, `s` derivatives of the
excedance generating function of the permutations whose first `s` points lie in distinct cycles
give `(A(x, u) exp((x - 1) u))^s A(x, u)`, and for the `s`-fixed-points permutations, whose fixed
points are moreover all among the first `s` points, `(A(x, u) exp((x - 1) u))^s A(x, u) exp(-u)`.

Differentiating `s` times shifts a family by `s` points. Removing the cycle of the point `s`
from a permutation of `n + s + 1` points whose first `s + 1` points lie in distinct cycles
leaves, after relabeling in order, a permutation of the same kind on `s` first points, and the
cycle itself, relabeled, is a single cycle; excedances add up. This gives the binomial
convolution behind multiplication by `d/du` of the single-cycle series, which is
`1 + x (A - 1) = A exp((x - 1) u)` by the exponential formula for `A`. The base cases are `A`
itself and the fixed-point-free series `A exp(-u)`.

## Main statements

* `MetaMathlibExt.permEGF_firstPoints_iterate_derivative`
* `MetaMathlibExt.fixedPointsPermEGF_iterate_derivative`

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated Stirling Eulerian
  Numbers and Their q-Analogues*, Journal of Integer Sequences 28 (2025), Article 25.5.7,
  Corollary 45 and Theorem 57.
-/

namespace MetaMathlibExt

open Finset

/-- Differentiating the excedance and cycle generating function of a family `(Pₙ)` `s` times
gives the series whose coefficient of `uⁿ` is `(1/n!) ∑_{σ ∈ P_{n+s}} x^{e(σ)} q^{c(σ)}`. -/
private theorem iterate_derivative_permExcedanceCycleEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)] (x q : R) (s : ℕ) :
    (PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF P x q) =
      PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) •
        ∑ σ ∈ univ.filter (P (n + s)),
          x ^ excedanceCount (n + s) σ * q ^ cycleQuotientCount σ := by
  ext n
  rw [PowerSeries.coeff_iterate_derivative, coeff_permExcedanceCycleEGF, PowerSeries.coeff_mk]
  set S := ∑ σ ∈ univ.filter (P (n + s)),
    x ^ excedanceCount (n + s) σ * q ^ cycleQuotientCount σ
  have hfac : (n.factorial : ℚ) * ((n + 1).ascFactorial s : ℚ) = ((n + s).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_mul_ascFactorial n s
  have hscalar : ((n + 1).ascFactorial s : ℚ) * (((n + s).factorial : ℚ)⁻¹) =
      ((n.factorial : ℚ)⁻¹) := by
    rw [← hfac, mul_inv, ← mul_assoc, mul_comm ((n + 1).ascFactorial s : ℚ), mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast (Nat.ascFactorial_pos n s).ne'), mul_one]
  rw [← hscalar, mul_smul, Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul]

/-- If `α` fixes every point outside `S` and `β` fixes every point of `S`, the excedances of
`α * β` are those of `α` together with those of `β`. -/
private theorem excedanceCount_mul_of_fixed {n : ℕ} (α β : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (hα : ∀ i ∉ S, α i = i) (hβ : ∀ i ∈ S, β i = i) :
    excedanceCount n (α * β) = excedanceCount n α + excedanceCount n β := by
  unfold excedanceCount
  have hβS (i : Fin n) (hi : i ∉ S) : β i ∉ S := by
    intro h
    have := hβ _ h
    exact hi (β.injective this ▸ h)
  have hmul (i : Fin n) : (α * β) i = if i ∈ S then α i else β i := by
    split_ifs with hi
    · simp [Equiv.Perm.mul_apply, hβ i hi]
    · simp [Equiv.Perm.mul_apply, hα _ (hβS i hi)]
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, hmul]
    by_cases hi : i ∈ S
    · simp [hi, hβ i hi]
    · simp [hi, hα i hi]
  · rw [disjoint_left]
    intro i hi hi'
    simp only [mem_filter, mem_univ, true_and] at hi hi'
    by_cases hS : i ∈ S
    · rw [hβ i hS] at hi'
      exact lt_irrefl _ hi'
    · rw [hα i hS] at hi
      exact lt_irrefl _ hi

/-- Extending a permutation of `Fin m` along an order-preserving identification of `Fin m` with
the points satisfying `p`, by the identity elsewhere, keeps the number of excedances. -/
private theorem excedanceCount_extendDomain_of_strictMono {m n : ℕ} {p : Fin n → Prop}
    [DecidablePred p] (e : Fin m ≃ Subtype p) (he : StrictMono fun a => (e a : Fin n))
    (τ : Equiv.Perm (Fin m)) :
    excedanceCount n (τ.extendDomain e) = excedanceCount m τ := by
  unfold excedanceCount
  rw [← card_map ⟨fun a => (e a : Fin n), he.injective⟩]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
  have himage (a : Fin m) : τ.extendDomain e (e a) = e (τ a) :=
    Equiv.Perm.extendDomain_apply_image τ e a
  constructor
  · intro hi
    by_cases hr : p i
    · refine ⟨e.symm ⟨i, hr⟩, ?_, by simp⟩
      have h := himage (e.symm ⟨i, hr⟩)
      simp only [Equiv.apply_symm_apply] at h
      rw [h] at hi
      refine he.lt_iff_lt.mp ?_
      simpa using hi
    · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hr] at hi
      exact absurd hi (lt_irrefl _)
  · rintro ⟨a, ha, rfl⟩
    rw [himage a]
    exact he.lt_iff_lt.mpr ha

/-- **Splitting off the fixed points.** For a set `K` of points of `Fin n` whose complement has
`m` points, the permutations of `Fin n` whose fixed points are exactly `K` have the same
excedance distribution as the fixed-point-free permutations of `Fin m`. -/
private theorem sum_fixedPoints_eq {R : Type*} [CommRing R] (x : R) {n m : ℕ}
    (K : Finset (Fin n)) (hm : Kᶜ.card = m) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i = i ↔ i ∈ K),
        x ^ excedanceCount n σ =
      ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin m) => ∀ i, τ i ≠ i), x ^ excedanceCount m τ := by
  set e : Fin m ≃ {i // i ∉ K} :=
    (Kᶜ.orderIsoOfFin hm).toEquiv.trans (Equiv.subtypeEquivRight fun i => mem_compl) with he
  have hmono : StrictMono fun a => (e a : Fin n) := by
    intro a b hab
    simpa [he] using (Kᶜ.orderEmbOfFin hm).strictMono hab
  have hpres (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i = i ↔ i ∈ K) (i : Fin n) :
      i ∉ K ↔ σ i ∉ K := by
    constructor
    · intro hi hσi
      have h1 := (hσ (σ i)).mpr hσi
      exact hi ((hσ i).mp (σ.injective h1))
    · intro hσi hi
      exact hσi (((hσ i).mpr hi).symm ▸ hi)
  symm
  refine Finset.sum_nbij' (fun τ => τ.extendDomain e)
    (fun σ => if hσ : ∀ i, σ i = i ↔ i ∈ K then
      e.trans ((σ.subtypePerm fun i => (hpres σ hσ i).symm).trans e.symm) else 1) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    intro i
    by_cases hi : i ∈ K
    · have hx : τ.extendDomain e i = i :=
        Equiv.Perm.extendDomain_apply_not_subtype τ e (not_not.mpr hi)
      simp [hx, hi]
    · simp only [hi, iff_false]
      intro h
      have h' := Equiv.Perm.extendDomain_apply_image τ e (e.symm ⟨i, hi⟩)
      simp only [Equiv.apply_symm_apply] at h'
      rw [h] at h'
      have h3 : e (τ (e.symm ⟨i, hi⟩)) = ⟨i, hi⟩ := Subtype.ext h'.symm
      have := congrArg e.symm h3
      simp only [Equiv.symm_apply_apply] at this
      exact hτ _ this
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [dite_eq_left hσ]
    intro i h
    simp only [Equiv.trans_apply, Equiv.Perm.subtypePerm_apply] at h
    have h2 := congrArg (fun z => (e z : Fin n)) h
    simp only [Equiv.apply_symm_apply] at h2
    exact (e i).2 ((hσ _).mp h2)
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    have hσ : ∀ i, τ.extendDomain e i = i ↔ i ∈ K := by
      intro i
      by_cases hi : i ∈ K
      · have hx : τ.extendDomain e i = i :=
          Equiv.Perm.extendDomain_apply_not_subtype τ e (not_not.mpr hi)
        simp [hx, hi]
      · simp only [hi, iff_false]
        intro h
        have h' := Equiv.Perm.extendDomain_apply_image τ e (e.symm ⟨i, hi⟩)
        simp only [Equiv.apply_symm_apply] at h'
        rw [h] at h'
        have h3 : e (τ (e.symm ⟨i, hi⟩)) = ⟨i, hi⟩ := Subtype.ext h'.symm
        have := congrArg e.symm h3
        simp only [Equiv.symm_apply_apply] at this
        exact hτ _ this
    rw [dite_eq_left hσ]
    ext a
    simp [Equiv.Perm.extendDomain_apply_image]
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    rw [dite_eq_left hσ]
    ext i
    by_cases hi : i ∈ K
    · rw [Equiv.Perm.extendDomain_apply_not_subtype _ e (not_not.mpr hi), ((hσ i).mpr hi)]
    · rw [Equiv.Perm.extendDomain_apply_subtype _ e hi]
      simp
  · intro τ hτ
    rw [excedanceCount_extendDomain_of_strictMono e hmono]

/-- Splitting the permutations of `Fin n` by their fixed points:
`∑_σ x^{e(σ)} = ∑_k C(n, k) D_{n-k}(x)`, where `D_m(x)` sums `x^{e(τ)}` over the
fixed-point-free permutations `τ` of `Fin m`. -/
private theorem sum_perm_eq_sum_choose_mul {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ =
      ∑ k ∈ range (n + 1), (n.choose k : R) *
        ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin (n - k)) => ∀ i, τ i ≠ i),
          x ^ excedanceCount (n - k) τ := by
  rw [← Finset.sum_fiberwise univ (fun σ : Equiv.Perm (Fin n) => univ.filter fun i => σ i = i)]
  have hK (K : Finset (Fin n)) :
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => univ.filter (fun i => σ i = i) = K),
        x ^ excedanceCount n σ =
      ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin (n - K.card)) => ∀ i, τ i ≠ i),
        x ^ excedanceCount (n - K.card) τ := by
    rw [← sum_fixedPoints_eq x K (by rw [card_compl, Fintype.card_fin])]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and, Finset.ext_iff]
  simp_rw [hK]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun k => ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin (n - k)) => ∀ i, τ i ≠ i),
      x ^ excedanceCount (n - k) τ)]
  simp [nsmul_eq_mul, card_univ, Fintype.card_fin]

/-- The excedance generating function of all permutations is `exp(u)` times that of the
fixed-point-free permutations. -/
private theorem permEGF_eq_exp_mul_derangementEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) :
    permExcedanceCycleEGF (fun _ _ => True) x 1 =
      PowerSeries.exp R * permExcedanceCycleEGF (fun _ σ => ∀ i, σ i ≠ i) x 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_permExcedanceCycleEGF]
  simp only [one_pow, mul_one, coeff_permExcedanceCycleEGF, PowerSeries.coeff_exp]
  rw [Finset.filter_true_of_mem fun _ _ => trivial, sum_perm_eq_sum_choose_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  set D := ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin (n - k)) => ∀ i, τ i ≠ i),
    x ^ excedanceCount (n - k) τ
  have hq : ((n.factorial : ℚ)⁻¹) * (n.choose k : ℚ) =
      (1 / (k.factorial : ℚ)) * (((n - k).factorial : ℚ)⁻¹) := by
    have h := Nat.choose_mul_factorial_mul_factorial hk'
    have h' : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast h
    field_simp
    linear_combination h'
  calc ((n.factorial : ℚ)⁻¹) • ((n.choose k : R) * D)
      = algebraMap ℚ R (((n.factorial : ℚ)⁻¹) * (n.choose k : ℚ)) * D := by
        rw [Algebra.smul_def, map_mul, map_natCast, mul_assoc]
    _ = algebraMap ℚ R (1 / (k.factorial : ℚ)) * ((((n - k).factorial : ℚ)⁻¹) • D) := by
        rw [hq, map_mul, Algebra.smul_def, mul_assoc]

/-- The excedance generating function of the fixed-point-free permutations is `A(x, u) exp(-u)`,
where `A(x, u)` is that of all permutations. -/
private theorem derangementEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    permExcedanceCycleEGF (fun _ σ => ∀ i, σ i ≠ i) x 1 =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst (-PowerSeries.X) (PowerSeries.exp R) := by
  have hneg : PowerSeries.subst (-PowerSeries.X) (PowerSeries.exp R) =
      PowerSeries.evalNegHom (PowerSeries.exp R) := by
    rw [show PowerSeries.evalNegHom (PowerSeries.exp R) =
        PowerSeries.rescale (-1 : R) (PowerSeries.exp R) from rfl,
      PowerSeries.rescale_eq_subst, neg_one_smul]
  rw [permEGF_eq_exp_mul_derangementEGF, hneg, mul_comm (PowerSeries.exp R), mul_assoc,
    PowerSeries.exp_mul_exp_neg_eq_one, mul_one]

/-- For `r ≥ 2`, the coefficient of `u^r` in the excedance generating function of the
single-cycle permutations is `(1/r!) x A_{r-1}(x)`, where `A_{r-1}(x)` sums `x^{e(σ)}` over all
permutations of `Fin (r - 1)`. -/
private theorem coeff_circularPermEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (r : ℕ)
    (hr : 2 ≤ r) :
    PowerSeries.coeff r
        (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1) =
      ((r.factorial : ℚ)⁻¹) •
        (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) := by
  have h := congrArg (PowerSeries.coeff r) (circularRCyclePermEGF_eq x r hr)
  simp only [PowerSeries.coeff_C_mul_X_pow, ↓reduceIte] at h
  rw [← h, coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
  congr 2
  ext σ
  simp

/-- The derivative of the excedance generating function of the single-cycle permutations is
`1 + x (A(x, u) - 1)`. -/
private theorem derivative_circularPermEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.derivative (R := R)
        (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1) =
      1 + PowerSeries.C x * (permExcedanceCycleEGF (fun _ _ => True) x 1 - 1) := by
  ext m
  rw [PowerSeries.coeff_derivative]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [zero_add, Nat.cast_zero, map_add, PowerSeries.coeff_one, ↓reduceIte,
      PowerSeries.coeff_C_mul, map_sub, coeff_zero_permExcedanceCycleEGF_true, sub_self, mul_zero,
      add_zero, mul_one]
    have hfilter : univ.filter (fun σ : Equiv.Perm (Fin 1) =>
        0 < 1 ∧ ∀ i j, σ.SameCycle i j) = univ :=
      Finset.filter_true_of_mem fun σ _ => ⟨by omega, fun i j => by rw [Subsingleton.elim i j]⟩
    have hexc : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
    rw [coeff_permExcedanceCycleEGF, hfilter,
      Fintype.sum_eq_single (1 : Equiv.Perm (Fin 1)) fun σ hσ => absurd (Subsingleton.elim σ 1) hσ,
      hexc]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [coeff_circularPermEGF x (k + 1 + 1) (by omega)]
    simp only [map_add, PowerSeries.coeff_one, Nat.add_one_ne_zero, ↓reduceIte, zero_add,
      PowerSeries.coeff_C_mul, map_sub, sub_zero, coeff_permExcedanceCycleEGF, one_pow, mul_one]
    rw [Finset.filter_true_of_mem fun _ _ => trivial]
    set S := ∑ σ : Equiv.Perm (Fin (k + 1)), x ^ excedanceCount (k + 1) σ
    have hq : (((k + 1 + 1).factorial : ℚ)⁻¹) * ((k + 1 + 1 : ℕ) : ℚ) =
        (((k + 1).factorial : ℚ)⁻¹) := by
      rw [Nat.factorial_succ (k + 1)]
      push_cast
      field_simp
    calc ((((k + 1 + 1).factorial : ℚ)⁻¹) • (x * S)) * ((k + 1 : ℕ) + 1 : R)
        = algebraMap ℚ R ((((k + 1 + 1).factorial : ℚ)⁻¹) * ((k + 1 + 1 : ℕ) : ℚ)) * (x * S) := by
          rw [Algebra.smul_def, map_mul, map_natCast]
          push_cast
          ring
      _ = x * ((((k + 1).factorial : ℚ)⁻¹) • S) := by
          rw [hq, Algebra.smul_def]
          ring

/-- Uniqueness for the linear differential equation `f' = g f` over a `ℚ`-algebra: two power
series with the same constant coefficient that both satisfy it are equal. -/
private theorem eq_of_derivative_eq_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (g f h : PowerSeries R)
    (hf : PowerSeries.derivative (R := R) f = g * f)
    (hh : PowerSeries.derivative (R := R) h = g * h)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff h) : f = h := by
  rw [← sub_eq_zero]
  set d := f - h with hd
  have hdd : PowerSeries.derivative (R := R) d = g * d := by
    rw [hd, map_sub, hf, hh, mul_sub]
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [hd, h0]
    · have hc := congrArg (PowerSeries.coeff n) hdd
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hc
      have hsum : ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 d =
          0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [ih p.2 (by have := Finset.mem_antidiagonal.mp hp; omega), mul_zero]
      rw [hsum] at hc
      have hunit : IsUnit ((n : R) + 1) := by
        have : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
        rw [this]
        exact (IsUnit.mk0 _ (by positivity)).map _
      exact (hunit.mul_left_eq_zero).mp hc

/-- Differentiating `exp(a u)`, written as a substitution, multiplies it by `a`. -/
private theorem derivative_subst_C_mul_X_exp {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) :
    PowerSeries.derivative (R := R)
        (PowerSeries.subst (PowerSeries.C a * PowerSeries.X) (PowerSeries.exp R)) =
      PowerSeries.C a *
        PowerSeries.subst (PowerSeries.C a * PowerSeries.X) (PowerSeries.exp R) := by
  have hs : PowerSeries.HasSubst (PowerSeries.C a * PowerSeries.X : PowerSeries R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.derivative_subst hs, PowerSeries.derivative_exp, mul_comm]
  congr 1
  simp

/-- Every power series over a `ℚ`-algebra has a primitive with zero constant term. -/
private theorem exists_primitive {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) :
    ∃ P : PowerSeries R, PowerSeries.constantCoeff P = 0 ∧
      PowerSeries.derivative (R := R) P = f := by
  refine ⟨PowerSeries.mk fun n => if n = 0 then 0 else ((n : ℚ)⁻¹) • PowerSeries.coeff (n - 1) f,
    by simp, ?_⟩
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n),
    Nat.add_sub_cancel]
  have h : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  rw [h, Algebra.smul_def, mul_comm, ← mul_assoc, ← map_mul, ← Nat.cast_succ,
    mul_inv_cancel₀ (by positivity), map_one, one_mul]

/-- The excedance generating function `A(x, u)` of all permutations satisfies
`A' = A (x A - (x - 1))`. -/
private theorem derivative_permEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.derivative (R := R) (permExcedanceCycleEGF (fun _ _ => True) x 1) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        (PowerSeries.C x * permExcedanceCycleEGF (fun _ _ => True) x 1 -
          PowerSeries.C (x - 1)) := by
  obtain ⟨P, hP0, hP⟩ := exists_primitive (permExcedanceCycleEGF (fun _ _ => True) x 1)
  have hA := exp_eulerianEGF_primitive x P hP0 hP
  have hs : PowerSeries.HasSubst
      (PowerSeries.C x * P - PowerSeries.C (x - 1) * PowerSeries.X : PowerSeries R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hP0])
  conv_lhs => rw [← hA]
  rw [PowerSeries.derivative_subst hs, PowerSeries.derivative_exp, hA]
  congr 1
  simp [hP]

/-- The derivative of the single-cycle excedance generating function in closed form:
`1 + x (A(x, u) - 1) = A(x, u) exp((x - 1) u)`. -/
private theorem one_add_C_mul_permEGF_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    1 + PowerSeries.C x * (permExcedanceCycleEGF (fun _ _ => True) x 1 - 1) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R) := by
  set A := permExcedanceCycleEGF (fun _ _ => True) x 1 with hAdef
  set E := PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R) with hE
  have hL : 1 + PowerSeries.C x * (A - 1) = PowerSeries.C x * A - PowerSeries.C (x - 1) := by
    rw [map_sub, map_one]
    ring
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    rw [hE, show PowerSeries.C (x - 1) * PowerSeries.X = (x - 1) • (PowerSeries.X : PowerSeries R)
      from (PowerSeries.smul_eq_C_mul PowerSeries.X (x - 1)).symm, ← PowerSeries.rescale_eq_subst,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hAdef,
      coeff_zero_permExcedanceCycleEGF_true]
  refine eq_of_derivative_eq_mul (PowerSeries.C x * A) _ _ ?_ ?_ ?_
  · rw [hL, map_sub, PowerSeries.derivative_C, sub_zero, Derivation.leibniz,
      PowerSeries.derivative_C,
      smul_zero, add_zero, smul_eq_mul, derivative_permEGF x, ← hAdef]
    ring
  · rw [Derivation.leibniz, derivative_subst_C_mul_X_exp, derivative_permEGF x, ← hAdef, ← hE,
      smul_eq_mul, smul_eq_mul]
    ring
  · rw [hL, map_mul, map_sub, map_mul, hA0, hE0]
    simp

/-- The derivative of the single-cycle excedance generating function is
`A(x, u) exp((x - 1) u)`. -/
private theorem derivative_circularPermEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.derivative (R := R)
        (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R) := by
  rw [derivative_circularPermEGF, one_add_C_mul_permEGF_sub_one]

/-- Binomial convolution of exponential generating functions: if
`a n = ∑_{i ≤ n} C(n, i) b i c (n - i)`, then `∑ a n uⁿ/n! = (∑ b n uⁿ/n!) (∑ c n uⁿ/n!)`. -/
private theorem egf_eq_mul_of_binomial {R : Type*} [CommRing R] [Algebra ℚ R] (a b c : ℕ → R)
    (h : ∀ n, a n = ∑ i ∈ range (n + 1), (n.choose i : R) * b i * c (n - i)) :
    PowerSeries.mk (fun n => ((n.factorial : ℚ)⁻¹) • a n) =
      PowerSeries.mk (fun n => ((n.factorial : ℚ)⁻¹) • b n) *
        PowerSeries.mk (fun n => ((n.factorial : ℚ)⁻¹) • c n) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk,
    h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [PowerSeries.coeff_mk]
  have hq : ((n.factorial : ℚ)⁻¹) * (n.choose i : ℚ) =
      ((i.factorial : ℚ)⁻¹) * (((n - i).factorial : ℚ)⁻¹) := by
    have h' : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
    field_simp
    linear_combination h'
  calc ((n.factorial : ℚ)⁻¹) • ((n.choose i : R) * b i * c (n - i))
      = algebraMap ℚ R (((n.factorial : ℚ)⁻¹) * (n.choose i : ℚ)) * (b i * c (n - i)) := by
        rw [Algebra.smul_def, map_mul, map_natCast]
        ring
    _ = (((i.factorial : ℚ)⁻¹) • b i) * ((((n - i).factorial : ℚ)⁻¹) • c (n - i)) := by
        rw [hq, map_mul, Algebra.smul_def, Algebra.smul_def]
        ring

/-- The case `s = 0` of the target: the `0`-fixed-points permutations are the fixed-point-free
ones, whose excedance generating function is `A(x, u) exp(-u)`. -/
private theorem fixedPointsPermEGF_iterate_derivative_zero {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) :
    (PowerSeries.derivative (R := R))^[0]
        (permExcedanceCycleEGF
          (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < 0) ∧ FirstPointsInDistinctCycles 0 n σ)
          x 1) =
      (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ 0 *
        permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst (-PowerSeries.X) (PowerSeries.exp R) := by
  rw [Function.iterate_zero, id, pow_zero, one_mul, ← derangementEGF_eq]
  ext n
  rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
  congr 2
  ext σ
  simp only [mem_filter, mem_univ, true_and, Nat.not_lt_zero, imp_false,
    FirstPointsInDistinctCycles]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun i _ hi => hi.elim⟩

/-- The order-preserving identification of `Fin a` with the points of `S`. -/
private noncomputable def inEquiv {N a : ℕ} (S : Finset (Fin N)) (ha : S.card = a) :
    Fin a ≃ {i // i ∈ S} :=
  (S.orderIsoOfFin ha).toEquiv

/-- The order-preserving identification of `Fin b` with the points outside `S`. -/
private noncomputable def outEquiv {N b : ℕ} (S : Finset (Fin N)) (hb : Sᶜ.card = b) :
    Fin b ≃ {i // i ∉ S} :=
  (Sᶜ.orderIsoOfFin hb).toEquiv.trans (Equiv.subtypeEquivRight fun _ => mem_compl)

private theorem inEquiv_strictMono {N a : ℕ} (S : Finset (Fin N)) (ha : S.card = a) :
    StrictMono fun c => (inEquiv S ha c : Fin N) := by
  intro c d hcd
  simpa [inEquiv] using (S.orderEmbOfFin ha).strictMono hcd

private theorem outEquiv_strictMono {N b : ℕ} (S : Finset (Fin N)) (hb : Sᶜ.card = b) :
    StrictMono fun c => (outEquiv S hb c : Fin N) := by
  intro c d hcd
  simpa [outEquiv] using (Sᶜ.orderEmbOfFin hb).strictMono hcd

/-- The permutation acting as `τ` on `S` and as `ρ` outside `S`, both relabeled in order. -/
private noncomputable def joinPerm {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin N) :=
  τ.extendDomain (inEquiv S ha) * ρ.extendDomain (outEquiv S hb)

private theorem joinPerm_apply_mem {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) {i : Fin N}
    (hi : i ∈ S) :
    joinPerm S ha hb τ ρ i = inEquiv S ha (τ ((inEquiv S ha).symm ⟨i, hi⟩)) := by
  rw [joinPerm, Equiv.Perm.mul_apply,
    Equiv.Perm.extendDomain_apply_not_subtype _ (outEquiv S hb) (not_not.mpr hi),
    Equiv.Perm.extendDomain_apply_subtype _ (inEquiv S ha) hi]

private theorem joinPerm_apply_not_mem {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) {i : Fin N}
    (hi : i ∉ S) :
    joinPerm S ha hb τ ρ i = outEquiv S hb (ρ ((outEquiv S hb).symm ⟨i, hi⟩)) := by
  rw [joinPerm, Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_subtype _ (outEquiv S hb) hi,
    Equiv.Perm.extendDomain_apply_not_subtype _ (inEquiv S ha)
      (outEquiv S hb (ρ ((outEquiv S hb).symm ⟨i, hi⟩))).2]

private theorem joinPerm_mem_iff {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) (i : Fin N) :
    joinPerm S ha hb τ ρ i ∈ S ↔ i ∈ S := by
  by_cases hi : i ∈ S
  · rw [joinPerm_apply_mem S ha hb τ ρ hi]
    exact iff_of_true (Subtype.property _) hi
  · rw [joinPerm_apply_not_mem S ha hb τ ρ hi]
    exact iff_of_false (outEquiv S hb (ρ ((outEquiv S hb).symm ⟨i, hi⟩))).2 hi

/-- The excedances of `joinPerm S τ ρ` are those of `τ` and of `ρ`. -/
private theorem excedanceCount_joinPerm {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) :
    excedanceCount N (joinPerm S ha hb τ ρ) = excedanceCount a τ + excedanceCount b ρ := by
  rw [joinPerm, excedanceCount_mul_of_fixed _ _ S
      (fun i hi => Equiv.Perm.extendDomain_apply_not_subtype _ (inEquiv S ha) hi)
      (fun i hi => Equiv.Perm.extendDomain_apply_not_subtype _ (outEquiv S hb) (not_not.mpr hi)),
    excedanceCount_extendDomain_of_strictMono _ (inEquiv_strictMono S ha),
    excedanceCount_extendDomain_of_strictMono _ (outEquiv_strictMono S hb)]

/-- The part on `S` of a permutation preserving `S`, relabeled to `Fin a`. -/
private noncomputable def restrictIn {N a : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, σ i ∈ S ↔ i ∈ S) : Equiv.Perm (Fin a) :=
  (inEquiv S ha).trans ((σ.subtypePerm hσ).trans (inEquiv S ha).symm)

/-- The part outside `S` of a permutation preserving `S`, relabeled to `Fin b`. -/
private noncomputable def restrictOut {N b : ℕ} (S : Finset (Fin N)) (hb : Sᶜ.card = b)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, σ i ∈ S ↔ i ∈ S) : Equiv.Perm (Fin b) :=
  (outEquiv S hb).trans ((σ.subtypePerm fun i => not_congr (hσ i)).trans (outEquiv S hb).symm)

private theorem joinPerm_restrict {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, σ i ∈ S ↔ i ∈ S) :
    joinPerm S ha hb (restrictIn S ha σ hσ) (restrictOut S hb σ hσ) = σ := by
  ext i
  by_cases hi : i ∈ S
  · rw [joinPerm_apply_mem S ha hb _ _ hi]
    simp [restrictIn]
  · rw [joinPerm_apply_not_mem S ha hb _ _ hi]
    simp [restrictOut]

private theorem restrictIn_joinPerm {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) :
    restrictIn S ha (joinPerm S ha hb τ ρ) (joinPerm_mem_iff S ha hb τ ρ) = τ := by
  ext c
  have h := joinPerm_apply_mem S ha hb τ ρ (inEquiv S ha c).2
  simp only [restrictIn, Equiv.trans_apply, Equiv.Perm.subtypePerm_apply]
  rw [show (⟨joinPerm S ha hb τ ρ (inEquiv S ha c), _⟩ : {i // i ∈ S}) =
      inEquiv S ha (τ c) from Subtype.ext (by simpa using h)]
  simp

private theorem restrictOut_joinPerm {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) :
    restrictOut S hb (joinPerm S ha hb τ ρ) (joinPerm_mem_iff S ha hb τ ρ) = ρ := by
  ext c
  have h := joinPerm_apply_not_mem S ha hb τ ρ (outEquiv S hb c).2
  simp only [restrictOut, Equiv.trans_apply, Equiv.Perm.subtypePerm_apply]
  rw [show (⟨joinPerm S ha hb τ ρ (outEquiv S hb c), _⟩ : {i // i ∉ S}) =
      outEquiv S hb (ρ c) from Subtype.ext (by simpa using h)]
  simp

/-- Sums over the permutations preserving `S` are sums over pairs of permutations of `S` and of
its complement, relabeled in order. -/
private theorem sum_preserving_eq_sum_joinPerm {M : Type*} [AddCommMonoid M] {N a b : ℕ}
    (S : Finset (Fin N)) (ha : S.card = a) (hb : Sᶜ.card = b) (P : Equiv.Perm (Fin N) → Prop)
    [DecidablePred P] (f : Equiv.Perm (Fin N) → M) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin N) => (∀ i, σ i ∈ S ↔ i ∈ S) ∧ P σ), f σ =
      ∑ q ∈ univ.filter (fun q : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) =>
          P (joinPerm S ha hb q.1 q.2)), f (joinPerm S ha hb q.1 q.2) := by
  symm
  refine Finset.sum_nbij' (fun q => joinPerm S ha hb q.1 q.2)
    (fun σ => if hσ : ∀ i, σ i ∈ S ↔ i ∈ S then (restrictIn S ha σ hσ, restrictOut S hb σ hσ)
      else (1, 1)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    exact ⟨joinPerm_mem_iff S ha hb q.1 q.2, hq⟩
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [dite_eq_left hσ.1]
    rw [joinPerm_restrict]
    exact hσ.2
  · intro q _
    rw [dite_eq_left (joinPerm_mem_iff S ha hb q.1 q.2), restrictIn_joinPerm, restrictOut_joinPerm]
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    rw [dite_eq_left hσ.1, joinPerm_restrict]

private theorem joinPerm_pow_apply_in {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) (k : ℕ) (c : Fin a) :
    (joinPerm S ha hb τ ρ ^ k) (inEquiv S ha c) = inEquiv S ha ((τ ^ k) c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, joinPerm_apply_mem S ha hb τ ρ (inEquiv S ha _).2]
    simp [pow_succ']

private theorem joinPerm_pow_apply_out {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) (k : ℕ) (c : Fin b) :
    (joinPerm S ha hb τ ρ ^ k) (outEquiv S hb c) = outEquiv S hb ((ρ ^ k) c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih,
      joinPerm_apply_not_mem S ha hb τ ρ (outEquiv S hb _).2]
    simp [pow_succ']

private theorem sameCycle_joinPerm_in_iff {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) (c d : Fin a) :
    (joinPerm S ha hb τ ρ).SameCycle (inEquiv S ha c) (inEquiv S ha d) ↔ τ.SameCycle c d := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [joinPerm_pow_apply_in] at hk
    exact ⟨k, by rw [zpow_natCast]; exact (inEquiv S ha).injective (Subtype.ext hk)⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, joinPerm_pow_apply_in, hk]⟩

private theorem sameCycle_joinPerm_out_iff {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) (c d : Fin b) :
    (joinPerm S ha hb τ ρ).SameCycle (outEquiv S hb c) (outEquiv S hb d) ↔ ρ.SameCycle c d := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [joinPerm_pow_apply_out] at hk
    exact ⟨k, by rw [zpow_natCast]; exact (outEquiv S hb).injective (Subtype.ext hk)⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, joinPerm_pow_apply_out, hk]⟩

/-- A point of `S` and a point outside `S` never lie in the same cycle of `joinPerm S τ ρ`. -/
private theorem not_sameCycle_joinPerm {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) {i j : Fin N}
    (hi : i ∈ S) (hj : j ∉ S) : ¬ (joinPerm S ha hb τ ρ).SameCycle i j := by
  intro h
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hmem : ∀ k : ℕ, (joinPerm S ha hb τ ρ ^ k) i ∈ S := by
    intro k
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (joinPerm_mem_iff S ha hb τ ρ _).mpr ih
  exact hj (hk ▸ hmem k)

/-- An order-preserving identification of `Fin b` with a set of points of `Fin N` that contains
`0, 1, …, s - 1` fixes each of these points. -/
private theorem outEquiv_val_of_lt {N b : ℕ} (S : Finset (Fin N)) (hb : Sᶜ.card = b) (s : ℕ)
    (hs : ∀ i : Fin N, (i : ℕ) < s → i ∉ S) (j : ℕ) (hj : j < s) (hjb : j < b) :
    ((outEquiv S hb ⟨j, hjb⟩ : Fin N) : ℕ) = j := by
  have hbN : b ≤ N := hb ▸ (card_le_univ Sᶜ).trans_eq (Fintype.card_fin N)
  set g : Fin b → ℕ := fun c => ((outEquiv S hb c : Fin N) : ℕ) with hgdef
  have hg : StrictMono g := fun c d hcd => outEquiv_strictMono S hb hcd
  have hsurj (k : ℕ) (hk : k < s) (hkb : k < b) : ∃ m : Fin b, g m = k := by
    obtain ⟨m, hm⟩ := (outEquiv S hb).surjective ⟨⟨k, by omega⟩, hs ⟨k, by omega⟩ hk⟩
    exact ⟨m, by simp [hgdef, hm]⟩
  change g ⟨j, hjb⟩ = j
  induction j with
  | zero =>
    obtain ⟨m, hm⟩ := hsurj 0 hj hjb
    have := hg.monotone (show (⟨0, hjb⟩ : Fin b) ≤ m from Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    omega
  | succ j ih =>
    have hprev := ih (by omega) (by omega)
    obtain ⟨m, hm⟩ := hsurj (j + 1) hj hjb
    have hmj : (⟨j + 1, hjb⟩ : Fin b) ≤ m := by
      rw [Fin.le_iff_val_le_val]
      by_contra h
      push Not at h
      have := hg.monotone (show m ≤ (⟨j, by omega⟩ : Fin b) from
        Fin.le_iff_val_le_val.mpr (by simp only at h ⊢; omega))
      omega
    have hle := hg.monotone hmj
    have hgt := hg (show (⟨j, by omega⟩ : Fin b) < ⟨j + 1, hjb⟩ from
      Fin.lt_def.mpr (Nat.lt_succ_self j))
    omega

/-- The points in the cycle of `p` under `σ`. -/
private def cycleSet {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Fin N) : Finset (Fin N) :=
  univ.filter fun j => σ.SameCycle p j

private theorem preserves_of_cycleSet_eq {N : ℕ} {σ : Equiv.Perm (Fin N)} {p : Fin N}
    {S : Finset (Fin N)} (h : cycleSet σ p = S) (i : Fin N) : σ i ∈ S ↔ i ∈ S := by
  rw [← h]
  simp [cycleSet, Equiv.Perm.sameCycle_apply_right]

/-- For `p` in `S`, the cycle of `p` under `joinPerm S τ ρ` is `S` exactly when `τ` is a single
cycle through the label of `p`. -/
private theorem cycleSet_joinPerm_eq_iff {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) (c₀ : Fin a) :
    cycleSet (joinPerm S ha hb τ ρ) (inEquiv S ha c₀) = S ↔ ∀ d, τ.SameCycle c₀ d := by
  constructor
  · intro h d
    have hd : ((inEquiv S ha d : {i // i ∈ S}) : Fin N) ∈ cycleSet (joinPerm S ha hb τ ρ)
        (inEquiv S ha c₀) := by
      rw [h]
      exact (inEquiv S ha d).2
    simp only [cycleSet, mem_filter, mem_univ, true_and] at hd
    exact (sameCycle_joinPerm_in_iff S ha hb τ ρ c₀ d).mp hd
  · intro h
    ext j
    simp only [cycleSet, mem_filter, mem_univ, true_and]
    constructor
    · intro hj
      by_contra hjS
      exact not_sameCycle_joinPerm S ha hb τ ρ (inEquiv S ha c₀).2 hjS hj
    · intro hjS
      have : j = inEquiv S ha ((inEquiv S ha).symm ⟨j, hjS⟩) := by simp
      rw [this]
      exact (sameCycle_joinPerm_in_iff S ha hb τ ρ _ _).mpr (h _)

/-- Sums over the permutations in which the cycle of a point `p ∈ S` is exactly `S` are sums over
single cycles of `S` paired with arbitrary permutations of its complement. -/
private theorem sum_cycleSet_eq {M : Type*} [AddCommMonoid M] {N a b : ℕ}
    (S : Finset (Fin N)) (ha : S.card = a) (hb : Sᶜ.card = b) (c₀ : Fin a)
    (P : Equiv.Perm (Fin N) → Prop) [DecidablePred P] (f : Equiv.Perm (Fin N) → M) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin N) =>
        cycleSet σ (inEquiv S ha c₀) = S ∧ P σ), f σ =
      ∑ q ∈ univ.filter (fun q : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) =>
          (∀ d, q.1.SameCycle c₀ d) ∧ P (joinPerm S ha hb q.1 q.2)),
        f (joinPerm S ha hb q.1 q.2) := by
  have h1 : univ.filter (fun σ : Equiv.Perm (Fin N) => cycleSet σ (inEquiv S ha c₀) = S ∧ P σ) =
      univ.filter (fun σ : Equiv.Perm (Fin N) =>
        (∀ i, σ i ∈ S ↔ i ∈ S) ∧ (cycleSet σ (inEquiv S ha c₀) = S ∧ P σ)) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨preserves_of_cycleSet_eq h.1, h⟩, fun h => h.2⟩
  rw [h1, sum_preserving_eq_sum_joinPerm S ha hb]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [mem_filter, mem_univ, true_and, cycleSet_joinPerm_eq_iff]

/-- If none of `0, 1, …, s - 1` lies in `S`, the complement of `S` has at least `s` points. -/
private theorem le_card_compl {N b : ℕ} (S : Finset (Fin N)) (hb : Sᶜ.card = b) (s : ℕ)
    (hsN : s ≤ N) (hs : ∀ i : Fin N, (i : ℕ) < s → i ∉ S) : s ≤ b := by
  rw [← hb]
  have h := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin s))) (t := Sᶜ)
    (fun i : Fin s => (⟨i, by omega⟩ : Fin N))
    (fun i _ => by simpa using hs ⟨i, by omega⟩ i.isLt)
    (fun i _ j _ hij => Fin.ext (by simpa using congrArg Fin.val hij))
  simpa using h

/-- Under the order relabeling of the complement of `S`, when none of `0, 1, …, s - 1` lies in
`S`, a point is below `s` exactly when its label is. -/
private theorem outEquiv_val_lt_iff {N b : ℕ} (S : Finset (Fin N)) (hb : Sᶜ.card = b) (s : ℕ)
    (hsb : s ≤ b) (hs : ∀ i : Fin N, (i : ℕ) < s → i ∉ S) (c : Fin b) :
    ((outEquiv S hb c : Fin N) : ℕ) < s ↔ (c : ℕ) < s := by
  constructor
  · intro h
    set k := ((outEquiv S hb c : Fin N) : ℕ) with hk
    have hkv := outEquiv_val_of_lt S hb s hs k h (by omega)
    have heq : outEquiv S hb ⟨k, by omega⟩ = outEquiv S hb c :=
      Subtype.ext (Fin.ext (by rw [hkv]))
    have := congrArg Fin.val ((outEquiv S hb).injective heq)
    simp only at this
    omega
  · intro h
    rw [outEquiv_val_of_lt S hb s hs c h c.isLt]
    exact h

/-- Transfer of "the first points lie in distinct cycles" through `joinPerm`, when `S` contains the
point `s` and none of `0, 1, …, s - 1`. -/
private theorem firstPoints_joinPerm_iff {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (s : ℕ) (hs : ∀ i : Fin N, (i : ℕ) < s → i ∉ S) (p : Fin N)
    (hp : p ∈ S) (hps : (p : ℕ) = s) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b)) :
    FirstPointsInDistinctCycles (s + 1) N (joinPerm S ha hb τ ρ) ↔
      FirstPointsInDistinctCycles s b ρ := by
  have hsb : s ≤ b := le_card_compl S hb s (by have := p.isLt; omega) hs
  have hval (c : Fin b) (hc : (c : ℕ) < s) : ((outEquiv S hb c : Fin N) : ℕ) = c :=
    outEquiv_val_of_lt S hb s hs c hc c.isLt
  constructor
  · intro h i' j' hi' hj' hsc
    have := h (outEquiv S hb i') (outEquiv S hb j') (by rw [hval i' hi']; omega)
      (by rw [hval j' hj']; omega) ((sameCycle_joinPerm_out_iff S ha hb τ ρ i' j').mpr hsc)
    exact (outEquiv S hb).injective (Subtype.ext this)
  · intro h i j hi hj hsc
    have hpt (k : Fin N) (hk : (k : ℕ) < s) :
        k = outEquiv S hb ⟨k, by omega⟩ := Fin.ext (by rw [outEquiv_val_of_lt S hb s hs k hk])
    by_cases hip : (i : ℕ) = s
    · by_cases hjp : (j : ℕ) = s
      · exact Fin.ext (by omega)
      · have hiS : i ∈ S := by rwa [show i = p from Fin.ext (by omega)]
        exact absurd hsc (not_sameCycle_joinPerm S ha hb τ ρ hiS (hs j (by omega)))
    · by_cases hjp : (j : ℕ) = s
      · have hjS : j ∈ S := by rwa [show j = p from Fin.ext (by omega)]
        exact absurd hsc.symm (not_sameCycle_joinPerm S ha hb τ ρ hjS (hs i (by omega)))
      · have hi' : (i : ℕ) < s := by omega
        have hj' : (j : ℕ) < s := by omega
        have hsc' : (joinPerm S ha hb τ ρ).SameCycle (outEquiv S hb ⟨i, by omega⟩)
            (outEquiv S hb ⟨j, by omega⟩) := by
          rwa [← hpt i hi', ← hpt j hj']
        rw [sameCycle_joinPerm_out_iff] at hsc'
        have := h _ _ (by simp only; omega) (by simp only; omega) hsc'
        exact Fin.ext (by simpa using congrArg Fin.val this)

/-- Transfer of "every fixed point is among the first `s + 1` points" through `joinPerm`, when the
cycle of the point `s` is exactly `S` and `S` contains none of `0, 1, …, s - 1`. -/
private theorem fixedPoints_joinPerm_iff {N a b : ℕ} (S : Finset (Fin N)) (ha : S.card = a)
    (hb : Sᶜ.card = b) (s : ℕ) (hs : ∀ i : Fin N, (i : ℕ) < s → i ∉ S) (p : Fin N)
    (hp : p ∈ S) (hps : (p : ℕ) = s) (τ : Equiv.Perm (Fin a)) (ρ : Equiv.Perm (Fin b))
    (hcyc : cycleSet (joinPerm S ha hb τ ρ) p = S) :
    (∀ i : Fin N, joinPerm S ha hb τ ρ i = i → (i : ℕ) < s + 1) ↔
      (∀ i : Fin b, ρ i = i → (i : ℕ) < s) := by
  have hsb : s ≤ b := le_card_compl S hb s (by have := p.isLt; omega) hs
  constructor
  · intro h i hi
    have hfix : joinPerm S ha hb τ ρ (outEquiv S hb i) = outEquiv S hb i := by
      rw [joinPerm_apply_not_mem S ha hb τ ρ (outEquiv S hb i).2]
      simp [hi]
    have h1 := h _ hfix
    have hne : ((outEquiv S hb i : Fin N) : ℕ) ≠ s := by
      intro he
      exact (outEquiv S hb i).2 (by rwa [show (outEquiv S hb i : Fin N) = p from
        Fin.ext (by omega)])
    exact (outEquiv_val_lt_iff S hb s hsb hs i).mp (by omega)
  · intro h i hi
    by_cases hiS : i ∈ S
    · have hsc : (joinPerm S ha hb τ ρ).SameCycle p i := by
        have : i ∈ cycleSet (joinPerm S ha hb τ ρ) p := by rw [hcyc]; exact hiS
        simpa [cycleSet] using this
      have := hsc.eq_of_right hi
      rw [← this, hps]
      omega
    · have hi' : ρ ((outEquiv S hb).symm ⟨i, hiS⟩) = (outEquiv S hb).symm ⟨i, hiS⟩ := by
        have h2 := joinPerm_apply_not_mem S ha hb τ ρ hiS
        rw [hi] at h2
        apply (outEquiv S hb).injective
        rw [Equiv.apply_symm_apply]
        exact (Subtype.ext h2).symm
      have h3 := (outEquiv_val_lt_iff S hb s hsb hs _).mpr (h _ hi')
      simp only [Equiv.apply_symm_apply] at h3
      omega

/-- The excedance sum over the permutations in which the cycle of `p ∈ S` is exactly `S` and a
condition `Q` holds factors as the sum over single cycles of `S` times the sum over the
permutations of the complement satisfying the condition `Q'` that `Q` becomes. -/
private theorem sum_cycleSet_eq_mul {R : Type*} [CommRing R] (x : R) {N : ℕ}
    (S : Finset (Fin N)) (p : Fin N) (hp : p ∈ S) (Q : Equiv.Perm (Fin N) → Prop)
    [DecidablePred Q] (Q' : Equiv.Perm (Fin Sᶜ.card) → Prop) [DecidablePred Q']
    (hQ : ∀ τ ρ, cycleSet (joinPerm S rfl rfl τ ρ) p = S →
      (Q (joinPerm S rfl rfl τ ρ) ↔ Q' ρ)) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin N) => cycleSet σ p = S ∧ Q σ),
        x ^ excedanceCount N σ =
      (∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin S.card) => ∀ i j, τ.SameCycle i j),
          x ^ excedanceCount S.card τ) *
        ∑ ρ ∈ univ.filter Q', x ^ excedanceCount Sᶜ.card ρ := by
  set c₀ := (inEquiv S rfl).symm ⟨p, hp⟩ with hc₀
  have hc : ((inEquiv S rfl c₀ : {i // i ∈ S}) : Fin N) = p := by simp [hc₀]
  have h := sum_cycleSet_eq S rfl rfl c₀ Q (fun σ => x ^ excedanceCount N σ)
  rw [hc] at h
  rw [h, Finset.sum_mul_sum, ← Finset.sum_product']
  have hfilter : univ.filter (fun q : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin Sᶜ.card) =>
      (∀ d, q.1.SameCycle c₀ d) ∧ Q (joinPerm S rfl rfl q.1 q.2)) =
      (univ.filter fun τ : Equiv.Perm (Fin S.card) => ∀ i j, τ.SameCycle i j) ×ˢ
        univ.filter Q' := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h1, h2⟩
      have hcyc : cycleSet (joinPerm S rfl rfl q.1 q.2) p = S := by
        rw [← hc]
        exact (cycleSet_joinPerm_eq_iff S rfl rfl q.1 q.2 c₀).mpr h1
      exact ⟨fun i j => (h1 i).symm.trans (h1 j), (hQ q.1 q.2 hcyc).mp h2⟩
    · rintro ⟨h1, h2⟩
      have hcyc : cycleSet (joinPerm S rfl rfl q.1 q.2) p = S := by
        rw [← hc]
        exact (cycleSet_joinPerm_eq_iff S rfl rfl q.1 q.2 c₀).mpr (fun d => h1 c₀ d)
      exact ⟨fun d => h1 c₀ d, (hQ q.1 q.2 hcyc).mpr h2⟩
  rw [hfilter]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [excedanceCount_joinPerm, pow_add]

/-- **Peeling the cycle of the point `s`.** For a condition `Q` on permutations of
`Fin (n + s + 1)` that forces the first `s + 1` points into distinct cycles and becomes `Q'` on
the complement of the cycle of `s`,
`∑_{σ ∈ Q} x^{e(σ)} = ∑_i C(n, i) Cyc_{i+1}(x) ∑_{ρ ∈ Q'_{n-i+s}} x^{e(ρ)}`, where `Cyc_m(x)`
sums `x^{e(τ)}` over the single cycles `τ` of `Fin m`. -/
private theorem sum_peel {R : Type*} [CommRing R] (x : R) (n s : ℕ)
    (Q : Equiv.Perm (Fin (n + s + 1)) → Prop) [DecidablePred Q]
    (Q' : ∀ k, Equiv.Perm (Fin k) → Prop) [∀ k, DecidablePred (Q' k)]
    (hQ : ∀ σ, Q σ → FirstPointsInDistinctCycles (s + 1) (n + s + 1) σ)
    (hT : ∀ S : Finset (Fin (n + s + 1)), (⟨s, by omega⟩ : Fin (n + s + 1)) ∈ S →
      (∀ i : Fin (n + s + 1), (i : ℕ) < s → i ∉ S) → ∀ τ ρ,
      cycleSet (joinPerm S rfl rfl τ ρ) ⟨s, by omega⟩ = S →
      (Q (joinPerm S rfl rfl τ ρ) ↔ Q' Sᶜ.card ρ)) :
    ∑ σ ∈ univ.filter Q, x ^ excedanceCount (n + s + 1) σ =
      ∑ i ∈ range (n + 1), (n.choose i : R) *
        ((∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin (i + 1)) => ∀ a b, τ.SameCycle a b),
            x ^ excedanceCount (i + 1) τ) *
          ∑ ρ ∈ univ.filter (Q' (n - i + s)), x ^ excedanceCount (n - i + s) ρ) := by
  set p : Fin (n + s + 1) := ⟨s, by omega⟩ with hpdef
  set free : Finset (Fin (n + s + 1)) := Finset.Ioi p with hfree
  have hfreecard : free.card = n := by rw [hfree, Fin.card_Ioi]; simp [hpdef]
  set Cyc : ℕ → R := fun m => ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin m) =>
    ∀ a b, τ.SameCycle a b), x ^ excedanceCount m τ with hCyc
  set H : ℕ → R := fun k => ∑ ρ ∈ univ.filter (Q' k), x ^ excedanceCount k ρ with hH
  have hpfree : p ∉ free := by simp [hfree]
  rw [← Finset.sum_fiberwise (univ.filter Q) (fun σ => cycleSet σ p)]
  have hzero : ∀ S ∈ (univ : Finset (Finset (Fin (n + s + 1)))),
      S ∉ free.powerset.image (insert p) →
      ∑ σ ∈ (univ.filter Q).filter (fun σ => cycleSet σ p = S),
        x ^ excedanceCount (n + s + 1) σ = 0 := by
    intro S _ hS
    refine Finset.sum_eq_zero fun σ hσ => absurd ?_ hS
    simp only [mem_filter, mem_univ, true_and] at hσ
    obtain ⟨hQσ, hcyc⟩ := hσ
    have hpS : p ∈ S := by
      rw [← hcyc]
      simp only [cycleSet, mem_filter, mem_univ, true_and]
      exact Equiv.Perm.SameCycle.refl σ p
    refine mem_image.mpr ⟨S.erase p, mem_powerset.mpr fun j hj => ?_, insert_erase hpS⟩
    obtain ⟨hjp, hjS⟩ := mem_erase.mp hj
    have hsc : σ.SameCycle p j := by
      have : j ∈ cycleSet σ p := by rw [hcyc]; exact hjS
      simpa [cycleSet] using this
    simp only [hfree, mem_Ioi, Fin.lt_def, hpdef]
    by_contra hle
    push Not at hle
    exact hjp (hQ σ hQσ p j (by simp [hpdef]) (by omega) hsc).symm
  rw [← Finset.sum_subset (subset_univ _) hzero,
    Finset.sum_image fun B hB C hC hBC => by
      rw [← erase_insert (fun h => hpfree (mem_powerset.mp hB h)),
        ← erase_insert (fun h => hpfree (mem_powerset.mp hC h)), hBC]]
  have hB (B : Finset (Fin (n + s + 1))) (hB : B ∈ free.powerset) :
      ∑ σ ∈ (univ.filter Q).filter (fun σ => cycleSet σ p = insert p B),
        x ^ excedanceCount (n + s + 1) σ = Cyc (B.card + 1) * H (n - B.card + s) := by
    have hBsub := mem_powerset.mp hB
    have hpB : p ∉ B := fun h => hpfree (hBsub h)
    have hfilt : (univ.filter Q).filter (fun σ => cycleSet σ p = insert p B) =
        univ.filter (fun σ => cycleSet σ p = insert p B ∧ Q σ) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      exact and_comm
    have hs : ∀ i : Fin (n + s + 1), (i : ℕ) < s → i ∉ insert p B := by
      intro i hi hiS
      rcases mem_insert.mp hiS with h | h
      · rw [h, hpdef] at hi
        simp at hi
      · have := hBsub h
        simp only [hfree, mem_Ioi, Fin.lt_def, hpdef] at this
        omega
    rw [hfilt, sum_cycleSet_eq_mul x (insert p B) p (mem_insert_self p B) Q
      (Q' (insert p B)ᶜ.card) (hT (insert p B) (mem_insert_self p B) hs)]
    have hc1 : (insert p B).card = B.card + 1 := card_insert_of_notMem hpB
    have hBn : B.card ≤ n := by
      have := card_le_card hBsub
      omega
    have hc2 : (insert p B)ᶜ.card = n - B.card + s := by
      rw [card_compl, Fintype.card_fin, hc1]
      omega
    change Cyc (insert p B).card * H (insert p B)ᶜ.card = _
    rw [hc1, hc2]
  rw [Finset.sum_congr rfl hB,
    Finset.sum_powerset_apply_card (fun k => Cyc (k + 1) * H (n - k + s)), hfreecard]
  simp only [nsmul_eq_mul, hCyc, hH]

/-- The series `∑ₙ (1/n!) ∑_{σ ∈ P_{n+s}} x^{e(σ)} uⁿ`. -/
private noncomputable def shiftEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)] (x : R) (s : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) •
    ∑ σ ∈ univ.filter (P (n + s)), x ^ excedanceCount (n + s) σ

private theorem iterate_derivative_eq_shiftEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)] (x : R) (s : ℕ) :
    (PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF P x 1) = shiftEGF P x s := by
  rw [iterate_derivative_permExcedanceCycleEGF]
  simp only [one_pow, mul_one, shiftEGF]

/-- The derivative of the single-cycle series as a shifted series. -/
private theorem shiftEGF_circular {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.mk (fun i => ((i.factorial : ℚ)⁻¹) •
      ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin (i + 1)) => ∀ a b, τ.SameCycle a b),
        x ^ excedanceCount (i + 1) τ) =
      PowerSeries.derivative (R := R)
        (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1) := by
  have h := iterate_derivative_eq_shiftEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1
  rw [Function.iterate_one] at h
  rw [h, shiftEGF]
  simp only [Nat.succ_pos, true_and]

/-- One peeling step at the level of series: if the excedance sums of the family `P` on
`n + s + 1` points are the binomial convolution of single-cycle sums with those of `P'` on
`n - i + s` points, then the shifted series of `P` is the derivative of the single-cycle series
times the shifted series of `P'`. -/
private theorem shiftEGF_succ {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (s : ℕ)
    (P P' : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)]
    [∀ n, DecidablePred (P' n)]
    (h : ∀ n, ∑ σ ∈ univ.filter (P (n + s + 1)), x ^ excedanceCount (n + s + 1) σ =
      ∑ i ∈ range (n + 1), (n.choose i : R) *
        ((∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin (i + 1)) => ∀ a b, τ.SameCycle a b),
            x ^ excedanceCount (i + 1) τ) *
          ∑ ρ ∈ univ.filter (P' (n - i + s)), x ^ excedanceCount (n - i + s) ρ)) :
    shiftEGF P x (s + 1) =
      PowerSeries.derivative (R := R)
          (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1) *
        shiftEGF P' x s := by
  rw [← shiftEGF_circular]
  exact egf_eq_mul_of_binomial _ _ (fun m => ∑ ρ ∈ univ.filter (P' (m + s)),
    x ^ excedanceCount (m + s) ρ) fun n => by
      rw [show n + (s + 1) = n + s + 1 by omega, h n]
      exact Finset.sum_congr rfl fun i _ => by ring

private theorem shiftEGF_firstPoints {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (s : ℕ) :
    shiftEGF (FirstPointsInDistinctCycles s) x s =
      (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  induction s with
  | zero =>
    rw [pow_zero, one_mul, ← iterate_derivative_eq_shiftEGF, Function.iterate_zero, id]
    ext n
    rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
    congr 2
    ext σ
    simp [FirstPointsInDistinctCycles]
  | succ s ih =>
    rw [shiftEGF_succ x s (FirstPointsInDistinctCycles (s + 1)) (FirstPointsInDistinctCycles s)
        (fun n => sum_peel x n s _ (fun k => FirstPointsInDistinctCycles s k) (fun _ h => h)
          (fun S hp hs τ ρ _ => firstPoints_joinPerm_iff S rfl rfl s hs _ hp rfl τ ρ)),
      ih, derivative_circularPermEGF_eq, pow_succ]
    ring

private theorem shiftEGF_fixedPoints {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (s : ℕ) :
    shiftEGF (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧
        FirstPointsInDistinctCycles s n σ) x s =
      (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst (-PowerSeries.X) (PowerSeries.exp R) := by
  induction s with
  | zero =>
    rw [← iterate_derivative_eq_shiftEGF]
    exact fixedPointsPermEGF_iterate_derivative_zero x
  | succ s ih =>
    rw [shiftEGF_succ x s _ (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧
          FirstPointsInDistinctCycles s n σ)
        (fun n => sum_peel x n s _ (fun k ρ => (∀ i : Fin k, ρ i = i → (i : ℕ) < s) ∧
            FirstPointsInDistinctCycles s k ρ) (fun _ h => h.2)
          (fun S hp hs τ ρ hcyc => and_congr
            (fixedPoints_joinPerm_iff S rfl rfl s hs _ hp rfl τ ρ hcyc)
            (firstPoints_joinPerm_iff S rfl rfl s hs _ hp rfl τ ρ))),
      ih, derivative_circularPermEGF_eq, pow_succ]
    ring

/-- **Derivative formula for permutations whose first $s$ points lie in distinct cycles.** Let
$R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$ and $s \in \mathbb{N}$. For a permutation
$\sigma$ of $\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with $\sigma(i) > i$. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $A_{[s]}(x,u)$ be the same series
with the inner sum restricted to the $\sigma$ in which no two distinct points less than $s$ lie
in the same cycle. Then the $s$-th derivative in $u$ is
$$\frac{d^s}{du^s} A_{[s]}(x,u) = \bigl(A(x,u) \exp((x-1)u)\bigr)^s A(x,u),$$
where $\exp(F) = \sum_{m \ge 0} F^m/m!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 45 (`jis-2025-25.5.7-cor-45`). -/
public theorem permEGF_firstPoints_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (s : ℕ) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF (FirstPointsInDistinctCycles s) x 1) =
      (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  rw [iterate_derivative_eq_shiftEGF]
  exact shiftEGF_firstPoints x s

/-- **Excedance generating function of s-fixed-points permutations.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x \in R$ and $s$ a natural number. Call a permutation $\sigma$ of
$\{0, \dots, n-1\}$ an $s$-fixed-points permutation if every fixed point of $\sigma$ is less than
$s$ and any two points less than $s$ in the same cycle of $\sigma$ are equal. Write $e(\sigma)$
for the number of $i$ with $\sigma(i) > i$, let $A(x,u) = \sum_{n \ge 0} \sum_{\sigma}
x^{e(\sigma)} u^n/n!$ over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F(x,u)$ be
the same series restricted to the $s$-fixed-points permutations. Then, as formal power series in
$u$ over $R$,
$$\frac{d^s}{du^s} F(x,u) = \left(A(x,u) \exp((x-1)u)\right)^s A(x,u) \exp(-u).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 57 (`jis-2025-25.5.7-thm-57`). -/
public theorem fixedPointsPermEGF_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (s : ℕ) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ)
          x 1) =
      (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst (-PowerSeries.X) (PowerSeries.exp R) := by
  rw [iterate_derivative_eq_shiftEGF]
  exact shiftEGF_fixedPoints x s

end MetaMathlibExt
