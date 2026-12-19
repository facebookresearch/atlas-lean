/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic

/-! # Iteration of a lacunary series on the closed unit disc -/

namespace MetaMathlibExt
open Filter Finset
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime]
private abbrev R (p : ℕ) [Fact p.Prime] :=
  ℤ_[p]

/-- **A lacunary series on the closed unit disc.**

The coefficient of $x^{p^j}$ is $p^j$. -/
@[expose]
public noncomputable def conradLacunaryMap (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] :=
  ∑' j : ℕ, (p : ℤ_[p]) ^ j * x ^ (p ^ j)

private noncomputable abbrev F :=
  conradLacunaryMap p

private lemma weighted (u : ℕ → R p) : Summable (fun j : ℕ ↦ (p : R p) ^ j * u j) := by
  have H : ‖(p : R p)‖ < 1 := by
    rw [PadicInt.norm_p];
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  apply (summable_geometric_of_lt_one (norm_nonneg _) H).of_norm_bounded; intro j;
  rw [norm_mul, norm_pow];
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

private lemma splitF (x : R p) :
    F x =
      x + (p : R p) * x ^ p + (p : R p) ^ 2 * (∑' j : ℕ, (p : R p) ^ j * x ^ (p ^ (j + 2))) := by
  have H := (weighted (fun j ↦ x ^ (p ^ j))).sum_add_tsum_nat_add 2
  have T := (weighted (fun j ↦ x ^ (p ^ (j + 2)))).hasSum.mul_left ((p : R p) ^ 2)
  have E := T.tsum_eq; rw [← E]; change (∑' j : ℕ, (p : R p) ^ j * x ^ (p ^ j)) = _; rw [← H];
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, one_mul]; congr 1;
  apply tsum_congr; intro j; rw [pow_add]; ring

private lemma dInit (x : R p) : ∃ t : R p, F x - x = p * x ^ p * (1 + p * t) := by
  let u (j : ℕ) := x ^ (p ^ (j + 2) - p); use ∑' j : ℕ, (p : R p) ^ j * u j
  have E := ((weighted u).hasSum.mul_left (x ^ p)).tsum_eq
  have H : ∀ j : ℕ, x ^ p * ((p : R p) ^ j * u j) = (p : R p) ^ j * x ^ (p ^ (j + 2)) := by
    intro j; dsimp [u];
    rw [mul_left_comm, ← pow_add,
      Nat.add_sub_of_le (show p ≤ p ^ (j + 2) from le_self_pow₀ hp.out.one_lt.le (by omega))]
  simp_rw [H] at E; rw [splitF, E]; ring

private noncomputable def quotPow (n : ℕ) (x y : R p) :=
  ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)

private lemma factor (n : ℕ) (x y : R p) : quotPow n x y * (x - y) = x ^ n - y ^ n :=
  geom_sum₂_mul ..

private lemma divide (x : R p) : (p : R p) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private def good (g : R p → R p) : Prop :=
  ∀ x y : R p,
    (p : R p) ∣ x - y → ∃ t : R p, (g x - g y) - (x - y) = (p : R p) ^ 2 * (x - y) * t

private lemma perturb : good (F (p := p)) := by
  intro x y H; have same := (divide _).mp H; rw [map_sub, sub_eq_zero] at same
  have A : (p : R p) ∣ quotPow p x y := by
    rw [divide]; dsimp [quotPow]; rw [map_sum];
    simp only [map_mul, map_pow, same, ← pow_add];
    rw [sum_congr rfl (g := fun _ ↦ (PadicInt.toZMod y) ^ (p - 1))
        (by intro i I; rw [show i + (p - 1 - i) = p - 1 by have := mem_range.mp I; omega]),
      sum_const, card_range, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨s, S⟩ := A; let q (j : ℕ) := quotPow (p ^ (j + 2)) x y;
  let C := ∑' j : ℕ, (p : R p) ^ j * q j
  use s + C; have E := ((weighted q).hasSum.mul_left (x - y)).tsum_eq
  have G (j : ℕ) :
    (x - y) * ((p : R p) ^ j * q j) =
      (p : R p) ^ j * x ^ (p ^ (j + 2)) - (p : R p) ^ j * y ^ (p ^ (j + 2)) :=
    by rw [← mul_sub, ← factor]; dsimp [q]; ring
  simp_rw [G] at E; rw [Summable.tsum_sub (weighted _) (weighted _)] at E;
  rw [splitF, splitF]; have J := factor p x y; rw [S] at J; dsimp only [C];
  linear_combination -(p : R p) * J + (p : R p) ^ 2 * E

private lemma allEq (x y : R p) : ∃ t : R p, F x - F y = (x - y) * (1 + (p : R p) * t) := by
  let q (j : ℕ) := quotPow (p ^ (j + 1)) x y; use ∑' j : ℕ, (p : R p) ^ j * q j
  have E := ((weighted q).hasSum.mul_left ((p : R p) * (x - y))).tsum_eq
  have G (j : ℕ) :
    (p : R p) * (x - y) * ((p : R p) ^ j * q j) =
      (p : R p) ^ (j + 1) * x ^ (p ^ (j + 1)) - (p : R p) ^ (j + 1) * y ^ (p ^ (j + 1)) :=
    by rw [← mul_sub, ← factor, pow_succ]; dsimp [q]; ring
  simp_rw [G] at E;
  rw [Summable.tsum_sub ((summable_nat_add_iff 1).mpr (weighted (fun j ↦ x ^ (p ^ j))))
      ((summable_nat_add_iff 1).mpr (weighted (fun j ↦ y ^ (p ^ j))))] at E
  change
    (∑' j : ℕ, (p : R p) ^ j * x ^ (p ^ j)) - (∑' j : ℕ, (p : R p) ^ j * y ^ (p ^ j)) = _;
  rw [(weighted (fun j ↦ x ^ (p ^ j))).tsum_eq_zero_add,
    (weighted (fun j ↦ y ^ (p ^ j))).tsum_eq_zero_add];
  simp only [pow_zero, pow_one, one_mul]; linear_combination E

private lemma unitAdd (t : R p) : IsUnit (1 + p * t) := by
  rw [PadicInt.isUnit_iff];
  have H := (PadicInt.norm_lt_one_iff_dvd ((p : R p) * t)).mpr (dvd_mul_right ..);
  rw [PadicInt.norm_add_eq_max_of_ne (by simpa using H.ne'), norm_one, max_eq_left H.le]

private lemma vU {u : R p} (h : IsUnit u) : u.valuation = 0 := by
  obtain ⟨b, B⟩ := h.exists_right_inv; have H := congrArg PadicInt.valuation B;
  rw [PadicInt.valuation_mul h.ne_zero (right_ne_zero_of_mul_eq_one B),
    PadicInt.valuation_one] at H;
  omega

private lemma iterGood {g : R p → R p} (G : good g) (m : ℕ) : good (g^[m]) := by
  induction m with
  | zero => intro x y H; exact ⟨0, by simp⟩
  | succ m ih =>
    intro x y H; obtain ⟨c, C⟩ := ih x y H; let D := g^[m] x - g^[m] y
    have E : D = (x - y) * (1 + p ^ 2 * c) := by dsimp [D]; linear_combination C
    obtain ⟨t, T⟩ := G _ _ (show (p : R p) ∣ D from E ▸ dvd_mul_of_dvd_left H _);
    use c + t * (1 + p ^ 2 * c);
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'];
    change (g _ - g _) - D = _ at T;
    linear_combination T + C + (p : R p) ^ 2 * t * E

private lemma approx {g : R p → R p} (G : good g) (x : R p) (D : (p : R p) ∣ g x - x)
    (m : ℕ) : ∃ t : R p, g^[m] x - x = (g x - x) * (m + (p : R p) ^ 2 * t) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, C⟩ := ih
    obtain ⟨t, T⟩ := G (g^[m] x) x (C ▸ dvd_mul_of_dvd_left D _); use c + t * (m + p ^ 2 * c);
    rw [Function.iterate_succ_apply']; push_cast;
    linear_combination T + C + (p : R p) ^ 2 * t * C

private lemma liftPow (x : R p) (h : ℕ) :
    ∃ u : R p, IsUnit u ∧ F^[p ^ h] x - x = (p : R p) ^ (h + 1) * x ^ p * u := by
  induction h with
  | zero => obtain ⟨c, C⟩ := dInit x; exact ⟨_, unitAdd c, by simpa using C⟩
  | succ h ih =>
    obtain ⟨u, U, E⟩ := ih; let g := (F (p := p))^[p ^ h];
    have D : (p : R p) ∣ g x - x :=
      E ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
    obtain ⟨t, T⟩ := approx (iterGood (perturb (p := p)) _) x D p; use u * (1 + p * t);
    refine ⟨U.mul (unitAdd t), ?_⟩; rw [pow_succ p h, Function.iterate_mul];
    change g^[p] x - x = _; change g^[p] x - x = (g x - x) * _ at T;
    rw [T, show g x - x = _ from E, pow_succ _ (h + 1)]; ring

private lemma allVal (x : R p) (X : x ≠ 0) (m : ℕ) (M : m ≠ 0) :
    F^[m] x - x ≠ 0 ∧ (F^[m] x - x).valuation = 1 + p * x.valuation + m.factorization p := by
  obtain ⟨h, q, Q, E⟩ := Nat.exists_eq_pow_mul_and_not_dvd M p hp.out.ne_one;
  let g := (F (p := p))^[p ^ h]; obtain ⟨u, U, V⟩ := liftPow x h
  have D : (p : R p) ∣ g x - x :=
    V ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  obtain ⟨c, C⟩ := approx (iterGood (perturb (p := p)) _) x D q
  have J : IsUnit ((q : R p) + (p : R p) ^ 2 * c) := by
    by_contra H;
    have Z : PadicInt.toZMod ((q : R p) + (p : R p) ^ 2 * c) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact H
    rw [map_add, map_mul, map_pow, map_natCast, map_natCast, ZMod.natCast_self,
      zero_pow (by decide), zero_mul, add_zero, ZMod.natCast_eq_zero_iff] at Z;
    exact Q Z
  have H : m.factorization p = h := by
    rw [E,
      Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero)
        (by rintro rfl; exact Q (dvd_zero _)),
      Finsupp.add_apply, Nat.factorization_pow_self hp.out,
      Nat.factorization_eq_zero_of_not_dvd Q, add_zero]
  rw [E, Function.iterate_mul]; change g^[q] x - x ≠ 0 ∧ _;
  change g^[q] x - x = (g x - x) * _ at C; rw [← E, H];
  change g^[q] x - x ≠ 0 ∧ (g^[q] x - x).valuation = _; rw [C, show g x - x = _ from V];
  have Pn : (p : R p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have N := pow_ne_zero (h + 1) Pn; have A := pow_ne_zero p X;
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero N A) U.ne_zero) J.ne_zero, ?_⟩;
  rw [PadicInt.valuation_mul (mul_ne_zero (mul_ne_zero N A) U.ne_zero) J.ne_zero,
    PadicInt.valuation_mul (mul_ne_zero N A) U.ne_zero, PadicInt.valuation_mul N A,
    PadicInt.valuation_pow, PadicInt.valuation_pow, PadicInt.valuation_p, vU J, vU U];
  omega

private lemma level (k : ℕ) (x y : R p) :
    PadicInt.toZModPow k (F x) = PadicInt.toZModPow k (F y) ↔
      PadicInt.toZModPow k x = PadicInt.toZModPow k y :=
  by
  let π := PadicInt.toZModPow (p := p) k; obtain ⟨c, C⟩ := allEq x y;
  rw [← sub_eq_zero, ← map_sub, C, map_mul]; change π (x - y) * π (1 + p * c) = 0 ↔ _;
  rw [(unitAdd c |>.map π).mul_left_eq_zero, map_sub, sub_eq_zero]

private noncomputable def g (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ZMod (p ^ k)) :=
  PadicInt.toZModPow k (conradLacunaryMap p (x.val : ℤ_[p]))

private lemma comm (k : ℕ) : Function.Semiconj (PadicInt.toZModPow (p := p) k) F (g p k) :=
  fun x ↦ (level k ..).mpr (by rw [map_natCast, ZMod.natCast_zmod_val])

private lemma perm (k : ℕ) : Function.Bijective (g p k) := by
  apply Finite.injective_iff_bijective.mp; intro x y H;
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k) x;
  obtain ⟨b, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k) y;
  exact (level k a b).mp (by rwa [comm k a, comm k b])

private lemma period (x : R p) (X : x ≠ 0) (k : ℕ) :
    Function.minimalPeriod (g p k) (PadicInt.toZModPow k x) =
      p ^ (k - (1 + p * x.valuation)) := by
  let π := PadicInt.toZModPow (p := p) k; let e := k - (1 + p * x.valuation)
  have L (m : ℕ) : Function.IsPeriodicPt (g p k) m (π x) ↔ p ^ e ∣ m := by
    rcases eq_or_ne m 0 with rfl | M
    · simp [Function.IsPeriodicPt, Function.IsFixedPt]
    · change (g p k)^[m] (π x) = π x ↔ _;
      rw [← (comm k).iterate_right m x, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
        PadicInt.ker_toZModPow, PadicInt.mem_span_pow_iff_le_valuation _ (allVal x X m M).1,
        (allVal x X m M).2, hp.out.pow_dvd_iff_le_factorization M];
      dsimp [e]; omega
  exact
    Nat.dvd_antisymm ((L _).mpr (dvd_refl _)).minimalPeriod_dvd
      ((L _).mp (Function.isPeriodicPt_minimalPeriod _ _))

/-- **Cycle lengths of a lacunary series at every prime power.**

For prime $p$, the series $F(x)=\sum_{j\ge0}p^jx^{p^j}$ is an isometry of the closed unit
disc and induces a permutation at each precision. Zero is fixed. At a nonzero point of
valuation $t$, the displacement after $m>0$ steps has valuation $1+pt+v_p(m)$. Thus the
cycle length modulo $p^k$ is $p^{\max(0,k-1-pt)}$, including at the prime two.

Source: Keith Conrad, [Infinite Series in p-adic Fields](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf#page=11),
Example 3.9 (convergence). The isometry and the cycle lengths are derived here. -/
public theorem lacunary_padic_cycle_lengths (p : ℕ) [Fact p.Prime] :
    let F := conradLacunaryMap p
    (∀ x : ℤ_[p], HasSum (fun j : ℕ ↦ (p : ℤ_[p]) ^ j * x ^ (p ^ j)) (F x)) ∧
      Isometry F ∧
        F 0 = 0 ∧
          (∀ x : ℤ_[p],
              x ≠ 0 →
                ∀ m : ℕ,
                  m ≠ 0 →
                    F^[m] x - x ≠ 0 ∧
                      (F^[m] x - x).valuation = 1 + p * x.valuation + m.factorization p) ∧
            ∀ k : ℕ,
              ∃ f : ZMod (p ^ k) → ZMod (p ^ k),
                Function.Bijective f ∧
                  Function.Semiconj (PadicInt.toZModPow k) F f ∧
                    ∀ x : ℤ_[p],
                      x ≠ 0 →
                        Function.minimalPeriod f (PadicInt.toZModPow k x) =
                          p ^ (k - (1 + p * x.valuation)) := by
  refine
    ⟨fun x ↦ (weighted _).hasSum, Isometry.of_dist_eq ?_, ?_, allVal, fun k ↦
      ⟨g p k, perm k, comm k, fun x X ↦ period x X k⟩⟩
  · intro x y; obtain ⟨c, C⟩ := allEq x y;
    rw [dist_eq_norm, dist_eq_norm, C, norm_mul, PadicInt.isUnit_iff.mp (unitAdd c), mul_one]
  · change (∑' j : ℕ, (p : ℤ_[p]) ^ j * 0 ^ (p ^ j)) = 0;
    simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

end MetaMathlibExt
