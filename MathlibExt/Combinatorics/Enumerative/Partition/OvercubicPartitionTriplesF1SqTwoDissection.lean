/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The 2-dissection of the square of the Euler product

The Euler-product identity under substitution of `-X` for `X`, together with the
reciprocal-square dissection, gives `f1_sq_two_dissection` after clearing denominators.

## References

* S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
  Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Lemma 1, eq. (39).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

private lemma factors_multipliable (a b : ℕ) (ha : 0 < a) (c : ℤ) :
    Multipliable (fun n : ℕ => (1 : ℤ⟦X⟧) + C c * X ^ (a * n + b)) := by
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro m hm
  have hnm : n < a * m + b := by nlinarith
  calc
    (n : ℕ∞) < (a * m + b : ℕ) := by exact_mod_cast hnm
    _ = order ((X : ℤ⟦X⟧) ^ (a * m + b)) := (order_X_pow _).symm
    _ ≤ order (C c * (X : ℤ⟦X⟧) ^ (a * m + b)) :=
      (le_add_of_nonneg_left (zero_le : 0 ≤ order (C c))).trans (le_order_mul _ _)

private lemma euler_hasProd (k : ℕ) (hk : 0 < k) :
    HasProd (fun n : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (n + 1))) (𝔣 k) := by
  simpa [qEulerProduct, sub_eq_add_neg, mul_add] using
    (factors_multipliable k k hk (-1)).hasProd

private lemma continuous_sign : Continuous (rescale (-1 : ℤ) : ℤ⟦X⟧ → ℤ⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simpa only [coeff_rescale] using
    ((WithPiTopology.continuous_coeff ℤ n).tendsto F).const_mul ((-1 : ℤ) ^ n)

private lemma sign_even_euler (k : ℕ) (hk : 0 < k) :
    rescale (-1 : ℤ) (𝔣 (2 * k)) = 𝔣 (2 * k) := by
  have h := (euler_hasProd (2 * k) (by omega)).map (rescale (-1 : ℤ)) continuous_sign
  have hf : ∀ n : ℕ, rescale (-1 : ℤ)
      ((1 : ℤ⟦X⟧) - X ^ (2 * k * (n + 1))) = 1 - X ^ (2 * k * (n + 1)) := by
    intro n
    rw [map_sub, map_one, map_pow, rescale_neg_one_X]
    rw [Even.neg_pow (show Even (2 * k * (n + 1)) from ⟨k * (n + 1), by ring⟩)]
  simpa only [Function.comp_def, hf, qEulerProduct] using h.tprod_eq.symm

private lemma sign_product : 𝔣 1 * rescale (-1 : ℤ) (𝔣 1) * 𝔣 4 = 𝔣 2 ^ 3 := by
  let A : ℤ⟦X⟧ := ∏' n : ℕ, (1 - X ^ (2 * n + 1))
  let B : ℤ⟦X⟧ := ∏' n : ℕ, (1 + X ^ (2 * n + 1))
  have hA : HasProd (fun n : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * n + 1)) A := by
    simpa [A, sub_eq_add_neg] using (factors_multipliable 2 1 (by decide) (-1)).hasProd
  have hB : HasProd (fun n : ℕ => (1 : ℤ⟦X⟧) + X ^ (2 * n + 1)) B := by
    simpa [B] using (factors_multipliable 2 1 (by decide) 1).hasProd
  have split1 : A * 𝔣 2 = 𝔣 1 := by
    have ho := (euler_hasProd 2 (by decide)).congr_fun
      (g := fun n : ℕ => (1 : ℤ⟦X⟧) - X ^ ((2 * n + 1) + 1))
      (fun n => by congr 2)
    have h1 : HasProd (fun n : ℕ => (1 : ℤ⟦X⟧) - X ^ (n + 1)) (𝔣 1) := by
      simpa only [one_mul] using euler_hasProd 1 (by decide)
    exact (HasProd.even_mul_odd (f := fun n : ℕ => (1 : ℤ⟦X⟧) - X ^ (n + 1)) hA ho).unique h1
  have signA : rescale (-1 : ℤ) A = B := by
    have h := hA.map (rescale (-1 : ℤ)) continuous_sign
    have hf : ∀ n : ℕ, rescale (-1 : ℤ)
        ((1 : ℤ⟦X⟧) - X ^ (2 * n + 1)) = 1 + X ^ (2 * n + 1) := by
      intro n
      simp [pow_add, pow_mul]
    exact (h.congr_fun (fun n => by simp only [Function.comp_def, hf])).unique hB
  have split_sign : B * 𝔣 2 = rescale (-1 : ℤ) (𝔣 1) := by
    simpa [map_mul, signA, sign_even_euler 1 (by decide)] using
      congrArg (rescale (-1 : ℤ)) split1
  have hAB : HasProd (fun n : ℕ => (1 : ℤ⟦X⟧) - X ^ (4 * n + 2)) (A * B) := by
    refine (hA.mul hB).congr_fun fun n => ?_
    have hp : 4 * n + 2 = 2 * (2 * n + 1) := by omega
    rw [hp, pow_mul]
    ring
  have split2 : A * B * 𝔣 4 = 𝔣 2 := by
    have he := hAB.congr_fun
      (g := fun n : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (2 * n + 1)))
      (fun n => by congr 2; omega)
    have ho := (euler_hasProd 4 (by decide)).congr_fun
      (g := fun n : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * ((2 * n + 1) + 1)))
      (fun n => by congr 2; omega)
    exact (HasProd.even_mul_odd
      (f := fun n : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (n + 1))) he ho).unique
      (euler_hasProd 2 (by decide))
  rw [← split_sign, ← split1]
  calc
    A * 𝔣 2 * (B * 𝔣 2) * 𝔣 4 = (A * B * 𝔣 4) * 𝔣 2 ^ 2 := by ring
    _ = 𝔣 2 ^ 3 := by rw [split2]; ring

/-- **The 2-dissection of $f_1^2$.** For $k \ge 1$ let $f_k = \prod_{m \ge 1} (1 - q^{km})$, an
integer power series in $q$. Then
$$f_1^2 f_4^2 f_8 f_{16}^2 = f_2 f_8^6 - 2 q f_2 f_4^2 f_{16}^4.$$
Dividing by $f_4^2 f_8 f_{16}^2$ gives
$f_1^2 = \frac{f_2 f_8^5}{f_4^2 f_{16}^2} - 2q \frac{f_2 f_{16}^2}{f_8}$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Lemma 1, eq. (39)
(`integers-2024-A80-lem-1`). -/
public theorem f1_sq_two_dissection :
    𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2 =
      𝔣 2 * 𝔣 8 ^ 6 - 2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4
    := by
  have h := congrArg (rescale (-1 : ℤ)) one_div_f1_sq_two_dissection
  simp only [map_mul, map_pow, map_add, map_ofNat, rescale_neg_one_X,
    sign_even_euler 1 (by decide), sign_even_euler 2 (by decide),
    sign_even_euler 4 (by decide), sign_even_euler 8 (by decide)] at h
  have hc : 𝔣 2 ^ 5 ≠ 0 := by
    apply pow_ne_zero
    intro hz
    have hh := congrArg constantCoeff hz
    rw [constantCoeff_qEulerProduct (by decide : 1 ≤ 2), map_zero] at hh
    exact one_ne_zero hh
  apply mul_left_cancel₀ hc
  calc
    𝔣 2 ^ 5 * (𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2) =
        (𝔣 1 ^ 2 * 𝔣 4 ^ 2) * (𝔣 2 ^ 5 * 𝔣 8 * 𝔣 16 ^ 2) := by ring
    _ = 𝔣 2 ^ 5 * (𝔣 2 * 𝔣 8 ^ 6 - 2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) := by
      rw [h]
      have hp' : 𝔣 1 ^ 2 * 𝔣 4 ^ 2 * rescale (-1 : ℤ) (𝔣 1) ^ 2 = 𝔣 2 ^ 6 := by
        calc
          _ = (𝔣 1 * rescale (-1 : ℤ) (𝔣 1) * 𝔣 4) ^ 2 := by ring
          _ = 𝔣 2 ^ 6 := by rw [sign_product]; ring
      calc
        _ = (𝔣 1 ^ 2 * 𝔣 4 ^ 2 * rescale (-1 : ℤ) (𝔣 1) ^ 2) *
            (𝔣 8 ^ 6 - 2 * X * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) := by ring
        _ = _ := by rw [hp']; ring

end

end MetaMathlibExt
