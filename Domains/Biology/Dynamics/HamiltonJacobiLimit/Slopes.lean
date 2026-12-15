/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.LogCount
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.GradEstimate

/-!
# Slopes of the compensators at maximizing indices

Draft. Bounds on the log-count generator `Lf` at a state whose log-scale exponents are within
`θ` of a vector `Â`, at an index maximizing `Â` (upper bound) or maximizing the gradient
functional `g` (gradient bound).
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set

namespace Slopes

variable {m : ℕ+}

/-- The offset weights `w ℓ = δ c G(rep(trait ℓ) c)`. -/
noncomputable def wt (K : ℕ) (m : ℕ+) (G : ℝ → ℝ) (ℓ : Fin (m : ℕ)) : ℝ :=
  spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K)

theorem wt_nonneg {K : ℕ} (hK : 1 ≤ K) {G : ℝ → ℝ} (hG0 : ∀ y, 0 ≤ G y) (ℓ : Fin (m : ℕ)) :
    0 ≤ wt K m G ℓ :=
  mul_nonneg (mul_nonneg (by unfold spacing; positivity)
    (Real.log_nonneg (by exact_mod_cast hK))) (hG0 _)

/-- **Upper slope at a maximizer of `Â`.** -/
theorem Lf_le_of_isMax {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar pbar θ : ℝ} (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar)
    (hpb : ∀ x, p x ≤ pbar) (n : Population m) (hn : ∀ j, 2 ≤ n j) (Â : Fin (m : ℕ) → ℝ)
    (hθ : ∀ j, |exponent K (n j) - Â j| ≤ θ) (i : Fin (m : ℕ)) (hmax : ∀ j, Â j ≤ Â i) :
    LogCount.Lf K m b d p G n i ≤
      (bbar + Real.exp (2 * Real.log K * θ) * pbar * ∑ ℓ, wt K m G ℓ) * (1 + 1 / n i) +
        2 * dbar / n i := by
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hn0 : ∀ j, n j ≠ 0 := fun j => by have := hn j; omega
  have hni : (0 : ℝ) < n i := by exact_mod_cast Nat.pos_of_ne_zero (hn0 i)
  have hS : LogCount.mutSum K m p G n i ≤
      Real.exp (2 * Real.log K * θ) * pbar * ∑ ℓ, wt K m G ℓ := by
    rw [LogCount.mutSum_eq hK p G n hn0 i, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hw := wt_nonneg (m := m) hK.le hG0 ℓ
    have he : Real.exp (Real.log K * (exponent K (n (i + ℓ)) - exponent K (n i))) ≤
        Real.exp (2 * Real.log K * θ) := by
      refine Real.exp_le_exp.2 ?_
      have h1 := abs_le.1 (hθ (i + ℓ))
      have h2 := abs_le.1 (hθ i)
      have h3 := hmax (i + ℓ)
      nlinarith
    calc spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K) * p (trait m (i + ℓ)) *
          Real.exp (Real.log K * (exponent K (n (i + ℓ)) - exponent K (n i)))
        = wt K m G ℓ * (p (trait m (i + ℓ)) *
            Real.exp (Real.log K * (exponent K (n (i + ℓ)) - exponent K (n i)))) := by
          unfold wt; ring
      _ ≤ wt K m G ℓ * (pbar * Real.exp (2 * Real.log K * θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hpb _) he (Real.exp_pos _).le
            ((hp (trait m (i + ℓ))).trans (hpb (trait m (i + ℓ))))) hw
      _ = _ := by ring
  have hS0 : 0 ≤ LogCount.mutSum K m p G n i := by
    rw [LogCount.mutSum_eq hK p G n hn0 i]
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (mul_nonneg (wt_nonneg (m := m) hK.le hG0 ℓ)
      (hp _)) (Real.exp_pos _).le
  have habs := LogCount.abs_Lf_sub_le K hb hd hp hG0 hK.le n i (hn i)
  have hup := (abs_le.1 habs).2
  have hbi := hbb (trait m i)
  have hdi := hdb (trait m i)
  have hd0 := hd (trait m i)
  have hb0 := hb (trait m i)
  have hinv : 0 ≤ 1 / (n i : ℝ) := by positivity
  rw [div_eq_mul_one_div _ (n i : ℝ)] at hup
  set u := 1 / (n i : ℝ)
  set S := LogCount.mutSum K m p G n i
  set E := Real.exp (2 * Real.log K * θ) * pbar * ∑ ℓ, wt K m G ℓ
  have h1 : (b (trait m i) + S) * (1 + u) ≤ (bbar + E) * (1 + u) :=
    mul_le_mul_of_nonneg_right (add_le_add hbi hS) (by linarith)
  have h2 : 2 * d (trait m i) * u ≤ 2 * dbar * u :=
    mul_le_mul_of_nonneg_right (by linarith) hinv
  calc LogCount.Lf K m b d p G n i ≤ (b (trait m i) - d (trait m i) + S) +
        (b (trait m i) + 2 * d (trait m i) + S) * u := by linarith
    _ = (b (trait m i) + S) * (1 + u) + 2 * d (trait m i) * u - d (trait m i) := by ring
    _ ≤ (bbar + E) * (1 + u) + 2 * dbar * u := by linarith
    _ = (bbar + E) * (1 + 1 / n i) + 2 * dbar / n i := by simp only [u]; ring

/-- **Lower slope.** -/
theorem Lf_ge {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar : ℝ} (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar)
    (n : Population m) (hn : ∀ j, 2 ≤ n j) (i : Fin (m : ℕ)) :
    b (trait m i) - d (trait m i) - (bbar + 2 * dbar) / n i ≤ LogCount.Lf K m b d p G n i := by
  have hn0 : ∀ j, n j ≠ 0 := fun j => by have := hn j; omega
  have hni : (1 : ℝ) ≤ n i := by exact_mod_cast (show 1 ≤ n i by have := hn i; omega)
  have hS0 : 0 ≤ LogCount.mutSum K m p G n i := by
    rw [LogCount.mutSum_eq hK p G n hn0 i]
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (mul_nonneg (wt_nonneg (m := m) hK.le hG0 ℓ)
      (hp _)) (Real.exp_pos _).le
  have habs := LogCount.abs_Lf_sub_le K hb hd hp hG0 hK.le n i (hn i)
  have hlo := (abs_le.1 habs).1
  have h1 : LogCount.mutSum K m p G n i / n i ≤ LogCount.mutSum K m p G n i :=
    div_le_self hS0 hni
  have h2 : (b (trait m i) + 2 * d (trait m i)) / n i ≤ (bbar + 2 * dbar) / n i :=
    div_le_div_of_nonneg_right (by linarith [hbb (trait m i), hdb (trait m i)]) (by linarith)
  rw [add_div] at hlo
  linarith

theorem dist_trait_add (j s : Fin (m : ℕ)) :
    dist (trait m (j + s)) (trait m j) = |Grid.rep (trait m s)| := by
  rw [Grid.dist_eq_abs_rep, Grid.trait_add, add_sub_cancel_left]

/-- The mutation sum is at most `p̄ C_R` on a Lipschitz state. -/
theorem mutSum_le {K : ℕ} (hK : 1 < K) {p : Trait → ℝ} {G : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hG0 : ∀ y, 0 ≤ G y) {pbar L' CR : ℝ} (hpb : ∀ x, p x ≤ pbar) (n : Population m)
    (hn0 : ∀ j, n j ≠ 0)
    (hLip : ∀ j ℓ, exponent K (n (j + ℓ)) - exponent K (n j) ≤ L' * |Grid.rep (trait m ℓ)|)
    (hR : ∑ ℓ, wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) ≤ CR)
    (j : Fin (m : ℕ)) :
    LogCount.mutSum K m p G n j ≤ pbar * CR := by
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hpbar : 0 ≤ pbar := (hp 0).trans (hpb 0)
  rw [LogCount.mutSum_eq hK p G n hn0 j]
  calc ∑ ℓ, spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K) * p (trait m (j + ℓ)) *
        Real.exp (Real.log K * (exponent K (n (j + ℓ)) - exponent K (n j)))
      ≤ ∑ ℓ, pbar * (wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|))) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        have hw := wt_nonneg (m := m) hK.le hG0 ℓ
        have he : Real.exp (Real.log K * (exponent K (n (j + ℓ)) - exponent K (n j))) ≤
            Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hLip j ℓ) hlogK.le)
        calc spacing m * Real.log K * G (Grid.rep (trait m ℓ) * Real.log K) *
              p (trait m (j + ℓ)) *
              Real.exp (Real.log K * (exponent K (n (j + ℓ)) - exponent K (n j)))
            = wt K m G ℓ * p (trait m (j + ℓ)) *
              Real.exp (Real.log K * (exponent K (n (j + ℓ)) - exponent K (n j))) := by
              unfold wt; ring
          _ ≤ wt K m G ℓ * pbar * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hpb _) hw) he (Real.exp_pos _).le
                (mul_nonneg hw hpbar)
          _ = _ := by ring
    _ = pbar * ∑ ℓ, wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ pbar * CR := mul_le_mul_of_nonneg_left hR hpbar

end Slopes

end WantedExt.Biology.HamiltonJacobiLimitWanted
