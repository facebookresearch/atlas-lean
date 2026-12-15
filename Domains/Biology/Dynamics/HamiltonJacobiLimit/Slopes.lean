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

/-- **Gradient slope at a maximizer of `g`.** -/
theorem grad_slope_le {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar pbar pmin Lp Lbd θ L' CR N₀ : ℝ} (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar)
    (hpb : ∀ x, p x ≤ pbar) (hpmin : 0 < pmin) (hpm : ∀ x, pmin ≤ p x) (hLp : 0 ≤ Lp)
    (hLbd : 0 ≤ Lbd)
    (hpLip : ∀ x y, |p x - p y| ≤ Lp * dist x y)
    (hbdLip : ∀ x y, |(b x - d x) - (b y - d y)| ≤ Lbd * dist x y)
    (n : Population m) (hn : ∀ j, 2 ≤ n j) (hN0 : 0 < N₀) (hN : ∀ j, N₀ ≤ n j)
    (hLip : ∀ j ℓ, exponent K (n (j + ℓ)) - exponent K (n j) ≤ L' * |Grid.rep (trait m ℓ)|)
    (hR : ∑ ℓ, wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) ≤ CR)
    (Â : Fin (m : ℕ) → ℝ) (hθ : ∀ j, |exponent K (n j) - Â j| ≤ θ) (s : Fin (m : ℕ))
    (hs : |Grid.rep (trait m s)| ≤ spacing m) (i : Fin (m : ℕ))
    (hmax : ∀ j, (Â (j + s) - Â j) / spacing m + Lp / pmin * Â (j + s) ≤
      (Â (i + s) - Â i) / spacing m + Lp / pmin * Â (i + s)) :
    (LogCount.Lf K m b d p G n (i + s) - LogCount.Lf K m b d p G n i) / spacing m +
        Lp / pmin * LogCount.Lf K m b d p G n (i + s) ≤
      Lbd + Lp / pmin * bbar + Lp / pmin * pbar * Real.exp 1 * ∑ ℓ, wt K m G ℓ +
        (Lp / pmin * Lp * spacing m + pbar * (2 * Real.log K * (Lp / pmin) * θ +
          4 * Real.log K * θ / spacing m)) * CR +
        (2 / spacing m + Lp / pmin) * ((bbar + 2 * dbar + pbar * CR) / N₀) := by
  set δ := spacing m with hδdef
  have hδ : 0 < δ := by rw [hδdef]; unfold spacing; positivity
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hn0 : ∀ j, n j ≠ 0 := fun j => by have := hn j; omega
  have hlam0 : 0 ≤ Lp / pmin := div_nonneg hLp hpmin.le
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans (hθ i)
  have hpbar : 0 ≤ pbar := (hp 0).trans (hpb 0)
  set S := fun j => LogCount.mutSum K m p G n j
  set Eb := (bbar + 2 * dbar + pbar * CR) / N₀
  -- Errors.
  have herr : ∀ j, |LogCount.Lf K m b d p G n j - (b (trait m j) - d (trait m j) + S j)| ≤ Eb := by
    intro j
    refine (LogCount.abs_Lf_sub_le K hb hd hp hG0 hK.le n j (hn j)).trans ?_
    have hS := mutSum_le hK hp hG0 hpb n hn0 hLip hR j
    have hnum : b (trait m j) + 2 * d (trait m j) + S j ≤ bbar + 2 * dbar + pbar * CR := by
      linarith [hbb (trait m j), hdb (trait m j)]
    have hnum0 : 0 ≤ b (trait m j) + 2 * d (trait m j) + S j := by
      have : 0 ≤ S j := by
        simp only [S]; rw [LogCount.mutSum_eq hK p G n hn0 j]
        exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (mul_nonneg (wt_nonneg (m := m) hK.le hG0 ℓ)
          (hp _)) (Real.exp_pos _).le
      linarith [hb (trait m j), hd (trait m j)]
    calc (b (trait m j) + 2 * d (trait m j) + S j) / n j
        ≤ (bbar + 2 * dbar + pbar * CR) / n j := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ Eb := div_le_div_of_nonneg_left (hnum0.trans hnum) hN0 (hN j)
  -- The gradient estimate.
  have hps : ∀ j, p (trait m (j + s)) ≤ p (trait m j) + Lp * δ := fun j => by
    have h := hpLip (trait m (j + s)) (trait m j)
    rw [dist_trait_add] at h
    have := (abs_le.1 h).2
    nlinarith [mul_le_mul_of_nonneg_left hs hLp]
  have hGE := GradEstimate.slope_le (wt K m G) (fun j => p (trait m j))
    (fun j => exponent K (n j)) Â (wt_nonneg hK.le hG0) hpmin
    (fun j => ⟨hpm _, hpb _⟩) hLp s hps hlogK.le hδ hθ i hmax
  have hSeq : ∀ j, S j = ∑ ℓ, wt K m G ℓ * p (trait m (j + ℓ)) *
      Real.exp (Real.log K * (exponent K (n (j + ℓ)) - exponent K (n j))) := fun j => by
    simp only [S]; rw [LogCount.mutSum_eq hK p G n hn0 j]; rfl
  rw [← hSeq, ← hSeq] at hGE
  have hcoef : 0 ≤ (Lp / pmin) * Lp * δ + pbar * (2 * Real.log K * (Lp / pmin) * θ +
      4 * Real.log K * θ / δ) := by positivity
  have hX : ∑ ℓ, wt K m G ℓ * Real.exp (Real.log K *
      (exponent K (n (i + s + ℓ)) - exponent K (n (i + s)))) ≤ CR := by
    refine le_trans (Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hLip (i + s) ℓ) hlogK.le))
      (wt_nonneg (m := m) hK.le hG0 ℓ)) hR
  have hGE' := hGE.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hX hcoef))
  -- `b - d` terms.
  have hbd1 : ((b (trait m (i + s)) - d (trait m (i + s))) - (b (trait m i) - d (trait m i))) / δ
      ≤ Lbd := by
    rw [div_le_iff₀ hδ]
    have h := hbdLip (trait m (i + s)) (trait m i)
    rw [dist_trait_add] at h
    nlinarith [(abs_le.1 h).2, mul_le_mul_of_nonneg_left hs hLbd]
  have hbd2 : (Lp / pmin) * (b (trait m (i + s)) - d (trait m (i + s))) ≤ (Lp / pmin) * bbar :=
    mul_le_mul_of_nonneg_left (by linarith [hbb (trait m (i + s)), hd (trait m (i + s))]) hlam0
  have he1 := abs_le.1 (herr (i + s))
  have he2 := abs_le.1 (herr i)
  -- Assemble.
  have hdecomp : (LogCount.Lf K m b d p G n (i + s) - LogCount.Lf K m b d p G n i) / δ +
      (Lp / pmin) * LogCount.Lf K m b d p G n (i + s) =
      ((b (trait m (i + s)) - d (trait m (i + s))) - (b (trait m i) - d (trait m i))) / δ +
      (Lp / pmin) * (b (trait m (i + s)) - d (trait m (i + s))) +
      ((S (i + s) - S i) / δ + (Lp / pmin) * S (i + s)) +
      ((LogCount.Lf K m b d p G n (i + s) - (b (trait m (i + s)) - d (trait m (i + s)) +
          S (i + s))) - (LogCount.Lf K m b d p G n i - (b (trait m i) - d (trait m i) + S i))) / δ +
      (Lp / pmin) * (LogCount.Lf K m b d p G n (i + s) -
          (b (trait m (i + s)) - d (trait m (i + s)) + S (i + s))) := by
    field_simp; ring
  have herr2 : ((LogCount.Lf K m b d p G n (i + s) - (b (trait m (i + s)) - d (trait m (i + s)) +
          S (i + s))) - (LogCount.Lf K m b d p G n i - (b (trait m i) - d (trait m i) + S i))) / δ
      ≤ 2 / δ * Eb := by
    rw [div_le_iff₀ hδ, show 2 / δ * Eb * δ = 2 * Eb by field_simp]; linarith
  have herr3 : (Lp / pmin) * (LogCount.Lf K m b d p G n (i + s) - (b (trait m (i + s)) -
      d (trait m (i + s)) + S (i + s))) ≤ (Lp / pmin) * Eb := mul_le_mul_of_nonneg_left he1.2 hlam0
  rw [hdecomp]
  have : (2 / δ + (Lp / pmin)) * Eb = 2 / δ * Eb + (Lp / pmin) * Eb := by ring
  linarith

end Slopes

end WantedExt.Biology.HamiltonJacobiLimitWanted
