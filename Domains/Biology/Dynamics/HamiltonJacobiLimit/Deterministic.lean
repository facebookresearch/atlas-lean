/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Slopes
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.MaxSlope

/-!
# Deterministic bounds on the compensators

Draft. Continuous compensators `Â i` whose right derivatives are the log-count generator at a
state `Z t` within `θ` of `Â` are nondecreasing, have a maximum growing at a bounded rate, and
have a gradient functional growing at a bounded rate (CMMT, Proposition 3.4, Lemma 3.6 and
Proposition 3.7, pathwise).
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set

namespace Deterministic

variable {m : ℕ+}

/-- **(a) Monotonicity.** -/
theorem le_of_slope_nonneg {f : ℝ → ℝ} {s : ℝ → ℝ} {τ : ℝ} (hf : ContinuousOn f (Icc 0 τ))
    (hd : ∀ t ∈ Ico 0 τ, HasDerivWithinAt f (s t) (Ici t) t) (hs : ∀ t ∈ Ico 0 τ, 0 ≤ s t) :
    ∀ t ∈ Icc 0 τ, f 0 ≤ f t := by
  intro t ht
  have h := MaxSlope.fmax_le (ι := Unit) (f := fun _ => fun t => -f t) (s := fun _ t => -s t)
    (C := 0) (fun _ => hf.neg) (fun _ t ht => (hd t ht).neg) (fun t ht _ _ => by
      simp only [Left.neg_nonpos_iff]; exact hs t ht) t ht
  simp only [MaxSlope.fmax, Finset.univ_unique, Finset.sup'_singleton, zero_mul, add_zero] at h
  linarith

/-- **(b) Growth of the maximum.** -/
theorem fmax_le_of_isMax {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar pbar θ N₀ τ : ℝ} (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar)
    (hpb : ∀ x, p x ≤ pbar) (hN0 : 0 < N₀) (Â : Fin (m : ℕ) → ℝ → ℝ) (Z : ℝ → Population m)
    (hc : ∀ i, ContinuousOn (Â i) (Icc 0 τ))
    (hder : ∀ i, ∀ t ∈ Ico 0 τ, HasDerivWithinAt (Â i) (LogCount.Lf K m b d p G (Z t) i)
      (Ici t) t)
    (hZ2 : ∀ t ∈ Ico 0 τ, ∀ j, 2 ≤ Z t j) (hZN : ∀ t ∈ Ico 0 τ, ∀ j, N₀ ≤ Z t j)
    (hθ : ∀ t ∈ Ico 0 τ, ∀ j, |exponent K (Z t j) - Â j t| ≤ θ) :
    ∀ t ∈ Icc 0 τ, MaxSlope.fmax Â t ≤ MaxSlope.fmax Â 0 +
      ((bbar + Real.exp (2 * Real.log K * θ) * pbar * ∑ ℓ, Slopes.wt K m G ℓ) * (1 + 1 / N₀) +
        2 * dbar / N₀) * (t - 0) := by
  have hbbar : 0 ≤ bbar := (hb 0).trans (hbb 0)
  have hdbar : 0 ≤ dbar := (hd 0).trans (hdb 0)
  have hpbar : 0 ≤ pbar := (hp 0).trans (hpb 0)
  have hW : 0 ≤ ∑ ℓ, Slopes.wt K m G ℓ := Finset.sum_nonneg fun ℓ _ => Slopes.wt_nonneg hK.le hG0 ℓ
  refine MaxSlope.fmax_le hc hder fun t ht i hi => ?_
  have hmax : ∀ j, Â j t ≤ Â i t := fun j => hi ▸ MaxSlope.le_fmax Â j t
  refine (Slopes.Lf_le_of_isMax hK hb hd hp hG0 hbb hdb hpb (Z t) (hZ2 t ht) (fun j => Â j t)
    (hθ t ht) i hmax).trans ?_
  have hni : N₀ ≤ Z t i := hZN t ht i
  have h1 : 1 / (Z t i : ℝ) ≤ 1 / N₀ := one_div_le_one_div_of_le hN0 hni
  have h2 : 2 * dbar / (Z t i : ℝ) ≤ 2 * dbar / N₀ :=
    div_le_div_of_nonneg_left (by positivity) hN0 hni
  have hE : 0 ≤ bbar + Real.exp (2 * Real.log K * θ) * pbar * ∑ ℓ, Slopes.wt K m G ℓ := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hE]

/-- The gradient functional `g j = (Â (j + s) - Â j) / δ + λ Â (j + s)`. -/
noncomputable def gfun (m : ℕ+) (lam : ℝ) (s : Fin (m : ℕ)) (Â : Fin (m : ℕ) → ℝ → ℝ)
    (j : Fin (m : ℕ)) (t : ℝ) : ℝ :=
  (Â (j + s) t - Â j t) / spacing m + lam * Â (j + s) t

/-- **(c) Growth of the gradient functional.** -/
theorem fmax_gfun_le {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar pbar pmin Lp Lbd θ L' CR N₀ τ : ℝ} (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar)
    (hpb : ∀ x, p x ≤ pbar) (hpmin : 0 < pmin) (hpm : ∀ x, pmin ≤ p x) (hLp : 0 ≤ Lp)
    (hLbd : 0 ≤ Lbd) (hpLip : ∀ x y, |p x - p y| ≤ Lp * dist x y)
    (hbdLip : ∀ x y, |(b x - d x) - (b y - d y)| ≤ Lbd * dist x y) (hN0 : 0 < N₀)
    (hR : ∑ ℓ, Slopes.wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) ≤ CR)
    (s : Fin (m : ℕ)) (hs : |Grid.rep (trait m s)| ≤ spacing m)
    (Â : Fin (m : ℕ) → ℝ → ℝ) (Z : ℝ → Population m)
    (hc : ∀ i, ContinuousOn (Â i) (Icc 0 τ))
    (hder : ∀ i, ∀ t ∈ Ico 0 τ, HasDerivWithinAt (Â i) (LogCount.Lf K m b d p G (Z t) i)
      (Ici t) t)
    (hZ2 : ∀ t ∈ Ico 0 τ, ∀ j, 2 ≤ Z t j) (hZN : ∀ t ∈ Ico 0 τ, ∀ j, N₀ ≤ Z t j)
    (hZL : ∀ t ∈ Ico 0 τ, ∀ j ℓ, exponent K (Z t (j + ℓ)) - exponent K (Z t j) ≤
      L' * |Grid.rep (trait m ℓ)|)
    (hθ : ∀ t ∈ Ico 0 τ, ∀ j, |exponent K (Z t j) - Â j t| ≤ θ) :
    ∀ t ∈ Icc 0 τ, MaxSlope.fmax (gfun m (Lp / pmin) s Â) t ≤
      MaxSlope.fmax (gfun m (Lp / pmin) s Â) 0 +
      (Lbd + Lp / pmin * bbar + Lp / pmin * pbar * Real.exp 1 * ∑ ℓ, Slopes.wt K m G ℓ +
        (Lp / pmin * Lp * spacing m + pbar * (2 * Real.log K * (Lp / pmin) * θ +
          4 * Real.log K * θ / spacing m)) * CR +
        (2 / spacing m + Lp / pmin) * ((bbar + 2 * dbar + pbar * CR) / N₀)) * (t - 0) := by
  refine MaxSlope.fmax_le (s := fun j t => (LogCount.Lf K m b d p G (Z t) (j + s) -
      LogCount.Lf K m b d p G (Z t) j) / spacing m + Lp / pmin * LogCount.Lf K m b d p G (Z t)
        (j + s)) (fun j => ?_) (fun j t ht => ?_) fun t ht i hi => ?_
  · exact (((hc (j + s)).sub (hc j)).div_const _).add ((hc (j + s)).const_smul (Lp / pmin))
  · exact (((hder (j + s) t ht).sub (hder j t ht)).div_const _).add
      ((hder (j + s) t ht).const_mul (Lp / pmin))
  · have hmax : ∀ j, gfun m (Lp / pmin) s Â j t ≤ gfun m (Lp / pmin) s Â i t :=
      fun j => hi ▸ MaxSlope.le_fmax _ j t
    exact Slopes.grad_slope_le hK hb hd hp hG0 hbb hdb hpb hpmin hpm hLp hLbd hpLip hbdLip
      (Z t) (hZ2 t ht) hN0 (hZN t ht) (hZL t ht) hR (fun j => Â j t) (hθ t ht) s hs i hmax

/-- From the growth of the gradient functional to a bound on the gradient of `Â`. -/
theorem grad_le_of_gfun {lam C₂ Ainit Bmax a₁ t : ℝ} (hlam : 0 ≤ lam) (s : Fin (m : ℕ))
    (Â : Fin (m : ℕ) → ℝ → ℝ)
    (hg : MaxSlope.fmax (gfun m lam s Â) t ≤ MaxSlope.fmax (gfun m lam s Â) 0 + C₂ * (t - 0))
    (hinitg : ∀ j, (Â (j + s) 0 - Â j 0) / spacing m ≤ Ainit) (hinitB : ∀ j, Â j 0 ≤ Bmax)
    (hlow : ∀ j, a₁ ≤ Â j t) (j : Fin (m : ℕ)) :
    (Â (j + s) t - Â j t) / spacing m ≤ Ainit + lam * (Bmax - a₁) + C₂ * t := by
  obtain ⟨k, hk⟩ := MaxSlope.exists_eq_fmax (gfun m lam s Â) 0
  have h1 := MaxSlope.le_fmax (gfun m lam s Â) j t
  have h0 : gfun m lam s Â k 0 ≤ Ainit + lam * Bmax := by
    unfold gfun
    linarith [hinitg k, mul_le_mul_of_nonneg_left (hinitB (k + s)) hlam]
  have h1' : gfun m lam s Â j t = (Â (j + s) t - Â j t) / spacing m + lam * Â (j + s) t := rfl
  have := mul_le_mul_of_nonneg_left (hlow (j + s)) hlam
  rw [← hk] at hg
  linarith

end Deterministic

end WantedExt.Biology.HamiltonJacobiLimitWanted
