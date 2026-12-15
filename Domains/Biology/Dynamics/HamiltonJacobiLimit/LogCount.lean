/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Nonexplosion
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Generator
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Grid

/-!
# Log-count increments of the birth–death–mutation model

Draft. Each event changes one count by `±1`, so from a count `n i ≥ 2` the logarithm moves by at
most `2 / n i`; the generator of `log (n i)` splits into the births, deaths and incoming
mutations at `i`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process

namespace LogCount

variable {m : ℕ+}

/-- The vertex an event changes. -/
def tgt : Event m → Fin (m : ℕ)
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr ij) => ij.2

theorem successor_apply_of_ne (e : Event m) (n : Population m) {i : Fin (m : ℕ)}
    (hi : i ≠ tgt e) : successor m e n i = n i := by
  rcases e with j | j | ij <;> simp only [successor, tgt] at hi ⊢ <;>
    exact Function.update_of_ne hi _ _

theorem successor_apply_tgt (e : Event m) (n : Population m) :
    successor m e n (tgt e) = n (tgt e) + 1 ∨ successor m e n (tgt e) = n (tgt e) - 1 := by
  rcases e with j | j | ij <;> simp [successor, tgt]

theorem abs_log_succ_sub_le {k : ℕ} (hk : 2 ≤ k) :
    |Real.log ((k + 1 : ℕ) : ℝ) - Real.log k| ≤ 2 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 : Real.log ((k + 1 : ℕ) : ℝ) - Real.log k = Real.log (((k + 1 : ℕ) : ℝ) / k) :=
    (Real.log_div (by positivity) hk0.ne').symm
  have hge : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) / k) :=
    Real.log_nonneg (by rw [le_div_iff₀ hk0]; push_cast; linarith)
  rw [h1, abs_of_nonneg hge]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hk0.ne']
  push_cast
  rw [add_sub_cancel_left]
  exact div_le_div_of_nonneg_right (by norm_num) hk0.le

theorem abs_log_pred_sub_le {k : ℕ} (hk : 2 ≤ k) :
    |Real.log ((k - 1 : ℕ) : ℝ) - Real.log k| ≤ 2 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hcast : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h1 : Real.log ((k - 1 : ℕ) : ℝ) - Real.log k = -Real.log (k / ((k - 1 : ℕ) : ℝ)) := by
    rw [Real.log_div hk0.ne' hk1.ne']; ring
  have hge : 0 ≤ Real.log (k / ((k - 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hk1, hcast]; linarith)
  rw [h1, abs_neg, abs_of_nonneg hge]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hk1.ne', hcast, sub_sub_cancel, div_le_div_iff₀ (by rw [← hcast]; exact hk1)
    hk0]
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- **Log increments.** From a population whose `i`-th count is at least `2`, every event moves
`log (n i)` by at most `2 / n i`. -/
theorem abs_log_successor_sub_le (e : Event m) {n : Population m} {i : Fin (m : ℕ)}
    (hn : 2 ≤ n i) :
    |Real.log (successor m e n i) - Real.log (n i)| ≤ 2 / n i := by
  by_cases hi : i = tgt e
  · subst hi
    rcases successor_apply_tgt e n with h | h <;> rw [h]
    · exact abs_log_succ_sub_le hn
    · exact abs_log_pred_sub_le hn
  · rw [successor_apply_of_ne e n hi, sub_self, abs_zero]
    positivity

/-- The total rate of the events that change the `i`-th count. -/
noncomputable def inflow (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (n : Population m)
    (i : Fin (m : ℕ)) : ℝ :=
  eventRate K m b d p G (.inl i) n + eventRate K m b d p G (.inr (.inl i)) n +
    ∑ j, eventRate K m b d p G (.inr (.inr (j, i))) n

/-- A weight that vanishes off the events changing the `i`-th count and is at most `B` on them
sums against the rates to at most `B` times the inflow. -/
theorem sum_rate_mul_le (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) (n : Population m)
    (i : Fin (m : ℕ)) (φ : Event m → ℝ) {B : ℝ} (hφ0 : ∀ e, tgt e ≠ i → φ e = 0)
    (hφB : ∀ e, φ e ≤ B) :
    ∑ e, eventRate K m b d p G e n * φ e ≤ B * inflow K m b d p G n i := by
  have hr : ∀ e, 0 ≤ eventRate K m b d p G e n := fun e => le_max_left _ _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun x _ hx => by rw [hφ0 _ (by simpa [tgt] using hx), mul_zero])
      (by simp),
    Finset.sum_eq_single i (fun x _ hx => by rw [hφ0 _ (by simpa [tgt] using hx), mul_zero])
      (by simp)]
  have hmut : ∀ x, ∑ y, eventRate K m b d p G (.inr (.inr (x, y))) n *
      φ (.inr (.inr (x, y))) = eventRate K m b d p G (.inr (.inr (x, i))) n *
        φ (.inr (.inr (x, i))) := fun x =>
    Finset.sum_eq_single i (fun y _ hy => by rw [hφ0 _ (by simpa [tgt] using hy), mul_zero])
      (by simp)
  rw [Finset.sum_congr rfl fun x _ => hmut x]
  unfold inflow
  rw [mul_add, mul_add, Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (hφB (.inl i)) (hr (.inl i))
  have h2 := mul_le_mul_of_nonneg_left (hφB (.inr (.inl i))) (hr (.inr (.inl i)))
  have h3 : ∑ x, eventRate K m b d p G (.inr (.inr (x, i))) n * φ (.inr (.inr (x, i))) ≤
      ∑ x, B * eventRate K m b d p G (.inr (.inr (x, i))) n :=
    Finset.sum_le_sum fun x _ => by
      rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hφB _) (hr _)
  linarith

/-- **Inflow bound on Lipschitz states.** -/
theorem inflow_le (K : ℕ) (b d p : Trait → ℝ) {G : ℝ → ℝ} (hG0 : ∀ y, 0 ≤ G y)
    {pbar L CR : ℝ} (hp : ∀ x, |p x| ≤ pbar) (hlogK : 0 ≤ Real.log K)
    (hR : ∀ s : Finset ℤ, ∑ ℓ ∈ s, spacing m * Real.log K *
      (G (spacing m * Real.log K * ℓ) * Real.exp (L * |spacing m * Real.log K * ℓ|)) ≤ CR)
    (n : Population m) (i : Fin (m : ℕ))
    (hLip : ∀ j, (n j : ℝ) ≤ n i * Real.exp (L * Real.log K * dist (trait m j) (trait m i))) :
    inflow K m b d p G n i ≤
      n i * (|b (trait m i)| + |d (trait m i)|) + n i * (pbar * CR) := by
  classical
  have hpbar : 0 ≤ pbar := (abs_nonneg _).trans (hp 0)
  have hδ : 0 ≤ spacing m := by unfold spacing; positivity
  unfold inflow
  have hb : eventRate K m b d p G (.inl i) n ≤ n i * |b (trait m i)| :=
    max_le (by positivity) (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hd : eventRate K m b d p G (.inr (.inl i)) n ≤ n i * |d (trait m i)| :=
    max_le (by positivity) (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  set F : ℝ → ℝ := fun r => pbar * (spacing m * Real.log K *
    (G (r * Real.log K) * Real.exp (L * |r * Real.log K|)))
  have hterm : ∀ j, eventRate K m b d p G (.inr (.inr (j, i))) n ≤
      n i * F (Grid.rep (trait m j - trait m i)) := by
    intro j
    refine max_le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hpbar (mul_nonneg
      (mul_nonneg hδ hlogK) (mul_nonneg (hG0 _) (Real.exp_pos _).le)))) ?_
    have hrep : dist (trait m j) (trait m i) = |Grid.rep (trait m j - trait m i)| :=
      Grid.dist_eq_abs_rep _ _
    have hG := hG0 (Grid.rep (trait m j - trait m i) * Real.log K)
    change (n j : ℝ) * p (trait m j) * spacing m * Real.log K *
      G (Grid.rep (trait m j - trait m i) * Real.log K) ≤ _
    have h1 : (n j : ℝ) * p (trait m j) ≤ n i * Real.exp (L * Real.log K *
        dist (trait m j) (trait m i)) * pbar :=
      calc (n j : ℝ) * p (trait m j) ≤ n j * pbar :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hp _)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (hLip j) hpbar
    have h2 : L * Real.log K * dist (trait m j) (trait m i) =
        L * |Grid.rep (trait m j - trait m i) * Real.log K| := by
      rw [hrep, abs_mul, abs_of_nonneg hlogK]; ring
    calc (n j : ℝ) * p (trait m j) * spacing m * Real.log K *
          G (Grid.rep (trait m j - trait m i) * Real.log K)
        = ((n j : ℝ) * p (trait m j)) * (spacing m * Real.log K *
            G (Grid.rep (trait m j - trait m i) * Real.log K)) := by ring
      _ ≤ (n i * Real.exp (L * Real.log K * dist (trait m j) (trait m i)) * pbar) *
            (spacing m * Real.log K * G (Grid.rep (trait m j - trait m i) * Real.log K)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = n i * F (Grid.rep (trait m j - trait m i)) := by rw [h2]; simp only [F]; ring
  obtain ⟨s, hs⟩ := Grid.exists_sum_eq m i F
  have hsum : ∑ j, eventRate K m b d p G (.inr (.inr (j, i))) n ≤ n i * (pbar * CR) := by
    calc ∑ j, eventRate K m b d p G (.inr (.inr (j, i))) n
        ≤ ∑ j, n i * F (Grid.rep (trait m j - trait m i)) := Finset.sum_le_sum fun j _ => hterm j
      _ = n i * ∑ ℓ ∈ s, F (ℓ * spacing m) := by rw [← Finset.mul_sum, hs]
      _ ≤ n i * (pbar * CR) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [F]
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hpbar
          convert hR s using 2 with ℓ
          ring_nf
  linarith

/-- A weight vanishing off the events changing the `i`-th count sums against the rates over
the births, deaths and incoming mutations at `i`. -/
theorem sum_rate_mul_eq (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) (n : Population m)
    (i : Fin (m : ℕ)) (φ : Event m → ℝ) (hφ0 : ∀ e, tgt e ≠ i → φ e = 0) :
    ∑ e, eventRate K m b d p G e n * φ e =
      eventRate K m b d p G (.inl i) n * φ (.inl i) +
      eventRate K m b d p G (.inr (.inl i)) n * φ (.inr (.inl i)) +
      ∑ j, eventRate K m b d p G (.inr (.inr (j, i))) n * φ (.inr (.inr (j, i))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun x _ hx => by rw [hφ0 _ (by simpa [tgt] using hx), mul_zero])
      (by simp),
    Finset.sum_eq_single i (fun x _ hx => by rw [hφ0 _ (by simpa [tgt] using hx), mul_zero])
      (by simp)]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_eq_single i
    (fun y _ hy => by rw [hφ0 _ (by simpa [tgt] using hy), mul_zero]) (by simp)]
  ring

/-- The generator applied to the log of the `i`-th count. -/
noncomputable def Lf (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (n : Population m)
    (i : Fin (m : ℕ)) : ℝ :=
  ∑ e, eventRate K m b d p G e n * (Real.log (successor m e n i) - Real.log (n i))

/-- The mutation sum `∑_j p_j h G(·) n_j / n_i`. -/
noncomputable def mutSum (K : ℕ) (m : ℕ+) (p : Trait → ℝ) (G : ℝ → ℝ) (n : Population m)
    (i : Fin (m : ℕ)) : ℝ :=
  ∑ j, p (trait m j) * spacing m * Real.log K *
    G (Grid.rep (trait m j - trait m i) * Real.log K) * ((n j : ℝ) / n i)

theorem log_one_add_bounds {u : ℝ} (hu : 0 < u) :
    u - u ^ 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + u by linarith)
    have : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp; ring, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg u, pow_pos hu 3]
    linarith
  · have := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith); linarith

theorem log_one_sub_bounds {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1 / 2) :
    -u - 2 * u ^ 2 ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ -u := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - u by linarith)
    have h1u : 1 - u ≠ 0 := by linarith
    have : -u - 2 * u ^ 2 ≤ 1 - (1 - u)⁻¹ := by
      rw [show 1 - (1 - u)⁻¹ = -u / (1 - u) by field_simp; ring, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg u, pow_pos hu 3]
    linarith
  · have := Real.log_le_sub_one_of_pos (show 0 < 1 - u by linarith); linarith

/-- **The log-count generator is close to its continuum form.** With nonnegative coefficients
and `n i ≥ 2`, `|Lf_i - (b_i - d_i + S_i)| ≤ (b_i + 2 d_i + S_i) / n_i`. -/
theorem abs_Lf_sub_le (K : ℕ) {b d p : Trait → ℝ} {G : ℝ → ℝ} (hb : ∀ x, 0 ≤ b x)
    (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y) (hK : 1 ≤ K)
    (n : Population m) (i : Fin (m : ℕ)) (hn : 2 ≤ n i) :
    |Lf K m b d p G n i - (b (trait m i) - d (trait m i) + mutSum K m p G n i)| ≤
      (b (trait m i) + 2 * d (trait m i) + mutSum K m p G n i) / n i := by
  have hn0 : (0 : ℝ) < n i := by exact_mod_cast (show 0 < n i by omega)
  have hn2 : (2 : ℝ) ≤ n i := by exact_mod_cast hn
  set u : ℝ := 1 / n i
  have hu : 0 < u := by positivity
  have hu2 : u ≤ 1 / 2 := by
    simp only [u]; rw [div_le_div_iff₀ hn0 two_pos]; linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  have hδ : 0 ≤ spacing m := by unfold spacing; positivity
  have hsucc : Real.log ((n i + 1 : ℕ) : ℝ) - Real.log (n i) = Real.log (1 + u) := by
    rw [← Real.log_div (by positivity) hn0.ne']; congr 1; push_cast
    rw [show u = 1 / n i from rfl]; field_simp
  have hpred : Real.log ((n i - 1 : ℕ) : ℝ) - Real.log (n i) = Real.log (1 - u) := by
    have hc : ((n i - 1 : ℕ) : ℝ) = n i - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← Real.log_div (by rw [hc]; linarith) hn0.ne', hc]; congr 1
    rw [show u = 1 / n i from rfl]; field_simp
  have hφ0 : ∀ e : Event m, tgt e ≠ i →
      Real.log (successor m e n i) - Real.log (n i) = 0 := fun e he => by
    rw [successor_apply_of_ne e n (Ne.symm he), sub_self]
  rw [Lf, sum_rate_mul_eq K b d p G n i _ hφ0]
  simp only [successor, Function.update_self]
  rw [hsucc, hpred]
  have hbr : eventRate K m b d p G (.inl i) n = n i * b (trait m i) :=
    max_eq_right (mul_nonneg (Nat.cast_nonneg _) (hb _))
  have hdr : eventRate K m b d p G (.inr (.inl i)) n = n i * d (trait m i) :=
    max_eq_right (mul_nonneg (Nat.cast_nonneg _) (hd _))
  have hmr : ∀ j, eventRate K m b d p G (.inr (.inr (j, i))) n =
      n i * (p (trait m j) * spacing m * Real.log K *
        G (Grid.rep (trait m j - trait m i) * Real.log K) * ((n j : ℝ) / n i)) := fun j => by
    have hpos : 0 ≤ (n j : ℝ) * p (trait m j) * spacing m * Real.log K *
        G (Grid.rep (trait m j - trait m i) * Real.log K) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp _)) hδ) hlogK)
        (hG0 _)
    change max 0 ((n j : ℝ) * p (trait m j) * spacing m * Real.log K *
      G (Grid.rep (trait m j - trait m i) * Real.log K)) = _
    rw [max_eq_right hpos]
    field_simp
  rw [hbr, hdr, Finset.sum_congr rfl fun j _ => by rw [hmr j], ← Finset.sum_mul,
    ← Finset.mul_sum]
  change |n i * b (trait m i) * Real.log (1 + u) + n i * d (trait m i) * Real.log (1 - u) +
    n i * mutSum K m p G n i * Real.log (1 + u) - _| ≤ _
  have hS : 0 ≤ mutSum K m p G n i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp _) hδ) hlogK) (hG0 _)) (by positivity)
  obtain ⟨h1, h2⟩ := log_one_add_bounds hu
  obtain ⟨h3, h4⟩ := log_one_sub_bounds hu hu2
  have hnu : (n i : ℝ) * u = 1 := by simp only [u]; field_simp
  have hnu2 : (n i : ℝ) * u ^ 2 = u := by rw [pow_two, ← mul_assoc, hnu, one_mul]
  have hL1a : 1 - u ≤ n i * Real.log (1 + u) := by nlinarith [mul_le_mul_of_nonneg_left h1 hn0.le]
  have hL1b : n i * Real.log (1 + u) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h2 hn0.le]
  have hL2a : -1 - 2 * u ≤ n i * Real.log (1 - u) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hn0.le]
  have hL2b : n i * Real.log (1 - u) ≤ -1 := by nlinarith [mul_le_mul_of_nonneg_left h4 hn0.le]
  set L1 := (n i : ℝ) * Real.log (1 + u)
  set L2 := (n i : ℝ) * Real.log (1 - u)
  have hX : (n i : ℝ) * b (trait m i) * Real.log (1 + u) + n i * d (trait m i) * Real.log (1 - u) +
      n i * mutSum K m p G n i * Real.log (1 + u) -
      (b (trait m i) - d (trait m i) + mutSum K m p G n i) =
      b (trait m i) * (L1 - 1) + d (trait m i) * (L2 + 1) + mutSum K m p G n i * (L1 - 1) := by
    simp only [L1, L2]; ring
  rw [hX, div_eq_mul_one_div _ (n i : ℝ), show (1 : ℝ) / n i = u from rfl, abs_le]
  have hbi := hb (trait m i)
  have hdi := hd (trait m i)
  have e1 := mul_le_mul_of_nonneg_left (show -u ≤ L1 - 1 by linarith) hbi
  have e2 := mul_le_mul_of_nonneg_left (show L1 - 1 ≤ 0 by linarith) hbi
  have e3 := mul_le_mul_of_nonneg_left (show -(2 * u) ≤ L2 + 1 by linarith) hdi
  have e4 := mul_le_mul_of_nonneg_left (show L2 + 1 ≤ 0 by linarith) hdi
  have e5 := mul_le_mul_of_nonneg_left (show -u ≤ L1 - 1 by linarith) hS
  have e6 := mul_le_mul_of_nonneg_left (show L1 - 1 ≤ 0 by linarith) hS
  have hu0 : 0 ≤ (b (trait m i) + 2 * d (trait m i) + mutSum K m p G n i) * u :=
    mul_nonneg (by linarith) hu.le
  constructor <;> nlinarith

theorem div_eq_exp_exponent {K : ℕ} (hK : 1 < K) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a : ℝ) / b = Real.exp (Real.log K * (exponent K a - exponent K b)) := by
  have hlog : Real.log K ≠ 0 := (Real.log_pos (by exact_mod_cast hK)).ne'
  have ha' : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  simp only [exponent, ha, hb, ↓reduceIte]
  rw [mul_sub, mul_div_cancel₀ _ hlog, mul_div_cancel₀ _ hlog, Real.exp_sub,
    Real.exp_log ha', Real.exp_log hb']

/-- The mutation sum as a translation-invariant weighted sum over offsets. -/
theorem mutSum_eq {K : ℕ} (hK : 1 < K) (p : Trait → ℝ) (G : ℝ → ℝ) (n : Population m)
    (hn : ∀ j, n j ≠ 0) (i : Fin (m : ℕ)) :
    mutSum K m p G n i = ∑ ℓ, spacing m * Real.log K *
      G (Grid.rep (trait m ℓ) * Real.log K) * p (trait m (i + ℓ)) *
        Real.exp (Real.log K * (exponent K (n (i + ℓ)) - exponent K (n i))) := by
  unfold mutSum
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [Grid.trait_add, add_sub_cancel_left, div_eq_exp_exponent hK (hn _) (hn _)]
  ring

end LogCount

end WantedExt.Biology.HamiltonJacobiLimitWanted
