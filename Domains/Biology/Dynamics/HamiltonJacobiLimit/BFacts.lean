/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Omega
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Interp2

/-!
# Bounds on the interpolated exponents along a good path

Draft. Along a good path the interpolated exponents are bounded, Lipschitz in the trait, have a
time modulus `C |t - s| + 2θ`, and start within `θ` of the interpolated initial exponents.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Interpolation
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion ProbabilityTheory
open MathlibExt.Probability.Process

namespace BFacts

variable {m : ℕ+} {K : ℕ} {b d p : Trait → ℝ} {G : ℝ → ℝ} {a M L' θ T : ℝ}
  {x : Population m} {η : Noise m} {N : ℕ}

/-- The exponents along the path at rescaled time `u`. -/
noncomputable def β (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (x : Population m)
    (η : Noise m) (u : ℝ) : Fin (m : ℕ) → ℝ :=
  fun i => exponent K (populationPath K m b d p G x η (u * Real.log K) i)

theorem abs_le_of_good {n : Population m} (hn : Good.GoodState K m a M L' n) (i : Fin (m : ℕ)) :
    |exponent K (n i)| ≤ max |a| |M| := by
  rw [abs_le]
  constructor
  · have := hn.2.1 i; have := neg_abs_le a; have := le_max_left |a| |M|; linarith
  · have := hn.2.2.1 i; have := le_abs_self M; have := le_max_right |a| |M|; linarith

theorem bound (P : PathFacts.GoodPath K m b d p G a M L' θ T x η N) {u : ℝ} (hu : u ∈ Icc 0 T)
    (z : Trait) : |interpolate m (β K m b d p G x η u) z| ≤ max |a| |M| :=
  abs_interpolate_le _ (fun i => abs_le_of_good (PathFacts.good_at P hu) i) z

theorem lip (P : PathFacts.GoodPath K m b d p G a M L' θ T x η N) (hL' : 0 ≤ L') {u : ℝ}
    (hu : u ∈ Icc 0 T) (z w : Trait) :
    |interpolate m (β K m b d p G x η u) z - interpolate m (β K m b d p G x η u) w| ≤
      L' * dist z w := by
  have hg := PathFacts.good_at P hu
  refine abs_interpolate_sub_le_dist _ (fun l => ?_) z w
  have hLm : L' / (m : ℝ) = L' * spacing m := by unfold spacing; ring
  have e1 := hg.2.2.2 (idx m l) 1
  have e2 := hg.2.2.2 (idx m (l + 1)) (-1)
  have h1 := mul_le_mul_of_nonneg_left (Chain.abs_rep_trait_one_le (m := m)) hL'
  have h2 := mul_le_mul_of_nonneg_left (Chain.abs_rep_trait_neg_one_le (m := m)) hL'
  rw [Interp2.idx_add_one] at e2 ⊢
  rw [add_neg_cancel_right] at e2
  rw [abs_le, hLm]
  simp only [β]
  constructor <;> linarith

/-- `|Lf| ≤ 2 (b̄ + d̄ + p̄ C)` on good states. -/
theorem abs_Lf_le_good (hK : 1 < K) (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x)
    (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y) {bbar dbar pbar CRin : ℝ} (hbb : ∀ x, b x ≤ bbar)
    (hdb : ∀ x, d x ≤ dbar) (hpb : ∀ x, p x ≤ pbar)
    (hRin : ∀ s : Finset ℤ, ∑ ℓ ∈ s, spacing m * Real.log K *
      (G (spacing m * Real.log K * ℓ) * Real.exp (L' * |spacing m * Real.log K * ℓ|)) ≤ CRin)
    {n : Population m} (hn : Good.GoodState K m a M L' n) (i : Fin (m : ℕ)) :
    |LogCount.Lf K m b d p G n i| ≤ 2 * (bbar + dbar + pbar * CRin) := by
  have h1 := ModelVar.abs_Lf_le (K := K) (b := b) (d := d) (p := p) (G := G) n i (hn.1 i)
  have h2 := ModelVar.inflow_le_good hK hb hd hp hG0 hbb hdb hpb hRin hn i
  have hn0 : (0 : ℝ) < n i := by have := hn.1 i; exact_mod_cast (by omega : 0 < n i)
  calc |LogCount.Lf K m b d p G n i| ≤ 2 / n i * LogCount.inflow K m b d p G n i := h1
    _ ≤ 2 / n i * (n i * (bbar + dbar + pbar * CRin)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * (bbar + dbar + pbar * CRin) := by field_simp

theorem Ahat_lip (P : PathFacts.GoodPath K m b d p G a M L' θ T x η N) {C : ℝ}
    (hC : ∀ n : Population m, Good.GoodState K m a M L' n → ∀ i,
      |LogCount.Lf K m b d p G n i| ≤ C) {u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T)
    (i : Fin (m : ℕ)) :
    |PathFacts.Ahat K m b d p G a x η N i u - PathFacts.Ahat K m b d p G a x η N i v| ≤
      C * |u - v| := by
  wlog huv : v ≤ u generalizing u v
  · push Not at huv
    rw [abs_sub_comm, abs_sub_comm u v]; exact this hv hu huv.le
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := PathFacts.Ahat K m b d p G a x η N i) (a := v) (b := u)
    (f' := fun s => LogCount.Lf K m b d p G (populationPath K m b d p G x η (s * Real.log K)) i)
    (C := C) (PathFacts.continuous_Ahat K b d p G a x η N i).continuousOn
    (fun s hs => PathFacts.deriv_right P ⟨hv.1.trans hs.1, hs.2.le.trans hu.2⟩ i)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      exact hC _ (PathFacts.good_at P ⟨hv.1.trans hs.1, hs.2.le.trans hu.2⟩) i)
    u ⟨huv, le_rfl⟩
  rw [Real.norm_eq_abs] at h
  rwa [abs_of_nonneg (sub_nonneg.2 huv)]

theorem time_modulus (P : PathFacts.GoodPath K m b d p G a M L' θ T x η N) {C : ℝ}
    (hC : ∀ n : Population m, Good.GoodState K m a M L' n → ∀ i,
      |LogCount.Lf K m b d p G n i| ≤ C) {u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T)
    (z : Trait) :
    |interpolate m (β K m b d p G x η u) z - interpolate m (β K m b d p G x η v) z| ≤
      C * |u - v| + 2 * θ := by
  refine abs_interpolate_sub_le _ _ (fun i => ?_) z
  have h1 := PathFacts.close_at P hu i
  have h2 := PathFacts.close_at P hv i
  have h3 := Ahat_lip P hC hu hv i
  simp only [β]
  calc |exponent K (populationPath K m b d p G x η (u * Real.log K) i) -
        exponent K (populationPath K m b d p G x η (v * Real.log K) i)|
      ≤ |exponent K (populationPath K m b d p G x η (u * Real.log K) i) -
          PathFacts.Ahat K m b d p G a x η N i u| +
        |PathFacts.Ahat K m b d p G a x η N i u - PathFacts.Ahat K m b d p G a x η N i v| +
        |PathFacts.Ahat K m b d p G a x η N i v -
          exponent K (populationPath K m b d p G x η (v * Real.log K) i)| := by
        refine (abs_sub_le _ (PathFacts.Ahat K m b d p G a x η N i v) _).trans ?_
        exact add_le_add (abs_sub_le _ _ _) le_rfl
    _ ≤ C * |u - v| + 2 * θ := by rw [abs_sub_comm] at h2; linarith

theorem initial (P : PathFacts.GoodPath K m b d p G a M L' θ T x η N) (z : Trait) :
    |interpolate m (β K m b d p G x η 0) z - interpolate m (fun i => exponent K (x i)) z| ≤ θ := by
  refine abs_interpolate_sub_le _ _ (fun i => ?_) z
  have h := PathFacts.close_at P ⟨le_rfl, P.hT0⟩ i
  have hq0 : ∀ y, 0 < EventJumpHold.holdRate (eventRate K m b d p G) y :=
    EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  unfold PathFacts.Ahat at h
  rw [zero_mul, Pathwise.compN_zero hq0 _ x P.hE, zero_div, add_zero] at h
  simpa only [β, zero_mul] using h

end BFacts

end WantedExt.Biology.HamiltonJacobiLimitWanted
