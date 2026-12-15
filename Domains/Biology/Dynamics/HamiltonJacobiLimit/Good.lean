/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Deterministic
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Chain

/-!
# Good states

Draft. The set of populations kept by the pathwise argument: counts at least `2`, log-scale
exponents in `[a, M]`, and exponents `L'`-Lipschitz along grid offsets. A population whose
exponents are within `θ` of a vector with the deterministic bounds is good.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Fin.NatCast

namespace Good

variable {m : ℕ+}

/-- The good populations. -/
def GoodState (K : ℕ) (m : ℕ+) (a M L' : ℝ) (n : Population m) : Prop :=
  (∀ j, 2 ≤ n j) ∧ (∀ j, a ≤ exponent K (n j)) ∧ (∀ j, exponent K (n j) ≤ M) ∧
    ∀ j ℓ, exponent K (n (j + ℓ)) - exponent K (n j) ≤ L' * |Grid.rep (trait m ℓ)|

theorem rpow_le_of_le_exponent {K n : ℕ} (hK : 1 < K) (hn : n ≠ 0) {a : ℝ}
    (h : a ≤ exponent K n) : (K : ℝ) ^ a ≤ n := by
  have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [exponent, hn, ↓reduceIte] at h
  rw [le_div_iff₀ hlog] at h
  rw [← Real.exp_log hn', Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < K))]
  exact Real.exp_le_exp.2 (by linarith [mul_comm (Real.log K) a])

theorem two_le_of_le_exponent {K n : ℕ} (hK : 1 < K) {a : ℝ} (ha : 0 < a)
    (h2 : (2 : ℝ) ≤ (K : ℝ) ^ a) (h : a ≤ exponent K n) : 2 ≤ n := by
  have hn : n ≠ 0 := by
    rintro rfl; simp [exponent] at h; linarith
  have := rpow_le_of_le_exponent hK hn h
  exact_mod_cast h2.trans this

/-- **Closeness to bounded compensators gives a good state.** -/
theorem goodState_of_close {K : ℕ} (hK : 1 < K) {a a₁ M Bup Dg L' θ : ℝ} (ha : 0 < a)
    (h2 : (2 : ℝ) ≤ (K : ℝ) ^ a) (haθ : a ≤ a₁ - θ) (hMθ : Bup + θ ≤ M)
    (hL : Dg + 2 * θ / spacing m ≤ L') (v : Fin (m : ℕ) → ℝ) (hlow : ∀ j, a₁ ≤ v j)
    (hup : ∀ j, v j ≤ Bup) (hf : ∀ j, (v (j + 1) - v j) / spacing m ≤ Dg)
    (hb : ∀ j, (v (j - 1) - v j) / spacing m ≤ Dg) (n : Population m)
    (hθ : ∀ j, |exponent K (n j) - v j| ≤ θ) : GoodState K m a M L' n := by
  have hδ : 0 < spacing m := by unfold spacing; positivity
  have hθ' := fun j => abs_le.1 (hθ j)
  refine ⟨fun j => two_le_of_le_exponent hK ha h2 (by linarith [(hθ' j).1, hlow j]),
    fun j => by linarith [(hθ' j).1, hlow j], fun j => by linarith [(hθ' j).2, hup j],
    fun j ℓ => ?_⟩
  have h2θ : 2 * θ ≤ (L' - Dg) * spacing m :=
    (div_le_iff₀ hδ).1 (by linarith : 2 * θ / spacing m ≤ L' - Dg)
  have hD : ∀ j, exponent K (n (j + 1)) - exponent K (n j) ≤ spacing m * L' := fun j => by
    have h := hf j
    rw [div_le_iff₀ hδ] at h
    nlinarith [(hθ' (j + 1)).2, (hθ' j).1]
  have hD' : ∀ j, exponent K (n (j - 1)) - exponent K (n j) ≤ spacing m * L' := fun j => by
    have h := hb j
    rw [div_le_iff₀ hδ] at h
    nlinarith [(hθ' (j - 1)).2, (hθ' j).1]
  have := Chain.sub_le (fun j => exponent K (n j)) hD hD' j ℓ
  rw [mul_comm (spacing m) L', mul_assoc, mul_div_cancel₀ _ hδ.ne'] at this
  exact this

end Good

end WantedExt.Biology.HamiltonJacobiLimitWanted
