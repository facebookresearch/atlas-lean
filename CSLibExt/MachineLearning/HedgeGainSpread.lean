/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeTuning
import Mathlib.Tactic

@[expose] public section

namespace Cslib.MachineLearning.Hedge

open Finset Real

variable {n : ℕ}

private theorem scaled_round {c : ℝ} (hc : 0 < c) (w ℓ : Fin n → ℝ) :
    roundLoss (fun j => c * w j) ℓ = roundLoss w ℓ := by
  simp only [roundLoss, total, mul_assoc, ← mul_sum]; rw [mul_div_mul_left _ _ hc.ne']

private theorem scaled_run {c : ℝ} (hc : 0 < c) (η : ℝ) (ls : List (Fin n → ℝ))
    (w : Fin n → ℝ) : algLoss η ls (fun j => c * w j) = algLoss η ls w := by
  induction ls generalizing w with
  | nil => rfl
  | cons l ls ih =>
    simp only [algLoss, scaled_round hc]
    have h : update η (fun j => c * w j) l = fun j => c * update η w l j := by
      funext j; exact mul_assoc ..
    rw [h, ih]

private noncomputable def topGain (hn : 0 < n) (g : Fin n → ℝ) :=
  univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ g

private theorem member_top (hn : 0 < n) (g : Fin n → ℝ) : ∃ j, g j = topGain hn g := by
  have h := exists_mem_eq_sup' (s := (univ : Finset (Fin n))) ⟨⟨0, hn⟩, mem_univ _⟩ g
  obtain ⟨j, _, hj⟩ := h; exact ⟨j,hj.symm⟩

private noncomputable def centered (hn : 0 < n) (Γ : ℝ) (g : Fin n → ℝ) :=
  fun j => (topGain hn g - g j) / Γ

private theorem shift_identity (hn : 0 < n) {Γ : ℝ} (hΓ : 0 < Γ) (η : ℝ)
    (gs : List (Fin n → ℝ)) (i : Fin n) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) :
    expertLoss i gs + algLoss (η / Γ) (gs.map fun g j => -g j) w =
    Γ * (algLoss η (gs.map (centered hn Γ)) w - expertLoss i (gs.map (centered hn Γ))) := by
  induction gs generalizing w with
  | nil => simp [algLoss, expertLoss]
  | cons g gs ih =>
    let l := centered hn Γ g
    let c := topGain hn g
    have h (j : Fin n) : Γ * l j = c - g j := by dsimp [l,centered,c]; field_simp
    have hfun : (fun j => -g j) = fun j => -c + Γ * l j := by funext j; rw [h]; ring
    have hround : roundLoss w (fun j => -g j) = -c + Γ * roundLoss w l := by
      rw [hfun, roundLoss_affine (total_pos hw hn).ne']
    have hup : update (η/Γ) w (fun j => -g j) = fun j => exp (η*c/Γ) * update η w l j := by
      funext j; simp only [update]
      have eq : -(η/Γ) * -g j = η*c/Γ + -η * l j := by
        field_simp; nlinarith only [congrArg (fun x => η*x) (h j)]
      rw [eq, exp_add]; ring
    have ht := ih (update η w l) (update_pos hw _)
    simp only [List.map_cons, algLoss, expertLoss, List.sum_cons] at ht ⊢
    rw [hround, hup, scaled_run (exp_pos _)]
    change _ = Γ * (roundLoss w l + _ - (l i + _)); linarith [h i]

/-- **Exponential-weights regret under per-round gain variation.** Suppose the gap between any
two expert gains on the same round is at most $\Gamma\ge 0$. Across different rounds there need
not be a common interval containing the gains. With $n$ experts and $T$ rounds, ordinary
exponential updates applied to the unshifted gains with learning rate $\eta=\sqrt{8\log
n/T}/\Gamma$ (read as $\eta=0$ when $\Gamma=0$) achieve regret to every fixed expert at most
$\Gamma\sqrt{T\log(n)/2}$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.3.3, Corollary 18.3.9, p. 321, for the regret
bound; the identity with the update on unshifted gains is proved here.
The proof in the book divides by a positive spread when it forms relative losses. The
zero-spread and zero-horizon conventions and the same-distribution unshifted update are
treated here. -/
theorem gain_regret_of_round_spread {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (gs : List (Fin n → ℝ))
    (hspread : ∀ g ∈ gs, ∀ i j, g i - g j ≤ Γ) (i : Fin n) :
    expertLoss i gs + algLoss (√(8 * log n / gs.length) / Γ)
      (gs.map fun g j => -g j) (fun _ => 1) ≤ Γ * √(gs.length * log n / 2) := by
  have hn0 : 0 < n := Fin.pos i
  by_cases hnil : gs = []
  · subst gs; simp [expertLoss, algLoss]
  have hT : 0 < gs.length := List.length_pos_iff.mpr hnil
  by_cases hd : Γ = 0 ∨ n = 1
  · have hh : ∀ g ∈ gs, ∀ j k, g j = g k := by
      intro g hg j k
      rcases hd with hz | rfl
      · have := hspread g hg j k; have := hspread g hg k j; linarith
      · rw [Subsingleton.elim j k]
    have h := algLoss_eq_expertLoss_of_const (η := √(8 * log n / gs.length) / Γ)
      (gs.map fun g j => -g j) (fun _ => 1) (fun _ => zero_lt_one) (by
        intro l hl j k
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
        exact congrArg Neg.neg (hh g hg j k)) i
    rw [h, expertLoss_map_neg, add_neg_cancel]; exact mul_nonneg hΓ0 (sqrt_nonneg _)
  have hn : 1 < n := by rcases Nat.eq_or_lt_of_le hn0 with hh | hh <;> grind
  have hΓ : 0 < Γ := lt_of_le_of_ne hΓ0 (fun he => hd (Or.inl he.symm))
  have hb : Bounded (gs.map (centered hn0 Γ)) := by
    intro l hl j; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
    obtain ⟨a, ha⟩ := member_top hn0 g
    have hge : g j ≤ topGain hn0 g := le_sup' g (mem_univ j)
    change 0 ≤ (topGain hn0 g - g j)/Γ ∧ (topGain hn0 g - g j)/Γ ≤ 1
    exact ⟨div_nonneg (sub_nonneg.mpr hge) hΓ.le,
      (div_le_iff₀ hΓ).mpr (by rw [← ha, one_mul]; exact hspread g hg a j)⟩
  rw [shift_identity hn0 hΓ _ gs i _ (fun _ => zero_lt_one)]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [List.length_map] using regret_le_sqrt_half _ hb (by simpa) hn i) hΓ.le

end Cslib.MachineLearning.Hedge
