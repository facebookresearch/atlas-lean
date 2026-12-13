/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Precautionary outside options can become a bargaining trap -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FallbackPurchaseTrap

/-- **Payoff after buying an outside option.** Each party may buy an outside payoff
between zero and $K$, paying $c$ per unit whether or not agreement follows. If the
outside payoffs sum to at most one, split the remaining surplus equally; otherwise
each takes its purchased option. Thus the own gross payoff is the larger of one's
option and one's share under the bargaining formula. The pie has size one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.1, p. 210, discusses outside
alternatives in a negotiation. The option technology and settlement are specified here. -/
def payoff (c x y : ℝ) := max x ((1 + x - y) / 2) - c * x

/-- **A Pareto-inferior outside-option equilibrium appears at a precise purchase cap.**
Suppose $1/2<c<1$ and $1/2<K<1$. No purchase by either party is always a strict
equilibrium. Against a rival buying the full option with probability $p$ and nothing
otherwise, only the two extreme purchases can be best. Their switch is at
$p(K-1/2)=(c-1/2)K$, with both extremes but no interior choice optimal at equality.
Even allowing arbitrary pure rival purchases, the only possible additional pure
equilibrium is mutual full purchase. It exists exactly when $(3-2c)K≥1$ and pays each
party strictly less than the no-purchase equilibrium, since the bargaining pie is lost.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.1, p. 210, concerns dividing
trade gains over outside offers. The endogenous fallback trap is analyzed here. -/
theorem trap (c K : ℝ) (price : c ∈ Set.Ioo (1 / 2) 1) (cap : K ∈ Set.Ioo (1 / 2) 1) :
    let I := Set.Icc (0 : ℝ) K
    let exp := fun p x => (1 - p) * payoff c x 0 + p * payoff c x K
    let best := fun (f : ℝ → ℝ) x => x ∈ I ∧ ∀ z ∈ I, f z≤f x
    let eq := fun x y => best (fun z => payoff c z y) x ∧ best (fun z => payoff c z x) y
    (∀ p ∈ Set.Icc (0 : ℝ) 1,∀ x, best (exp p) x ↔
      (x=0 ∧ p * (K - 1 / 2)≤(c - 1 / 2) * K) ∨ (x=K ∧ (c - 1 / 2) * K≤p * (K - 1 / 2))) ∧
      (∀ x y, eq x y ↔ (x=0 ∧ y=0) ∨ (x=K ∧ y=K ∧ 1≤(3 - 2 * c) * K)) ∧
      payoff c K K<payoff c 0 0 := by
  intro I exp best eq; have kp : 0<K := by linarith only [cap.1]
  have zero : (0 : ℝ) ∈ I := ⟨le_rfl, kp.le⟩; have full : K ∈ I := ⟨kp.le, le_rfl⟩
  have p0 x (hx : x ∈ I) : payoff c x 0=(1 + x) / 2 - c * x := by
    dsimp [payoff]; rw [max_eq_right (by linarith only [hx.2, cap.2]), sub_zero]
  have pK : payoff c K K=K - c * K := by dsimp [payoff]; rw [max_eq_left (by linarith only [cap.1])]
  have zK : payoff c 0 K=(1 - K) / 2 := by
    dsimp [payoff]; rw [max_eq_right (by linarith only [cap.2])]; ring
  let D := fun p : ℝ => p * (K - 1 / 2) - (c - 1 / 2) * K
  have diff p : exp p K - exp p 0=D p := by dsimp [exp, D]; rw [p0 _ full, p0 _ zero, pK, zK]; ring
  have rule p (hp : p ∈ Set.Icc (0 : ℝ) 1) x : best (exp p) x ↔
      (x=0 ∧ p * (K - 1 / 2)≤(c - 1 / 2) * K) ∨ (x=K ∧ (c - 1 / 2) * K≤p * (K - 1 / 2)) := by
    have inner z (lo : 0<z) (hi : z<K) : exp p z < max (exp p 0) (exp p K) := by
      have iz : z ∈ I := ⟨lo.le, hi.le⟩; dsimp only [exp]
      rw [p0 _ iz, p0 _ zero, p0 _ full, zK, pK]
      dsimp [payoff]; rw [max_def]; split_ifs with side
      · apply lt_of_lt_of_le _ (le_max_left ..)
        nlinarith only [mul_pos lo (sub_pos.mpr price.1)]
      · by_cases slope : 0<(1 + p) / 2 - c
        · apply lt_of_lt_of_le _ (le_max_right ..); nlinarith only [mul_pos (sub_pos.mpr hi) slope]
        · apply lt_of_lt_of_le _ (le_max_left ..)
          by_cases pz : p=0
          · subst p; nlinarith only [mul_pos lo (sub_pos.mpr price.1)]
          · nlinarith only [mul_pos (lt_of_le_of_ne hp.1 (Ne.symm pz)) (sub_pos.mpr cap.2),
              mul_nonpos_of_nonneg_of_nonpos lo.le (le_of_not_gt slope)]
    constructor
    · intro h; rcases eq_or_lt_of_le h.1.1 with l|l
      · left; rw [← l] at h; refine ⟨l.symm, ?_⟩
        have v := h.2 _ full; dsimp [D] at diff; linarith only [v, diff p]
      · rcases lt_or_eq_of_le h.1.2 with lt|eq'
        · exact ((inner _ l lt).not_ge (max_le (h.2 _ zero) (h.2 _ full))).elim
        · right; rw [eq'] at h; refine ⟨eq', ?_⟩
          have v := h.2 _ zero; dsimp [D] at diff; linarith only [v, diff p]
    · intro h; have endpts z (hz : z ∈ I) : exp p z ≤ max (exp p 0) (exp p K) := by
        rcases eq_or_lt_of_le hz.1 with eq'|l
        · rw [← eq']; exact le_max_left ..
        · rcases lt_or_eq_of_le hz.2 with lt|eq'
          · exact (inner _ l lt).le
          · rw [eq']; exact le_max_right ..
      dsimp [D] at diff; rcases h with ⟨rfl, le⟩|⟨rfl, le⟩
      · exact ⟨zero, fun z hz =>
          (endpts z hz).trans (max_le le_rfl (by linarith only [diff p, le]))⟩
      · exact ⟨full, fun z hz =>
          (endpts z hz).trans (max_le (by linarith only [diff p, le]) le_rfl)⟩
  have extreme y (hy : y ∈ I) x (h : best (fun z => payoff c z y) x) : x=0 ∨ x=K := by
    by_contra! no; have xp := lt_of_le_of_ne h.1.1 (Ne.symm no.1)
    have xk := lt_of_le_of_ne h.1.2 no.2
    have a := h.2 _ zero; have b := h.2 _ full; dsimp [payoff] at a b
    rcases le_total x ((1 + x - y) / 2) with l|l
    · rw [max_eq_right l] at a; nlinarith only [a, le_max_right 0 ((1 + 0 - y) / 2),
        mul_pos xp (sub_pos.mpr price.1)]
    · rw [max_eq_left l] at b; nlinarith only [b, le_max_left K ((1 + K - y) / 2),
        mul_pos (sub_pos.mpr price.2) (sub_pos.mpr xk)]
  have ab x : best (fun z => payoff c z 0) x ↔ x=0 := by
    have q := rule 0 (by constructor <;> norm_num) x
    have prod := mul_pos (sub_pos.mpr price.1) kp
    simpa only [exp, sub_zero, one_mul, zero_mul, add_zero, true_and, and_true, and_false, or_false,
      prod.le, not_le.mpr prod] using q
  have kk : best (fun z => payoff c z K) K ↔ 1≤(3 - 2 * c) * K := by
    have q := rule 1 (by constructor <;> norm_num) K; simp [exp, kp.ne'] at q
    exact q.trans (by constructor <;> intro z <;> linarith)
  refine ⟨rule, ?_, ?_⟩
  · intro x y; constructor
    · rintro ⟨a, b⟩; rcases extreme _ b.1 _ a with rfl|h
      · exact Or.inl ⟨rfl, (ab _).1 b⟩
      · subst x; rcases extreme _ a.1 _ b with rfl|h
        · exact (kp.ne' ((ab _).1 a)).elim
        · subst y; exact Or.inr ⟨rfl, rfl, kk.1 a⟩
    · rintro (⟨rfl, rfl⟩|⟨hx, hy, h⟩)
      · exact ⟨(ab _).2 rfl, (ab _).2 rfl⟩
      · subst x; subst y; exact ⟨kk.2 h, kk.2 h⟩
  · rw [pK, p0 _ zero]; nlinarith only [mul_pos (sub_pos.mpr price.1) kp, cap.2]

end MathlibExt.GameTheory.FallbackPurchaseTrap
