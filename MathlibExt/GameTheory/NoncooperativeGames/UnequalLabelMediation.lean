/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Unequal label frequencies in a mediated cyclic contest -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UnequalLabelMediation

/-- **Obedience in a tie-free three-label contest.** Label $i$ beats its successor
modulo three. Edge $i$ is sampled with mass $e_i$. Its two directions have masses
$a_i,b_i$, with player one winning in direction $a_i$. At either player's label the
advice must beat both deviations. One deviation trades the losing event for a win
and the winning event for a tie costing $D$; the other gives a loss or a costly tie.
The two players must also have identical marginal probabilities for each label.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, introduces a tie cost
in a cyclic contest. Unequal edge frequencies and their orientation are specified here. -/
def device (e a b : Fin 3 → ℝ) (D : ℝ) := ∀ i, 0≤a i ∧ 0≤b i ∧ a i + b i=e i ∧
  a i + b (i - 1)=b i + a (i - 1) ∧ b (i - 1) - D * a i≤a i ∧ a (i - 1) - D * b i≤b i

/-- **The sharp delay penalty and winner-bias range for unequal public frequencies.**
Fix positive unordered edge masses adding to one, with at least one decrease from
a preceding edge. Both players' one-label frequencies are consequently nonuniform.
The largest preceding-to-current mass ratio minus one is the least tie penalty at
which a tie-free obedient device is possible. For every nonnegative penalty all
such devices are given by a single signed circulation: the difference of the two
orientation masses is identical on all edges. The sharp two-sided constraints below
classify every feasible circulation, including when the cutoff forces zero bias.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, studies recommendation
incentives. The fixed unequal frequencies and their penalty threshold are derived here. -/
theorem mediation (e : Fin 3 → ℝ) (pos : ∀ i, 0 < e i) (total : ∑ i, e i = 1)
    (unequal : ∃ i, e i < e (i - 1)) :
    ∃ k : Fin 3, let T := e (k - 1) / e k - 1
      0<T ∧ IsLeast {D : ℝ | 0≤D ∧ ∃ a b, device e a b D} T ∧
      ∀ D : ℝ, 0≤D → ∀ a b, device e a b D ↔ ∃ s : ℝ,
        (∑ i, a i)=1 / 2 + 3 * s / 2 ∧ (∀ i, a i=(e i + s) / 2 ∧ b i=(e i - s) / 2) ∧
        ∀ i,|s|≤e i ∧ (D + 2)*|s|≤(D + 1) * e i - e (i - 1) := by
  obtain ⟨k, _, maxi⟩ :=
    Finset.univ.exists_max_image (fun i => e (i - 1) / e i - 1) Finset.univ_nonempty
  refine ⟨k, ?_⟩; intro T; obtain ⟨j, drop⟩ := unequal
  have bound i : e (i - 1) / e i - 1≤T := maxi i (Finset.mem_univ _)
  have tp : 0<T := by
    have more := (one_lt_div (pos j)).2 drop; linarith only [bound j, more]
  have edge i : e (i - 1)≤(T + 1) * e i := (div_le_iff₀ (pos i)).1 (by linarith only [bound i])
  have fits D (nn : 0≤D) (a b : Fin 3 → ℝ) : device e a b D ↔ ∃ s : ℝ,
      (∑ i, a i)=1 / 2 + 3 * s / 2 ∧ (∀ i, a i=(e i + s) / 2 ∧ b i=(e i - s) / 2) ∧
      ∀ i,|s|≤e i ∧ (D + 2)*|s|≤(D + 1) * e i - e (i - 1) := by
    constructor
    · intro h; let s := a 0 - b 0
      have diff i : a i - b i=s := by
        have z1 := (h 1).2.2.2.1; have z2 := (h 2).2.2.2.1
        change a 1 + b 0=b 1 + a 0 at z1; change a 2 + b 1=b 2 + a 1 at z2
        dsimp [s]; fin_cases i
        · rfl
        · change a 1 - b 1=a 0 - b 0; linarith only [z1]
        · change a 2 - b 2=a 0 - b 0; linarith only [z1, z2]
      have form i : a i=(e i + s) / 2 ∧ b i=(e i - s) / 2 := by
        have z := (h i).2.2.1; constructor <;> linarith only [z, diff i]
      refine ⟨s, ?_, form, ?_⟩
      · rw [Fin.sum_univ_three] at total ⊢
        linarith only [total, (form 0).1, (form 1).1, (form 2).1]
      · intro i; have g := h i; have v := (form i); have w := form (i - 1)
        refine ⟨abs_le.mpr ⟨by linarith only [g.1, v.1], by linarith only [g.2.1, v.2]⟩, ?_⟩
        rcases le_or_gt 0 s with ps|ns
        · rw [abs_of_nonneg ps]; have u := g.2.2.2.2.2; rw [w.1, v.2] at u; linarith only [u]
        · rw [abs_of_neg ns]; have u := g.2.2.2.2.1; rw [w.2, v.1] at u; linarith only [u]
    · rintro ⟨s, _, form, ob⟩ i
      have ab := abs_le.mp (ob i).1; have v := form i; have w := form (i - 1)
      have non : 0≤D + 2 := by linarith
      have hi := (mul_le_mul_of_nonneg_left (le_abs_self s) non).trans (ob i).2
      have lo := (mul_le_mul_of_nonneg_left (neg_le_abs s) non).trans (ob i).2
      rw [v.1, v.2, w.1, w.2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [ab.1, ab.2, hi, lo]
  refine ⟨tp,⟨⟨tp.le, fun i => e i / 2, fun i => e i / 2, ?_⟩, ?_⟩, fits⟩
  · intro i; have p := pos i; have v := edge i
    refine ⟨by linarith, by linarith, by ring, by ring, ?_, ?_⟩ <;> nlinarith only [v]
  · rintro D ⟨nn, a, b, h⟩; obtain ⟨s, _, _, ob⟩ := (fits D nn a b).1 h
    have non := mul_nonneg (show 0≤D + 2 by linarith) (abs_nonneg s)
    dsimp [T]; apply sub_le_iff_le_add.mpr; apply (div_le_iff₀ (pos k)).2
    linarith only [non, (ob k).2]

end MathlibExt.GameTheory.UnequalLabelMediation
