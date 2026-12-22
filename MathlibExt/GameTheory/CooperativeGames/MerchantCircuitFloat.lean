/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Funding a fee-charging credit circuit from any entrance -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MerchantCircuitFloat

/-- **Balances after one circuit from each possible entrance.** Merchant one doubles
the arriving credit before charging fee $a$. Merchant two halves it before charging
$b$; merchant three multiplies it by $r$ before charging $c$. For an opening balance
$w$, report the final balances from starting at one, two, or three, with each
merchant visited once in the circular order. All charges are in post-conversion units.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns splitting
resources. The conversion circuit and its common float requirement are specified here. -/
def finishes (r a b c w : ℝ) : ℝ × ℝ × ℝ :=
  (r * ((2 * w - a) / 2 - b) - c, 2 * (r * (w / 2 - b) - c) - a, (2 * (r * w - c) - a) / 2 - b)

/-- **The best split of circuit fees changes when the last conversion reaches two.**
Fix total fees $F>0$ and last multiplier $r>1$. Nonnegative fees must leave at least
the opening balance after a full circuit at every entrance, for every balance at or
above the common float. If $r≤2$, the least float is $F/(r-1)$ and only charging
all fees at merchant one attains it. If $r>2$, it is $2F/r$: merchant one must
charge exactly that amount, merchant three takes the remaining fees, and merchant
two charges nothing. These conditions compare every nonnegative split and every
nonnegative float, not just the fee schedules with an uncharged middle merchant.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares divisions.
The common starting-balance optimization for the three conversions is derived here. -/
theorem float (F r : ℝ) (fee : 0 < F) (rate : 1 < r) :
    let ok := fun a b c W : ℝ => 0≤a ∧ 0≤b ∧ 0≤c ∧ a + b + c=F ∧ 0≤W ∧ ∀ w≥W,
      let t := finishes r a b c w; w≤t.1 ∧ w≤t.2.1 ∧ w≤t.2.2
    let A := if r≤2 then F else 2 * F / r
    let M := if r≤2 then F / (r - 1) else 2 * F / r
    (∀ W, (∃ a b c, ok a b c W) ↔ M≤W) ∧
      ∀ a b c, ok a b c M ↔ a=A ∧ b=0 ∧ c=F - A := by
  intro ok A M; have rp : 0<r := by linarith
  have pos := sub_pos.mpr rate
  have test a b c W : ok a b c W ↔ 0≤a ∧ 0≤b ∧ 0≤c ∧ a + b + c=F ∧ 0≤W ∧
      r * a / 2 + r * b + c≤(r - 1) * W ∧ a + 2 * r * b + 2 * c≤(r - 1) * W ∧
      a / 2 + b + c≤(r - 1) * W := by
    constructor
    · rintro ⟨x, y, z, e, n, h⟩; obtain ⟨l, m, u⟩ := h W le_rfl; dsimp [finishes] at l m u
      exact ⟨x, y, z, e, n, by linarith only [l], by linarith only [m], by linarith only [u]⟩
    · rintro ⟨x, y, z, e, n, l, m, u⟩; refine ⟨x, y, z, e, n, ?_⟩; intro w hw
      have c0 := mul_le_mul_of_nonneg_left hw pos.le; dsimp [finishes]; constructor
      · linarith only [c0, l]
      · exact ⟨by linarith only [c0, m], by linarith only [c0, u]⟩
  have budget W (h : M≤W) : ok A 0 (F - A) W := by
    apply (test ..).2; by_cases low : r≤2
    · simp only [A, M, low,↓reduceIte] at h ⊢; have k := (div_le_iff₀ pos).1 h
      have mw := (div_pos fee pos).le.trans h
      refine ⟨fee.le, le_rfl, by linarith, by ring, mw, ?_, ?_, ?_⟩ <;>
        nlinarith only [k, fee, mul_nonneg fee.le (sub_nonneg.mpr low)]
    · simp only [A, M, low,↓reduceIte] at h ⊢; let a := 2 * F / r
      have eq : a * r=2 * F := div_mul_cancel₀ _ rp.ne'
      have ap : 0<a := div_pos (by positivity) rp
      have af : a≤F := (div_le_iff₀ rp).2 (by
        nlinarith only [mul_pos fee (sub_pos.mpr (lt_of_not_ge low))])
      change 0≤a ∧ _; change a≤W at h
      have cap := mul_le_mul_of_nonneg_left h pos.le
      refine ⟨ap.le, le_rfl, sub_nonneg.mpr af, by ring, ap.le.trans h, ?_, ?_, ?_⟩ <;>
        dsimp [a] at eq ap af cap ⊢ <;> nlinarith only [eq, ap, af, cap, fee]
  have lower a b c W (h : ok a b c W) : M≤W ∧ (W=M → a=A ∧ b=0 ∧ c=F - A) := by
    obtain ⟨na, nb, nc, mass, _, l, m, _⟩ := (test ..).1 h
    have rb := mul_nonneg pos.le nb
    by_cases low : r≤2
    · simp only [A, M, low,↓reduceIte]; constructor
      · apply (div_le_iff₀ pos).2; nlinarith only [rb, nb, nc, m, mass]
      · intro eq; have fix := (eq_div_iff pos.ne').1 eq
        exact ⟨by nlinarith only [fix, rb, nb, nc, m, mass],
          by nlinarith only [fix, rb, nb, nc, m, mass],
          by nlinarith only [fix, rb, nb, nc, m, mass]⟩
    · simp only [A, M, low,↓reduceIte]; have high : 0<r - 2 := by linarith
      have avg := add_le_add (mul_le_mul_of_nonneg_left l (by norm_num : (0 : ℝ)≤2))
        (mul_le_mul_of_nonneg_left m high.le)
      have extra := mul_nonneg (sq_nonneg (r - 1)) nb
      have e : 2 * F≤r * W := by
        by_contra bad; nlinarith only [avg, extra, mul_pos pos (sub_pos.mpr (lt_of_not_ge bad)),
          congrArg (fun z : ℝ => 2 * (r - 1) * z) mass]
      refine ⟨(div_le_iff₀ rp).2 (by linarith only [e]), ?_⟩; intro eq
      have fix := (eq_div_iff rp.ne').1 eq
      have bz : b=0 := by
        by_contra bad; have p := mul_pos (sq_pos_of_pos pos) (lt_of_le_of_ne nb (Ne.symm bad))
        nlinarith only [avg, p, congrArg (fun z : ℝ => 2 * (r - 1) * z) mass,
          congrArg (fun z : ℝ => (r - 1) * z) fix]
      subst b; have aw : a=W := by
        apply le_antisymm
        · by_contra bad
          nlinarith only [fix, l, mass, mul_pos high (sub_pos.mpr (lt_of_not_ge bad))]
        · nlinarith only [fix, m, mass]
      exact ⟨aw.trans eq, rfl, by linarith only [mass, aw, eq]⟩
  refine ⟨fun W => ⟨fun ⟨a, b, c, h⟩ => (lower a b c W h).1, fun h => ⟨_, _, _, budget W h⟩⟩, ?_⟩
  intro a b c; constructor
  · intro h; exact (lower a b c M h).2 rfl
  · rintro ⟨rfl, rfl, rfl⟩; exact budget _ le_rfl

end MathlibExt.GameTheory.MerchantCircuitFloat
