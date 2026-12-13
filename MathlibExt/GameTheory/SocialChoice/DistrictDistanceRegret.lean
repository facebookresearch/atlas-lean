/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Three messages suffice for an additional facility-location survey -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DistrictDistanceRegret

/-- **Worst travel regret after observing one previously unlocated resident.** Each
of two districts has $2k+1$ residents. Their respective median locations are zero and
one on the unit corridor, certifying $k+1$ residents at each end. One of the remaining
$2k$ residents reports $x$. Use the endpoint envelope for absolute-distance regret:
place the other $2k-1$ unknown residents all at zero or all at one. Relative to the
informed site in each case, the excess total distances at $z$ are the two terms below.
The reported coordinate and all facility sites lie on the unit corridor.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.12, p. 51, considers locations
along a road. The endpoint populations and the one-report survey are specified here. -/
def regret (k : ℕ) (x z : ℝ) :=
  max (2 * k * z - 2 * min z x) (2 * k * (1 - z) - 2 * min (1 - z) (1 - x))

/-- **Exactly three messages preserve the best guarantee of an exact position report.**
For $k≥2$ write $a=(k-1)/(2k-1)$ and $b=1-a$. Report only whether the observed position
is at most $a$, at least $b$, or in between. Siting at $a,b,1/2$, respectively, attains
the optimal worst-case regret $2ka$ even among rules that see the precise coordinate.
No two-site rule attains it: at reports zero and one the sites $a$ and $b$ are forced,
while at report $1/2$ neither site works. The necessity applies to arbitrary partitions
of the report space, not just to surveys that separate it at one threshold.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.12, p. 51, concerns siting on a
road. The minimum message count and the attaining survey rule are proved here. -/
theorem survey (k : ℕ) (large : 2 ≤ k) :
    let I := Set.Icc (0 : ℝ) 1
    let a := ((k : ℝ) - 1) / (2 * k - 1); let b := 1 - a; let E := 2 * k * a
    let site := fun x : ℝ => if x≤a then a else if b≤x then b else 1 / 2
    let ok := fun (f : ℝ → ℝ) e => ∀ x ∈ I, f x ∈ I ∧ regret k x (f x)≤e
    ok site E ∧ (∀ f e, ok f e → E≤e) ∧
      (∀ x ∈ I, site x=a ∨ site x=b ∨ site x=1 / 2) ∧
      ∀ f, ok f E → f 0=a ∧ f 1=b ∧ f (1 / 2)≠a ∧ f (1 / 2)≠b ∧ f 0≠f 1 := by
  intro I a b E site ok
  have two : (2 : ℝ)≤k := by exact_mod_cast large
  have kp : (0 : ℝ)<k := by linarith
  have den : (0 : ℝ)<2 * k - 1 := by linarith
  have id : a * (2 * k - 1)=k - 1 := div_mul_cancel₀ _ den.ne'
  have ap : 0<a := div_pos (by linarith) den
  have half : a<1 / 2 := (div_lt_iff₀ den).2 (by linarith)
  have low : 1 / 3≤a := (le_div_iff₀ den).2 (by linarith only [two])
  have bh : 1 / 2<b := by dsimp [b]; linarith only [half]
  have sum : a + b=1 := by dsimp [b]; ring
  have bi : b<1 := by linarith only [sum, ap]
  have link : E=2 * ((k : ℝ) - 1) * b := by dsimp [E, b]; linarith only [id]
  have e0 : E=2 * k * a := rfl
  have leftEnd z (iz : z ∈ I) : regret k 0 z=max (2 * k * z) (2 * ((k : ℝ) - 1) * (1 - z)) := by
    dsimp [regret]; rw [min_eq_right iz.1, min_eq_left (by linarith only [iz.1])]; ring_nf
  have rightEnd z (iz : z ∈ I) : regret k 1 z=max (2 * ((k : ℝ) - 1) * z) (2 * k * (1 - z)) := by
    dsimp [regret]; rw [min_eq_left iz.2, min_eq_right (by linarith only [iz.2])]; ring_nf
  have zero : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩; have one : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have mid : (1 / 2 : ℝ) ∈ I := by constructor <;> norm_num
  have opt z (iz : z ∈ I) : E≤regret k 0 z := by
    rw [leftEnd _ iz]; rcases le_or_gt a z with l|l
    · apply le_trans _ (le_max_left ..); dsimp [E]
      exact mul_le_mul_of_nonneg_left l (by positivity)
    · apply le_trans _ (le_max_right ..); rw [link]; apply mul_le_mul_of_nonneg_left <;> linarith
  refine ⟨?_, fun f e h => (opt _ (h _ zero).1).trans (h _ zero).2, ?_, ?_⟩
  · intro x ix; dsimp [site]; split_ifs with left right
    · refine ⟨⟨ap.le, by linarith⟩, ?_⟩; dsimp [regret]; apply max_le
      · rw [min_eq_right left]; linarith only [e0, ix.1]
      · rw [min_eq_left (by linarith only [left])]; dsimp [b] at link; linarith only [link]
    · refine ⟨⟨by linarith, bi.le⟩, ?_⟩; dsimp [regret]; apply max_le
      · rw [min_eq_left right]; linarith only [link]
      · rw [min_eq_right (by linarith only [right])]; dsimp [b]; linarith only [e0, ix.2]
    · refine ⟨mid, ?_⟩; dsimp [regret]; apply max_le <;> rw [min_def] <;> split_ifs <;>
        linarith only [id, e0, left, right, sum, low]
  · intro x _; dsimp [site]; split_ifs <;> simp
  · intro f h; have A := (h _ zero).2; have B := (h _ one).2; have C := (h _ mid).2
    rw [leftEnd _ (h _ zero).1, max_le_iff] at A; rw [rightEnd _ (h _ one).1, max_le_iff] at B
    have p : 0<2 * (k : ℝ) := by positivity
    have q : 0<2 * ((k : ℝ) - 1) := by linarith only [two]
    have lo := (mul_le_mul_iff_right₀ p).1 (A.1.trans_eq e0)
    have hi := (mul_le_mul_iff_right₀ q).1 (A.2.trans_eq link)
    have lo' := (mul_le_mul_iff_right₀ p).1 (B.2.trans_eq e0)
    have hi' := (mul_le_mul_iff_right₀ q).1 (B.1.trans_eq link)
    have f0 : f 0=a := by linarith only [lo, hi, sum]
    have f1 : f 1=b := by linarith only [lo', hi', sum]
    refine ⟨f0, f1, ?_, ?_, by linarith only [f0, f1, half, bh]⟩
    · intro eq; rw [eq] at C; dsimp [regret] at C
      have u := (max_le_iff.mp C).2; rw [min_eq_right (by linarith only [half])] at u
      dsimp [b] at link; linarith only [u, link, half]
    · intro eq; rw [eq] at C; dsimp [regret] at C
      have u := (max_le_iff.mp C).1; rw [min_eq_right bh.le] at u; linarith only [u, link, bh]

end MathlibExt.GameTheory.DistrictDistanceRegret
