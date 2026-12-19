/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Switching projects as a bargaining transfer limit is relaxed -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TransferCapProjectRanking

/-- **Best Nash product after a capped transfer.** Initial gains on a project are $s+d$
and $s-d$ with $0≤d≤s$. Sending $t$ units from the first party to the second gives product
$(s+d-t)(s-d+t)$. Transfers may go either way but have magnitude at most $C$. The best
product is $s^2-\max(0,d-C)^2$. The cap applies to the actual cash movement, not to either
party's final gain. Disagreement gains have already been subtracted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, pp. 210–211, studies bargaining over gains.
The cap-constrained project value is defined here. -/
def value (s d C : ℝ) := s ^ 2 - (max 0 (d - C)) ^ 2

/-- **Exact side-payment ceiling at which the preferred project changes.** The second
project has larger half-surplus $S$ and imbalance $D$, the first $s,d$. Assume
$0≤d<D$, $d≤s<S$, $D≤S$, and that the first project strictly wins without transfers.
Write $h=S^2-s^2$ and $e=D-d$. If $h≤e^2$, the switch occurs at $D-\sqrt h$; otherwise
it occurs at $(D+d-h/e)/2$. Below that positive cap the first project strictly wins,
above it the second strictly wins, and exactly at it the two best Nash products agree.
Within each project the best transfer is unique, including when its cap does not bind.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, pp. 210–211, considers two-party gains.
The two-project switch threshold under bounded transfers is proved here. -/
theorem switchCap (s S d D : ℝ) (lo : 0 ≤ d) (gap : d < D) (base : d ≤ s) (larger : s < S)
    (legal : D ≤ S) (initial : S ^ 2 - D ^ 2 < s ^ 2 - d ^ 2) :
    let h := S ^ 2 - s ^ 2; let e := D - d
    let c := if h ≤ e ^ 2 then D - Real.sqrt h else (D + d - h / e) / 2
    (∀ z f C : ℝ, 0 ≤ f → f ≤ z → 0 ≤ C → let t := min f C
      (z + f - t) * (z - f + t)=value z f C ∧ 0 ≤ z - f + t ∧ 0 ≤ z + f - t ∧
        ∀ u ∈ Set.Icc (-C) C, (z + f - u) * (z - f + u) ≤ value z f C ∧
          ((z + f - u) * (z - f + u)=value z f C ↔ u=t)) ∧
      0 < c ∧ c < D ∧ ∀ C : ℝ, 0 ≤ C →
        (value s d C < value S D C ↔ c < C) ∧ (value s d C=value S D C ↔ C=c) ∧
        (value S D C < value s d C ↔ C < c) ∧ 0 ≤ value S D C := by
  intro h e c
  have ep : 0 < e := sub_pos.mpr gap
  have hp : 0 < h := by
    dsimp [h]; nlinarith [mul_pos (sub_pos.mpr larger) (show 0 < S + s by linarith)]
  let F := fun x => (max 0 (D - x)) ^ 2 - (max 0 (d - x)) ^ 2
  have below x (le : x ≤ d) : F x=e * (D + d - 2 * x) := by
    dsimp [F, e]; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have above x (low : d ≤ x) : F x=(max 0 (D - x)) ^ 2 := by
    simp [F, max_eq_left (sub_nonpos.mpr low)]
  have form x : value S D x - value s d x=h - F x := by dsimp [F, h, value]; ring
  have root := Real.sq_sqrt hp.le; have rp := Real.sqrt_pos.2 hp
  have ec : 0 < c ∧ c < D ∧ F c=h := by
    dsimp [c]; split_ifs with cut
    · have l : Real.sqrt h ≤ e := by nlinarith only [root, cut, ep, rp]
      have strict : Real.sqrt h < D := by dsimp [h] at root; nlinarith [sq_nonneg d]
      refine ⟨by linarith, by linarith, ?_⟩; rw [above _ (by dsimp [e] at l; linarith)]
      simp [rp.le, root]
    · have z := div_mul_cancel₀ h ep.ne'
      have g : e < h / e := (lt_div_iff₀ ep).2 (by nlinarith)
      have u : h / e < D + d := (div_lt_iff₀ ep).2 (by dsimp [e, h]; linarith only [initial])
      have l : (D + d - h / e) / 2 ≤ d := by dsimp [e] at g; linarith
      refine ⟨by linarith, by linarith, ?_⟩; rw [below _ l]; linarith only [z]
  have fall x y (xy : x < y) (yd : y ≤ D) : F y < F x := by
    have first u v (uv : u < v) (small : v ≤ d) : F v < F u := by
      rw [below _ small, below _ (uv.le.trans small)]; nlinarith only [mul_pos ep (sub_pos.mpr uv)]
    have last u v (uv : u < v) (big : d ≤ u) (endV : v ≤ D) : F v < F u := by
      rw [above _ big, above _ (big.trans uv.le), max_eq_right (sub_nonneg.mpr endV),
        max_eq_right (by linarith : 0 ≤ D - u)]
      nlinarith only [mul_pos (sub_pos.mpr uv) (by linarith : 0 < 2 * D - u - v)]
    rcases le_or_gt y d with small|big
    · exact first _ _ xy small
    · rcases lt_or_ge x d with a|a
      · exact (last _ _ big le_rfl yd).trans (first _ _ a le_rfl)
      · exact last _ _ xy a yd
  refine ⟨?_, ec.1, ec.2.1, ?_⟩
  · intro z f C nf fz nC t; have t0 : 0 ≤ t := le_min nf nC
    have tf : t ≤ f := min_le_left ..
    have dist : max 0 (f - C)=f - t := by dsimp [t]; grind
    dsimp [value]; rw [dist]; refine ⟨by ring, by linarith, by linarith, ?_⟩
    intro u hu; by_cases same : u=t
    · rw [same]; constructor <;> ring_nf; simp
    · have sq : (f - t) ^ 2 < (f - u) ^ 2 := by
        rcases le_total f C with l|l
        · dsimp [t] at *; rw [min_eq_left l] at same ⊢
          nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm same))]
        · have ub := hu.2; dsimp [t] at *; rw [min_eq_right l] at same ⊢
          have lt := lt_of_le_of_ne ub same
          nlinarith only [mul_pos (sub_pos.mpr lt) (show 0 < 2 * f - C - u by linarith)]
      have lt : (z + f - u) * (z - f + u) < z ^ 2 - (f - t) ^ 2 := by linarith only [sq]
      exact ⟨lt.le, by grind⟩
  · intro C nC; have eq := ec.2.2; have z := form C
    have dir : (c < C → F C < h) ∧ (C < c → h < F C) := by
      refine ⟨?_, fun lt => eq ▸ fall C c lt ec.2.1.le⟩
      intro lt; rcases le_or_gt C D with u|u
      · exact (fall c C lt u).trans_eq eq
      · rw [above _ (by linarith), max_eq_left (by linarith), zero_pow (by decide)]; exact hp
    have nn : 0 ≤ value S D C := by
      dsimp [value]; have l : max 0 (D - C) ≤ S := max_le (by linarith) (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.mpr l)
        (by linarith [le_max_left 0 (D - C)] : 0 ≤ S + max 0 (D - C))]
    rcases lt_trichotomy C c with lt|e|lt <;> grind

end MathlibExt.GameTheory.TransferCapProjectRanking
