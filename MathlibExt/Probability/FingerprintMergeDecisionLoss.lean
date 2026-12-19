/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Decision loss from merging membership fingerprints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §6.1.1, Definition 6.2, p. 169. Vadhan tests exact
membership by inspecting the stored key. The lossy fingerprint classifier and its cost-sensitive
merge law are derived here, not a property of that exact dictionary.
-/

@[expose] public section
namespace MathlibExt.Probability.FingerprintMergeDecisionLoss

/-- **Optimal decision cost in one fingerprint.** When a membership query has positive
mass $a$ and negative mass $b$ in one observed bucket, the cheaper constant answer pays
$\min(a,tb)$ for false-negative price one and false-positive price $t$. The masses need not
be normalized: this is their contribution to total weighted error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §6.1.1, Definition 6.2, p. 169. Vadhan tests
membership by reading an exact table. This cost is for a lossy observation where either kind of
query can occur. -/
noncomputable def cost (a b t : ℝ) := min a (t*b)

/-- **Price-dependent loss from merging observations.** The classifier can no longer
tell which of two fingerprints was seen. Compare its optimal pooled cost with the sum of
their separate optimal costs, at the same false-positive price.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §6.1.1, Definition 6.2, p. 169. The source defines
finite statistical tests. This merge regret uses two different error prices. -/
noncomputable def loss (a b c d t : ℝ) := cost (a+c) (b+d) t-cost a b t-cost c d t

/-- **Exact worst price for a two-fingerprint merge.** Suppose both negative masses are
positive, both positive-class masses are nonnegative, and the first likelihood ratio is no
larger than the second. At any nonnegative price the loss is the positive part of the
smaller of two affine expressions. Its maximum occurs at the pooled ratio $(a+c)/(b+d)$
and equals $(bc-ad)/(b+d)$. In particular a merge is costless at every price exactly when
the likelihood ratios agree. Swap the fingerprint names if their ratios are in reverse order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §6.1.1, Definition 6.2, p. 169. Vadhan discusses
hash tables for membership and event tests for finite laws. This complete cost curve and the
normalized determinant at its peak are derived here. -/
theorem peak (a b c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 < b) (hd : 0 < d)
    (ord : a * d ≤ b * c) :
    let t := (a+c)/(b+d); let v := (b*c-a*d)/(b+d)
    (∀ s : ℝ,0 ≤ s → loss a b c d s=max 0 (min (s*b-a) (c-s*d))) ∧
      loss a b c d t=v ∧ (∀ s : ℝ,0 ≤ s → loss a b c d s ≤ v) ∧
        ((∀ s : ℝ,0 ≤ s → loss a b c d s=0) ↔ a*d=b*c) := by
  intro t v
  have pos := add_pos hb hd
  have tv : 0 ≤ t := div_nonneg (add_nonneg ha hc) pos.le
  have vv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ord) pos.le
  have curve (s : ℝ) : loss a b c d s=max 0 (min (s*b-a) (c-s*d)) := by
    unfold loss cost; by_cases l : s*b ≤ a
    · have r : s*d ≤ c := by nlinarith only [ord,mul_le_mul_of_nonneg_right l hd.le,hb]
      rw [min_eq_right l,min_eq_right r,min_eq_right (by nlinarith only [l,r])];
      rw [max_eq_left ((min_le_left ..).trans (sub_nonpos.mpr l))]; ring
    · by_cases r : c ≤ s*d
      · rw [min_eq_left (le_of_not_ge l),min_eq_left r,
          min_eq_left (by nlinarith only [le_of_not_ge l,r])]
        rw [max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr r))]; ring
      · rw [min_eq_left (le_of_not_ge l),min_eq_right (le_of_not_ge r)]
        rcases le_total (s*b-a) (c-s*d) with e|e
        · rw [min_eq_left e,max_eq_right (sub_nonneg.mpr (le_of_not_ge l)),
            min_eq_right (by linarith only [e])]; ring
        · rw [min_eq_right e,max_eq_right (sub_nonneg.mpr (le_of_not_ge r)),
            min_eq_left (by linarith only [e])]; ring
  have left : t*b-a=v := by dsimp [t,v]; field_simp; ring
  have right : c-t*d=v := by dsimp [t,v]; field_simp; ring
  have atT : loss a b c d t=v := by rw [curve,left,right,min_self,max_eq_right vv]
  have bound (s : ℝ) : loss a b c d s ≤ v := by
    rw [curve]; apply max_le vv; rcases le_total s t with h|h
    · apply (min_le_left ..).trans; rw [← left]; gcongr
    · apply (min_le_right ..).trans; rw [← right]; gcongr
  refine ⟨fun s _ ↦ curve s,atT,fun s _ ↦ bound s,⟨?_,?_⟩⟩
  · intro h; have z := h t tv; rw [atT] at z; dsimp [v] at z
    have e := (div_eq_zero_iff.mp z).resolve_right pos.ne'; linarith
  · intro e s _; have z : v=0 := by simp [v,e]
    have top := bound s
    exact le_antisymm (top.trans_eq z) (by rw [curve]; exact le_max_left ..)

end MathlibExt.Probability.FingerprintMergeDecisionLoss
