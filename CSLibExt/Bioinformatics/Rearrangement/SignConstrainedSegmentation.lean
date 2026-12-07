/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import MathlibExt.Probability.Statistics.SignConstrainedSegmentation

/-!
# Computing sign-constrained segmentation by two scans

Lemaitre et al., *Precise detection of rearrangement breakpoints in mammalian chromosomes*
(2008), Methods, “Speed-up”, Lemma 1, <https://doi.org/10.1186/1471-2105-9-286>.
The left scan maximizes the positive-prefix gain. The same scan on negated observations in
reverse order maximizes the negative-suffix gain. Their independently selected cuts minimize
the real three-segment squared residual loss, including ties and empty ends. For rational
observations the executable scan returns the same cuts as their real embedding.

## Cost model

One `TimeM` tick charges one indexed sample access; the first scan reads forward and the
second backward. Arithmetic, comparisons, indexing arithmetic, recursion, and constructing
records are not charged. Each update uses only a fixed number of scalar operations, so under
unit-cost arithmetic, comparisons and indexed access these scans take linear work. The exact
`2 * n` theorem counts **reads**, not all operations, bit complexity, wall time or stack space.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.SignConstrainedSegmentation

open Cslib.Algorithms.Lean Finset
open MathlibExt.Probability.Statistics.SignConstrainedSegmentation

/-- State after a prefix scan: its running total, the length of a maximizing prefix, and its
finite gain. The empty prefix is the initial incumbent with gain zero. -/
structure ScanState (K : Type*) where
  total : K
  cut : ℕ
  gain : K

/-- Incorporate one observation `v` at prefix length `k`. Nonpositive totals never compete;
a tie keeps the earlier cut. The score of the incumbent is cached, not recomputed. -/
def ScanState.update {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (st : ScanState K) (k : ℕ) (v : K) : ScanState K :=
  let t := st.total + v
  let g := t ^ 2 / k
  if 0 < t ∧ st.gain < g then ⟨t, k, g⟩ else ⟨t, st.cut, st.gain⟩

/-- Scan `k` ordered-field observations from left to right, charging one indexed input read
per step. Nonpositive prefix totals do not compete, and ties keep the earlier cut. -/
def scan {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : ℕ → K) :
    ℕ → TimeM ℕ (ScanState K)
  | 0 => pure ⟨0, 0, 0⟩
  | k + 1 => do
    let st ← scan x k
    TimeM.tick 1
    pure (st.update (k + 1) (x k))

/-- Scanning `k` observations costs exactly `k` indexed input reads; updates are not charged. -/
@[simp] theorem scan_time {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : ℕ → K) (k : ℕ) : (scan x k).time = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan, ih]

/-- For real observations, the cached total is the prefix sum. The cached gain is the gain at
the reported cut and is maximal among all prefix cuts seen so far. -/
theorem scan_spec (x : ℕ → ℝ) (k : ℕ) :
    let st := (scan x k).ret
    st.total = ∑ i ∈ range k, x i ∧ st.cut ≤ k ∧ (st.gain : EReal) = firstGain x st.cut ∧
      ∀ u ≤ k, firstGain x u ≤ st.gain := by
  induction k with
  | zero =>
    change (0 : ℝ) = _ ∧ 0 ≤ 0 ∧ ((0 : ℝ) : EReal) = firstGain x 0 ∧ ∀ u ≤ 0, firstGain x u ≤ 0
    simp
  | succ k ih =>
    let st := (scan x k).ret
    obtain ⟨ht, hc, hg, hm⟩ := ih
    let t := st.total + x k
    let g := t ^ 2 / (k + 1 : ℕ)
    have ht' : t = ∑ i ∈ range (k + 1), x i := by rw [sum_range_succ, ← ht]
    have hnew : firstGain x (k + 1) = if 0 < t then (g : EReal) else ⊥ := by
      simp [firstGain, endGain, ← ht', g]
    have step : (scan x (k + 1)).ret = st.update (k + 1) (x k) := rfl
    dsimp only
    rw [step]
    by_cases hw : 0 < t ∧ st.gain < g
    · have hup : st.update (k + 1) (x k) = ⟨t, k + 1, g⟩ := ite_eq_left hw
      rw [hup]
      refine ⟨ht', le_rfl, (hnew.trans (ite_eq_left hw.1)).symm, fun u hu => ?_⟩
      rcases Nat.eq_or_lt_of_le hu with rfl | hu
      · exact (hnew.trans (ite_eq_left hw.1)).le
      · exact (hm u (by omega)).trans (EReal.coe_le_coe_iff.mpr hw.2.le)
    · have hup : st.update (k + 1) (x k) = ⟨t, st.cut, st.gain⟩ := ite_eq_right hw
      rw [hup]
      refine ⟨ht', hc.trans (Nat.le_succ k), hg, fun u hu => ?_⟩
      rcases Nat.eq_or_lt_of_le hu with rfl | hu
      · rw [hnew]
        split_ifs with hp
        · exact EReal.coe_le_coe_iff.mpr (le_of_not_gt (fun h => hw ⟨hp, h⟩))
        · exact bot_le
      · exact hm u (by omega)

/-- Run the two scans on `n` ordered-field observations. The second scan negates its inputs
and reads from the right; the returned cuts are both measured from the left. -/
def scanCuts {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : ℕ → K) (n : ℕ) :
    TimeM ℕ (ℕ × ℕ) := do
  let left ← scan x n
  let right ← scan (fun i => -x (n - 1 - i)) n
  pure (left.cut, n - right.cut)

/-- The forward and backward scans together cost exactly `2 * n` indexed input reads. -/
@[simp] theorem scanCuts_time {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : ℕ → K) (n : ℕ) : (scanCuts x n).time = 2 * n := by
  simp [scanCuts, two_mul]

/-- For real observations, the returned ordered cuts attain both independent gain maxima
and globally minimize the direct three-segment loss among ordered cuts. -/
theorem scanCuts_spec (x : ℕ → ℝ) (n : ℕ) :
    let (a, b) := (scanCuts x n).ret
    a ≤ b ∧ b ≤ n ∧ (∀ u ≤ n, firstGain x u ≤ firstGain x a) ∧
      (∀ v ≤ n, lastGain x n v ≤ lastGain x n b) ∧
      ∀ u v, u ≤ v → v ≤ n → loss x n a b ≤ loss x n u v := by
  let y := fun i => -x (n - 1 - i)
  let l := (scan x n).ret
  let r := (scan y n).ret
  obtain ⟨_, ha, hga, hma⟩ := scan_spec x n
  obtain ⟨_, hk, hgk, hmk⟩ := scan_spec y n
  have h₁ (u : ℕ) (hu : u ≤ n) : firstGain x u ≤ firstGain x l.cut := (hma u hu).trans_eq hga
  have h₃ (v : ℕ) (hv : v ≤ n) : lastGain x n v ≤ lastGain x n (n - r.cut) := by
    have h := (hmk (n - v) (Nat.sub_le ..)).trans_eq hgk
    change firstGain (fun i => -x (n - 1 - i)) (n - v) ≤
      firstGain (fun i => -x (n - 1 - i)) r.cut at h
    have hk' : r.cut ≤ n := hk
    simpa only [firstGain_reverse_neg x (Nat.sub_le ..), firstGain_reverse_neg x hk',
      Nat.sub_sub_self hv] using h
  have hb := Nat.sub_le n r.cut
  exact ⟨maximizers_ordered x ha hb h₁ h₃, hb, h₁, h₃,
    fun _ _ => loss_minimal_of_maximizers x ha hb h₁ h₃⟩

private def castState (st : ScanState ℚ) : ScanState ℝ := ⟨st.total, st.cut, st.gain⟩

private theorem castState_update (st : ScanState ℚ) (k : ℕ) (v : ℚ) :
    castState (st.update k v) = (castState st).update k v := by
  rcases st with ⟨s, c, g⟩
  have ht : (0 : ℝ) < (s : ℝ) + v ↔ (0 : ℚ) < s + v := by exact_mod_cast Iff.rfl
  have hg : (g : ℝ) < ((s : ℝ) + v) ^ 2 / k ↔ g < (s + v) ^ 2 / k := by
    exact_mod_cast Iff.rfl
  by_cases h : 0 < s + v ∧ g < (s + v) ^ 2 / k <;>
    simp [ScanState.update, castState, ht, hg, h]

/-- A prefix scan on exact rationals and a scan after casting to reals return the same cut;
the real state also contains exactly the casts of the rational running total and gain. -/
theorem scan_ratCast (x : ℕ → ℚ) (k : ℕ) :
    (scan (fun i => (x i : ℝ)) k).ret =
      ⟨((scan x k).ret.total : ℝ), (scan x k).ret.cut, ((scan x k).ret.gain : ℝ)⟩ := by
  change _ = castState _
  induction k with
  | zero => simp [scan, castState]
  | succ k ih =>
    change ((scan (fun i => (x i : ℝ)) k).ret.update (k + 1) _) =
      castState ((scan x k).ret.update (k + 1) _)
    rw [ih, castState_update]

/-- Casting all rational observations to reals leaves both selected cut positions unchanged. -/
theorem scanCuts_ratCast (x : ℕ → ℚ) (n : ℕ) :
    (scanCuts (fun i => (x i : ℝ)) n).ret = (scanCuts x n).ret := by
  simp only [scanCuts, TimeM.ret_bind, TimeM.ret_pure, ← Rat.cast_neg, scan_ratCast]

/-- For every rational sample, the executable two-scan result is an ordered pair in `[0,n]`
and minimizes the real residual loss of its exact embedding among all ordered cuts. -/
theorem scanCuts_rat_minimal (x : ℕ → ℚ) (n : ℕ) :
    let y := fun i => (x i : ℝ)
    let (a, b) := (scanCuts x n).ret
    a ≤ b ∧ b ≤ n ∧ ∀ u v, u ≤ v → v ≤ n → loss y n a b ≤ loss y n u v := by
  rw [← scanCuts_ratCast]
  obtain ⟨hab, hb, _, _, hm⟩ := scanCuts_spec (fun i => (x i : ℝ)) n
  exact ⟨hab, hb, hm⟩

end Cslib.Bioinformatics.Rearrangement.SignConstrainedSegmentation
