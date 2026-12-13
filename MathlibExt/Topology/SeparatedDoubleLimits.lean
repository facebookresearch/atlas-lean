/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Linarith

/-!
# Separated triangular submatrices and iterated limits

Two different orders of taking limits in an array can be distinguished without knowing the
limits in advance. In a bounded real array, an oriented gap greater than a given threshold is
possible on a submatrix exactly when two separated triangular parts occur on a submatrix.
The diagonal entries need not satisfy any separation condition.
-/

public section

open Filter Function Set
open scoped Topology NNReal

namespace MathlibExt.SeparatedDoubleLimits

/-- **The two iterated limits of an array.** For an array in a topological space, there is a
choice of limits for all rows that converges to $a$, and a choice of limits for all columns
that converges to $b$. No joint limit is assumed.

Source: proved here. -/
@[expose] def HasIteratedLimits {X : Type*} [TopologicalSpace X] (u : ℕ → ℕ → X) (a b : X) : Prop :=
  ∃ r c : ℕ → X, (∀ i, Tendsto (u i) atTop (𝓝 (r i))) ∧
    (∀ j, Tendsto (fun i ↦ u i j) atTop (𝓝 (c j))) ∧
    Tendsto r atTop (𝓝 a) ∧ Tendsto c atTop (𝓝 b)

/-- **One common subsequence gives both iterated limits of a compact-valued array.**
For any array in a first-countable compact space, the same strictly increasing sequence of
indices can be used on both axes so that all inner limits and both outer limits exist.

Source: proved here. -/
theorem common_extraction {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [CompactSpace X] (u : ℕ → ℕ → X) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ a b : X, HasIteratedLimits (fun i j ↦ u (φ i) (φ j)) a b := by
  obtain ⟨L, σ, hσ, hL⟩ := CompactSpace.tendsto_subseq (fun k i : ℕ ↦ (u i k, u k i))
  obtain ⟨v, τ, hτ, hv⟩ := CompactSpace.tendsto_subseq (fun n ↦ L (σ n))
  let φ := σ ∘ τ
  refine ⟨φ, hσ.comp hτ, v.1, v.2, fun i ↦ (L (φ i)).1, fun j ↦ (L (φ j)).2, ?_, ?_,
    (continuous_fst.tendsto v).comp hv, (continuous_snd.tendsto v).comp hv⟩
  · intro i; exact ((continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp hL (φ i))).comp
      hτ.tendsto_atTop
  · intro j; exact ((continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp hL (φ j))).comp
      hτ.tendsto_atTop

/-- **A common subsequence puts the two strict triangles on the prescribed sides of thresholds.**
Suppose the limits of the row and column limits of a real array are $a$ and $b$ respectively.
If $a<p$ and $q<b$, a common strictly increasing subsequence puts every strictly upper entry
below $p$ and every strictly lower entry above $q$. When $p<q$ this separates the triangles.
No boundedness assumption is needed.

Source: proved here. -/
theorem extract_triangles {u : ℕ → ℕ → ℝ} {a b p q : ℝ} (h : HasIteratedLimits u a b)
    (hap : a < p) (hqb : q < b) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i j : ℕ, i < j → u (φ i) (φ j) < p ∧ q < u (φ j) (φ i) := by
  obtain ⟨r, c, rows, cols, hr, hc⟩ := h
  obtain ⟨N, good⟩ := eventually_atTop.mp ((hr.eventually_lt_const hap).and
    (hc.eventually_const_lt hqb))
  have thresholds (i : ℕ) : ∃ k : ℕ, ∀ l ≥ k, N ≤ i → u i l < p ∧ q < u l i := by
    by_cases hi : N ≤ i
    · obtain ⟨k, hk⟩ := eventually_atTop.mp (((rows i).eventually_lt_const (good i hi).1).and
        ((cols i).eventually_const_lt (good i hi).2))
      exact ⟨k, fun l hl _ ↦ hk l hl⟩
    · exact ⟨0, fun _ _ e ↦ (hi e).elim⟩
  choose k hk using thresholds
  let φ : ℕ → ℕ := Nat.rec N (fun _ t ↦ max (t+1) (k t))
  have inc : StrictMono φ := strictMono_nat_of_lt_succ fun i ↦
    (Nat.lt_succ_self (φ i)).trans_le (le_max_left ..)
  refine ⟨φ, inc, fun i j hij ↦ hk (φ i) (φ j) ?_ (inc.monotone (Nat.zero_le i))⟩
  exact (show k (φ i) ≤ φ (i+1) from le_max_right ..).trans (inc.monotone hij)

/-- **A bounded array admits an iterated-limit gap exactly when it contains separated triangles.**
Let $u$ be a bounded real array and $d\ge0$. Some submatrix has both iterated limits, with the
column-limit value exceeding the row-limit value by more than $d$, if and only if some
submatrix has all strictly upper entries at most $p$ and all strictly lower entries at least
$q$ for two numbers with $q-p>d$. Both axes retain their original order.

Source: proved here. -/
theorem gap_iff_separated {u : ℕ → ℕ → ℝ} {M : ℝ} (bound : ∀ i j, |u i j| ≤ M) (d : ℝ≥0) :
    (∃ r c : ℕ → ℕ, StrictMono r ∧ StrictMono c ∧ ∃ a b : ℝ,
      HasIteratedLimits (fun i j ↦ u (r i) (c j)) a b ∧ (d : ℝ) < b-a) ↔
    ∃ r c : ℕ → ℕ, StrictMono r ∧ StrictMono c ∧ ∃ p q : ℝ, (d : ℝ) < q-p ∧
      ∀ i j : ℕ, i < j → u (r i) (c j) ≤ p ∧ q ≤ u (r j) (c i) := by
  constructor
  · rintro ⟨r,c,hr,hc,a,b,lim,gap⟩
    let e := (b-a-d)/3
    have he : 0 < e := by dsimp [e]; linarith
    obtain ⟨φ, hφ, sep⟩ := extract_triangles (p := a+e) (q := b-e) lim (by linarith) (by linarith)
    exact ⟨r ∘ φ, c ∘ φ, hr.comp hφ, hc.comp hφ, a+e, b-e, by dsimp [e]; linarith,
      fun i j hij ↦ ⟨(sep i j hij).1.le, (sep i j hij).2.le⟩⟩
  · rintro ⟨r,c,hr,hc,p,q,gap,sep⟩
    let g := fun i j : ℕ ↦ (⟨u (r i) (c j), abs_le.mp (bound _ _)⟩ : Icc (-M) M)
    obtain ⟨φ,hφ,a,b,R,C,rows,cols,hR,hC⟩ := common_extraction g
    have rowLim (i : ℕ) := continuous_subtype_val.continuousAt.tendsto.comp (rows i)
    have colLim (j : ℕ) := continuous_subtype_val.continuousAt.tendsto.comp (cols j)
    have rLim := continuous_subtype_val.continuousAt.tendsto.comp hR
    have cLim := continuous_subtype_val.continuousAt.tendsto.comp hC
    have low (i : ℕ) : (R i : ℝ) ≤ p := le_of_tendsto (rowLim i) <|
      (eventually_gt_atTop i).mono fun j hj ↦ (sep _ _ (hφ hj)).1
    have high (i : ℕ) : q ≤ (C i : ℝ) := ge_of_tendsto (colLim i) <|
      (eventually_gt_atTop i).mono fun j hj ↦ (sep _ _ (hφ hj)).2
    refine ⟨r ∘ φ, c ∘ φ, hr.comp hφ, hc.comp hφ, a, b,
      ⟨fun i ↦ (R i : ℝ), fun j ↦ (C j : ℝ), rowLim, colLim, rLim, cLim⟩, ?_⟩
    have ha := le_of_tendsto rLim (.of_forall low)
    have hb := ge_of_tendsto cLim (.of_forall high)
    linarith

end MathlibExt.SeparatedDoubleLimits
