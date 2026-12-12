/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Basic

/-!
# The sets $\mathcal{A}_q$: measurability and Lebesgue measure

For $\psi : \mathbb{N} \to \mathbb{R}$ and $q \ge 1$, the set
$\mathcal{A}_q(\psi) = [0, 1] \cap \bigcup_{0 \le a \le q,\ \gcd(a, q) = 1}
[a/q - \psi(q)/q,\ a/q + \psi(q)/q]$ (`approxSet`) is measurable, and when
$0 \le \psi \le 1/2$ its Lebesgue measure is $2\varphi(q)\psi(q)/q$
(D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192
(2020), 251–307, Section 1).

## Main results

* `measurableSet_approxSet`: $\mathcal{A}_q(\psi)$ is measurable.
* `volume_approxSet`: $\lambda(\mathcal{A}_q(\psi)) = 2\varphi(q)\psi(q)/q$ for
  $0 \le \psi \le 1/2$ and $q \ge 1$.
* `measurableSet_limsupSet`, `limsupSet_eq`: the limsup set is measurable and equals the filter
  limsup of the sets $\mathcal{A}_q(\psi)$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open MeasureTheory Set

/-- The set $\mathcal{A}_q(\psi)$ is contained in $[0, 1]$. -/
theorem approxSet_subset_Icc (ψ : ℕ → ℝ) (q : ℕ) : approxSet ψ q ⊆ Icc 0 1 :=
  inter_subset_left

/-- The set $\mathcal{A}_0(\psi)$ is empty: no $a \le 0$ is coprime to $0$. -/
theorem approxSet_zero (ψ : ℕ → ℝ) : approxSet ψ 0 = ∅ := by
  simp [approxSet]

/-- The set $\mathcal{A}_q(\psi)$ is measurable (a finite union of closed intervals,
intersected with $[0, 1]$). -/
theorem measurableSet_approxSet (ψ : ℕ → ℝ) (q : ℕ) : MeasurableSet (approxSet ψ q) :=
  measurableSet_Icc.inter (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_closedBall)

/-- Monotonicity in $\psi$: if $\psi(q) \le \psi'(q)$, then
$\mathcal{A}_q(\psi) \subseteq \mathcal{A}_q(\psi')$. -/
theorem approxSet_mono {ψ ψ' : ℕ → ℝ} {q : ℕ} (h : ψ q ≤ ψ' q) :
    approxSet ψ q ⊆ approxSet ψ' q := by
  refine inter_subset_inter_right _ (iUnion₂_mono fun a _ ↦ Metric.closedBall_subset_closedBall ?_)
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg q)

/-- The limsup set of $\psi$ is the filter limsup of the sets $\mathcal{A}_q(\psi)$ along
`Filter.atTop`. -/
theorem limsupSet_eq (ψ : ℕ → ℝ) : limsupSet ψ = Filter.limsup (approxSet ψ) Filter.atTop := by
  ext x
  simp [limsupSet, Filter.mem_limsup_iff_frequently_mem, Nat.frequently_atTop_iff_infinite]

/-- The limsup set of $\psi$ is measurable. -/
theorem measurableSet_limsupSet (ψ : ℕ → ℝ) : MeasurableSet (limsupSet ψ) := by
  rw [limsupSet_eq]
  exact MeasurableSet.measurableSet_limsup fun q ↦ measurableSet_approxSet ψ q

/-- The limsup set of $\psi$ is contained in $[0, 1]$. -/
theorem limsupSet_subset_Icc (ψ : ℕ → ℝ) : limsupSet ψ ⊆ Icc 0 1 := by
  intro x hx
  obtain ⟨q, hq⟩ := hx.nonempty
  exact approxSet_subset_Icc ψ q hq

/-- Closed intervals $[a, b]$ and $[c, d]$ with $b \le c$ are almost disjoint. -/
private lemma aedisjoint_Icc {a b c d : ℝ} (h : b ≤ c) :
    AEDisjoint volume (Icc a b) (Icc c d) := by
  refine measure_mono_null (t := Icc c b) ?_ (by simp [Real.volume_Icc, h])
  intro x ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
  exact ⟨h2, h1⟩

/-- **The measure of $\mathcal{A}_q$.** If $0 \le \psi \le 1/2$ and $q \ge 1$, then
$\lambda(\mathcal{A}_q(\psi)) = 2\varphi(q)\psi(q)/q$: the intervals around the reduced
fractions $a/q$ are almost disjoint and lie in $[0, 1]$ (for $q = 1$ the two half-intervals at
$0$ and $1$ add up to one full interval). See Koukoulopoulos–Maynard, Section 1. -/
theorem volume_approxSet {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) {q : ℕ} (hq : 0 < q) :
    volume (approxSet ψ q) = ENNReal.ofReal (2 * Nat.totient q * ψ q / q) := by
  obtain ⟨h0, h1⟩ := hψ q
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · obtain rfl : q = 1 := by omega
    have hS : (Finset.range (1 + 1)).filter (fun a ↦ Nat.Coprime a 1) = {0, 1} := by decide
    have : approxSet ψ 1 = Icc 0 (ψ 1) ∪ Icc (1 - ψ 1) 1 := by
      simp only [approxSet, hS, Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
        iUnion_iUnion_eq_left, Nat.cast_zero, Nat.cast_one, div_one,
        Real.closedBall_eq_Icc, inter_union_distrib_left]
      congr 1
      · ext x; simp only [mem_inter_iff, mem_Icc]
        constructor
        · rintro ⟨⟨h2, h3⟩, h4, h5⟩; exact ⟨h2, by linarith⟩
        · rintro ⟨h2, h3⟩; exact ⟨⟨h2, by linarith⟩, by linarith, by linarith⟩
      · ext x; simp only [mem_inter_iff, mem_Icc]
        constructor
        · rintro ⟨⟨h2, h3⟩, h4, h5⟩; exact ⟨by linarith, h3⟩
        · rintro ⟨h2, h3⟩; exact ⟨⟨by linarith, h3⟩, by linarith, by linarith⟩
    rw [this, measure_union₀ measurableSet_Icc.nullMeasurableSet (aedisjoint_Icc (by linarith)),
      Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    simp
    ring
  · have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    set S := (Finset.range (q + 1)).filter (fun a ↦ Nat.Coprime a q) with hSdef
    have hmem : ∀ a ∈ S, 1 ≤ a ∧ a + 1 ≤ q := by
      intro a ha
      simp only [hSdef, Finset.mem_filter, Finset.mem_range] at ha
      refine ⟨Nat.one_le_iff_ne_zero.2 ?_, ?_⟩
      · rintro rfl; simp [Nat.coprime_zero_left] at ha; omega
      · rcases Nat.lt_or_ge a q with h | h
        · omega
        · obtain rfl : a = q := by omega
          simp [Nat.coprime_self] at ha; omega
    have hsub : ∀ a ∈ S, Metric.closedBall ((a : ℝ) / q) (ψ q / q) ⊆ Icc 0 1 := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := hmem a ha
      have h1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      have h2' : (a : ℝ) + 1 ≤ q := by exact_mod_cast ha2
      rw [Real.closedBall_eq_Icc]
      refine Icc_subset_Icc ?_ ?_
      · rw [← sub_div]; exact div_nonneg (by linarith) hq0.le
      · rw [← add_div, div_le_one hq0]; linarith
    have hU : approxSet ψ q = ⋃ a ∈ S, Metric.closedBall ((a : ℝ) / q) (ψ q / q) :=
      inter_eq_right.2 (iUnion₂_subset hsub)
    have hcard : S.card = Nat.totient q := by
      rw [Nat.totient_eq_card_coprime, hSdef, Finset.range_add_one, Finset.filter_insert]
      simp only [show ¬ q.Coprime q by rw [Nat.coprime_self]; omega, ↓reduceIte]
      exact congrArg Finset.card (Finset.filter_congr fun a _ ↦ Nat.coprime_comm)
    rw [hU, measure_biUnion_finset₀ ?_ fun _ _ ↦ measurableSet_closedBall.nullMeasurableSet,
      Finset.sum_congr rfl fun _ _ ↦ Real.volume_closedBall _ _, Finset.sum_const, nsmul_eq_mul,
      hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    · congr 1; field_simp
    · intro a ha b hb hab
      have key : ∀ a b : ℕ, a < b → AEDisjoint volume (Metric.closedBall ((a : ℝ) / q) (ψ q / q))
          (Metric.closedBall ((b : ℝ) / q) (ψ q / q)) := by
        intro a b hab
        rw [Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
        apply aedisjoint_Icc
        have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
        rw [← add_div, ← sub_div, div_le_div_iff_of_pos_right hq0]
        linarith
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact key a b h
      · exact (key b a h).symm
end MathlibExt.NumberTheory.DuffinSchaeffer
