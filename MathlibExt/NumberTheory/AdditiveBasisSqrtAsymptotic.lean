/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Basic


/-!
# Additive-basis square-root asymptotic

We retain the finite additive-basis definition and its optimal size, and refute their
conjectured asymptotic. Two arithmetic progressions and three intervals give bases of
`[0, 14 * t * t]` with at most `7 * t + 5` elements. Arbitrarily large such intervals
contradict convergence of the normalized optimal sizes to one.

Source: T. F. Bloom, Erdos Problem #791 (last edited 24 Sep 2025),
https://www.erdosproblems.com/791; A. Mrose, Untere Schranken fur die Reichweiten von
Extremalbasen fester Ordnung, Abh. Math. Semin. Univ. Hamb. 48 (1979) 118-124,
https://doi.org/10.1007/BF02941296.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.AdditiveBasisSqrtAsymptoticWanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `EP-791`),
CC BY 4.0. -/

/-- A finite set is an additive basis of [0,n] if it lies in [0,n] and
every m ≤ n is a sum a + b of two of its elements. -/
def IsAdditiveBasis (A : Finset ℕ) (n : ℕ) : Prop :=
  A ⊆ Finset.range (n + 1) ∧
    ∀ m ∈ Finset.range (n + 1), ∃ a ∈ A, ∃ b ∈ A, a + b = m

/-- Every [0,n] has an additive basis (namely itself). -/
theorem basisNonempty (n : ℕ) :
    ∃ k, ∃ A : Finset ℕ, A.card = k ∧ IsAdditiveBasis A n := by
  refine ⟨(Finset.range (n + 1)).card, Finset.range (n + 1), rfl,
    Finset.Subset.rfl, ?_⟩
  intro m hm
  exact ⟨m, hm, 0, Finset.mem_range.mpr (Nat.zero_lt_succ n),
    Nat.add_zero m⟩

/-- The optimal additive-basis size of [0,n]: the minimum |A| over
additive bases A. -/
noncomputable def optimalSize (n : ℕ) : ℕ :=
  @Nat.find (fun k => ∃ A : Finset ℕ, A.card = k ∧ IsAdditiveBasis A n)
    (fun _ => Classical.propDecidable _) (basisNonempty n)

/-- [EP-791] Optimal sizes are asymptotic to 2√n. -/
def conjecture : Prop :=
  Filter.Tendsto (fun n => (optimalSize n : ℝ) / (2 * Real.sqrt n))
    Filter.atTop (nhds 1)

private def progression (t : ℕ) : Finset ℕ :=
  (Finset.range (3 * t + 1)).image (fun i => i * t)

private def progression' (t : ℕ) : Finset ℕ :=
  (Finset.range (t + 1)).image (fun i => 3 * t * t + i * (t + 1))

private def block (t d : ℕ) : Finset ℕ :=
  (Finset.range (t + 1)).image (fun i => d + i)

private def basis (t : ℕ) : Finset ℕ :=
  progression t ∪ progression' t ∪ block t 0 ∪ block t (6 * t * t) ∪
    block t (10 * t * t)

private theorem mem_progression (t i : ℕ) (hi : i ≤ 3 * t) : i * t ∈ basis t := by
  have h : i * t ∈ progression t :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  simp only [basis, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl h)))

private theorem mem_progression' (t i : ℕ) (hi : i ≤ t) :
    3 * t * t + i * (t + 1) ∈ basis t := by
  have h : 3 * t * t + i * (t + 1) ∈ progression' t :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  simp only [basis, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

private theorem mem_block (t d i : ℕ) (hi : i ≤ t)
    (hd : d = 0 ∨ d = 6 * t * t ∨ d = 10 * t * t) : d + i ∈ basis t := by
  have h : d + i ∈ block t d :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  rcases hd with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  · exact Finset.mem_union_right _ h

private theorem block_representation (t d m : ℕ) (ht : 0 < t)
    (hd : d = 0 ∨ d = 6 * t * t ∨ d = 10 * t * t)
    (hm : d ≤ m) (hm' : m ≤ d + 4 * t * t) :
    ∃ a ∈ basis t, ∃ b ∈ basis t, a + b = m := by
  by_cases h : m - d ≤ 3 * t * t
  · have hdiv : (m - d) / t ≤ 3 * t := by
      apply (Nat.div_le_iff_le_mul ht).mpr
      omega
    have hmod : (m - d) % t ≤ t := by
      have := Nat.mod_lt (m - d) ht
      omega
    refine ⟨((m - d) / t) * t, mem_progression t _ hdiv,
      d + (m - d) % t, mem_block t d _ hmod hd, ?_⟩
    nlinarith [Nat.div_add_mod (m - d) t, Nat.sub_add_cancel hm]
  · have hx' : 3 * t * t ≤ m - d := by omega
    have hx : m - d - 3 * t * t ≤ t * t := by
      nlinarith [Nat.sub_add_cancel hx', Nat.sub_add_cancel hm]
    have hdiv : (m - d - 3 * t * t) / (t + 1) ≤ t := by
      apply (Nat.div_le_iff_le_mul (by omega : 0 < t + 1)).mpr
      have heq : t * (t + 1) + (t + 1) = t * t + 2 * t + 1 := by ring
      omega
    have hmod : (m - d - 3 * t * t) % (t + 1) ≤ t := by
      have hmod : (m - d - 3 * t * t) % (t + 1) < t + 1 :=
        Nat.mod_lt _ (by omega)
      omega
    refine ⟨3 * t * t + ((m - d - 3 * t * t) / (t + 1)) * (t + 1),
      mem_progression' t _ hdiv, d + (m - d - 3 * t * t) % (t + 1),
      mem_block t d _ hmod hd, ?_⟩
    nlinarith [Nat.div_add_mod (m - d - 3 * t * t) (t + 1),
      Nat.sub_add_cancel hx', Nat.sub_add_cancel hm]

private theorem middle_representation (t m : ℕ) (ht : 0 < t)
    (hm : 4 * t * t ≤ m) (hm' : m ≤ 6 * t * t) :
    ∃ a ∈ basis t, ∃ b ∈ basis t, a + b = m := by
  let q := (m - 3 * t * t) / t
  let r := (m - 3 * t * t) % t
  have heq : t * q + r = m - 3 * t * t := Nat.div_add_mod _ _
  have hr : r < t := Nat.mod_lt _ ht
  have hq : t ≤ q := by
    by_contra hq
    have : q + 1 ≤ t := by omega
    have hx : t * t ≤ m - 3 * t * t := by
      have hlow : 3 * t * t ≤ m := by nlinarith
      nlinarith [Nat.sub_add_cancel hlow]
    have hmul := Nat.mul_le_mul_right t this
    nlinarith
  have hq' : q ≤ 3 * t := by
    by_contra hq'
    have : 3 * t + 1 ≤ q := by omega
    have hx : m - 3 * t * t ≤ 3 * t * t := by
      have hlow : 3 * t * t ≤ m := by nlinarith
      nlinarith [Nat.sub_add_cancel hlow]
    have hmul := Nat.mul_le_mul_right t this
    nlinarith
  have hrq : r ≤ q := by omega
  refine ⟨(q - r) * t, mem_progression t _ (by omega),
    3 * t * t + r * (t + 1), mem_progression' t r (by omega), ?_⟩
  have hx : 3 * t * t ≤ m := by nlinarith
  nlinarith [Nat.sub_add_cancel hrq, Nat.sub_add_cancel hx]

private theorem basis_valid (t : ℕ) (ht : 0 < t) :
    IsAdditiveBasis (basis t) (14 * t * t) := by
  constructor
  · intro x hx
    simp only [basis, Finset.mem_union] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : i ≤ 3 * t := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      apply Finset.mem_range.mpr
      nlinarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : i ≤ t := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      apply Finset.mem_range.mpr
      nlinarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : i ≤ t := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      apply Finset.mem_range.mpr
      nlinarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : i ≤ t := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      apply Finset.mem_range.mpr
      nlinarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : i ≤ t := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      apply Finset.mem_range.mpr
      nlinarith
  · intro m hm
    have hm' : m ≤ 14 * t * t := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hm
    by_cases h4 : m ≤ 4 * t * t
    · exact block_representation t 0 m ht (Or.inl rfl) (Nat.zero_le _) (by omega)
    by_cases h6 : m ≤ 6 * t * t
    · exact middle_representation t m ht (by omega) h6
    by_cases h10 : m ≤ 10 * t * t
    · exact block_representation t (6 * t * t) m ht (Or.inr (Or.inl rfl))
        (by omega) (by nlinarith)
    · exact block_representation t (10 * t * t) m ht (Or.inr (Or.inr rfl))
        (by omega) (by nlinarith)

private theorem basis_card (t : ℕ) : (basis t).card ≤ 7 * t + 5 := by
  have hp : (progression t).card ≤ 3 * t + 1 := by
    simpa only [progression, Finset.card_range] using
      (Finset.card_image_le (s := Finset.range (3 * t + 1)) (f := fun i => i * t))
  have hq : (progression' t).card ≤ t + 1 := by
    simpa only [progression', Finset.card_range] using
      (Finset.card_image_le (s := Finset.range (t + 1))
        (f := fun i => 3 * t * t + i * (t + 1)))
  have hb : ∀ d, (block t d).card ≤ t + 1 := fun d => by
    simpa only [block, Finset.card_range] using
      (Finset.card_image_le (s := Finset.range (t + 1)) (f := fun i => d + i))
  have h1 := Finset.card_union_le (progression t) (progression' t)
  have h2 := Finset.card_union_le (progression t ∪ progression' t) (block t 0)
  have h3 := Finset.card_union_le (progression t ∪ progression' t ∪ block t 0)
    (block t (6 * t * t))
  have h4 := Finset.card_union_le
    (progression t ∪ progression' t ∪ block t 0 ∪ block t (6 * t * t))
    (block t (10 * t * t))
  change (progression t ∪ progression' t ∪ block t 0 ∪ block t (6 * t * t) ∪
    block t (10 * t * t)).card ≤ 7 * t + 5
  have := hb 0
  have := hb (6 * t * t)
  have := hb (10 * t * t)
  omega

private theorem optimal_bound (t : ℕ) (ht : 0 < t) :
    optimalSize (14 * t * t) ≤ 7 * t + 5 := by
  classical
  have h : optimalSize (14 * t * t) ≤ (basis t).card :=
    Nat.find_min' (basisNonempty _) ⟨basis t, rfl, basis_valid t ht⟩
  exact h.trans (basis_card t)

/--
Resolved false: The site records that Mrose (1979) disproved g(n) ~ 2 sqrt n with g(n)^2 <=
(7/2) n; the current best bound is g(n)^2 <= (3.458... + o(1)) n (Kohonen). So limsup g(n)/(2
sqrt n) <= sqrt(3.5)/2 ≈ 0.935 < 1 and the Lean Tendsto-to-1 target is false. The Lean basis
definition (A ⊆ [0,n], every m <= n equal to a + b with a, b in A) matches the source. The
database lists #791 as open, but only because of 'Estimate g(n)', which is not formalized. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: T. F. Bloom, Erdos Problem #791 (last edited 24 Sep 2025),
https://www.erdosproblems.com/791; A. Mrose, Untere Schranken fur die Reichweiten von
Extremalbasen fester Ordnung, Abh. Math. Semin. Univ. Hamb. 48 (1979) 118-124,
https://doi.org/10.1007/BF02941296. Moved from
`OpenConjectures/NumberTheory/AdditiveBasisSqrtAsymptotic`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  change Filter.Tendsto (fun n => (optimalSize n : ℝ) / (2 * Real.sqrt n))
    Filter.atTop (nhds 1) at h
  have hevent : ∀ᶠ n in Filter.atTop,
      (19 / 20 : ℝ) < (optimalSize n : ℝ) / (2 * Real.sqrt n) :=
    h.eventually (eventually_gt_nhds (by norm_num : (19 / 20 : ℝ) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
  let t := max N 1000
  have ht : 1000 ≤ t := le_max_right _ _
  have ht0 : 0 < t := by omega
  have hNt : N ≤ t := le_max_left _ _
  have hn : N ≤ 14 * t * t := by nlinarith
  have hbound : (optimalSize (14 * t * t) : ℝ) ≤ 7 * (t : ℝ) + 5 := by
    exact_mod_cast optimal_bound t ht0
  have ht' : (1000 : ℝ) ≤ t := by exact_mod_cast ht
  have hroot : (37 / 10 : ℝ) * t ≤ Real.sqrt (14 * t * t : ℕ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    push_cast
    nlinarith [sq_nonneg (t : ℝ)]
  have hden : 0 < 2 * Real.sqrt (14 * t * t : ℕ) := by nlinarith
  have hsmall : (optimalSize (14 * t * t) : ℝ) /
      (2 * Real.sqrt (14 * t * t : ℕ)) ≤ 19 / 20 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  linarith [hN (14 * t * t) hn]

end MathlibExt.NumberTheory.AdditiveBasisSqrtAsymptoticWanted
