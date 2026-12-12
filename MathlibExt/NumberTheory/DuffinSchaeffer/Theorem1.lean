/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.ApproxSet

/-!
# Koukoulopoulos–Maynard Theorem 1 from its version for `ψ : ℕ → ℝ`

`DSCore` states Theorem 1 of D. Koukoulopoulos and J. Maynard (*On the Duffin–Schaeffer
conjecture*, Ann. of Math. 192 (2020), 251–307) for $\psi : \mathbb{N} \to \mathbb{R}$, through the
limsup set `limsupSet`. This file transfers it to the statement `Theorem1Statement`, about a
function $\psi$ from the positive integers to the nonnegative reals and the set
$\mathcal{A}(\psi)$ of pairs $(a, q)$ with $\gcd(a, q) = 1$.

## Main results

* `measurableSet_𝒜`: $\mathcal{A}(\psi)$ is a Borel set.
* `theorem1Statement_of_dsCore`: `DSCore` implies `Theorem1Statement`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture

open NNReal ENNReal MeasureTheory Set
open MathlibExt.NumberTheory.DuffinSchaeffer
open scoped Nat

/-- **$\mathcal{A}(\psi)$ is a Borel set.** For every function $\psi$ from the positive integers
to the nonnegative reals, the set $\mathcal{A}(\psi)$ of real numbers $\alpha \in [0, 1]$ for which
$|\alpha - a/q| \le \psi(q)/q$ has infinitely many solutions $(a, q)$ with $a$ a natural number,
$q$ a positive integer and $\gcd(a, q) = 1$ is measurable. -/
theorem measurableSet_𝒜 (ψ : ℕ+ → ℝ≥0) : MeasurableSet (𝒜 ψ) := by
  classical
  let ball (p : ℕ × ℕ+) := Metric.closedBall (p.1 / (p.2 : ℝ)) (ψ p.2 / (p.2 : ℝ))
  have h : 𝒜 ψ = Icc 0 1 ∩ ⋂ F : Finset (ℕ × ℕ+),
      ⋃ p : {p : ℕ × ℕ+ // p ∉ F ∧ Nat.Coprime p.1 p.2}, ball p := by
    ext x
    simp only [𝒜, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, and_congr_right_iff]
    intro _
    constructor
    · intro hx F
      obtain ⟨⟨a, q⟩, ⟨ha, hax⟩, hF⟩ := hx.exists_notMem_finset F
      exact ⟨⟨(a, q), hF, ha⟩, hax⟩
    · intro hx hfin
      obtain ⟨p, hp⟩ := hx hfin.toFinset
      exact p.2.1 (hfin.mem_toFinset.mpr ⟨p.2.2, hp⟩)
  rw [h]
  exact measurableSet_Icc.inter <| .iInter fun _ ↦
    .iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet

/-- The function `ψ` extended by zero from the positive integers to `ℕ`, valued in `ℝ`. -/
private noncomputable def extend (ψ : ℕ+ → ℝ≥0) (n : ℕ) : ℝ :=
  if h : 0 < n then ψ ⟨n, h⟩ else 0

private theorem extend_nonneg (ψ : ℕ+ → ℝ≥0) (n : ℕ) : 0 ≤ extend ψ n := by
  unfold extend
  split_ifs <;> simp

private theorem not_summable_extend {ψ : ℕ+ → ℝ≥0}
    (hdiv : ¬ Summable fun q ↦ (ψ q * φ q) / q) :
    ¬ Summable fun q ↦ extend ψ q * Nat.totient q / q := by
  intro hs
  apply hdiv
  rw [← NNReal.summable_coe, ← Equiv.pnatEquivNat.symm.summable_iff]
  refine ((_root_.summable_nat_add_iff 1).mpr hs).congr fun n ↦ ?_
  simp [extend, Equiv.pnatEquivNat, Nat.succPNat]

-- Distinct denominators give distinct pairs, so the limsup set lies in `𝒜 ψ`.
private theorem limsupSet_extend_subset (ψ : ℕ+ → ℝ≥0) : limsupSet (extend ψ) ⊆ 𝒜 ψ := by
  intro x hx
  have key : ∀ q ∈ {q : ℕ | x ∈ approxSet (extend ψ) q},
      ∃ p ∈ {(a, q) : ℕ × ℕ+ | Nat.Coprime a q ∧ inequality_1_7 ψ x a q}, (p.2 : ℕ) = q := by
    intro q hq
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, approxSet_zero] at hq
    simp only [approxSet, mem_ofPred_eq, mem_inter_iff, mem_iUnion, Finset.mem_filter,
      Finset.mem_range, exists_prop] at hq
    obtain ⟨-, a, ⟨-, hcop⟩, hball⟩ := hq
    refine ⟨(a, ⟨q, hq0⟩), ⟨hcop, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq] at hball
    simpa [inequality_1_7, extend, hq0] using hball
  refine ⟨limsupSet_subset_Icc _ hx, fun hfin ↦ hx ((hfin.image fun p ↦ (p.2 : ℕ)).subset ?_)⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := key q hq
  exact ⟨p, hp, rfl⟩

/-- **Koukoulopoulos–Maynard Theorem 1 from its version for $\psi : \mathbb{N} \to \mathbb{R}$.**
If, for every $\psi : \mathbb{N} \to [0, \infty)$ such that $\sum_q \psi(q)\varphi(q)/q$ diverges,
almost every $\alpha \in [0, 1]$ lies in $\mathcal{A}_q(\psi)$ for infinitely many $q$ (`DSCore`),
then for every function $\psi$ from the positive integers to the nonnegative reals such that
$\sum_{q \ge 1} \psi(q)\varphi(q)/q$ diverges, the set $\mathcal{A}(\psi)$ is a Borel set of
Lebesgue measure $1$ (`Theorem1Statement`).

Source: D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192
(2020), 251–307, Theorem 1. -/
theorem theorem1Statement_of_dsCore (h : MathlibExt.NumberTheory.DuffinSchaeffer.DSCore) :
    Theorem1Statement := by
  intro ψ hdiv
  refine ⟨measurableSet_𝒜 ψ, le_antisymm ?_ ?_⟩
  · calc volume (𝒜 ψ) ≤ volume (Icc (0 : ℝ) 1) := measure_mono fun x hx ↦ hx.1
      _ = 1 := by simp
  · rw [← h (extend ψ) (extend_nonneg ψ) (not_summable_extend hdiv)]
    exact measure_mono (limsupSet_extend_subset ψ)

end MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture
