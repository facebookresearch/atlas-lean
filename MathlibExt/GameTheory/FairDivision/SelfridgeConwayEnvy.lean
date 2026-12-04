/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.CutAndChoose
import Mathlib.MeasureTheory.Measure.Real

/-!
# Envy-freeness of a two-stage allocation

The payoff half of the Selfridge–Conway correctness proof, stated without the protocol. A cake
partition (`IsCakePartition`) is a family of measurable, pairwise disjoint pieces whose union is
exactly `[0, 1]`. For such a partition, envy-freeness implies proportionality
(`isProportional_of_isEnvyFree`), by summing the envy inequalities of one agent.

A two-stage allocation gives agent `i` the union `P (σ i) ∪ S (τ i)` of a first-stage piece and
a second-stage piece, where the first-stage pieces `P` and the second-stage pieces `S` together
form a cake partition. If both assignments are bijective, the result is again a cake partition
(`isCakePartition_twoStage`).

`isEnvyFree_twoStage` is the arithmetic heart of Selfridge–Conway for three agents `0`, `r`, `j`:
every agent is happiest with its own first-stage piece; in the second stage `r` is happiest
with its own piece, `j` values all second-stage pieces equally, and `0` prefers its own piece to
`j`'s; and `0` values `r`'s two pieces together at most as much as its own first-stage piece.
The last hypothesis is what replaces second-stage envy-freeness for `0` towards `r`: agent `0`
may envy `r`'s second-stage piece, but `r`'s first-stage piece together with all of the second
stage is worth no more to `0` than `0`'s own first-stage piece. No hypothesis here mentions a
protocol step; the protocol file discharges each of them from its selection rules.

## References

* A. D. Procaccia, *Cake Cutting Algorithms*, in *Handbook of Computational Social Choice*,
  Cambridge University Press, 2016, Chapter 13, §13.2 (proportionality and envy-freeness) and
  §13.3.3, pp. 315–316 (the envy-freeness argument for Selfridge–Conway).
-/

@[expose] public section

set_option autoImplicit false

open Function MeasureTheory Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb

namespace MathlibExt.GameTheory.FairDivision.SelfridgeConway

/-- A **cake partition**: measurable, pairwise disjoint pieces whose union is exactly `[0, 1]`.
Empty pieces are allowed. -/
def IsCakePartition {ι : Type*} (A : ι → Set ℝ) : Prop :=
  (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ ⋃ i, A i = Icc (0 : ℝ) 1

/-- The pieces of a finite cake partition have total value one to every valuation. -/
theorem sum_measureReal_eq_one {ι : Type*} [Fintype ι] (V : RWValuation) {A : ι → Set ℝ}
    (hA : IsCakePartition A) : ∑ i, V.measure.real (A i) = 1 := by
  have := V.probability
  rw [← measureReal_iUnion_fintype hA.2.1 hA.1, hA.2.2]
  exact V.measureReal_Icc_zero_one

/-- **Envy-freeness implies proportionality** on a cake partition among finitely many agents. -/
theorem isProportional_of_isEnvyFree {ι : Type*} [Fintype ι] (V : ι → RWValuation)
    {A : ι → Set ℝ} (hA : IsCakePartition A) (hE : IsEnvyFree V A) : IsProportional V A := by
  intro i
  have hsum := sum_measureReal_eq_one (V i) hA
  have hle : ∑ k, (V i).measure.real (A k) ≤ ∑ _k : ι, (V i).measure.real (A i) :=
    Finset.sum_le_sum fun k _ => hE i k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum] at hle
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  rw [div_le_iff₀ hc]
  linarith

/-- **Two-stage allocations of a partition.** If the first-stage pieces `P` and second-stage
pieces `S` together form a cake partition, and agents are assigned first-stage pieces by a
bijection `σ` and second-stage pieces by a bijection `τ`, the agents' unions form a cake
partition. -/
theorem isCakePartition_twoStage {ι κ μ : Type*} {P : κ → Set ℝ} {S : μ → Set ℝ}
    (hPS : IsCakePartition (Sum.elim P S)) {σ : ι → κ} {τ : ι → μ} (hσ : Bijective σ)
    (hτ : Bijective τ) : IsCakePartition fun i => P (σ i) ∪ S (τ i) := by
  obtain ⟨hmeas, hdisj, hcover⟩ := hPS
  refine ⟨fun i => (hmeas (Sum.inl (σ i))).union (hmeas (Sum.inr (τ i))), ?_, ?_⟩
  · have hd : ∀ a b : κ ⊕ μ, a ≠ b → Disjoint (Sum.elim P S a) (Sum.elim P S b) :=
      fun a b h => hdisj h
    intro i j hij
    have hPP : Disjoint (P (σ i)) (P (σ j)) :=
      hd (Sum.inl (σ i)) (Sum.inl (σ j)) fun h => hij (hσ.1 (Sum.inl_injective h))
    have hSS : Disjoint (S (τ i)) (S (τ j)) :=
      hd (Sum.inr (τ i)) (Sum.inr (τ j)) fun h => hij (hτ.1 (Sum.inr_injective h))
    have hPS' : Disjoint (P (σ i)) (S (τ j)) := hd (Sum.inl (σ i)) (Sum.inr (τ j)) Sum.inl_ne_inr
    have hSP : Disjoint (S (τ i)) (P (σ j)) := hd (Sum.inr (τ i)) (Sum.inl (σ j)) Sum.inr_ne_inl
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hPP, hPS'⟩,
      disjoint_union_right.mpr ⟨hSP, hSS⟩⟩
  · rw [iUnion_union_distrib, hσ.2.iUnion_comp P, hτ.2.iUnion_comp S, ← iUnion_sumElim, hcover]

/-- Every element of `Fin 3` is `0`, `r` or `j` when `r`, `j` are distinct and nonzero. -/
theorem eq_zero_or_eq_or_eq {r j : Fin 3} (hr0 : r ≠ 0) (hj0 : j ≠ 0) (hrj : r ≠ j)
    (i : Fin 3) : i = 0 ∨ i = r ∨ i = j := by
  revert i r j
  decide

/-- **Envy-freeness of a two-stage allocation for three agents.** Agents `0`, `r`, `j` receive
`P (σ i) ∪ S (τ i)`, where the `P`'s and `S`'s form a cake partition. Suppose
* every agent values its own first-stage piece at least as much as every first-stage piece;
* `r` values its own second-stage piece at least as much as every second-stage piece;
* `j` values all second-stage pieces equally;
* `0` values its own second-stage piece at least as much as `j`'s; and
* `0` values `r`'s first-stage piece plus `r`'s second-stage piece at most as much as `0`'s own
  first-stage piece.

Then no agent envies another. -/
theorem isEnvyFree_twoStage (V : Fin 3 → RWValuation) {P S : Fin 3 → Set ℝ}
    (hPS : IsCakePartition (Sum.elim P S)) (σ τ : Fin 3 → Fin 3) {r j : Fin 3} (hr0 : r ≠ 0)
    (hj0 : j ≠ 0) (hrj : r ≠ j)
    (hfirst : ∀ i m, (V i).measure.real (P m) ≤ (V i).measure.real (P (σ i)))
    (hrecipient : ∀ n, (V r).measure.real (S n) ≤ (V r).measure.real (S (τ r)))
    (hcutter : ∀ n, (V j).measure.real (S n) = (V j).measure.real (S (τ j)))
    (hzero : (V 0).measure.real (S (τ j)) ≤ (V 0).measure.real (S (τ 0)))
    (hbound : (V 0).measure.real (P (σ r)) + (V 0).measure.real (S (τ r)) ≤
      (V 0).measure.real (P (σ 0))) :
    IsEnvyFree V fun i => P (σ i) ∪ S (τ i) := by
  have hval : ∀ i k, (V i).measure.real (P (σ k) ∪ S (τ k)) =
      (V i).measure.real (P (σ k)) + (V i).measure.real (S (τ k)) := by
    intro i k
    have := (V i).probability
    have hd : Disjoint (Sum.elim P S (Sum.inl (σ k))) (Sum.elim P S (Sum.inr (τ k))) :=
      hPS.2.1 Sum.inl_ne_inr
    exact measureReal_union hd (hPS.1 (Sum.inr (τ k)))
  intro i k
  change (V i).measure.real (P (σ k) ∪ S (τ k)) ≤ (V i).measure.real (P (σ i) ∪ S (τ i))
  rw [hval, hval]
  rcases eq_zero_or_eq_or_eq hr0 hj0 hrj i with rfl | rfl | rfl
  · rcases eq_zero_or_eq_or_eq hr0 hj0 hrj k with rfl | rfl | rfl
    · exact le_rfl
    · have h0 : 0 ≤ (V 0).measure.real (S (τ 0)) := measureReal_nonneg
      linarith
    · have h1 := hfirst 0 (σ k)
      linarith
  · have h1 := hfirst i (σ k)
    have h2 := hrecipient (τ k)
    linarith
  · have h1 := hfirst i (σ k)
    have h2 := hcutter (τ k)
    linarith

end MathlibExt.GameTheory.FairDivision.SelfridgeConway
