/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionAscending
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Existence of Walrasian equilibrium under gross substitutes

For finite bidders and items with normalized, monotone, gross substitutes valuations, a
Walrasian equilibrium exists, with every price at most `∑ i, v i univ`
(`exists_isWalrasian_of_isGrossSubstitutes`). The proof runs the ascending `ε`-auction of
`MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionAscending` for `ε = 1 / (n + 1)`.
Some allocation `A` is the outcome for infinitely many `n`. For that `A`, the sets of
bounded prices that make `A` an `ε`-equilibrium are compact, closed and decreasing in `ε`,
and each is nonempty, so their intersection contains a price vector that makes `A` an exact
Walrasian equilibrium. Neither an integral optimum of the configuration LP nor a convergent
price adjustment process is assumed.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: §11.7.1, Definitions 11.28–11.29, Figure 11.3,
  Claim 11.31 and Theorem 11.30.
* Faruk Gul and Ennio Stacchetti, "Walrasian Equilibrium with Gross Substitutes", *Journal of
  Economic Theory* 87 (1999), 95–124, §3.
* Alexander S. Kelso Jr. and Vincent P. Crawford, "Job Matching, Coalition Formation, and
  Gross Substitutes", *Econometrica* 50 (1982), 1483–1504.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

variable {ι M : Type*}

/-- **Approximate equilibrium prices.** For the allocation `A`, the prices in `[0, B]` that
vanish on unallocated items and make each bundle `A i` demanded up to `ε` per item outside
`A i`. -/
def approxEquilibriumPrices [DecidableEq M] (v : ι → Finset M → ℝ) (B : ℝ)
    (A : ι → Finset M) (ε : ℝ) : Set (M → ℝ) :=
  {p | (∀ j, 0 ≤ p j ∧ p j ≤ B) ∧ (∀ j, (∀ i, j ∉ A i) → p j = 0) ∧
    ∀ i T, v i T - ∑ j ∈ T, p j - ε * (T \ A i).card ≤ v i (A i) - ∑ j ∈ A i, p j}

/-- A smaller error gives fewer approximate equilibrium prices. -/
theorem approxEquilibriumPrices_mono [DecidableEq M] {v : ι → Finset M → ℝ} {B : ℝ}
    {A : ι → Finset M} {ε ε' : ℝ} (h : ε ≤ ε') :
    approxEquilibriumPrices v B A ε ⊆ approxEquilibriumPrices v B A ε' := by
  rintro p ⟨hb, hz, hd⟩
  refine ⟨hb, hz, fun i T => ?_⟩
  have := hd i T
  have := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (T \ A i).card)
  linarith

theorem isClosed_approxEquilibriumPrices [DecidableEq M] (v : ι → Finset M → ℝ)
    (B : ℝ) (A : ι → Finset M) (ε : ℝ) : IsClosed (approxEquilibriumPrices v B A ε) := by
  have hsum : ∀ T : Finset M, Continuous (fun p : M → ℝ => ∑ j ∈ T, p j) := fun T =>
    continuous_finsetSum _ (fun j _ => continuous_apply j)
  have hc : ∀ j : M, Continuous fun p : M → ℝ => p j := fun j => continuous_apply j
  simp only [approxEquilibriumPrices, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun j =>
    (isClosed_le (f := fun _ => (0 : ℝ)) continuous_const (hc j)).inter
      (isClosed_le (g := fun _ => B) (hc j) continuous_const)).inter
    ((isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (g := fun _ => (0 : ℝ)) (hc j) continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun T =>
      isClosed_le
        (f := fun x : M → ℝ => v i T - ∑ j ∈ T, x j - ε * ((T \ A i).card : ℝ))
        (g := fun x : M → ℝ => v i (A i) - ∑ j ∈ A i, x j)
        ((continuous_const.sub (hsum T)).sub continuous_const)
        (continuous_const.sub (hsum (A i)))))

theorem isCompact_approxEquilibriumPrices [DecidableEq M]
    (v : ι → Finset M → ℝ) (B : ℝ) (A : ι → Finset M) (ε : ℝ) :
    IsCompact (approxEquilibriumPrices v B A ε) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    (isClosed_approxEquilibriumPrices v B A ε)
    (fun _ hp j _ => hp.1 j)

/-- **Kelso–Crawford existence theorem.** For finite bidders and items, if every valuation
is normalized, monotone and has gross substitutes, then there is a Walrasian equilibrium whose
prices are at most `∑ i, v i univ`. Empty bidder or item types are allowed. Some allocation is
the outcome of the ascending `ε`-auction for infinitely many `ε = 1 / (n + 1)`; Cantor's
intersection theorem for its compact sets of approximate equilibrium prices gives exact
equilibrium prices. Kelso and Crawford (1982); Gul and Stacchetti (1999), §3; Blumrosen and
Nisan (2007), §11.7.1, Theorem 11.30. -/
theorem exists_isWalrasian_of_isGrossSubstitutes [Fintype ι] [Fintype M]
    (v : ι → Finset M → ℝ) (hnorm : ∀ i, v i ∅ = 0) (hmono : ∀ i, Monotone (v i))
    (hgs : ∀ i, IsGrossSubstitutes (v i)) :
    ∃ (A : ι → Finset M) (p : M → ℝ), IsWalrasian v A p ∧ ∀ j, p j ≤ ∑ i, v i univ := by
  classical
  set B := ∑ i, v i univ
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε_anti : Antitone ε := fun m n hmn =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have happrox : ∀ n, ∃ A : ι → Finset M, Set.univ.PairwiseDisjoint A ∧
      (approxEquilibriumPrices v B A (ε n)).Nonempty := fun n => by
    obtain ⟨A, p, hA, hb, hz, hd, -⟩ :=
      exists_approxEquilibrium_of_isGrossSubstitutes v hnorm hmono hgs (hε n)
    exact ⟨A, hA, p, hb, hz, hd⟩
  choose A' hA' hP' using happrox
  obtain ⟨A, hinf⟩ := Finite.exists_infinite_fiber A'
  have hinf' : (A' ⁻¹' {A}).Infinite := Set.infinite_coe_iff.mp hinf
  obtain ⟨n₀, hn₀⟩ := hinf'.nonempty
  have hA : Set.univ.PairwiseDisjoint A := by
    have := hA' n₀
    rwa [show A' n₀ = A from hn₀] at this
  set t : ℕ → Set (M → ℝ) := fun k => approxEquilibriumPrices v B A (ε k)
  have hne : ∀ k, (t k).Nonempty := by
    intro k
    obtain ⟨n, hn, hkn⟩ := hinf'.exists_gt k
    have hP := hP' n
    rw [show A' n = A from hn] at hP
    exact hP.mono (approxEquilibriumPrices_mono (hε_anti hkn.le))
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun k => approxEquilibriumPrices_mono (hε_anti (Nat.le_succ k))) hne
    (isCompact_approxEquilibriumPrices v B A (ε 0))
    (fun k => isClosed_approxEquilibriumPrices v B A (ε k))
  rw [Set.mem_iInter] at hp
  obtain ⟨hb, hz, -⟩ := hp 0
  refine ⟨A, p, ⟨hA, fun j => (hb j).1, fun i T => ?_, hz⟩, fun j => (hb j).2⟩
  -- Pass to the limit `ε → 0` in the approximate demand inequality.
  set c : ℝ := ((T \ A i).card : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  by_contra hlt
  push Not at hlt
  set δ := (v i T - ∑ j ∈ T, p j) - (v i (A i) - ∑ j ∈ A i, p j)
  have hδ : 0 < δ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (c / δ)
  have hk' : c < δ * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hδ] at hk
    nlinarith
  have hsmall : ε k * c < δ := by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc ε k * c = c / ((k : ℝ) + 1) := by simp only [ε]; ring
      _ < δ := (div_lt_iff₀ hpos).2 hk'
  have := (hp k).2.2 i T
  linarith

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
