/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairCostSharingComputations

/-! # Smoothness and price of anarchy of fair cost sharing

For finitely many players and resources, a unilateral deviator pays at most the full
cost of the resources it uses in the comparison profile. Those costs are bounded by
that profile's social cost, so the game is `(k, 0)`-smooth for `k` players. This bounds
pure Nash costs and, with finite strategy types, coarse correlated expected costs.
The bounds compare costs without dividing, so they apply also at zero social cost.

For `k > 0` the two-parallel-link example with costs `1 + ε` and `k`, for `ε ≥ 0`,
attains the bound at `ε = 0` and has strict equilibria with ratios approaching it for
`k > 1` as `ε` decreases to zero. The optimum is the cheaper of the two links.

## References

* Tim Roughgarden, "Intrinsic Robustness of the Price of Anarchy", *Journal of the ACM*
  62(5), 2015, Article 32, Definition 2.1, equations (3)–(5), and Theorem 3.2.
* Éva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method",
  *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.3.1, Figure 19.3(a)
  and Exercise 19.9.
* Tim Roughgarden and Éva Tardos, "Introduction to the Inefficiency of Equilibria",
  *Algorithmic Game Theory*, Cambridge University Press, 2007, Example 17.2, p. 449.
  They credit Elliot Anshelevich, Anirban Dasgupta, Éva Tardos and Tom Wexler,
  "Near-Optimal Network Design with Selfish Agents", *Theory of Computing* 4 (2008),
  77–109, Figure 3 and the paragraph "The price of anarchy" (STOC 2003).
-/

namespace MathlibExt.GameTheory.PotentialGame.FairCostSharing

open Finset NoRegretDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isSmooth_card {R : Type*} [Finite R] [DecidableEq R]
    {S : ι → Type*} (G : FairCostSharing ι R S) :
    IsSmooth G.toCongestionGame.cost (Fintype.card ι) 0 := by
  let := Fintype.ofFinite R
  intro s t
  rw [zero_mul, add_zero, socialCost_eq_networkCost, networkCost, ← nsmul_eq_mul,
    ← Finset.card_univ, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  simp only [CongestionGame.cost, Function.update_self]
  change (∑ e ∈ G.uses i (t i), G.edgeCost e /
    G.toCongestionGame.load (Function.update s i (t i)) e) ≤ _
  have load_pos {u : ∀ i, S i} {e : R} (he : e ∈ G.uses i (u i)) :
      0 < G.toCongestionGame.load u e :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  calc
    _ ≤ ∑ e ∈ G.uses i (t i), G.edgeCost e := by
      refine sum_le_sum fun e he => ?_
      have hp := load_pos (u := Function.update s i (t i)) (by simpa using he)
      exact div_le_self (G.edgeCost_nonneg e) (by exact_mod_cast hp)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun e he => mem_filter.mpr ⟨mem_univ _, load_pos he⟩) fun e _ _ => G.edgeCost_nonneg e

/-- **Smoothness and sharp price of anarchy of fair cost sharing.** For a fair cost-sharing
game with finite player and resource types, let `k` be the number of players and `C` the sum of
their costs. The game is `(k, 0)`-smooth and every pure Nash equilibrium has cost at most
`k * C(t)` for every profile `t`. If each strategy type is finite, every exact coarse
correlated equilibrium has expected cost at most `k * C(t)` for every `t`. These inequalities
also apply to zero costs and an empty player type.

For `k > 0` and `ε ≥ 0`, in the two-link game with link costs `1 + ε` and `k`, the all-`true`
profile is Nash, strictly preferring to stay over switching to `false` if `ε > 0`. The all-`true`
and all-`false` profiles cost `k` and `1 + ε`, respectively, with cost ratio `k / (1 + ε)`.
The minimum social cost is `min (1 + ε) k`, so this ratio is against the optimum whenever
`1 + ε ≤ k`, including equality at the factor `k` when `ε = 0`.

The smoothness and equilibrium implications use Roughgarden (2015), Definition 2.1,
equations (3)–(5) and Theorem 3.2; the two-link game is Roughgarden and Tardos (2007),
Example 17.2, with the endpoint `ε = 0` as in Tardos and Wexler (2007), Figure 19.3(a). -/
public theorem smoothness_and_price_of_anarchy {R : Type*} [Finite R] [DecidableEq R]
    {S : ι → Type*} (G : FairCostSharing ι R S) :
    (let c := G.toCongestionGame.cost
     IsSmooth c (Fintype.card ι) 0 ∧
       (∀ s, IsPureNash c s → ∀ t, socialCost c s ≤ Fintype.card ι * socialCost c t) ∧
       (∀ [∀ i, Fintype (S i)] (σ : (∀ i, S i) → ℝ), IsCoarseCorrelatedEq c σ 0 →
         ∀ t, ∑ s, σ s * socialCost c s ≤ Fintype.card ι * socialCost c t)) ∧
    (∀ (ε : ℝ) (hε : 0 ≤ ε), 0 < Fintype.card ι →
      let c := (parallelLinks ι (1 + ε) (Fintype.card ι)
        (by positivity) (Nat.cast_nonneg _)).toCongestionGame.cost
      let high : ι → Bool := fun _ => true
      let low : ι → Bool := fun _ => false
      IsPureNash c high ∧ (0 < ε → ∀ i, c i high < c i (Function.update high i false)) ∧
        socialCost c high = Fintype.card ι ∧ socialCost c low = 1 + ε ∧
        socialCost c high / socialCost c low = Fintype.card ι / (1 + ε) ∧
        IsLeast (Set.range (socialCost c)) (min (1 + ε) (Fintype.card ι))) := by
  constructor
  · have hsm := isSmooth_card G
    refine ⟨hsm, ?_, ?_⟩
    · intro s hs t
      have hdev : socialCost G.toCongestionGame.cost s ≤
          ∑ i, G.toCongestionGame.cost i (Function.update s i (t i)) :=
        sum_le_sum fun i _ => hs i (t i)
      exact hdev.trans (by simpa using hsm s t)
    · intro _ σ hσ t
      simpa using hsm.expected_socialCost_le hσ t
  · intro ε hε hk c high low
    have : Nonempty ι := Fintype.card_pos_iff.mp hk
    obtain ⟨j⟩ := ‹Nonempty ι›
    have hk' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hk
    have hstay (i : ι) : c i high = 1 := by
      dsimp only [c]
      rw [parallelLinks_cost]
      simp [high, hk'.ne']
    have hswitch (i : ι) : c i (Function.update high i false) = 1 + ε := by
      dsimp only [c]
      rw [parallelLinks_cost, Function.update_self]
      have husers : (univ.filter fun j => Function.update high i false j = false) = {i} := by
        ext j
        by_cases h : j = i
        · simp [h]
        · simp [h, high]
      simp [husers]
    have hhigh : socialCost c high = Fintype.card ι := by
      dsimp only [c]
      rw [parallelLinks_socialCost]
      simp [high]
    have hlow : socialCost c low = 1 + ε := by
      dsimp only [c]
      rw [parallelLinks_socialCost]
      simp [low]
    refine ⟨?_, ?_, hhigh, hlow, by rw [hhigh, hlow], ?_⟩
    · intro i a
      cases a
      · rw [hstay, hswitch]
        linarith
      · have h : Function.update high i true = high := Function.update_eq_self i high
        rw [h]
    · intro h i
      rw [hstay, hswitch]
      linarith
    · constructor
      · rcases le_total (1 + ε) (Fintype.card ι : ℝ) with h | h
        · exact ⟨low, hlow.trans (min_eq_left h).symm⟩
        · exact ⟨high, hhigh.trans (min_eq_right h).symm⟩
      · rintro _ ⟨s, rfl⟩
        dsimp only [c]
        rw [parallelLinks_socialCost]
        by_cases hlo : ∃ i, s i = false
        · rw [ite_eq_left hlo]
          exact (min_le_left _ _).trans (le_add_of_nonneg_right (by split_ifs <;> positivity))
        · have hhi : ∃ i, s i = true := ⟨j, by simpa using fun h => hlo ⟨j, h⟩⟩
          simp [hlo, hhi]

end MathlibExt.GameTheory.PotentialGame.FairCostSharing
