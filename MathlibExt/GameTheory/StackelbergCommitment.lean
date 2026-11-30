/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson

/-! # Optimistic mixed commitment and Nash equilibrium

In a finite, nonempty, two-player bimatrix game, the row player commits to a mixed strategy.
The column player best-responds to the distribution, not to a realized row. Among best responses,
the follower selects one that maximizes the leader's payoff.

The comparison with Nash payoffs is B. von Stengel and S. Zamir, *Leadership games with
convex strategy sets*, Games and Economic Behavior 69(2) (2010) 446–457, Proposition 6
applied to mixed extensions of bimatrix games in Corollary 8: the optimistic commitment
value is at least the leader's payoff at every Nash equilibrium. The definition and its
attainment follow Conitzer and Sandholm, *Computing the Optimal Strategy to Commit to*,
ACM EC 2006, §2.1 and the proof of Theorem 2 in §2.3.
It makes no claim about pessimistic ties, Bayesian games, input encodings, or LP runtime.

## References

* B. von Stengel and S. Zamir, "Leadership games with convex strategy sets",
  Games and Economic Behavior 69(2) (2010), 446–457: Proposition 6 and Corollary 8.
* V. Conitzer and T. Sandholm, "Computing the Optimal Strategy to Commit to",
  ACM Conference on Electronic Commerce (2006): §2.1 and Theorem 2.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity LemkeHowsonWanted

/-- Leader payoffs feasible when the leader commits to `x` and the follower plays a pure best
response. Maximizing over this set implements optimistic tie-breaking without selecting a
particular response when several give the same leader payoff. -/
def commitmentPayoffs {M N : Type*} [Fintype M] [Fintype N]
    (A B : M → N → ℝ) : Set ℝ :=
  {v | ∃ (x : StdSimplex ℝ M) (j : N),
    j ∈ bestResponses₂ B x ∧ bilinPayoff A x (StdSimplex.single j) = v}

/-- Helper: the payoff of a pure column against a row mixture is continuous in the mixture. -/
private theorem continuous_colPayoff {M N : Type*} [Fintype M]
    (C : M → N → ℝ) (k : N) :
    Continuous fun x : StdSimplex ℝ M => ∑ i, x.weights i * C i k := by
  have h : ∀ i : M, Continuous fun x : StdSimplex ℝ M => x.weights i * C i k := by
    intro i
    exact (StdSimplex.continuous_weights_apply ℝ i).mul continuous_const
  exact continuous_finsetSum Finset.univ (fun i _ => h i)

/-- Helper: the mixtures to which a given pure column is a best response form a closed set. -/
private theorem isClosed_bestResponse_preimage {M N : Type*} [Fintype M] [Fintype N]
    (B : M → N → ℝ) (j : N) :
    IsClosed {x : StdSimplex ℝ M | j ∈ bestResponses₂ B x} := by
  have heq : {x : StdSimplex ℝ M | j ∈ bestResponses₂ B x} =
      ⋂ j', {x : StdSimplex ℝ M | ∑ i, x.weights i * B i j' ≤ ∑ i, x.weights i * B i j} := by
    ext x
    simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun j' => isClosed_le (continuous_colPayoff B j') (continuous_colPayoff B j)

/-- Helper: the expected payoff against a pure column is the pure-column payoff. -/
private theorem bilinPayoff_single_right {M N : Type*} [Fintype M] [Fintype N]
    (C : M → N → ℝ) (x : StdSimplex ℝ M) (j : N) :
    bilinPayoff C x (StdSimplex.single j) = ∑ i, x.weights i * C i j := by
  classical
  rw [bilinPayoff_eq_right]
  simp only [StdSimplex.weights_single, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The greatest optimistic mixed-commitment payoff exists and is at least the leader's payoff
at every mixed Nash equilibrium of the simultaneous bimatrix game. The same attained optimum
bounds all equilibria, not just an equilibrium selected in advance. -/
theorem exists_isGreatest_commitmentPayoffs_ge_nash {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A B : M → N → ℝ) :
    ∃ v, IsGreatest (commitmentPayoffs A B) v ∧
      ∀ (x : StdSimplex ℝ M) (y : StdSimplex ℝ N),
        IsBimatrixNash A B x y → bilinPayoff A x y ≤ v := by
  classical
  have hcont : ∀ j : N,
      Continuous fun x : StdSimplex ℝ M => bilinPayoff A x (StdSimplex.single j) := by
    intro j
    simpa only [bilinPayoff_single_right] using continuous_colPayoff A j
  have hcompact : ∀ j : N, IsCompact
      ((fun x : StdSimplex ℝ M => bilinPayoff A x (StdSimplex.single j)) ''
        {x : StdSimplex ℝ M | j ∈ bestResponses₂ B x}) := by
    intro j
    exact (isClosed_bestResponse_preimage B j).isCompact.image (hcont j)
  have hPEq : commitmentPayoffs A B = ⋃ j ∈ (Finset.univ : Finset N),
      (fun x : StdSimplex ℝ M => bilinPayoff A x (StdSimplex.single j)) ''
        {x : StdSimplex ℝ M | j ∈ bestResponses₂ B x} := by
    ext v
    constructor
    · rintro ⟨x, j, hj, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨j, Finset.mem_univ j, x, hj, rfl⟩
    · intro h
      simp only [Set.mem_iUnion, Set.mem_image] at h
      obtain ⟨j, _, x, hj, rfl⟩ := h
      exact ⟨x, j, hj, rfl⟩
  have hPcompact : IsCompact (commitmentPayoffs A B) := by
    rw [hPEq]
    exact Finset.isCompact_biUnion Finset.univ fun j _ => hcompact j
  have hne : (commitmentPayoffs A B).Nonempty := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty M)
    let x₀ : StdSimplex ℝ M := StdSimplex.single i₀
    obtain ⟨j₀, _, hj₀max⟩ := Finset.exists_max_image Finset.univ
      (fun j => ∑ i, x₀.weights i * B i j) Finset.univ_nonempty
    refine ⟨bilinPayoff A x₀ (StdSimplex.single j₀), x₀, j₀, ?_, rfl⟩
    simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j'
    exact hj₀max j' (Finset.mem_univ j')
  obtain ⟨v, hv⟩ := hPcompact.exists_isGreatest hne
  refine ⟨v, hv, fun x y hNash => ?_⟩
  rw [isBimatrixNash_iff] at hNash
  obtain ⟨-, hcol⟩ := hNash
  rw [bilinPayoff_eq_right]
  calc ∑ j, y.weights j * ∑ i, x.weights i * A i j
      ≤ ∑ j, y.weights j * v := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : y.weights j = 0
        · simp [hj]
        · refine mul_le_mul_of_nonneg_left ?_ (y.weights_nonneg j)
          have hmem : j ∈ bestResponses₂ B x := hcol j hj
          have hPv : bilinPayoff A x (StdSimplex.single j) ∈ commitmentPayoffs A B :=
            ⟨x, j, hmem, rfl⟩
          have hle := hv.2 hPv
          rwa [bilinPayoff_single_right] at hle
    _ = v := by rw [← Finset.sum_mul, y.total_of_fintype, one_mul]

end MathlibExt.GameTheory
