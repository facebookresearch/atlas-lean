/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.LinearProgrammingSlackness
import CSLibExtTest.Algorithms.Lean.Greedy.GreedyMatroidCharacterizationTests
import MathlibExtTest.Combinatorics.MatchingPolytope
import MathlibExtTest.Combinatorics.SquareAssignment
import DomainsTest.Economics.ExchangeEquilibriumExistence
import MathlibExt.Analysis.Convex.RationalLPOptimality
import MathlibExtTest.Analysis.Convex.RationalLPCertificate

/-!
# Mathematical methods for economics and computation: capstone

Replay the two counterexamples and the two economic certificates from their Lean modules.
From the repository root, build the imports listed above and run
`lake env lean docs/teaching/examples/EconCSMethodsCapstone.lean`.
The integer scan and rational certificates execute. The universal real bounds and fixed-point
existence claims are checked as proofs rather than approximated by sampling.
-/

namespace EconCSMethodsCapstone

open scoped Matrix
open Finset
open Cslib.Algorithms.Lean.TimeM
open CSLibExtTest.Algorithms.Lean.Greedy.GreedyMatroidCharacterizationTests
open MathlibExtTest.Combinatorics.MatchingPolytope
open MathlibExt.Combinatorics.MatchingPolytopeWanted
open MathlibExtTest.Combinatorics.SquareAssignment
open MathlibExtTest.Analysis.Convex.RationalLPCertificate.ResourcePrices
open MathlibExtTest.Economics.ExchangeEquilibriumExistence

-- The list is c,a,b, where c=0. Printing only these three weights is not an optimality proof.
#eval (let G := (matroidGreedy pairOrSingleton [0, 1, 2]).ret;
  ((List.finRange 3).filter (· ∈ G), ∑ e ∈ G, pairWeight e,
    ∑ e ∈ ({1, 2} : Finset (Fin 3)), pairWeight e))

example : ¬ ∃ e ∈ ({1, 2} : Finset (Fin 3)), e ∉ ({0} : Finset (Fin 3)) ∧
    pairOrSingleton (insert e {0}) = true := pairOrSingleton_not_augment

example : pairOrSingleton {1, 2} = true ∧ (∑ e ∈ ({1, 2} : Finset (Fin 3)), pairWeight e) = 4 ∧
    (∀ I : Finset (Fin 3), pairOrSingleton I = true → ∑ e ∈ I, pairWeight e ≤ 4) ∧
    ∑ e ∈ (matroidGreedy pairOrSingleton [0, 1, 2]).ret, pairWeight e <
      ∑ e ∈ ({1, 2} : Finset (Fin 3)), pairWeight e := pairOrSingleton_optimum

-- The two optimization problems have different feasible sets and both bounds are attained.
example : IsGreatest ((fun x : triangle.edgeSet → ℝ => ∑ e, x e) '' degreePolytope) (3 / 2) ∧
    IsGreatest ((fun x : triangle.edgeSet → ℝ => ∑ e, x e) ''
      {x | ∃ M : triangle.Subgraph, M.IsMatching ∧ x = edgeIncidence triangle M}) 1 :=
  ⟨isGreatest_degreePolytope, isGreatest_matching⟩

-- The midpoint of the assignment polytope can be feasible without being integral.
example : MathlibExt.Combinatorics.SquareAssignment.assignmentValue v X = 5 ∧
    (∀ σ : Equiv.Perm (Fin 2), X ≠ σ.permMatrix ℝ) := ⟨value_X, X_not_permMatrix⟩

open MathlibExt.Combinatorics.SquareAssignment in
example : (∃ σ : Equiv.Perm (Fin 2), 5 ≤ permValue v σ) ∧
    IsGreatest (assignmentValue v '' (doublyStochastic ℝ (Fin 2) : Set _)) 7 := by
  obtain ⟨σ, hσ⟩ := exists_perm_assignmentValue_le v X_mem
  exact ⟨⟨σ, value_X ▸ hσ⟩, isGreatest_welfare⟩

#eval MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap 2 2 requirements ![4, 5]
  ![3, 2] ![1, 3] ![1, 1] 0
#eval MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap 2 2 requirements ![4, 5]
  ![3, 2] ![1, 3] ![1, 0] 0

example (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h₁ : s + t ≤ 4) (h₂ : 2 * s + t ≤ 5) :
    3 * s + 2 * t ≤ 9 := welfare_le_nine s t hs ht h₁ h₂

example : ∃ p, symmetricEconomy.IsFreeDisposalEquilibrium p ∧ p = ![1 / 2, 1 / 2] :=
  symmetricEconomy_equilibrium_price

example : symmetricEconomy.excessDemand ![1 / 2, 1 / 2] = 0 := by
  funext l
  rw [symmetricEconomy_excessDemand]
  norm_num

-- Free disposal is weaker than clearing: E2 has a unique equilibrium but no clearing price.
example (p : Fin 2 → ℝ) : E2.IsFreeDisposalEquilibrium p ↔ p = ![1, 0] :=
  E2_isFreeDisposalEquilibrium_iff p

example : (∃ p, E2.IsFreeDisposalEquilibrium p ∧ p = ![1, 0]) ∧
    ¬ ∃ p ∈ MathlibExt.Economics.ExchangeEquilibriumExistence.priceSimplex (Fin 2),
      E2.excessDemand p = 0 := ⟨E2_equilibrium_price, E2_no_clear⟩

-- Williamson–Shmoys, Appendix A, Theorems A.1 and A.2. Their primal is a minimization.
-- Use Aᵀ as Atlas's maximization matrix, so the roles of primal and dual swap.
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (hx : 0 ≤ x) (hp : b ≤ A *ᵥ x)
    (hy : 0 ≤ y) (hd : Aᵀ *ᵥ y ≤ c) : b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  exact MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality
    Aᵀ c b hy hd hx (fun i => by simpa using hp i)

example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (hx : 0 ≤ x) (hp : b ≤ A *ᵥ x)
    (hy : 0 ≤ y) (hd : Aᵀ *ᵥ y ≤ c)
    (hmin : ∀ z : Fin n → ℝ, 0 ≤ z → b ≤ A *ᵥ z → c ⬝ᵥ x ≤ c ⬝ᵥ z)
    (hmax : ∀ z : Fin m → ℝ, 0 ≤ z → Aᵀ *ᵥ z ≤ c → b ⬝ᵥ z ≤ b ⬝ᵥ y) :
    c ⬝ᵥ x = b ⬝ᵥ y := by
  have weak (z : Fin m → ℝ) (hz : 0 ≤ z) (hAz : Aᵀ *ᵥ z ≤ c) : b ⬝ᵥ z ≤ c ⬝ᵥ x :=
    MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality Aᵀ c b
      hz hAz hx (fun i => by simpa using hp i)
  obtain ⟨y', x', hy', hd', hx', hp', heq⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality Aᵀ c b
      ⟨y, hy, hd⟩ ⟨c ⬝ᵥ x, weak⟩
  exact le_antisymm ((hmin x' hx' (fun i => by simpa using hp' i)).trans
    (heq.ge.trans (hmax y' hy' hd'))) (weak y hy hd)

-- Certificate existence, rather than a supplied certificate. The only row is 2x ≤ 1.
example : ∃ x y, MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap 1 1
    (fun _ _ => 2) (fun _ => 1) (fun _ => 1) x y 0 = true := by
  apply MathlibExt.Analysis.Convex.RationalLPCertificate.exists_checksLPGap_zero
  · refine ⟨0, le_rfl, fun i => ?_⟩
    simp
  · refine ⟨1/2, fun z _ hz => ?_⟩
    have h := hz 0
    change (∑ j : Fin 1, ((2 : ℚ) : ℝ) * z j) ≤ ((1 : ℚ) : ℝ) at h
    norm_num [dotProduct] at h ⊢
    linarith

-- Run the triangle's incidence-matrix certificate as well as the graph proofs above.
private def triangleRows : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 0, 1], ![1, 1, 0], ![0, 1, 1]]

#guard MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap 3 3 triangleRows 1 1
  (fun _ => 1/2) (fun _ => 1/2) 0
#guard !(MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap 3 3 triangleRows 1 1
  (fun _ => 1/2) ![1/2, 1/2, 0] 0)

-- The final transfer exercise uses the row and column equality constraints in paired signs.
private def assignmentRows : Matrix (Fin 8) (Fin 4) ℚ :=
  ![![1, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, -1, -1],
    ![1, 0, 1, 0], ![-1, 0, -1, 0], ![0, 1, 0, 1], ![0, -1, 0, -1]]

#guard MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap 8 4 assignmentRows
  ![1, -1, 1, -1, 1, -1, 1, -1] ![3, 1, 2, 4] ![1, 0, 0, 1] ![3, 0, 4, 0, 0, 0, 0, 0] 0

#print axioms pairOrSingleton_optimum
#print axioms isGreatest_degreePolytope
#print axioms isGreatest_matching
#print axioms welfare_le_nine
#print axioms symmetricEconomy_equilibrium_price

end EconCSMethodsCapstone
