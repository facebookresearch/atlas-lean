/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.HypercubePathDecomposition
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Data.Fin.VecNotation

/-! Clients for the hypercube criterion and the vertex-sequence interface. -/

set_option linter.privateModule false

namespace SimpleGraph

open Function

private theorem oneCube : (hypercubeGraph 1).HasPathEdgePartition 1 :=
  (hasPathEdgePartition_hypercubeGraph_iff 1 1 (by decide)
    (by norm_num)).2 ⟨by decide, by norm_num⟩

private theorem nineCube : (hypercubeGraph 9).HasPathEdgePartition 6 :=
  (hasPathEdgePartition_hypercubeGraph_iff 9 6 (by decide)
    (by norm_num)).2 ⟨by decide, by norm_num⟩

-- Four divides the twelve edges, but exceeds the dimension.
private theorem threeCubeNoFour : ¬ (hypercubeGraph 3).HasPathEdgePartition 4 := by
  rw [hasPathEdgePartition_hypercubeGraph_iff 3 4 (by decide) (by norm_num)]
  norm_num

-- Three is within the length bound, but does not divide eighty.
private theorem fiveCubeNoThree : ¬ (hypercubeGraph 5).HasPathEdgePartition 3 := by
  rw [hasPathEdgePartition_hypercubeGraph_iff 5 3 (by decide) (by norm_num)]
  norm_num

private theorem boundaryDvd (q t : ℕ) (h : t ≤ q - 1) : (2 : ℕ) ^ t ∣ q * 2 ^ (q - 1) :=
  dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 h) q

-- Largest admitted odd dimension and highest power-of-two exponent in the construction.
private theorem largestDimension :
    (hypercubeGraph (2 ^ 32 - 1)).HasPathEdgePartition (2 ^ 31) :=
  (hasPathEdgePartition_hypercubeGraph_iff (2 ^ 32 - 1) (2 ^ 31)
    ⟨2147483647, by norm_num⟩ (by norm_num)).2
      ⟨by norm_num, boundaryDvd (2 ^ 32 - 1) 31 (by norm_num)⟩

-- The empty family works for any length, including zero.
private theorem zeroCube (m : ℕ) : (hypercubeGraph 0).HasPathEdgePartition m := by
  rw [edgeSet_eq_empty.mp hypercubeGraph_zero_edgeSet]
  exact hasPathEdgePartition_bot m

private theorem zeroCubeZero : (hypercubeGraph 0).HasPathEdgePartition 0 :=
  hasPathEdgePartition_zero_iff.mpr (edgeSet_eq_empty.mp hypercubeGraph_zero_edgeSet)

private theorem oneCubeNoZero : ¬ (hypercubeGraph 1).HasPathEdgePartition 0 := by
  rw [hasPathEdgePartition_hypercubeGraph_iff 1 0 (by decide) (by norm_num)]
  norm_num

private theorem swappedBox : (hypercubeGraph 1 □ hypercubeGraph 3).HasPathEdgePartition 1 :=
  (boxProdComm (hypercubeGraph 3) (hypercubeGraph 1)).hasPathEdgePartition_iff.mp
    ((hasPathEdgePartition_one (hypercubeGraph 3)).boxProd oneCube)

private def vertex3 (v : Fin 8) : Fin 3 → Bool :=
  fun i ↦ decide (v.val / 2 ^ i.val % 2 = 1)

-- The six paths of the 3-cube decomposition in the source formalization.
private def paths3 : Fin 6 → Fin 3 → (Fin 3 → Bool) :=
  ![![vertex3 0, vertex3 1, vertex3 3],
    ![vertex3 1, vertex3 5, vertex3 4],
    ![vertex3 0, vertex3 4, vertex3 6],
    ![vertex3 0, vertex3 2, vertex3 3],
    ![vertex3 2, vertex3 6, vertex3 7],
    ![vertex3 3, vertex3 7, vertex3 5]]

private theorem threeCubeFromExplicitPaths : (hypercubeGraph 3).HasPathEdgePartition 2 := by
  rw [hasPathEdgePartition_iff_vertexSequences]
  refine ⟨6, paths3, by decide, by decide, ?_⟩
  ext e
  induction e using Sym2.inductionOn with
  | hf u v =>
    change (∃ a : Fin 6 × Fin 2,
      s(paths3 a.1 a.2.castSucc, paths3 a.1 a.2.succ) = s(u, v)) ↔
        (hypercubeGraph 3).Adj u v
    rw [hypercubeGraph_adj]
    have checked : ∀ u v : Fin 3 → Bool,
        (∃ a : Fin 6 × Fin 2,
          s(paths3 a.1 a.2.castSucc, paths3 a.1 a.2.succ) = s(u, v)) ↔
            ∃! i, u i ≠ v i := by
      unfold ExistsUnique
      decide
    exact checked u v

private theorem threeCubeEdgeCountDivisible : 2 ∣ (hypercubeGraph 3).edgeSet.ncard :=
  threeCubeFromExplicitPaths.dvd_edgeSet_ncard

private theorem threeCubeNecessary : 2 ≤ 3 ∧ 2 ∣ 3 * 2 ^ (3 - 1) :=
  threeCubeFromExplicitPaths.hypercubeGraph_necessary (by decide)

-- Two different paths in this partition share their first vertex.
private theorem paths3ShareVertex : (0 : Fin 6) ≠ 2 ∧ paths3 0 0 = paths3 2 0 :=
  ⟨by decide, rfl⟩

private def squareClosed : Fin 5 → Fin 2 → Bool :=
  ![![false, false], ![true, false], ![true, true], ![false, true], ![false, false]]

-- A closed square repeats its first vertex, so no path copy follows this sequence.
private theorem squareClosedNotCopy :
    ¬ ∃ c : (pathGraph 5).Copy (hypercubeGraph 2), ∀ i, c i = squareClosed i := by
  rintro ⟨c, hc⟩
  have h : c 0 = c 4 := (hc 0).trans (hc 4).symm
  exact (by decide : (0 : Fin 5) ≠ 4) (c.injective h)

private def squareOpen : Fin 4 → Fin 2 → Bool :=
  ![![false, false], ![true, false], ![true, true], ![false, true]]

-- The endpoints of this 3-edge copy have a chord in the ambient square.
private theorem squareOpenChorded :
    ∃ c : (pathGraph 4).Copy (hypercubeGraph 2),
      (hypercubeGraph 2).Adj (c 0) (c 3) ∧ ¬ (pathGraph 4).Adj 0 3 := by
  have hadj : (hypercubeGraph 2).Adj (squareOpen 0) (squareOpen 3) := by
    rw [hypercubeGraph_adj]
    unfold ExistsUnique
    decide
  have hnot : ¬ (pathGraph 4).Adj 0 3 := by
    rw [pathGraph_adj]
    decide
  refine ⟨⟨⟨squareOpen, ?_⟩, (show Injective squareOpen by decide)⟩, hadj, hnot⟩
  intro a b h
  rw [hypercubeGraph_adj]
  have checked : ∀ a b : Fin 4,
      a.val + 1 = b.val ∨ b.val + 1 = a.val → ∃! i, squareOpen a i ≠ squareOpen b i := by
    unfold ExistsUnique
    decide
  exact checked a b (pathGraph_adj.mp h)

private def reversedPair : Fin 2 → Fin 2 → Bool := ![![false, true], ![true, false]]

private def reversedCopy (i : Fin 2) : (pathGraph 2).Copy (⊤ : SimpleGraph Bool) :=
  ⟨⟨reversedPair i, by
    intro a b h
    exact (show ∀ i a b : Fin 2, (pathGraph 2).Adj a b → reversedPair i a ≠ reversedPair i b by
      decide) i a b h⟩, (show ∀ i, Injective (reversedPair i) by decide) i⟩

-- Reversing the copy gives a second occurrence of the same unordered edge.
private theorem reversedPairRepeatsEdge :
    ¬ Injective (fun a : Fin 2 × (pathGraph 2).edgeSet => (reversedCopy a.1).mapEdgeSet a.2) := by
  intro h
  let e : (pathGraph 2).edgeSet := ⟨s((0 : Fin 2), 1), pathGraph_adj.mpr (Or.inl rfl)⟩
  have he : (reversedCopy 0).mapEdgeSet e = (reversedCopy 1).mapEdgeSet e := by
    apply Subtype.ext
    change s(false, true) = s(true, false)
    exact Sym2.eq_swap
  have hpair := @h (0, e) (1, e) he
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst hpair)

-- Beyond the cutoff, the length and divisibility conditions can allow exponent 32.
private theorem outsideRangeArithmetic :
    Odd ((2 : ℕ) ^ 32 + 1) ∧ ¬ ((2 : ℕ) ^ 32 + 1 < 2 ^ 32) ∧
    (2 : ℕ) ^ 32 ≤ 2 ^ 32 + 1 ∧ (2 : ℕ) ^ 32 ∣ (2 ^ 32 + 1) * 2 ^ (2 ^ 32 + 1 - 1) :=
  ⟨⟨2147483648, by norm_num⟩, by norm_num, by norm_num, boundaryDvd (2 ^ 32 + 1) 32 (by norm_num)⟩

end SimpleGraph
