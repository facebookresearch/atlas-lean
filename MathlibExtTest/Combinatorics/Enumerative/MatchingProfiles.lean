/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MatchingProfiles
import Mathlib.Algebra.Order.Field.Rat

/-! # Small matching-profile polynomials and finite matching counts -/

namespace MatchingProfilesTest

open MatchingProfiles Multiset

private def profilesThree : List (Nat.Partition 3) :=
  [.ofMultiset {1, 1, 1}, .ofMultiset {1, 2}, .ofMultiset {3}]

private def profilesFive : List (Nat.Partition 5) :=
  [.ofMultiset {1, 1, 1, 1, 1}, .ofMultiset {1, 1, 1, 2}, .ofMultiset {1, 1, 3},
   .ofMultiset {1, 2, 2}, .ofMultiset {1, 4}, .ofMultiset {2, 3}, .ofMultiset {5}]

-- There is no marked monomial of weight zero. The series starts at x⁰ with s₁ instead.
example : differential .unrestricted (fun (_ : Fin 0) (_ : Nat.Partition 0) => (1 : ℚ))
    0 (.ofMultiset {1}) = 0 ∧ coefficients ℚ .bipartite 0 0 (.ofMultiset {1}) = 1 := by
  decide +kernel

-- A second derivative at s₁² has multiplicity 2·1, not 2² or 1. The unrestricted operator
-- doubles the ordered join; the bipartite one does not.
private def twoSingles : Layer ℕ 2 := fun r p => if r = 0 ∧ p.parts = {1, 1} then 1 else 0

example : differential .bipartite twoSingles 0 (.ofMultiset {3}) = 2 ∧
    differential .unrestricted twoSingles 0 (.ofMultiset {3}) = 4 := by decide +kernel

-- A downstream degree-two monomial sees both ordered cuts, the unrestricted square term,
-- and the marked extension. None of the implementation's local names is needed by the client.
private def oneDouble : Layer ℕ 2 := fun r p => if r = 0 ∧ p.parts = {2} then 1 else 0

example : differential .bipartite oneDouble 0 (.ofMultiset {1, 2}) = 4 ∧
    differential .bipartite oneDouble 0 (.ofMultiset {3}) = 0 ∧
    differential .unrestricted oneDouble 0 (.ofMultiset {3}) = 4 ∧
    differential .bipartite oneDouble 1 (.ofMultiset {3}) = 2 := by decide +kernel

-- The instance selecting the operator family must also reduce across the module boundary.
example : decide (Family.unrestricted = Family.bipartite) = false ∧
    decide (Family.bipartite = Family.bipartite) = true := by decide +kernel

-- Check the ordinary x² coefficient, not its second derivative at zero.
example : profilesThree.map (coefficients ℚ .unrestricted 2 0) = [1, 3, 4] := by decide +kernel

example : profilesThree.map (coefficients ℚ .unrestricted 2 1) = [0, 3, 3] ∧
    profilesThree.map (coefficients ℚ .unrestricted 2 2) = [0, 0, 1] := by decide +kernel

-- All seven partitions, including the absent terms. The two three-part profiles both survive.
example : profilesFive.map (coefficients ℚ .bipartite 4 0) = [1, 0, 10, 5, 0, 0, 8] := by
  decide +kernel

/-! Directly enumerate matchings in the six-vertex test. The least remaining endpoint chooses
its partner; neither the order of edges nor the order of their endpoints gives another matching. -/

private abbrev Edges := List (ℕ × ℕ)

private def pairings : ℕ → List ℕ → List Edges
  | 0, vs => if vs.isEmpty then [[]] else []
  | _ + 1, [] => []
  | k + 1, x :: xs => xs.flatMap fun y => (pairings k (xs.erase y)).map ((x, y) :: ·)

private def mate (edges : Edges) (x : ℕ) : ℕ :=
  edges.foldr (fun e fallback => if x = e.1 then e.2 else if x = e.2 then e.1 else fallback) x

-- The alternating walk lists both endpoints at each step. Stop on returning to its start;
-- k=n suffices because the component has at most n edges of either color.
private def walk (a q : Edges) (start : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x =>
    let y := mate a x
    let z := mate q y
    x :: y :: (if z = start then [] else walk a q start k z)

private def profile (n : ℕ) (a q : Edges) : Multiset ℕ :=
  let step (acc : List ℕ × Multiset ℕ) (x : ℕ) :=
    if x ∈ acc.1 then acc else
      let vertices := walk a q x n x
      (vertices ++ acc.1, (vertices.length / 2) ::ₘ acc.2)
  ((List.range (2 * n)).foldl step ([], 0)).2

private def sixVertexCount (m : Family) (r : Fin 3) (p : Nat.Partition 3) : ℕ :=
  let a : Edges := [(0, 1), (2, 3), (4, 5)]
  let b : Edges := [(1, 2), (3, 4), (5, 0)]
  ((pairings 3 (List.range 6)).filter fun q =>
    (m == .unrestricted || q.all (fun e => e.1 % 2 != e.2 % 2)) &&
    (profile 3 b q).card == r.val + 1 && profile 3 a q == p.parts).length

-- Compare complete coefficient tables, including zeros and all three powers of u.
private def agreesThree (m : Family) (r : Fin 3) : Prop :=
  profilesThree.map (coefficients ℚ m 2 r) =
    profilesThree.map (fun p => (sixVertexCount m r p : ℚ))

example : ∀ r : Fin 3, agreesThree .unrestricted r ∧ agreesThree .bipartite r := by
  unfold agreesThree
  decide +kernel

-- On a singleton the independent bipartite count has one bijection and one component.
example : ∑ p : Nat.Partition 1, bipartiteCount 0 p = 1 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} :=
    Finset.ext fun σ => ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim σ 1),
      fun _ => Finset.mem_univ σ⟩
  have hrot : finRotate 1 * (1 : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
  have hparts : (1 : Equiv.Perm (Fin 1)).partition.parts.card = 1 := by
    simp [Equiv.Perm.parts_partition]
  calc
    _ = (if 1 = (0 : Fin 1).val + 1 then 1 else 0) := by
      rw [sum_bipartiteCount, hu, Finset.sum_singleton, hrot, hparts]
    _ = 1 := ite_eq_left (by decide : (1 : ℕ) = (0 : Fin 1).val + 1)

#print axioms existsUnique_solution
#print axioms coeff_cyclePolynomial
#print axioms coeff_bipartite_cyclePolynomial

end MatchingProfilesTest
