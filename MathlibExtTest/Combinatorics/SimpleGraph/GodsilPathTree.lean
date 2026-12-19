/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.GodsilPathTree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open SimpleGraph SimpleGraph.GodsilPathTree Finset Polynomial

private abbrev triangle := completeGraph (Fin 3)

-- The five rooted paths in order along the path graph P₅. In particular the two
-- paths ending at vertex 1 are distinct. The trivial path is in the middle.
private def word : Fin 5 → List (Fin 3) := ![[0, 1, 2], [0, 1], [0], [0, 2], [0, 2, 1]]
private def vtx (i : Fin 5) : ↥(vertices triangle 0) := by
  refine ⟨⟨word i, ?_⟩, (mem_vertices ..).mpr ?_⟩
  · fin_cases i <;> decide +kernel
  · fin_cases i <;> decide +kernel
private theorem onto : Function.Surjective vtx := by
  rintro ⟨⟨l, nd⟩, m⟩; have h := ((mem_vertices ..).mp m).1
  have bound := nd.length_le_card; change l.length ≤ 3 at bound
  rcases l with _ | ⟨x, l⟩; · contradiction
  change some x = some 0 at h; obtain rfl := Option.some.inj h
  rcases l with _ | ⟨y, l⟩; · exact ⟨2, rfl⟩
  rcases l with _ | ⟨z, l⟩
  · fin_cases y <;> first | exact ⟨1, rfl⟩ | exact ⟨3, rfl⟩ | exact (by simp at nd)
  cases l with
  | nil =>
    fin_cases y <;> fin_cases z <;>
      first | exact ⟨0, rfl⟩ | exact ⟨4, rfl⟩ | exfalso; simp [List.nodup_cons] at nd
  | cons a l => simp at bound; omega
private noncomputable def triangleIso : pathGraph 5 ≃g tree triangle 0 := by
  have inj : Function.Injective vtx := by
    intro i j eq; have e : word i = word j := congrArg (fun v => v.val.val) eq
    exact (by decide +kernel : ∀ i j : Fin 5, word i = word j → i = j) i j e
  refine ⟨Equiv.ofBijective vtx ⟨inj, onto⟩, ?_⟩
  intro i j; rw [tree_adj]; change ((∃ x, word j = word i ++ [x]) ∨ ∃ x, word i = word j ++ [x]) ↔ _
  exact (by decide +kernel : ∀ i j : Fin 5,
    ((∃ x, word j = word i ++ [x]) ∨ ∃ x, word i = word j ++ [x]) ↔ (pathGraph 5).Adj i j) i j

example : Fintype.card ↥(vertices triangle 0) = 5 :=
    (Fintype.card_congr triangleIso.toEquiv).symm

-- At 2 the five-path polynomial has value 6, not the triangle's adjacency value.
-- Deleting its middle leaves two copies of K₂, with value 3² = 9. At 1 both
-- polynomials vanish: the denominator-free evaluator is still valid there.
example : evalPair triangle 2 3 (univ.erase 0) 0 = (6, 9) := by decide +kernel
example : evalPair triangle 1 3 (univ.erase 0) 0 = (0, 0) := by decide +kernel
open Classical in
example : (((tree triangle 0).adjMatrix ℤ).charpoly.eval 2,
    ((forest triangle 0).adjMatrix ℤ).charpoly.eval 2) = (6, 9) := by
  rw [← evalPair_correct]
  exact (by decide +kernel : evalPair triangle 2 3 (univ.erase 0) 0 = (6, 9))

-- With a disconnected graph the identity holds but divisibility need not. For two
-- isolated vertices, the rooted path tree has a single vertex, not two.
private abbrev isolated := (⊥ : SimpleGraph (Fin 2))
private theorem lone (p : ↥(vertices isolated 0)) : p = root isolated 0 := by
  obtain ⟨⟨l, nd⟩, m⟩ := p; have ⟨h, chain⟩ := (mem_vertices ..).mp m
  cases l with
  | nil => contradiction
  | cons u l =>
    change some u = some 0 at h; obtain rfl := Option.some.inj h
    cases l with
    | nil => rfl
    | cons v l => exact ((List.isChain_cons_cons.mp chain).1 : False).elim
open Classical in
example : ¬isolated.matchingPolynomial ∣ ((tree isolated 0).adjMatrix ℤ).charpoly := by
  let _ : Subsingleton ↥(vertices isolated 0) := ⟨fun p q => (lone p).trans (lone q).symm⟩
  let _ : Nonempty ↥(vertices isolated 0) := ⟨root isolated 0⟩
  intro dvd; have le := natDegree_le_of_dvd dvd (Matrix.charpoly_monic _).ne_zero
  have one : Fintype.card ↥(vertices isolated 0) = 1 := Fintype.card_eq_one_iff.mpr ⟨_, lone⟩
  rw [natDegree_matchingPolynomial, Matrix.charpoly_natDegree_eq_dim, one] at le
  exact (by decide : ¬2 ≤ 1) le

-- For C₃ the common factor has degree 5−3=2, including multiplicity; this does
-- not follow just from containment of the sets of matching roots.
open Classical in
example : ∃ q : ℤ[X], q.natDegree = 2 ∧
    ((tree triangle 0).adjMatrix ℤ).charpoly = triangle.matchingPolynomial * q := by
  have con : triangle.Connected := by
    refine ⟨fun u v => ?_⟩; by_cases eq : u = v
    · exact eq ▸ Reachable.refl _
    · exact (show triangle.Adj u v from eq).reachable
  obtain ⟨q, ⟨mon, eq, _⟩, _⟩ := common_quotient triangle con 0
  have deg := congrArg natDegree eq
  rw [Matrix.charpoly_natDegree_eq_dim, natDegree_mul triangle.matchingPolynomial_monic.ne_zero
    mon.ne_zero, natDegree_matchingPolynomial] at deg
  have size : Fintype.card ↥(vertices triangle 0) = 5 :=
    (Fintype.card_congr triangleIso.toEquiv).symm
  rw [size, Fintype.card_fin] at deg; exact ⟨q, by omega, eq⟩
