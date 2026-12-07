/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.VertexCover
public meta import CSLibExt.Algorithms.Lean.Approximation.VertexCover
public meta import Mathlib.Data.Finset.Sort

/-!
# Vertex cover 2-approximation tests

Executed fixtures check the returned cover and the one-unit-per-edge cost on paths, stars, a
triangle, repeated and reversed edges, and the empty list. The path on four vertices is the tight
case: the scan returns all four vertices while `{1, 2}` covers it. Concrete graphs instantiate the
public theorems with decided hypotheses.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM

private meta def check (label : String) (edges : List (Nat × Nat)) (expected : List Nat)
    (cost : Nat) : IO Unit := do
  let result := approxVertexCover edges
  let got := result.ret.sort (· ≤ ·)
  unless got == expected && result.time == cost do
    throw (IO.userError s!"{label}: got {got} with cost {result.time}")
  IO.println s!"{label}: {got}, cost {result.time}"

#eval check "no edges" [] [] 0
#eval check "single edge" [(3, 7)] [3, 7] 1
#eval check "path 0-1-2-3 (tight)" [(0, 1), (1, 2), (2, 3)] [0, 1, 2, 3] 3
#eval check "path, middle edge first" [(1, 2), (0, 1), (2, 3)] [1, 2] 3
#eval check "star centred at 0" [(0, 1), (0, 2), (0, 3)] [0, 1] 3
#eval check "triangle" [(0, 1), (1, 2), (2, 0)] [0, 1] 3
#eval check "repeated and reversed edges" [(0, 1), (1, 0), (0, 1), (2, 3)] [0, 1, 2, 3] 4
#eval check "two disjoint edges" [(0, 1), (2, 3)] [0, 1, 2, 3] 2

private def path4 : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 3)]

/-- The path `0 - 1 - 2 - 3` as a Mathlib simple graph. -/
private def path4Graph : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => (a, b) ∈ path4

private instance : DecidableRel path4Graph.Adj := fun a b => by
  unfold path4Graph SimpleGraph.fromRel; infer_instance

private theorem path4_sound : ∀ e ∈ path4, path4Graph.Adj e.1 e.2 := by decide

private theorem path4_complete :
    ∀ ⦃u v⦄, path4Graph.Adj u v → (u, v) ∈ path4 ∨ (v, u) ∈ path4 := by decide

example : (approxVertexCover path4).ret = Finset.univ := by decide

/-- The tight instance: `{1, 2}` is a cover of half the size of the returned one. -/
example : path4Graph.IsVertexCover ({1, 2} : Set (Fin 4)) := by
  intro u v h
  revert u v
  decide

example : path4Graph.IsVertexCover ↑(approxVertexCover path4).ret ∧
    ((approxVertexCover path4).ret.card : ℕ∞) ≤ 2 * path4Graph.vertexCoverNum :=
  approxVertexCover_two_approximation path4Graph path4 path4_sound path4_complete

example : ((approxVertexCover path4).ret.card : ℕ∞) ≤ 2 * ({1, 2} : Set (Fin 4)).encard :=
  card_approxVertexCover_le_two_mul path4Graph path4 path4_sound _
    (by intro u v h; revert u v; decide)

example : ∃ A : List (Fin 4 × Fin 4), A.Sublist path4 ∧ A.Pairwise VertexDisjoint ∧
    (∀ e ∈ path4, ∃ f ∈ A, e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) ∧
    (∀ x, x ∈ (approxVertexCover path4).ret ↔ ∃ e ∈ A, x = e.1 ∨ x = e.2) ∧
    (approxVertexCover path4).ret.card = 2 * A.length :=
  approxVertexCover_matching path4Graph path4 path4_sound

example : (approxVertexCover path4).time = 3 := by simp [path4]

universe u

example {V : Type u} [DecidableEq V] (edges : List (V × V)) :
    (approxVertexCover edges).time = edges.length := approxVertexCover_time edges

#print axioms approxVertexCover
#print axioms approxVertexCover_time
#print axioms approxVertexCover_covers
#print axioms approxVertexCover_isVertexCover
/-- `m` vertex-disjoint pairs `(2i, 2i + 1)`, for `k ≤ i < k + m`. -/
private def disjointPairs (k m : ℕ) : List (ℕ × ℕ) :=
  (List.range' k m).map fun i => (2 * i, 2 * i + 1)

/-- Starting from the cover `{0, …, 2k − 1}`, the scan takes every one of the disjoint pairs and
returns `{0, …, 2(k + m) − 1}`. -/
private theorem scan_disjointPairs (m : ℕ) :
    ∀ k, (vertexCoverScan (Finset.range (2 * k)) (disjointPairs k m)).ret =
      Finset.range (2 * (k + m)) := by
  induction m with
  | zero => intro k; simp [disjointPairs, vertexCoverScan]
  | succ m ih =>
    intro k
    have hcons : disjointPairs k (m + 1) = (2 * k, 2 * k + 1) :: disjointPairs (k + 1) m := by
      simp [disjointPairs, List.range'_succ]
    rw [hcons]
    have hstep : (vertexCoverScan (Finset.range (2 * k))
        ((2 * k, 2 * k + 1) :: disjointPairs (k + 1) m)).ret =
        (vertexCoverScan (insert (2 * k) (insert (2 * k + 1) (Finset.range (2 * k))))
          (disjointPairs (k + 1) m)).ret := by
      simp [vertexCoverScan]
    rw [hstep]
    have hins : insert (2 * k) (insert (2 * k + 1) (Finset.range (2 * k))) =
        Finset.range (2 * (k + 1)) := by
      ext x; simp; omega
    rw [hins, ih (k + 1)]
    congr 2; omega

/-- The factor 2 is attained on every number `m` of disjoint edges, not only on the path: the scan
returns `2m` vertices, the even endpoints form a cover of `m` vertices, every cover has at least
`m`, the scan's cover leaves no vertex out, and the `m` even endpoints are pairwise non-adjacent. -/
example (m : ℕ) :
    (approxVertexCover (disjointPairs 0 m)).ret.card = 2 * m ∧
      (∀ e ∈ disjointPairs 0 m, e.1 ∈ (Finset.range m).image (2 * ·) ∨
        e.2 ∈ (Finset.range m).image (2 * ·)) ∧
      ((Finset.range m).image (2 * ·)).card = m ∧
      (∀ S : Finset ℕ, (∀ e ∈ disjointPairs 0 m, e.1 ∈ S ∨ e.2 ∈ S) → m ≤ S.card) ∧
      Finset.range (2 * m) \ (approxVertexCover (disjointPairs 0 m)).ret = ∅ ∧
      (∀ e ∈ disjointPairs 0 m, ¬ (e.1 ∈ (Finset.range m).image (2 * ·) ∧
        e.2 ∈ (Finset.range m).image (2 * ·))) := by
  have hscan : (approxVertexCover (disjointPairs 0 m)).ret = Finset.range (2 * m) := by
    have := scan_disjointPairs m 0
    simpa [approxVertexCover] using this
  have hmem : ∀ e, e ∈ disjointPairs 0 m ↔ ∃ i < m, e = (2 * i, 2 * i + 1) := by
    intro e; simp [disjointPairs, List.mem_map, List.mem_range', eq_comm]
  refine ⟨by simp [hscan], ?_, ?_, ?_, by simp [hscan], ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := (hmem e).1 he
    left; simp only [Finset.mem_image, Finset.mem_range]; exact ⟨i, hi, rfl⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  · intro S hS
    have hcov : ∀ i ∈ Finset.range m, 2 * i ∈ S ∨ 2 * i + 1 ∈ S := fun i hi =>
      hS _ ((hmem _).2 ⟨i, Finset.mem_range.1 hi, rfl⟩)
    classical
    let g : ℕ → ℕ := fun i => if 2 * i ∈ S then 2 * i else 2 * i + 1
    have hg : ∀ i ∈ Finset.range m, g i ∈ S := by
      intro i hi; by_cases h : 2 * i ∈ S
      · simp [g, h]
      · simp only [g, h, ite_false]; exact (hcov i hi).resolve_left h
    have hinj : Set.InjOn g (Finset.range m) := by
      intro a _ b _ hab
      have ha : g a / 2 = a := by by_cases h : 2 * a ∈ S <;> simp [g, h]; omega
      have hb : g b / 2 = b := by by_cases h : 2 * b ∈ S <;> simp [g, h]; omega
      rw [← ha, ← hb, hab]
    simpa using Finset.card_le_card_of_injOn g hg hinj
  · intro e he ⟨_, h2⟩
    obtain ⟨i, _, rfl⟩ := (hmem e).1 he
    simp at h2; omega

#print axioms card_approxVertexCover_le_two_mul
#print axioms approxVertexCover_two_approximation
#print axioms approxVertexCover_matching

end Cslib.Algorithms.Lean.TimeM
