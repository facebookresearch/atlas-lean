/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.BirthDeathMoran
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for the birth-death Moran process with node-dependent fitness

* The complete graph on two vertices, with fitness values `a 0`, `a 1` of a mutant and `b 0`,
  `b 1` of a resident. From the single mutant at `0`, the mutant is chosen to reproduce with
  probability `a 0 / (a 0 + b 1)` and its offspring replaces the resident at `1`; otherwise the
  resident's offspring replaces the mutant. So a single mutant at `0` fixes with probability
  `a 0 / (a 0 + b 1)`, and one at `1` with probability `a 1 / (a 1 + b 0)`; the fitness of each
  type depends on its vertex. Both follow from the uniqueness of the solution of the first-step
  equations, `fixationProbFrom_eq_of_harmonic`.
* A single vertex has no neighbour: its offspring replaces it, so the transition matrix is the
  identity and a single mutant has fixed already, with fixation probability `1`.
-/

namespace DomainsTest.Biology.Ecology.BirthDeathMoran

open Finset Domains.Biology.Ecology.BirthDeathMoran
open Domains.Biology.Ecology.DeathBirthMoran (replace)

/-! ### Two vertices -/

-- The complete graph on two vertices.
private abbrev twoVertices : SimpleGraph (Fin 2) := ⊤

private theorem dispersal_twoVertices (u v : Fin 2) :
    dispersal twoVertices u v = if u = v then 0 else 1 := by
  by_cases h : u = v <;> simp [dispersal, h]

-- The mutant sets other than `∅` and `univ` are the two singletons.
private theorem transient_twoVertices (S : Finset (Fin 2)) (h0 : S ≠ ∅) (h1 : S ≠ univ) :
    S = {0} ∨ S = {1} := by
  revert S
  decide

-- The candidate solution of the first-step equations.
private noncomputable def twoVerticesSolution (a b : Fin 2 → ℝ) (S : Finset (Fin 2)) : ℝ :=
  if S = ∅ then 0 else if S = univ then 1 else if S = {0} then a 0 / (a 0 + b 1)
  else a 1 / (a 1 + b 0)

private theorem twoVertices_harmonic (a b : Fin 2 → ℝ) (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v)
    (S : Finset (Fin 2)) (h0 : S ≠ ∅) (h1 : S ≠ univ) :
    twoVerticesSolution a b S =
      ∑ T, transitionMatrix twoVertices a b S T * twoVerticesSolution a b T := by
  have h01 : a 0 + b 1 ≠ 0 := (add_pos (ha 0) (hb 1)).ne'
  have h10 : a 1 + b 0 ≠ 0 := (add_pos (ha 1) (hb 0)).ne'
  have e0 : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have e1 : (insert (1 : Fin 2) {0} : Finset (Fin 2)) = univ := by decide
  have e2 : (insert (0 : Fin 2) {1} : Finset (Fin 2)) = univ := by decide
  have e3 : ({0} : Finset (Fin 2)) ≠ univ := by decide
  have e4 : ({1} : Finset (Fin 2)) ≠ univ := by decide
  have e5 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  rw [sum_transitionMatrix_mul]
  rcases transient_twoVertices S h0 h1 with rfl | rfl
  · simp [Fin.sum_univ_two, dispersal_twoVertices, fitness, replace, twoVerticesSolution, e0, e1,
      e3]
  · simp [Fin.sum_univ_two, dispersal_twoVertices, fitness, replace, twoVerticesSolution, e0, e2,
      e4, e5, add_comm (b 0)]

-- A single mutant at `0` fixes with probability `a 0 / (a 0 + b 1)`.
example (a b : Fin 2 → ℝ) (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) :
    fixationProbFrom twoVertices a b {0} = a 0 / (a 0 + b 1) := by
  have e0 : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  rw [fixationProbFrom_eq_of_harmonic SimpleGraph.connected_top ha hb
    (φ := twoVerticesSolution a b) (by simp [twoVerticesSolution])
    (by simp [twoVerticesSolution, e0]) (twoVertices_harmonic a b ha hb)]
  have : ({0} : Finset (Fin 2)) ≠ univ := by decide
  simp [twoVerticesSolution, this]

-- The fixation probability of a uniformly placed single mutant averages the two.
example (a b : Fin 2 → ℝ) (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) :
    fixationProb twoVertices a b = (a 0 / (a 0 + b 1) + a 1 / (a 1 + b 0)) / 2 := by
  have e0 : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have e3 : ({0} : Finset (Fin 2)) ≠ univ := by decide
  have e4 : ({1} : Finset (Fin 2)) ≠ univ := by decide
  have e5 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  simp only [fixationProb, Fin.sum_univ_two, Fintype.card_fin,
    fixationProbFrom_eq_of_harmonic SimpleGraph.connected_top ha hb
      (φ := twoVerticesSolution a b) (by simp [twoVerticesSolution])
      (by simp [twoVerticesSolution, e0]) (twoVertices_harmonic a b ha hb)]
  simp [twoVerticesSolution, e3, e4, e5]

-- With constant fitness `r` for mutants and `1` for residents this is `r / (r + 1)`.
example (r : ℝ) (hr : 0 < r) :
    fixationProb twoVertices (fun _ => r) (fun _ => 1) = r / (r + 1) := by
  have e0 : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have e3 : ({0} : Finset (Fin 2)) ≠ univ := by decide
  have e4 : ({1} : Finset (Fin 2)) ≠ univ := by decide
  have e5 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  simp only [fixationProb, Fin.sum_univ_two, Fintype.card_fin,
    fixationProbFrom_eq_of_harmonic SimpleGraph.connected_top (fun _ => hr) (fun _ => one_pos)
      (φ := twoVerticesSolution (fun _ => r) (fun _ => 1)) (by simp [twoVerticesSolution])
      (by simp [twoVerticesSolution, e0])
      (twoVertices_harmonic _ _ (fun _ => hr) (fun _ => one_pos))]
  simp [twoVerticesSolution, e3, e4, e5]

/-! ### A single vertex -/

-- The graph on one vertex.
private abbrev oneVertex : SimpleGraph (Fin 1) := ⊥

-- Its only vertex has no neighbour, so its offspring replaces it.
example : dispersal oneVertex 0 0 = 1 := by
  simp [dispersal]

-- A single mutant has fixed already.
example (a b : Fin 1 → ℝ) (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) :
    fixationProb oneVertex a b = 1 := by
  have hu : ({0} : Finset (Fin 1)) = univ := by decide
  rw [fixationProb, Fin.sum_univ_one, hu, fixationProbFrom_univ ha hb, Fintype.card_fin]
  norm_num

-- The transition matrix is the identity.
example (a b : Fin 1 → ℝ) (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) (S : Finset (Fin 1)) :
    transitionMatrix oneVertex a b S S = 1 := by
  have h := sum_transitionMatrix_mul_of_forall (G := oneVertex) ha hb S
    (g := fun T => if T = S then 1 else 0) (c := 1) fun u v => by
      have huv : u = v := Subsingleton.elim u v
      subst huv
      by_cases hu : u ∈ S
      · simp [replace, hu]
      · simp [replace, hu]
  simpa using h

end DomainsTest.Biology.Ecology.BirthDeathMoran
