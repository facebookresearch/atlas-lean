/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SingleInputUpstreamControllability

/-! Tests for `Domains.Biology.Dynamics.SingleInputUpstreamControllability`, through
`singleInput_upstreamStructuralControllability`.

* A star network `0 → 1`, `0 → 2` with nodal orders `(2, 1, 1)` and numerator degrees
  `(1, 1, 0)`, so node `1` is biproper and has a feedthrough: `{0}` is a minimum upstream set,
  the input attached to node `0` admits a controllable realization, and one is the least number
  of inputs. In particular no input matrix without columns admits a controllable realization.
* Necessity on the star: every controllable input matrix drives the source node `0` directly, so
  an input attached to node `1` alone, or to the downstream nodes `1` and `2`, admits no
  controllable realization.
* A two-node cycle `0 ⇄ 1` with a biproper third-order node: the set `{1}` is a minimum upstream
  set although node `1` is not a source, and the input attached to node `1` admits a controllable
  realization.
-/

open WantedExt.Biology.SingleInputUpstreamControllabilityWanted

namespace DomainsTest.Biology.Dynamics.SingleInputUpstreamControllability

/-- An upstream singleton is a minimum upstream set. -/
theorem isMinimum_singleton {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (d : Fin N)
    (h : IsUpstreamSet A ↑({d} : Finset (Fin N))) : IsMinimumUpstreamSet A {d} := by
  refine ⟨h, fun E hE => ?_⟩
  obtain ⟨e, he, -⟩ := hE d
  rw [Finset.card_singleton]
  exact Finset.card_pos.2 ⟨e, he⟩

/-! ### A star network -/

/-- Star network: node `0` feeds nodes `1` and `2`. -/
def starA : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 1, 0, 0]

/-- Nodal orders of the star network. -/
def starDeg : Fin 3 → ℕ := ![2, 1, 1]

/-- Numerator degrees of the star network; node `1` is biproper. -/
def starNum : Fin 3 → ℕ := ![1, 1, 0]

theorem starA_row_zero (k : Fin 3) : starA 0 k = 0 := by
  fin_cases k <;> simp [starA]

theorem star_upstream : IsUpstreamSet starA ↑({0} : Finset (Fin 3)) := by
  intro j
  refine ⟨0, Finset.mem_coe.2 (Finset.mem_singleton_self 0), ?_⟩
  fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by simp [starA])
  · exact Relation.ReflTransGen.single (by simp [starA])

theorem star_main :
    HasNodalControllableRealization starA starDeg starNum
      (fun i (_ : Fin 1) => if i ∈ ({0} : Finset (Fin 3)) then 1 else 0) ∧
      IsLeast {P : ℕ | ∃ B : Matrix (Fin 3) (Fin P) ℝ,
        HasNodalControllableRealization starA starDeg starNum B} 1 ∧
      (∀ (P : ℕ) (B : Matrix (Fin 3) (Fin P) ℝ),
        HasNodalControllableRealization starA starDeg starNum B →
          IsUpstreamSet starA {i | ∃ j, B i j ≠ 0}) :=
  singleInput_upstreamStructuralControllability (by norm_num) starA starDeg starNum (by decide)
    (by decide) {0} (isMinimum_singleton _ _ star_upstream)

/-- The input attached to the minimum upstream set `{0}` admits a controllable realization. -/
example : HasNodalControllableRealization starA starDeg starNum
    (fun i (_ : Fin 1) => if i ∈ ({0} : Finset (Fin 3)) then 1 else 0) :=
  star_main.1

/-- One is the least number of inputs for the star network. -/
example : IsLeast {P : ℕ | ∃ B : Matrix (Fin 3) (Fin P) ℝ,
    HasNodalControllableRealization starA starDeg starNum B} 1 :=
  star_main.2.1

/-- No input matrix without columns admits a controllable realization. -/
example : ¬ ∃ B : Matrix (Fin 3) (Fin 0) ℝ,
    HasNodalControllableRealization starA starDeg starNum B := by
  intro h
  have := star_main.2.1.2 h
  omega

/-- Every controllable input matrix drives the source node `0` directly. -/
theorem star_source_driven (P : ℕ) (B : Matrix (Fin 3) (Fin P) ℝ)
    (hB : HasNodalControllableRealization starA starDeg starNum B) : ∃ j, B 0 j ≠ 0 := by
  obtain ⟨d, hd, hpath⟩ := star_main.2.2 P B hB 0
  rcases hpath.cases_tail with rfl | ⟨b, -, hb⟩
  · exact hd
  · exact absurd (starA_row_zero b) hb

/-- An input attached to node `1` alone admits no controllable realization. -/
example : ¬ HasNodalControllableRealization starA starDeg starNum
    (fun i (_ : Fin 1) => if i = 1 then 1 else 0) := by
  intro h
  obtain ⟨j, hj⟩ := star_source_driven 1 _ h
  exact hj (by simp)

/-- Two inputs at the downstream nodes `1` and `2` have no controllable realization. -/
example : ¬ HasNodalControllableRealization starA starDeg starNum
    (fun i (j : Fin 2) => if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) := by
  intro h
  obtain ⟨j, hj⟩ := star_source_driven 2 _ h
  exact hj (by simp)

/-! ### A two-node cycle -/

/-- Two-node cycle `0 ⇄ 1`. -/
def cycA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Nodal orders of the cycle. -/
def cycDeg : Fin 2 → ℕ := ![3, 1]

/-- Numerator degrees of the cycle; node `0` is biproper of order three. -/
def cycNum : Fin 2 → ℕ := ![3, 0]

theorem cyc_upstream : IsUpstreamSet cycA ↑({1} : Finset (Fin 2)) := by
  intro j
  refine ⟨1, Finset.mem_coe.2 (Finset.mem_singleton_self 1), ?_⟩
  fin_cases j
  · exact Relation.ReflTransGen.single (by simp [cycA])
  · exact Relation.ReflTransGen.refl

theorem cyc_main :
    HasNodalControllableRealization cycA cycDeg cycNum
      (fun i (_ : Fin 1) => if i ∈ ({1} : Finset (Fin 2)) then 1 else 0) ∧
      IsLeast {P : ℕ | ∃ B : Matrix (Fin 2) (Fin P) ℝ,
        HasNodalControllableRealization cycA cycDeg cycNum B} 1 ∧
      (∀ (P : ℕ) (B : Matrix (Fin 2) (Fin P) ℝ),
        HasNodalControllableRealization cycA cycDeg cycNum B →
          IsUpstreamSet cycA {i | ∃ j, B i j ≠ 0}) :=
  singleInput_upstreamStructuralControllability (by norm_num) cycA cycDeg cycNum (by decide)
    (by decide) {1} (isMinimum_singleton _ _ cyc_upstream)

/-- The input attached to the non-source node `1` admits a controllable realization. -/
example : HasNodalControllableRealization cycA cycDeg cycNum
    (fun i (_ : Fin 1) => if i ∈ ({1} : Finset (Fin 2)) then 1 else 0) :=
  cyc_main.1

/-- One is the least number of inputs for the cycle. -/
example : IsLeast {P : ℕ | ∃ B : Matrix (Fin 2) (Fin P) ℝ,
    HasNodalControllableRealization cycA cycDeg cycNum B} 1 :=
  cyc_main.2.1

/-- Every controllable input matrix of the cycle drives an upstream set, hence some node. -/
example (P : ℕ) (B : Matrix (Fin 2) (Fin P) ℝ)
    (hB : HasNodalControllableRealization cycA cycDeg cycNum B) : ∃ i j, B i j ≠ 0 := by
  obtain ⟨d, ⟨j, hj⟩, -⟩ := cyc_main.2.2 P B hB 0
  exact ⟨d, j, hj⟩

end DomainsTest.Biology.Dynamics.SingleInputUpstreamControllability
