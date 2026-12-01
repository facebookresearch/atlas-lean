/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import OpenConjectures.Algebra.Mathoverflow21003.Statement
import OpenConjectures.Combinatorics.ProjectivePlanePrimePower.Statement
import OpenConjectures.GroupTheory.LeinsterGroup.Helper.Basic
import OpenConjectures.GroupTheory.LeinsterGroup.Statement
import OpenConjectures.NumberTheory.ErdosMoserEquation.Statement
import OpenConjectures.Analysis.FlintHillsSeriesConvergence.Statement
import OpenConjectures.Combinatorics.CompleteBipartiteExtremalLowerBound.Statement
import OpenConjectures.Combinatorics.DenseOctahedronFreeIndependence.Statement
import OpenConjectures.Combinatorics.EvenCycleExtremalLowerBound.Statement
import OpenConjectures.NumberTheory.AndricaPrimeGapConjecture.Statement
import OpenConjectures.Combinatorics.CernyResetWordBound.Statement
import OpenConjectures.Combinatorics.NonzeroLogAdditiveRepresentationLimit.Statement
import OpenConjectures.GraphTheory.DiagonalRamseyNormalizedDivergence.Statement

open Filter

universe u v

namespace MappedSourceInterfaces

/-! FlintHillsSeriesConvergence: the source writes `((n + 1 : ℕ) : ℝ)` (cast of
`n + 1`); upstream `((n + 1) : ℝ)` and `Real.sin (n + 1)` elaborate to `↑n + 1`.
Propositional, by `Nat.cast_add` and `Nat.cast_one`. -/
example : OpenConjectures.Analysis.FlintHillsSeriesConvergence.conjecture ↔
    Summable (fun n : ℕ => 1 / ((((n + 1) : ℝ)^3) * (Real.sin (n + 1)^2))) := by
  simp only [OpenConjectures.Analysis.FlintHillsSeriesConvergence.conjecture,
    Nat.cast_add, Nat.cast_one]

/-! CompleteBipartiteExtremalLowerBound: `Real.rpow x y` versus `x ^ y`, and an
implicit versus explicit coercion of the right-hand side. -/
open SimpleGraph in
example : OpenConjectures.Combinatorics.CompleteBipartiteExtremalLowerBound.conjecture ↔
    ∀ r : ℕ, 2 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
  simp only [OpenConjectures.Combinatorics.CompleteBipartiteExtremalLowerBound.conjecture,
    Real.rpow_eq_pow]

/-! DenseOctahedronFreeIndependence: explicit casts where upstream relies on
coercion insertion; both use classical decidability for `edgeFinset`. -/
open scoped Classical in
example : OpenConjectures.Combinatorics.DenseOctahedronFreeIndependence.conjecture ↔
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      OpenConjectures.Combinatorics.DenseOctahedronFreeIndependence.octahedron.Free G →
      δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card → c * n ≤ (G.indepNum : ℝ) :=
  Iff.rfl

/-! EvenCycleExtremalLowerBound: `∃ c > (0 : ℝ)` versus `∃ c : ℝ, 0 < c ∧`,
`Real.rpow` versus `^`, theorem binders versus `∀ … →`. -/
example : OpenConjectures.Combinatorics.EvenCycleExtremalLowerBound.conjecture ↔
    ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ) := by
  simp only [OpenConjectures.Combinatorics.EvenCycleExtremalLowerBound.conjecture,
    Real.rpow_eq_pow, gt_iff_lt]

/-! AndricaPrimeGapConjecture: explicit `((… : ℕ) : ℝ)` casts, theorem binder
`(n : ℕ)` versus `∀ k : ℕ`.  Definitional. -/
example : OpenConjectures.NumberTheory.AndricaPrimeGapConjecture.conjecture ↔
    ∀ n : ℕ, Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 :=
  Iff.rfl

/-! CernyResetWordBound: the upstream `DFA.IsSynchronizingWord` and
`DFA.IsSynchronizing` bodies, used with dot notation upstream and as functions
in the source.  Definitional. -/
section Cerny
open OpenConjectures.Combinatorics.CernyResetWordBound

example {α σ : Type*} (M : DFA α σ) (w : List α) :
    IsSynchronizingWord M w ↔ ∃ p : σ, ∀ q : σ, M.evalFrom q w = p :=
  Iff.rfl

example {α σ : Type*} (M : DFA α σ) :
    IsSynchronizing M ↔ ∃ w : List α, IsSynchronizingWord M w :=
  Iff.rfl

example : conjecture.{u, v} ↔
    ∀ {α : Type u} {σ : Type v} [Fintype σ] (M : DFA α σ) (_hM : IsSynchronizing M),
      ∃ w : List α, IsSynchronizingWord M w ∧ w.length ≤ (Fintype.card σ - 1)^2 :=
  Iff.rfl
end Cerny

/-! NonzeroLogAdditiveRepresentationLimit: upstream `sumRep A n` is replaced by
`AdditiveCombinatorics.orderedRepresentationCount A n`.  Upstream proves
`sumRep A n = ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card`
(lemma `sumRep_def` in the cited upstream revision); this probe checks that the
replacement is that same filter count, and that the statement is unchanged
otherwise. -/
open scoped Classical in
example (A : Set ℕ) (n : ℕ) :
    AdditiveCombinatorics.orderedRepresentationCount A n =
      ((Finset.antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A)).card :=
  rfl

open scoped Classical in
example : OpenConjectures.Combinatorics.NonzeroLogAdditiveRepresentationLimit.conjecture ↔
    ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun n : ℕ =>
        (((Finset.antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) /
          Real.log n) atTop (nhds c) :=
  Iff.rfl

/-! DiagonalRamseyNormalizedDivergence: upstream `SimpleGraph.diagonalRamsey k`
unfolds to `classicalRamsey k k = graphRamsey (completeGraph (Fin k))
(completeGraph (Fin k))`, i.e. the infimum below; the source's
`SimpleGraph.graphRamsey k k` is checked against that unfolded body, then the
statement against upstream with `Real.rpow` written as `^`. -/
open SimpleGraph in
example (k : ℕ) : SimpleGraph.graphRamsey k k =
    sInf {n : ℕ | ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ} :=
  rfl

example : OpenConjectures.GraphTheory.DiagonalRamseyNormalizedDivergence.conjecture ↔
    Tendsto (fun k : ℕ => (SimpleGraph.graphRamsey k k : ℝ) /
      ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))) atTop atTop := by
  simp only [OpenConjectures.GraphTheory.DiagonalRamseyNormalizedDivergence.conjecture,
    Real.rpow_eq_pow]

end MappedSourceInterfaces

namespace MappedSourceInterfaces
open OpenConjectures.Algebra OpenConjectures.Combinatorics
open OpenConjectures.GroupTheory OpenConjectures.NumberTheory

#check (Mathoverflow21003.polyBijectionQQ : Prop)
#check (ProjectivePlanePrimePower.conjecture : Prop)
#check LeinsterGroup.IsLeinster
#check (LeinsterGroup.infinitely_many_leinster_groups : Prop)
#check (ErdosMoserEquation.conjecture : Prop)

example : ErdosMoserEquation.powerSum 1 3 = 3 := by decide
example : ErdosMoserEquation.powerSum 2 4 = 14 := by decide
example : ErdosMoserEquation.powerSum 1 0 = 0 := by decide

example (M : DFA Unit Unit) : CernyResetWordBound.IsSynchronizingWord M [] :=
  ⟨(), fun _ => Subsingleton.elim _ _⟩
example (M : DFA Unit Bool) : ¬ CernyResetWordBound.IsSynchronizingWord M [] := by
  rintro ⟨p, h⟩
  have impossible : (false : Bool) = true := (h false).trans (h true).symm
  cases impossible

example : ¬ LeinsterGroup.IsLeinster PUnit.{1} := by
  let _ : Unique {H : Subgroup PUnit.{1} // H.Normal} :=
    { default := ⟨⊥, inferInstance⟩
      uniq := fun _ => Subsingleton.elim _ _ }
  simp [LeinsterGroup.IsLeinster]

#check_failure (show Mathoverflow21003.polyBijectionQQ from Mathoverflow21003.polyBijectionQQ)
#check_failure (show ErdosMoserEquation.conjecture from ErdosMoserEquation.conjecture)
end MappedSourceInterfaces
