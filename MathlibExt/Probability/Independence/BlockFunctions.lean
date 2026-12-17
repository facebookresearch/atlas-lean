/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import MathlibExt.Probability.Independence.SequenceConsequences

/-! # Measurable functions of independent blocks -/

public section

open MeasureTheory MeasurableSpace

namespace ProbabilityTheory

/-- **Measurable functions of disjoint blocks preserve mutual independence.** Let the real random
variables $X_{ij}$, with $1\le i\le n$ and $1\le j\le m(i)$, be mutually independent on a
probability space. For each $i$, choose a Borel measurable function $f_i:\mathbb R^{m(i)}\to
\mathbb R$. Then the $n$ random variables $f_i(X_{i1},\ldots,X_{i,m(i)})$ are mutually independent.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[§2.1, Theorem 2.1.10, p. 47](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=55). -/
theorem iIndepFun_block_functions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {m : Fin n → ℕ} {X : (i : Fin n) → Fin (m i) → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun ij : (i : Fin n) × Fin (m i) ↦ X ij.1 ij.2) P)
    (f : (i : Fin n) → (Fin (m i) → ℝ) → ℝ) (hf : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω ↦ f i (fun j ↦ X i j ω)) P := by
  apply iIndepFun.comp (f := fun i ω j ↦ X i j ω) (g := f) _ hf
  let B (i : Fin n) := {p : (i : Fin n) × Fin (m i) | p.1 = i}
  have hB : Pairwise (Function.onFun Disjoint B) := by
    intro i k h; exact Set.disjoint_left.mpr fun x hi hk ↦ h (hi.symm.trans hk)
  rw [iIndepFun_iff_iIndep] at hind ⊢
  have h := CDIS.iIndep_biSup_of_pairwise_disjoint (fun ij ↦ (hX ij.1 ij.2).comap_le) hind hB
  apply iIndep_of_iIndep_of_le h
  intro i
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun j ↦ ?_
  let ij : (k : Fin n) × Fin (m k) := ⟨i, j⟩
  exact le_iSup_of_le ij (le_iSup_of_le (show ij ∈ B i from rfl) le_rfl)

end ProbabilityTheory
