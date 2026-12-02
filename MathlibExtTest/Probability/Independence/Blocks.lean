/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Independence.Blocks
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for events determined by blocks of independent events

Four independent events split into the blocks `{0, 1}` and `{2, 3}`: an intersection of the first
two and a union of the last two are independent. With singleton blocks the original family is
recovered. Vectors built from disjoint blocks of an independent sequence are independent, with the
other consequences of independence that the CDIS course lists (Probabilités IV, "Conséquences"),
and complements of independent events are independent (Probabilités I).
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory

namespace MathlibExtTest.Probability.Independence.Blocks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The block map `{0, 1} ↦ 0`, `{2, 3} ↦ 1`. -/
def halves (x : Fin 4) : Fin 2 := if (x : ℕ) < 2 then 0 else 1

/-- An intersection of the first two of four independent events is independent of a union of the
last two. -/
example {E : Fin 4 → Set Ω} (hE : ∀ x, MeasurableSet (E x)) (h : iIndepSet E μ) :
    μ ((E 0 ∩ E 1) ∩ (E 2 ∪ E 3)) = μ (E 0 ∩ E 1) * μ (E 2 ∪ E 3) := by
  have hmem (x : Fin 4) (i : Fin 2) (hx : halves x = i) :
      MeasurableSet[generateFrom (E '' (halves ⁻¹' {i}))] (E x) :=
    measurableSet_generateFrom ⟨x, hx, rfl⟩
  have hD : iIndepSet ![E 0 ∩ E 1, E 2 ∪ E 3] μ := by
    refine h.iIndepSet_of_measurableSet_generateFrom hE halves fun i => ?_
    fin_cases i
    · exact (hmem 0 0 rfl).inter (hmem 1 0 rfl)
    · exact (hmem 2 1 rfl).union (hmem 3 1 rfl)
  have := hD.meas_biInter Finset.univ
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at this
  convert this using 2
  ext ω
  simp [Fin.forall_fin_two]

/-- With singleton blocks, the events are the original independent events. -/
example {E : Fin 4 → Set Ω} (hE : ∀ x, MeasurableSet (E x)) (h : iIndepSet E μ) :
    iIndepSet E μ :=
  h.iIndepSet_of_measurableSet_generateFrom hE id fun i =>
    measurableSet_generateFrom ⟨i, rfl, rfl⟩

/-- Use (the CDIS course's consequences of the independence of a sequence, Probabilités IV,
"Conséquences"): if `(Xₙ)` is independent, so are every subsequence, the vectors built from
pairwise disjoint finite blocks of the `Xₙ`, and every sequence `(fₙ(Xₙ))` of Borel functions. -/
example [IsProbabilityMeasure μ] {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)]
    {X : ∀ n, Ω → β n} (hX : ∀ n, Measurable (X n)) (h : iIndepFun X μ)
    {γ : ℕ → Type*} [∀ n, MeasurableSpace (γ n)] {f : ∀ n, β n → γ n}
    (hf : ∀ n, Measurable (f n)) :
    (∀ φ : ℕ → ℕ, StrictMono φ → iIndepFun (fun k ↦ X (φ k)) μ) ∧
      (∀ S : ℕ → Finset ℕ, Pairwise (Function.onFun Disjoint S) →
        iIndepFun (fun k ω (i : S k) ↦ X i ω) μ) ∧
      iIndepFun (fun n ω ↦ f n (X n ω)) μ := by
  refine ⟨fun φ hφ ↦ h.precomp hφ.injective, fun S hS ↦ ?_, h.comp f hf⟩
  rw [iIndepFun_iff_iIndep] at h ⊢
  have hblock : ∀ k, MeasurableSpace.comap (fun ω (i : S k) ↦ X i ω) MeasurableSpace.pi =
      ⨆ i ∈ (S k : Set ℕ), MeasurableSpace.comap (X i) inferInstance := by
    intro k
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact iSup_subtype' (p := fun i ↦ i ∈ (S k : Set ℕ))
      (f := fun i _ ↦ MeasurableSpace.comap (X i) inferInstance) |>.symm
  simp_rw [hblock]
  exact iIndep_biSup_of_pairwise_disjoint (fun i ↦ (hX i).comap_le) h
    fun k l hkl ↦ Finset.disjoint_coe.2 (hS hkl)

/-- Use of Mathlib (complements of independent events, Probabilités I of the CDIS course): if `A`
and `B` are independent, so are `Aᶜ` and `B`, `A` and `Bᶜ`, and `Aᶜ` and `Bᶜ`. The independence of
two events is that of the σ-algebras they generate, which contain their complements. -/
example {A B : Set Ω} (h : IndepSet A B μ) :
    IndepSet Aᶜ B μ ∧ IndepSet A Bᶜ μ ∧ IndepSet Aᶜ Bᶜ μ :=
  ⟨Indep.indepSet_of_measurableSet h (measurableSet_generateFrom rfl).compl
      (measurableSet_generateFrom rfl),
    Indep.indepSet_of_measurableSet h (measurableSet_generateFrom rfl)
      (measurableSet_generateFrom rfl).compl,
    Indep.indepSet_of_measurableSet h (measurableSet_generateFrom rfl).compl
      (measurableSet_generateFrom rfl).compl⟩

end MathlibExtTest.Probability.Independence.Blocks
