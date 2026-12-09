/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.OccupationKets
import Mathlib.Tactic.NormNum

/-!
# Tests for occupation kets and ladder maps

The private `MathlibExtTest.Physics.OccupationKets.occupation` describes two oscillator
occupations, and `MathlibExtTest.Physics.OccupationKets.ket` gives their delta kets.
`MathlibExtTest.Physics.OccupationKets.superposition` has two nonzero coefficients, one nonreal.
The tests extract the witnesses of `MathlibExt.Physics.occupationKets_ladderMaps` and check
coordinates, density, the conjugate-first inner product, equal and unequal kets, vacuum norm,
creation at occupation 17, both annihilation branches, and number-map composition.
`MathlibExtTest.Physics.OccupationKets.Operators` and
`MathlibExtTest.Physics.OccupationKets.specification` express the alternative-triple uniqueness
test using the complete ladder specification.
`MathlibExtTest.Physics.OccupationKets.coordinateInnerProduct` derives the existence of the
conjugate-first coordinate inner product on finite superpositions with two oscillator labels.
-/

public section

open scoped ComplexConjugate lp

namespace MathlibExtTest.Physics.OccupationKets

/-- `MathlibExtTest.Physics.OccupationKets.coordinateInnerProduct` realizes the conjugate-first
coordinate inner product on finite superpositions with two oscillator labels. -/
private theorem coordinateInnerProduct :
    ∃ core : InnerProductSpace.Core ℂ ((Fin 2 → ℕ) →₀ ℂ),
      ∀ v w : (Fin 2 → ℕ) →₀ ℂ,
        core.inner v w = v.sum (fun n c => conj c * w n) := by
  obtain ⟨core, hinner, _⟩ := MathlibExt.Physics.occupationKets_ladderMaps (Fin 2)
  exact ⟨core, hinner⟩

private abbrev S := Fin 2 → ℕ
private abbrev D := S →₀ ℂ

private def occupation (a b : ℕ) : S := fun k => if k = 0 then a else b

private noncomputable def ket (n : S) : D := Finsupp.single n 1

private noncomputable def superposition : D :=
  (2 + Complex.I) • ket (occupation 17 3) + (3 : ℂ) • ket (occupation 0 3)

example :
    ∃ core : InnerProductSpace.Core ℂ D,
      letI := core
      letI : NormedAddCommGroup D := InnerProductSpace.Core.toNormedAddCommGroup
      letI : InnerProductSpace ℂ D := InnerProductSpace.ofCore core.toCore
      ∃ inclusion : D →ₗᵢ[ℂ] ℓ²(S, ℂ),
        inclusion superposition (occupation 17 3) = 2 + Complex.I ∧
        inclusion superposition (occupation 0 3) = 3 ∧ DenseRange inclusion ∧
        inner ℂ (ket (occupation 17 3)) (ket (occupation 17 3)) = 1 ∧
        inner ℂ (ket (occupation 17 3)) (ket (occupation 0 3)) = 0 ∧
        inner ℂ superposition (ket (occupation 17 3)) = conj (2 + Complex.I) ∧
        ‖ket 0‖ = 1 := by
  classical
  obtain ⟨core, _, h⟩ := MathlibExt.Physics.occupationKets_ladderMaps (Fin 2)
  refine ⟨core, ?_⟩
  let : InnerProductSpace.Core ℂ D := core
  let : NormedAddCommGroup D := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ D := InnerProductSpace.ofCore core.toCore
  obtain ⟨inclusion, hcoord, hdense, horth, hvac, _⟩ := h
  have hne : occupation 17 3 ≠ occupation 0 3 := by decide
  refine ⟨inclusion, ?_, ?_, hdense, ?_, ?_, ?_, hvac⟩
  · rw [hcoord]
    simp [superposition, ket, hne]
  · rw [hcoord]
    simp [superposition, ket, Ne.symm hne]
  · simpa only [ket, ↓reduceIte] using horth (occupation 17 3) (occupation 17 3)
  · simpa only [ket, hne, ↓reduceIte] using horth (occupation 17 3) (occupation 0 3)
  · rw [superposition, inner_add_left, inner_smul_left, inner_smul_left]
    have hself : inner ℂ (ket (occupation 17 3)) (ket (occupation 17 3)) = 1 := by
      simpa only [ket, ↓reduceIte] using horth (occupation 17 3) (occupation 17 3)
    have hcross : inner ℂ (ket (occupation 0 3)) (ket (occupation 17 3)) = 0 := by
      simpa only [ket, Ne.symm hne, ↓reduceIte] using horth (occupation 0 3) (occupation 17 3)
    rw [hself, hcross]
    simp only [mul_one, mul_zero, add_zero]

private abbrev Operators := (Fin 2 → Module.End ℂ D) × (Fin 2 → Module.End ℂ D) ×
  (Fin 2 → Module.End ℂ D)

private def specification (operators : Operators) : Prop :=
  (∀ (k : Fin 2) (n : S), operators.1 k (ket n) =
    (Real.sqrt ((n k : ℝ) + 1) : ℂ) • ket (n + Pi.single k 1)) ∧
  (∀ (k : Fin 2) (n : S), 0 < n k → operators.2.1 k (ket n) =
    (Real.sqrt (n k : ℝ) : ℂ) • ket (n - Pi.single k 1)) ∧
  (∀ (k : Fin 2) (n : S), n k = 0 → operators.2.1 k (ket n) = 0) ∧
  (∀ k : Fin 2, operators.2.2 k = (operators.1 k).comp (operators.2.1 k))

example :
    ∃ operators : Operators,
      operators.1 0 (ket (occupation 17 3)) =
        (Real.sqrt 18 : ℂ) • ket (occupation 18 3) ∧
      operators.2.1 0 (ket (occupation 17 3)) =
        (Real.sqrt 17 : ℂ) • ket (occupation 16 3) ∧
      operators.2.1 0 (ket (occupation 0 3)) = 0 ∧
      operators.2.2 0 (ket (occupation 17 3)) =
        operators.1 0 (operators.2.1 0 (ket (occupation 17 3))) ∧
      ∀ alternative : Operators, specification alternative → alternative = operators := by
  classical
  obtain ⟨core, _, h⟩ := MathlibExt.Physics.occupationKets_ladderMaps (Fin 2)
  let : InnerProductSpace.Core ℂ D := core
  let : NormedAddCommGroup D := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ D := InnerProductSpace.ofCore core.toCore
  obtain ⟨_, _, _, _, _, operators, hspec, hunique⟩ := h
  obtain ⟨hc, ha, hz, hn⟩ := hspec
  have hraise : occupation 17 3 + Pi.single (0 : Fin 2) 1 = occupation 18 3 := by decide
  have hlower : occupation 17 3 - Pi.single (0 : Fin 2) 1 = occupation 16 3 := by decide
  refine ⟨operators, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum : (17 : ℝ) + 1 = 18 := by norm_num
    simpa [occupation, hraise, ket, hsum] using hc 0 (occupation 17 3)
  · simpa [occupation, hlower, ket] using ha 0 (occupation 17 3) (by decide)
  · exact hz 0 (occupation 0 3) (by decide)
  · exact LinearMap.congr_fun (hn 0) (ket (occupation 17 3))
  · intro alternative halt
    exact hunique alternative halt

end MathlibExtTest.Physics.OccupationKets
