/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariant

/-!
# The conjugate of a period pair

The complex conjugate `L̄` of a period pair `L` (`PeriodPair.conj`) has the conjugate lattice
(`PeriodPair.mem_lattice_conj`), conjugate Eisenstein series (`PeriodPair.G_conj`) and conjugate
`j`-invariant (`PeriodPair.jInvariant_conj`).

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 14,
  Definition 14.19 and Theorem 14.29, and Lecture 15, Definition 15.2.
-/

@[expose] public section

namespace PeriodPair

/-- The complex conjugate `L̄` of a period pair: periods `ω̄₁, ω̄₂`. -/
noncomputable def conj (L : PeriodPair) : PeriodPair where
  ω₁ := starRingEnd ℂ L.ω₁
  ω₂ := starRingEnd ℂ L.ω₂
  indep := by
    have h : ![starRingEnd ℂ L.ω₁, starRingEnd ℂ L.ω₂] =
        (Complex.conjLIE.toLinearEquiv.toLinearMap) ∘ ![L.ω₁, L.ω₂] := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact L.indep.map' _ (LinearMap.ker_eq_bot_of_injective Complex.conjLIE.injective)

/-- The first period of `L̄` is the complex conjugate `ω̄₁` of the first period `ω₁` of `L`. -/
@[simp] theorem conj_ω₁ (L : PeriodPair) : L.conj.ω₁ = starRingEnd ℂ L.ω₁ := rfl
/-- The second period of `L̄` is the complex conjugate `ω̄₂` of the second period `ω₂` of `L`. -/
@[simp] theorem conj_ω₂ (L : PeriodPair) : L.conj.ω₂ = starRingEnd ℂ L.ω₂ := rfl

/-- The lattice of `L̄` is the complex conjugate of the lattice of `L`. -/
theorem mem_lattice_conj {L : PeriodPair} {x : ℂ} :
    x ∈ L.conj.lattice ↔ starRingEnd ℂ x ∈ L.lattice := by
  simp only [mem_lattice, conj_ω₁, conj_ω₂]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by simp⟩
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    have := congrArg (starRingEnd ℂ) h
    simpa only [map_add, map_mul, map_intCast, Complex.conj_conj] using this

/-- Conjugation as a bijection from the lattice of `L` onto that of `L̄`. -/
private noncomputable def latticeConjEquiv (L : PeriodPair) : L.lattice ≃ L.conj.lattice where
  toFun l := ⟨starRingEnd ℂ l, mem_lattice_conj.mpr (by simp)⟩
  invFun l := ⟨starRingEnd ℂ l, mem_lattice_conj.mp l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

/-- The Eisenstein series of `L̄` are the conjugates of those of `L`. -/
theorem G_conj (L : PeriodPair) (n : ℕ) : L.conj.G n = starRingEnd ℂ (L.G n) := by
  rw [G, G, Complex.conj_tsum, ← (latticeConjEquiv L).tsum_eq]
  congr 1
  ext l
  simp [latticeConjEquiv]

/-- **The `j`-invariant of the conjugate lattice.** For a period pair `L` with lattice `Λ` and its
conjugate `L̄`, with periods `ω̄₁, ω̄₂` and lattice `Λ̄`, `j(Λ̄) = conj j(Λ)`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 14,
Definition 14.19, p. 8, and Theorem 14.29, p. 12 (`G_k`, `g₂ = 60G₄`, `g₃ = 140G₆`), and Lecture 15,
Definition 15.2, p. 3 (the `j`-invariant of a lattice); the conjugation is written out here. -/
theorem jInvariant_conj (L : PeriodPair) : L.conj.jInvariant = starRingEnd ℂ L.jInvariant := by
  simp only [jInvariant, g₂, g₃, G_conj, map_div₀, map_mul, map_sub, map_pow, map_ofNat]

end PeriodPair
