/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointGaloisAction
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Rational points as Galois invariants

For a perfect field `K` with algebraic closure `K̄ = AlgebraicClosure K` and a
Weierstrass curve `W'` over `K`, the points of `W'` over `K` are, through the base
change map, exactly the points over `K̄` that every `K`-algebra automorphism of `K̄`
fixes, for the coordinatewise action of
`MathlibExt.AlgebraicGeometry.EllipticCurve.PointGaloisAction`.
-/

@[expose] public section

open scoped WeierstrassCurve.Affine

universe u

namespace WeierstrassCurve.Affine.Point

variable {K : Type u} [Field K] [DecidableEq K] [DecidableEq (AlgebraicClosure K)]

/-- For a perfect field `K` and a Weierstrass curve `W'` over `K`, the range of the base
change map `Point.baseChange K (AlgebraicClosure K)` from the points of `W'⁄K` (the
base change of `W'` to `K` itself) to the points of `W'⁄(AlgebraicClosure K)` is the set
of fixed points of the group `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K` of `K`-algebra
automorphisms, which acts on a point by applying the automorphism to its coordinates. -/
theorem range_baseChange_eq_fixedPoints [PerfectField K] (W' : Affine K) :
    Set.range (Point.baseChange (W' := W') K (AlgebraicClosure K)) =
      MulAction.fixedPoints (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
        (W'⁄(AlgebraicClosure K)).Point := by
  ext P
  rw [MulAction.mem_fixedPoints]
  constructor
  · rintro ⟨Q, rfl⟩ σ
    rw [algEquiv_smul_def]
    exact map_baseChange (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) Q
  · intro hP
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some x y h =>
      have hxy : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ x = x ∧ σ y = y := by
        intro σ
        have hσ := hP σ
        rw [algEquiv_smul_def, map_some] at hσ
        exact Point.some.inj hσ
      obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr
        fun σ => (hxy σ).1
      obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr
        fun σ => (hxy σ).2
      have h' : (W'⁄K).Nonsingular a b :=
        (baseChange_nonsingular W' (f := Algebra.ofId K (AlgebraicClosure K))
          (algebraMap K (AlgebraicClosure K)).injective a b).mp h
      exact ⟨some a b h', map_some _ h'⟩

end WeierstrassCurve.Affine.Point
