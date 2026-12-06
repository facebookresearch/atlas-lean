/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite left- and right-generating tuples

Let R be a semiring, I a finite index type and a:I→R. The tuple is left-generating when
∃c:I→R, $\sum_i c_i a_i = 1$, and right-generating when ∃c:I→R, $\sum_i a_i c_i = 1$. These
orientations
differ over a noncommutative semiring; the left equation is Rieffel's Lg_n convention.
Coefficient homomorphisms preserve both, and star reverses their orientation.
The left predicate says that the entries generate Mathlib's full left ideal;
the right predicate is Mathlib's `Module.IsUnimodular R a` on the left module `I → R`.

Reference for the left-generating convention and topological stable rank: M. A. Rieffel,
*Dimension and stable rank in the K-theory of C\*-algebras*, Proc. London Math. Soc. (3)
46 (1983), 301–333.
-/

public section

open scoped BigOperators

universe uR uS uI

/-- **Tuple generating the unit with left coefficients.**

Let R be a semiring, I a finite index type and a:I→R. The tuple is left-generating when
∃c:I→R, $\sum_i c_i a_i = 1$, and right-generating when ∃c:I→R, $\sum_i a_i c_i = 1$.
IsLeftGeneratingTuple a
is the left equation $\sum_i c_i a_i = 1$ for some c. Equivalently,
`Ideal.span (Set.range a) = ⊤`: the entries generate the full left ideal of R.
-/
@[expose] def IsLeftGeneratingTuple
    {R : Type uR} [Semiring R] {ι : Type uI} [Fintype ι]
    (a : ι → R) : Prop :=
  ∃ b : ι → R, ∑ i, b i * a i = 1

/-- **Tuple generating the unit with right coefficients.**

Let R be a semiring, I a finite index type and a:I→R. The tuple is left-generating when
∃c:I→R, $\sum_i c_i a_i = 1$, and right-generating when ∃c:I→R, $\sum_i a_i c_i = 1$.
IsRightGeneratingTuple a
is the right equation $\sum_i a_i c_i = 1$ for some c. This is exactly
Mathlib's `Module.IsUnimodular R a` for the left R-module of tuples.
-/
@[expose] def IsRightGeneratingTuple
    {R : Type uR} [Semiring R] {ι : Type uI} [Fintype ι]
    (a : ι → R) : Prop :=
  ∃ b : ι → R, ∑ i, a i * b i = 1


/-- The explicit left-generating equation says that the entries generate the full left ideal.
The semiring need not be commutative, and empty tuples and the zero semiring are included. -/
theorem isLeftGeneratingTuple_iff_span_eq_top
    {R : Type uR} [Semiring R] {ι : Type uI} [Fintype ι] (a : ι → R) :
    IsLeftGeneratingTuple a ↔ Ideal.span (Set.range a) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  change (∃ b : ι → R, ∑ i, b i * a i = 1) ↔
    (1 : R) ∈ Submodule.span R (Set.range a)
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [smul_eq_mul]

/-- The explicit right-generating equation is unimodularity in the left module of tuples.
An R-linear functional on that module evaluates as a sum of entries times right coefficients. -/
theorem isRightGeneratingTuple_iff_isUnimodular
    {R : Type uR} [Semiring R] {ι : Type uI} [Fintype ι] (a : ι → R) :
    IsRightGeneratingTuple a ↔ Module.IsUnimodular R a := by
  classical
  rw [Module.isUnimodular_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨Fintype.linearCombination R b, ?_⟩
    simpa only [Fintype.linearCombination_apply, smul_eq_mul] using hb
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f (Pi.single i (1 : R)), ?_⟩
    have hsum : (∑ i, a i • Pi.single i (1 : R)) = a := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg f hsum).trans hf

namespace IsLeftGeneratingTuple

/-- **Coefficient homomorphisms preserve left-generating tuples.**

Let R be a semiring, I a finite index type and a:I→R. The tuple is left-generating when
∃c:I→R, $\sum_i c_i a_i = 1$, and right-generating when ∃c:I→R, $\sum_i a_i c_i = 1$. For a semiring
S and
homomorphism f:R→S, left generation of a implies left generation of (f(a_i))_i, with
coefficients f(c_i).
-/
theorem map
    {R : Type uR} {S : Type uS} [Semiring R] [Semiring S]
    {ι : Type uI} [Fintype ι]
    {a : ι → R} (ha : IsLeftGeneratingTuple a) (f : R →+* S) :
    IsLeftGeneratingTuple (fun i => f (a i)) := by
  obtain ⟨b, hb⟩ := ha
  refine ⟨fun i => f (b i), ?_⟩
  simpa only [map_sum, map_mul, map_one] using congrArg f hb

/-- **Star sends left generation to right generation.**

Let R be a semiring, I a finite index type and a:I→R. The tuple is left-generating when
∃c:I→R, $\sum_i c_i a_i = 1$, and right-generating when ∃c:I→R, $\sum_i a_i c_i = 1$. If R is a star
ring and
a is left-generating, then (star(a_i))_i is right-generating, using coefficients star(c_i).
-/
theorem star
    {R : Type uR} [Semiring R] [StarRing R]
    {ι : Type uI} [Fintype ι]
    {a : ι → R} (ha : IsLeftGeneratingTuple a) :
    IsRightGeneratingTuple (fun i => Star.star (a i)) := by
  obtain ⟨b, hb⟩ := ha
  refine ⟨fun i => Star.star (b i), ?_⟩
  have hstarSum (x : ι → R) :
      Star.star (∑ i, x i) = ∑ i, Star.star (x i) :=
    map_sum (starAddEquiv : R ≃+ R) _ _
  calc
    (∑ i, Star.star (a i) * Star.star (b i)) =
        ∑ i, Star.star (b i * a i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [star_mul]
    _ = Star.star (∑ i, b i * a i) := (hstarSum fun i => b i * a i).symm
    _ = Star.star (1 : R) := congrArg Star.star hb
    _ = 1 := star_one R

end IsLeftGeneratingTuple

namespace IsRightGeneratingTuple

/-- **Coefficient homomorphisms preserve right-generating tuples.**

Let R be a semiring, I a finite index type and a:I→R. The tuple is left-generating when
∃c:I→R, $\sum_i c_i a_i = 1$, and right-generating when ∃c:I→R, $\sum_i a_i c_i = 1$. For a semiring
S and
homomorphism f:R→S, right generation of a implies right generation of (f(a_i))_i.
-/
theorem map
    {R : Type uR} {S : Type uS} [Semiring R] [Semiring S]
    {ι : Type uI} [Fintype ι]
    {a : ι → R} (ha : IsRightGeneratingTuple a) (f : R →+* S) :
    IsRightGeneratingTuple (fun i => f (a i)) := by
  obtain ⟨b, hb⟩ := ha
  refine ⟨fun i => f (b i), ?_⟩
  simpa only [map_sum, map_mul, map_one] using congrArg f hb

/-- **Star sends right generation to left generation.**

Let R be a semiring, I a finite index type and a:I→R. The tuple is left-generating when
∃c:I→R, $\sum_i c_i a_i = 1$, and right-generating when ∃c:I→R, $\sum_i a_i c_i = 1$. If R is a star
ring and
a is right-generating, then (star(a_i))_i is left-generating.
-/
theorem star
    {R : Type uR} [Semiring R] [StarRing R]
    {ι : Type uI} [Fintype ι]
    {a : ι → R} (ha : IsRightGeneratingTuple a) :
    IsLeftGeneratingTuple (fun i => Star.star (a i)) := by
  obtain ⟨b, hb⟩ := ha
  refine ⟨fun i => Star.star (b i), ?_⟩
  have hstarSum (x : ι → R) :
      Star.star (∑ i, x i) = ∑ i, Star.star (x i) :=
    map_sum (starAddEquiv : R ≃+ R) _ _
  calc
    (∑ i, Star.star (b i) * Star.star (a i)) =
        ∑ i, Star.star (a i * b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [star_mul]
    _ = Star.star (∑ i, a i * b i) := (hstarSum fun i => a i * b i).symm
    _ = Star.star (1 : R) := congrArg Star.star hb
    _ = 1 := star_one R

end IsRightGeneratingTuple

/-- **Left and right generating equations agree in a commutative semiring.**

Let R be a semiring, I a finite index type and a:I→R. The tuple is left-generating when
∃c:I→R, $\sum_i c_i a_i = 1$, and right-generating when ∃c:I→R, $\sum_i a_i c_i = 1$. If R is
commutative,
IsLeftGeneratingTuple a↔IsRightGeneratingTuple a.
-/
theorem isLeftGeneratingTuple_iff_isRightGeneratingTuple
    {R : Type uR} [CommSemiring R]
    {ι : Type uI} [Fintype ι] (a : ι → R) :
    IsLeftGeneratingTuple a ↔ IsRightGeneratingTuple a := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    calc
      (∑ i, a i * b i) = ∑ i, b i * a i := by
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
      _ = 1 := hb
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    calc
      (∑ i, b i * a i) = ∑ i, a i * b i := by
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
      _ = 1 := hb
