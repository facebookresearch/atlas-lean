/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeneralPrismaticComparisonIdealBaseChange

/-!
# Tests for ideal base change of bounded prisms

These corollaries identify a target ideal and its quotient relations from an orientation
of the source prism, including after composition of prism maps.

Reference: Bhatt--Scholze, arXiv:1905.08229v4, Lemma 3.5.
-/

public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.GeneralPrismaticComparisonIdealBaseChange

open CategoryTheory MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.AlgebraicGeometry.GeneralPrismaticComparison

example (P Q : Prism.{0} 2) (f : P ⟶ Q) (d : P.ring)
    (hd : P.ideal = Ideal.span {d}) : Q.ideal = Ideal.span {f.hom d} := by
  rw [← idealBaseChange 2 P Q f, hd, Ideal.map_span, Set.image_singleton]

example (P Q : Prism.{0} 2) (f : P ⟶ Q) (d : P.ring)
    (hd : P.ideal = Ideal.span {d}) (b : Q.ring) :
    Ideal.Quotient.mk Q.ideal b = 0 ↔ ∃ c : Q.ring, b = f.hom d * c := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← idealBaseChange 2 P Q f, hd,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  rfl

example (P Q R : Prism.{0} 2) (f : P ⟶ Q) (g : Q ⟶ R) (d : P.ring)
    (hd : P.ideal = Ideal.span {d}) : R.ideal = Ideal.span {g.hom (f.hom d)} := by
  have h := idealBaseChange 2 P R (f ≫ g)
  rw [hd, Ideal.map_span, Set.image_singleton] at h
  exact h.symm

end MathlibExtTest.AlgebraicGeometry.GeneralPrismaticComparisonIdealBaseChange
