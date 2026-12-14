/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitKProjective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# An unbounded native K-projective split complex

The complex has the regular `ZMod 4` module in every integer degree and zero
differentials. It is K-projective by its actual zero splitting and projective
terms, although no integer bounds its nonzero terms above or below.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace UnboundedSplitKProjective

private abbrev R := ZMod 4
private abbrev C := ModuleCat R

def complex : CochainComplex C ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of R R) (fun _ => 0) (by intro i; simp)

private instance projective_term (i : ℤ) : Projective (complex.X i) := by
  change Projective (ModuleCat.of R R)
  infer_instance

/-- This genuine all-integer complex is native K-projective. -/
theorem isKProjective : complex.IsKProjective :=
  CochainComplex.isKProjective_of_zeroDifferential complex
    (by intro i j; simp [complex, CochainComplex.of.d])

private theorem term_not_zero (i : ℤ) : ¬ IsZero (complex.X i) := by
  intro h
  have hid : (𝟙 (complex.X i)) = 0 := (IsZero.iff_id_eq_zero _).mp h
  have h1 := congrArg (fun f : complex.X i ⟶ complex.X i => f.hom (1 : R)) hid
  norm_num [ModuleCat.hom_id, ModuleCat.hom_zero] at h1

/-- Its terms do not admit a strict upper bound. -/
theorem not_isStrictlyLE (d : ℤ) : ¬ complex.IsStrictlyLE d := by
  intro h
  letI : complex.IsStrictlyLE d := h
  exact term_not_zero (d + 1)
    (complex.isZero_of_isStrictlyLE d (d + 1) (by simp))

/-- Its terms do not admit a strict lower bound. -/
theorem not_isStrictlyGE (d : ℤ) : ¬ complex.IsStrictlyGE d := by
  intro h
  letI : complex.IsStrictlyGE d := h
  exact term_not_zero (d - 1)
    (complex.isZero_of_isStrictlyGE d (d - 1) (by simp))

end UnboundedSplitKProjective
