/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual unbounded zero-differential projective complexes are K-projective

For an arbitrary integer-indexed cochain complex whose differential is zero and whose
terms are genuinely projective, every map to an acyclic complex admits a null-homotopy.
In each degree the closed component lifts through the actual neighboring exact short
complex. The independent degreewise projective lifts form a degree−1 cochain whose native
Hom differential is the original map, hence an actual null-homotopy.

There is no support bound, local-finiteness condition or assumed output K-flatness. This
provides a genuine unbounded K-projective input client. General unbounded complexes with
nonzero differential still require actual K-projective replacement existence separately.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Independent actual projective lifts null-homotope every map from a zero-differential
unbounded projective complex to an acyclic target. -/
def zeroDifferentialProjectiveNullHomotopy (K L : CochainComplex C ℤ)
    [∀ n : ℤ, Projective (K.X n)] (hK : ∀ i j, K.d i j = 0)
    (f : K ⟶ L) (hL : L.Acyclic) : Homotopy f 0 := by
  have hExact (n : ℤ) : (L.sc' (n - 1) n (n + 1)).Exact :=
    (L.exactAt_iff'
      ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (n - 1) n by simp))
      ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel n (n + 1) by simp))).1 (hL n)
  have hClosed (n : ℤ) : f.f n ≫ L.d n (n + 1) = 0 := by
    rw [f.comm n (n + 1), hK, Limits.zero_comp]
  let lift (n : ℤ) : K.X n ⟶ L.X (n - 1) :=
    (hExact n).liftFromProjective (f.f n) (hClosed n)
  have hLift (n : ℤ) : lift n ≫ L.d (n - 1) n = f.f n :=
    (hExact n).liftFromProjective_comp (f.f n) (hClosed n)
  let z : Cochain K L (-1) := Cochain.mk
    (fun i j hij => lift i ≫ eqToHom (congrArg L.X (by omega : i - 1 = j)))
  have hz : δ (-1) 0 z = Cochain.ofHom f := by
    ext i j hij
    obtain rfl : j = i := by omega
    rw [Cochain.δ_v (-1) 0 (by omega) z i i (add_zero i) (i - 1) (i + 1) rfl rfl]
    simp only [z, Cochain.mk_v, eqToHom_refl, Category.comp_id,
      hK, Limits.zero_comp, smul_zero, add_zero, Cochain.ofHom_v]
    exact hLift i
  exact (Cochain.equivHomotopy f 0).symm ⟨z, by
    rw [hz, Cochain.ofHom_zero, add_zero]⟩

/-- Every actual zero-differential projective complex is K-projective without any boundedness assumption. -/
theorem isKProjective_of_projective_zeroDifferential (K : CochainComplex C ℤ)
    [∀ n : ℤ, Projective (K.X n)] (hK : ∀ i j, K.d i j = 0) : K.IsKProjective where
  nonempty_homotopy_zero f hL := ⟨zeroDifferentialProjectiveNullHomotopy K _ hK f hL⟩

end CochainComplex
