/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.NonnegativeEIntExtension
public meta import Lean.Elab.Tactic.Omega

/-!
# Natural-index computations in the completed diagram

Let C have zero morphisms and a zero object, let F be a natural-indexed diagram,
and let ι be a compatible family of maps from F to X. Its native EInt completion
is zero at bottom and negative finite indices and has value X at top.

At a natural index n, the existing finite-stage chart identifies the completed
map to top with ι_n. These formulas use the original completion and chart.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- Let C have zero morphisms and a zero object, F : ℕ ⥤ C, X : C, and
ι : F ⟶ const X. For n : ℕ, let e_n be the canonical chart from the completed
stage at n to F(n). The completed map n ⟶ ⊤ is e_n.hom followed by ι_n. -/
@[reassoc]
theorem nonnegativeEIntExtension_map_to_top_nat
    (F : ℕ ⥤ C) (X : C) (ι : F ⟶ (Functor.const ℕ).obj X) (n : ℕ) :
    (nonnegativeEIntExtension F X ι).map
        (homOfLE (show ((n : ℤ) : EInt) ≤ ⊤ by simp)) =
      (nonnegativeIntObjIso F (n : ℤ) (by omega)).hom ≫ ι.app n := by
  simpa only [Int.toNat_natCast] using
    (nonnegativeEIntExtension_map_to_top F X ι (n : ℤ)).trans
      (nonnegativeIntToTopMap_of_nonneg F X ι (n : ℤ) (by omega))

/-- Let C have zero morphisms and a zero object, F : ℕ ⥤ C, X : C, and
ι : F ⟶ const X. For n : ℕ, the inverse canonical chart followed by the
completed map n ⟶ ⊤ is the original cocone component ι_n. -/
@[reassoc (attr := simp)]
theorem nonnegativeEIntExtension_objIso_inv_comp_map_to_top_nat
    (F : ℕ ⥤ C) (X : C) (ι : F ⟶ (Functor.const ℕ).obj X) (n : ℕ) :
    (nonnegativeIntObjIso F (n : ℤ) (by omega)).inv ≫
        (nonnegativeEIntExtension F X ι).map
          (homOfLE (show ((n : ℤ) : EInt) ≤ ⊤ by simp)) =
      ι.app n := by
  have h := congrArg
    (fun f : (nonnegativeEIntExtension F X ι).obj ((n : ℤ) : EInt) ⟶ X =>
      (nonnegativeIntObjIso F (n : ℤ) (by omega)).inv ≫ f)
    (nonnegativeEIntExtension_map_to_top_nat F X ι n)
  simpa only [Iso.inv_hom_id_assoc] using h

end CategoryTheory.Functor
