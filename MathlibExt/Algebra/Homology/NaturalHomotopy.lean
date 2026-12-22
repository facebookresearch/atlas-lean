/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Natural families of cochain homotopies

Compatible homotopies of the actual parameter evaluations assemble into a homotopy
of the original maps of complexes of functors.
-/

public section

open CategoryTheory

namespace HomologicalComplex

variable {J C : Type*} [Category* J] [Category* C] [Preadditive C]
variable {ι : Type*} {c : ComplexShape ι}
variable {A B : HomologicalComplex (J ⥤ C) c} {f g : A ⟶ B}

local notation "E" => complexOfFunctorsToFunctorToComplex (T := J) (V := C) (c := c)

/-- A natural family of homotopies of the evaluated maps gives a homotopy between the
original complex maps. Naturality is required of the degreewise operators, not merely
of the endpoints. -/
def homotopyOfEvaluations
    (h : ∀ t, Homotopy (((E).map f).app t) (((E).map g).app t))
    (hn : ∀ {s t : J} (a : s ⟶ t) (i j : ι),
      (A.X i).map a ≫ (h t).hom i j = (h s).hom i j ≫ (B.X j).map a) : Homotopy f g where
  hom i j := { app := fun t ↦ (h t).hom i j, naturality := fun _ _ a ↦ hn a i j }
  zero i j hij := by
    apply NatTrans.ext
    funext t
    exact (h t).zero i j hij
  comm i := by
    apply NatTrans.ext
    funext t
    exact (h t).comm i

/-- Evaluation reads exactly the given operator of the assembled homotopy. -/
@[simp]
theorem homotopyOfEvaluations_hom_app
    (h : ∀ t, Homotopy (((E).map f).app t) (((E).map g).app t))
    (hn : ∀ {s t : J} (a : s ⟶ t) (i j : ι),
      (A.X i).map a ≫ (h t).hom i j = (h s).hom i j ≫ (B.X j).map a)
    (i j : ι) (t : J) : ((homotopyOfEvaluations h hn).hom i j).app t = (h t).hom i j := by
  unfold homotopyOfEvaluations
  rfl

/-- The actual Hom-complex differential of the assembled degree `-1` cochain reads the
pointwise difference of the original map components at each parameter. -/
theorem homotopyOfEvaluations_delta_v_app
    {A B : CochainComplex (J ⥤ C) ℤ} {f g : A ⟶ B}
    (h : ∀ t, Homotopy ((complexOfFunctorsToFunctorToComplex.map f).app t)
      ((complexOfFunctorsToFunctorToComplex.map g).app t))
    (hn : ∀ {s t : J} (a : s ⟶ t) (i j : ℤ),
      (A.X i).map a ≫ (h t).hom i j = (h s).hom i j ≫ (B.X j).map a)
    (i : ℤ) (t : J) :
    ((CochainComplex.HomComplex.δ (-1) 0
      (CochainComplex.HomComplex.Cochain.ofHomotopy
        (homotopyOfEvaluations h hn))).v i i (add_zero i)).app t =
      (f.f i).app t - (g.f i).app t := by
  rw [CochainComplex.HomComplex.δ_ofHomotopy, CochainComplex.HomComplex.Cochain.sub_v,
    CochainComplex.HomComplex.Cochain.ofHom_v, CochainComplex.HomComplex.Cochain.ofHom_v]
  rfl

end HomologicalComplex
