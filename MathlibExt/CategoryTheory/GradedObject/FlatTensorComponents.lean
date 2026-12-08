/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FlatCofan
public import MathlibExt.CategoryTheory.GradedObject.Preadditive
public import MathlibExt.Algebra.Category.ModuleCat.UniverseTensorExactness

/-!
# Flat components of the native graded tensor

Each total degree is the actual coproduct of its tensor bidegrees.
Flatness of the two graded families makes every coefficient tensor flat;
the native coproduct cofan then earns flatness of the chosen degree object.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor TensorProduct

universe u v

namespace CategoryTheory.GradedObject

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- Flat component families earn flatness of every actual native graded tensor degree. -/
theorem tensor_component_flat (A B : GradedObject ℕ MC)
    (hA : ∀ p : ℕ, Module.Flat R (A p)) (hB : ∀ q : ℕ, Module.Flat R (B q)) (n : ℕ) :
    Module.Flat R ((A ⊗ B) n) := by
  let I := {pq : ℕ × ℕ // pq.1 + pq.2 = n}
  let F : I → MC := fun i => A i.1.1 ⊗ B i.1.2
  let c : Cofan F := Cofan.mk ((A ⊗ B) n)
    (fun i => Monoidal.ιTensorObj A B i.1.1 i.1.2 n i.2)
  have hc : IsColimit c := by
    refine Cofan.IsColimit.mk _
      (fun s => Monoidal.tensorObjDesc (fun p q h => s.inj ⟨(p, q), h⟩)) ?_ ?_
    · intro s i
      exact Monoidal.ι_tensorObjDesc _ i.1.1 i.1.2 i.2
    · intro s f hf
      apply Monoidal.tensorObj_ext
      intro p q h
      exact (hf ⟨(p, q), h⟩).trans (Monoidal.ι_tensorObjDesc _ p q h).symm
  apply ModuleCat.flat_of_isColimit_cofan F c hc
  intro i
  letI : Module.Flat R (A i.1.1) := hA i.1.1
  letI : Module.Flat R (B i.1.2) := hB i.1.2
  change Module.Flat R (A i.1.1 ⊗[R] B i.1.2)
  infer_instance

end CategoryTheory.GradedObject
