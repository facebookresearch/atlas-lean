/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Category.Basic
public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementWeakEquivalences

/-!
# Weak-equivalence clients for arbitrary replacement choices

The clients use maps with arbitrary endpoints and independent cofibrant and
fibrant replacement records. Both orders of replacement detect the original
weak equivalences. The canonical clients retain their supplied factorization
instances and require no endpoint cofibrancy or fibrancy.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory HomotopicalAlgebra

namespace MathlibExtTest.ReplacementWeakEquivalences

variable {C : Type u} [Category.{v} C] [ModelCategory C]

section Chosen

variable (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))

example {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C f) :
    weakEquivalences C (q.Q.map f) := (q.q_map_weak_iff f).mpr hf

example {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C (q.Q.map f)) :
    weakEquivalences C f := (q.q_map_weak_iff f).mp hf

example {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C f) :
    weakEquivalences C (r.R.map f) := (r.r_map_weak_iff f).mpr hf

example {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C (r.R.map f)) :
    weakEquivalences C f := (r.r_map_weak_iff f).mp hf

example {X Y : C} (f : X ⟶ Y) :
    weakEquivalences C (r.R.map (q.Q.map f)) ↔ weakEquivalences C f :=
  (r.r_map_weak_iff (q.Q.map f)).trans (q.q_map_weak_iff f)

example {X Y : C} (f : X ⟶ Y) :
    weakEquivalences C (q.Q.map (r.R.map f)) ↔ weakEquivalences C f :=
  (q.q_map_weak_iff (r.R.map f)).trans (r.r_map_weak_iff f)

end Chosen

section CanonicalCofibrant

variable [MorphismProperty.HasFunctorialFactorization (cofibrations C) (trivialFibrations C)]

example {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence ((cofibrantReplacement (C := C)).map f) :=
  cofibrantReplacement_map_weakEquivalence f

example {X Y : C} (f : X ⟶ Y)
    (hf : WeakEquivalence ((cofibrantReplacement (C := C)).map f)) : WeakEquivalence f :=
  (cofibrantReplacement_map_weakEquivalence_iff f).mp hf

end CanonicalCofibrant

section CanonicalFibrant

variable [MorphismProperty.HasFunctorialFactorization (trivialCofibrations C) (fibrations C)]

example {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence ((fibrantReplacement (C := C)).map f) :=
  fibrantReplacement_map_weakEquivalence f

example {X Y : C} (f : X ⟶ Y)
    (hf : WeakEquivalence ((fibrantReplacement (C := C)).map f)) : WeakEquivalence f :=
  (fibrantReplacement_map_weakEquivalence_iff f).mp hf

end CanonicalFibrant

end MathlibExtTest.ReplacementWeakEquivalences
