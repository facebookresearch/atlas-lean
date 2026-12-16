/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`MathlibExt/AlgebraicTopology/ModelCategory/FunctorialCofibrantReplacementWeak.lean`
([ATLAS](https://github.com/facebookresearch/atlas-lean),
revision `cf9dc0e690eabebfa763b01cf3492e08ef822c88`):
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
Licensed under the Apache License, Version 2.0 (see LICENSE in the source tree).
Author of the source commit: Tsutomu Okano.

The adapted portion is `cofibrantReplacement_map_weakEquivalence`.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.Replacement
public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData

/-!
# Replacement functors preserve and reflect weak equivalences

The weak counit of a cofibrant replacement and the weak unit of a fibrant
replacement identify the weak-equivalence status of a map with that of its
replacement. Naturality and two-out-of-three prove both directions for
arbitrary original objects, with no cofibrancy or fibrancy assumption on them.

The same conclusions apply to the canonical functors obtained from their
specified functorial-factorization instances.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

namespace CofibrantReplacementData

variable (d : CofibrantReplacementData (C := C))

/-- For any arrow `f` of `C`, `d.Q.map f` is a weak equivalence iff `f` is. -/
theorem q_map_weak_iff {X Y : C} (f : X ⟶ Y) :
    weakEquivalences C (d.Q.map f) ↔ weakEquivalences C f := by
  constructor
  · intro hf
    apply (weakEquivalences C).of_precomp (d.q.app X) f (d.q_trivialFibration X).2
    change weakEquivalences C (d.q.app X ≫ (𝟭 C).map f)
    rw [← d.q.naturality f]
    exact (weakEquivalences C).comp_mem _ _ hf (d.q_trivialFibration Y).2
  · exact d.q_map_weak f

end CofibrantReplacementData

namespace FibrantReplacementData

variable (d : FibrantReplacementData (C := C))

/-- For any arrow `f` of `C`, `d.R.map f` is a weak equivalence iff `f` is. -/
theorem r_map_weak_iff {X Y : C} (f : X ⟶ Y) :
    weakEquivalences C (d.R.map f) ↔ weakEquivalences C f := by
  constructor
  · intro hf
    apply (weakEquivalences C).of_postcomp f (d.r.app Y) (d.r_trivialCofibration Y).2
    change weakEquivalences C ((𝟭 C).map f ≫ d.r.app Y)
    rw [d.r.naturality f]
    exact (weakEquivalences C).comp_mem _ _ (d.r_trivialCofibration X).2 hf
  · exact d.r_map_weak f

end FibrantReplacementData

section CofibrantReplacement

variable [HasFunctorialFactorization (cofibrations C) (trivialFibrations C)]

/-- For a weak equivalence `f`, the arrow `(cofibrantReplacement (C := C)).map f` is a weak
equivalence. -/
theorem cofibrantReplacement_map_weakEquivalence {X Y : C} (f : X ⟶ Y)
    [WeakEquivalence f] : WeakEquivalence ((cofibrantReplacement (C := C)).map f) := by
  let Q := cofibrantReplacement (C := C)
  let q := cofibrantReplacementCounit (C := C)
  let _ : WeakEquivalence (q.app X) := inferInstance
  let _ : WeakEquivalence (q.app Y) := inferInstance
  have h : WeakEquivalence (Q.map f ≫ q.app Y) := by
    rw [q.naturality f]
    change WeakEquivalence (q.app X ≫ f)
    infer_instance
  exact (weakEquivalence_postcomp_iff (Q.map f) (q.app Y)).mp h

/-- For any arrow `f` of `C`, `(cofibrantReplacement (C := C)).map f` is a weak equivalence iff
`f` is. -/
theorem cofibrantReplacement_map_weakEquivalence_iff {X Y : C} (f : X ⟶ Y) :
    WeakEquivalence ((cofibrantReplacement (C := C)).map f) ↔ WeakEquivalence f := by
  constructor
  · intro hf
    let Q := cofibrantReplacement (C := C)
    let q := cofibrantReplacementCounit (C := C)
    let _ : WeakEquivalence (Q.map f) := hf
    let _ : WeakEquivalence (q.app X) := inferInstance
    let _ : WeakEquivalence (q.app Y) := inferInstance
    apply (weakEquivalence_precomp_iff (q.app X) f).mp
    change WeakEquivalence (q.app X ≫ (𝟭 C).map f)
    rw [← q.naturality f]
    change WeakEquivalence (Q.map f ≫ q.app Y)
    infer_instance
  · intro hf
    let _ : WeakEquivalence f := hf
    exact cofibrantReplacement_map_weakEquivalence f

end CofibrantReplacement

section FibrantReplacement

variable [HasFunctorialFactorization (trivialCofibrations C) (fibrations C)]

/-- For a weak equivalence `f`, the arrow `(fibrantReplacement (C := C)).map f` is a weak
equivalence. -/
theorem fibrantReplacement_map_weakEquivalence {X Y : C} (f : X ⟶ Y)
    [WeakEquivalence f] : WeakEquivalence ((fibrantReplacement (C := C)).map f) := by
  let R := fibrantReplacement (C := C)
  let r := fibrantReplacementUnit (C := C)
  let _ : WeakEquivalence (r.app X) := inferInstance
  let _ : WeakEquivalence (r.app Y) := inferInstance
  have h : WeakEquivalence (r.app X ≫ R.map f) := by
    rw [← r.naturality f]
    change WeakEquivalence (f ≫ r.app Y)
    infer_instance
  exact (weakEquivalence_precomp_iff (r.app X) (R.map f)).mp h

/-- For any arrow `f` of `C`, `(fibrantReplacement (C := C)).map f` is a weak equivalence iff
`f` is. -/
theorem fibrantReplacement_map_weakEquivalence_iff {X Y : C} (f : X ⟶ Y) :
    WeakEquivalence ((fibrantReplacement (C := C)).map f) ↔ WeakEquivalence f := by
  constructor
  · intro hf
    let R := fibrantReplacement (C := C)
    let r := fibrantReplacementUnit (C := C)
    let _ : WeakEquivalence (R.map f) := hf
    let _ : WeakEquivalence (r.app X) := inferInstance
    let _ : WeakEquivalence (r.app Y) := inferInstance
    apply (weakEquivalence_postcomp_iff f (r.app Y)).mp
    change WeakEquivalence ((𝟭 C).map f ≫ r.app Y)
    rw [r.naturality f]
    change WeakEquivalence (r.app X ≫ R.map f)
    infer_instance
  · intro hf
    let _ : WeakEquivalence f := hf
    exact fibrantReplacement_map_weakEquivalence f

end FibrantReplacement

end HomotopicalAlgebra
