/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension

/-!
# Support bounds for functor-family defects

Let $α_n:F_n\to G_n$ be natural transformations between functors $C\to D$,
where $D$ is abelian. The kernel family is supported inside the source family;
the cokernel family is supported inside the target family. Consequently source
upper vanishing bounds the kernels and target upper vanishing bounds the
cokernels. Under such a bound, exact dimension is detected by a nonzero defect
in the boundary degree.

**Hypotheses.** $C$ is a category, $D$ abelian, and degree indices are
nonnegative integers. The functor families are arbitrary.

**Source.** Pointwise kernel/cokernel universal properties and zero-object
cancellation.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.FunctorFamily

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : ℕ → C ⥤ D) (α : ∀ n, F n ⟶ G n)

private theorem kernel_obj_isZero_of_source
    (n : ℕ) (X : C) (h : IsZero ((F n).obj X)) :
    IsZero ((kernel (α n)).obj X) := by
  let f := (α n).app X
  letI : Mono f := by
    constructor
    intro Y p q _
    exact h.eq_of_tgt p q
  let e : (kernel (α n)).obj X ≅ kernel f :=
    asIso (kernelComparison (α n) ((evaluation C D).obj X))
  exact e.isZero_iff.mpr (isZero_kernel_of_mono f)

private theorem cokernel_obj_isZero_of_target
    (n : ℕ) (X : C) (h : IsZero ((G n).obj X)) :
    IsZero ((cokernel (α n)).obj X) := by
  let f := (α n).app X
  letI : Epi f := by
    constructor
    intro Y p q _
    exact h.eq_of_src p q
  let e : (cokernel (α n)).obj X ≅ cokernel f :=
    (asIso (cokernelComparison (α n) ((evaluation C D).obj X))).symm
  exact e.isZero_iff.mpr (isZero_cokernel_of_epi f)

/-- **Kernel support bound.** For $α_n:F_n\to G_n$, set $K_n=\ker α_n$.
Then every degree with a nonzero $K_n(X)$ has a nonzero $F_n(X)$.

**Hypotheses.** $C$ is a category, $D$ abelian, $F_n,G_n:C\to D$ are arbitrary,
and $n\ge0$.

**Source.** Evaluation preserves kernels; a kernel of a map with zero source
is zero.

Source: derived here. -/
theorem kernel_support_subset :
    support (fun n => kernel (α n)) ⊆ support F := by
  intro n hn
  obtain ⟨X, hX⟩ := hn
  refine ⟨X, ?_⟩
  intro h
  exact hX (kernel_obj_isZero_of_source F G α n X h)

/-- **Cokernel support bound.** For $α_n:F_n\to G_n$, set
$Q_n=\operatorname{coker}α_n$. Every degree with a nonzero $Q_n(X)$ has a
nonzero $G_n(X)$.

**Hypotheses.** $C$ is a category, $D$ abelian, $F_n,G_n:C\to D$ are arbitrary,
and $n\ge0$.

**Source.** Evaluation preserves cokernels; a cokernel of a map with zero
target is zero.

Source: derived here. -/
theorem cokernel_support_subset :
    support (fun n => cokernel (α n)) ⊆ support G := by
  intro n hn
  obtain ⟨X, hX⟩ := hn
  refine ⟨X, ?_⟩
  intro h
  exact hX (cokernel_obj_isZero_of_target F G α n X h)

/-- **Kernel upper vanishing.** If $F_n(X)=0$ for every $n>d$ and $X$, then
$(\ker α_n)(X)=0$ for every $n>d$ and $X$.

**Hypotheses.** $C$ is a category, $D$ abelian, $α_n:F_n\to G_n$ is a family
of natural transformations between arbitrary functors $C\to D$, and $d\ge0$.

**Source.** The kernel support bound, pointwise in every higher degree.

Source: derived here. -/
theorem kernel_vanishesAbove_of_source (d : ℕ) (h : VanishesAbove F d) :
    VanishesAbove (fun n => kernel (α n)) d := by
  intro n hn X
  exact kernel_obj_isZero_of_source F G α n X (h n hn X)

/-- **Cokernel upper vanishing.** If $G_n(X)=0$ for every $n>d$ and $X$, then
$(\operatorname{coker}α_n)(X)=0$ for every $n>d$ and $X$.

**Hypotheses.** $C$ is a category, $D$ abelian, $α_n:F_n\to G_n$ is a family
of natural transformations between arbitrary functors $C\to D$, and $d\ge0$.

**Source.** The cokernel support bound, pointwise in every higher degree.

Source: derived here. -/
theorem cokernel_vanishesAbove_of_target (d : ℕ) (h : VanishesAbove G d) :
    VanishesAbove (fun n => cokernel (α n)) d := by
  intro n hn X
  exact cokernel_obj_isZero_of_target F G α n X (h n hn X)

/-- **Boundary witness for kernel dimension.** Under uniform source vanishing
above $d$, the kernel family has exact dimension $d$ iff
$(\ker α_d)(X)\ne0$ for some $X$.

**Hypotheses.** $C$ is a category, $D$ abelian, $α_n:F_n\to G_n$ is a family
between arbitrary functors $C\to D$, $d\ge0$, and $F$ vanishes above $d$.

**Source.** Kernel upper vanishing and the nonzero boundary witness defining
exact dimension.

Source: derived here. -/
theorem kernel_hasDimension_iff_of_source_vanishesAbove
    (d : ℕ) (h : VanishesAbove F d) :
    HasDimension (fun n => kernel (α n)) d ↔
      ∃ X : C, ¬ IsZero ((kernel (α d)).obj X) := by
  constructor
  · intro hd
    exact hd.2
  · intro hd
    exact ⟨kernel_vanishesAbove_of_source F G α d h, hd⟩

/-- **Boundary witness for cokernel dimension.** Under uniform target
vanishing above $d$, the cokernel family has exact dimension $d$ iff
$(\operatorname{coker}α_d)(X)\ne0$ for some $X$.

**Hypotheses.** $C$ is a category, $D$ abelian, $α_n:F_n\to G_n$ is a family
between arbitrary functors $C\to D$, $d\ge0$, and $G$ vanishes above $d$.

**Source.** Cokernel upper vanishing and the nonzero boundary witness defining
exact dimension.

Source: derived here. -/
theorem cokernel_hasDimension_iff_of_target_vanishesAbove
    (d : ℕ) (h : VanishesAbove G d) :
    HasDimension (fun n => cokernel (α n)) d ↔
      ∃ X : C, ¬ IsZero ((cokernel (α d)).obj X) := by
  constructor
  · intro hd
    exact hd.2
  · intro hd
    exact ⟨cokernel_vanishesAbove_of_target F G α d h, hd⟩

end CategoryTheory.FunctorFamily
