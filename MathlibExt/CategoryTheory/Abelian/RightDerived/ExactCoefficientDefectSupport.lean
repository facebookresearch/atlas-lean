/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactVanishing
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CoefficientZeroDefects
public import MathlibExt.CategoryTheory.FunctorFamily.Defects

/-!
# Exact coefficient defect support

For $α:F\to G$, exactness of $F$ makes positive derived maps monic and
positive kernel defects zero. Exactness of $G$ makes positive derived maps
epic and positive cokernel defects zero. When both functors are left exact,
the degree-zero defects identify with $\ker α$ and $\operatorname{coker}α$.
Thus support is concentrated at zero, with exact dimension zero precisely
when the original defect has a nonzero value.

**Hypotheses.** Abelian $C,D$, enough injectives in $C$, and additive
coefficient functors; only the indicated side needs finite-colimit preservation.

**Source.** Exact-functor vanishing, degree-zero comparison, and defect support bounds.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- **Positive monicity.** For $α:F\to G$, $n>0$, $X\in C$,
$(\mathrm R^nα)_X$ is monic if $F$ is exact.

**Hypotheses.** Abelian $C,D$, enough injectives in $C$, additive $F,G:C\to D$, and
$F$ preserving finite limits and finite colimits.

**Source.** The zero source object $\mathrm R^nF(X)$.

Source: derived here. -/
theorem rightDerived_mono_of_exact_source
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (α : F ⟶ G) (n : ℕ) (hn : 0 < n) (X : C) :
    Mono ((NatTrans.rightDerived α n).app X) := by
  have h := F.rightDerived_vanishesAbove_zero_of_exact
  constructor
  intro Y p q _
  exact (h n hn X).eq_of_tgt p q

/-- **Positive epicity.** For $α:F\to G$, $n>0$, $X\in C$,
$(\mathrm R^nα)_X$ is epic if $G$ is exact.

**Hypotheses.** Abelian $C,D$, enough injectives in $C$, additive $F,G:C\to D$, and
$G$ preserving finite limits and finite colimits.

**Source.** The zero target object $\mathrm R^nG(X)$.

Source: derived here. -/
theorem rightDerived_epi_of_exact_target
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (n : ℕ) (hn : 0 < n) (X : C) :
    Epi ((NatTrans.rightDerived α n).app X) := by
  have h := G.rightDerived_vanishesAbove_zero_of_exact
  constructor
  intro Y p q _
  exact (h n hn X).eq_of_src p q

/-- **Positive kernel vanishing.** If $F$ is exact, the family
$n\mapsto\ker\mathrm R^nα$ vanishes uniformly above zero.

**Hypotheses.** Abelian $C,D$, enough injectives in $C$, additive $F,G:C\to D$,
$α:F\to G$, and $F$ preserving finite limits and finite colimits.

**Source.** Exact-source vanishing and the kernel support bound.

Source: derived here. -/
theorem rightDerived_kernel_vanishesAbove_zero
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (α : F ⟶ G) :
    FunctorFamily.VanishesAbove (fun n => kernel (NatTrans.rightDerived α n)) 0 := by
  exact FunctorFamily.kernel_vanishesAbove_of_source
    F.rightDerived G.rightDerived (fun n => NatTrans.rightDerived α n) 0
    F.rightDerived_vanishesAbove_zero_of_exact

/-- **Positive cokernel vanishing.** If $G$ is exact, the family
$n\mapsto\operatorname{coker}\mathrm R^nα$ vanishes uniformly above zero.

**Hypotheses.** Abelian $C,D$, enough injectives in $C$, additive $F,G:C\to D$,
$α:F\to G$, and $G$ preserving finite limits and finite colimits.

**Source.** Exact-target vanishing and the cokernel support bound.

Source: derived here. -/
theorem rightDerived_cokernel_vanishesAbove_zero
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) :
    FunctorFamily.VanishesAbove (fun n => cokernel (NatTrans.rightDerived α n)) 0 := by
  exact FunctorFamily.cokernel_vanishesAbove_of_target
    F.rightDerived G.rightDerived (fun n => NatTrans.rightDerived α n) 0
    G.rightDerived_vanishesAbove_zero_of_exact

section Boundary

variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- **Complete kernel support.** For $α:F\to G$, the family
$n\mapsto\ker\mathrm R^nα$ has support
$\{n:n=0\text{ and }(\ker α)(X)\ne0\text{ for some }X\in C\}$.

**Hypotheses.** Abelian $C,D$, enough injectives in $C$, additive left exact
$F,G:C\to D$, and $F$ preserving finite colimits.

**Source.** Positive kernel vanishing and the original boundary defect.

Source: derived here. -/
theorem rightDerived_kernel_support_eq_boundary
    [PreservesFiniteColimits F] (α : F ⟶ G) :
    FunctorFamily.support (fun n => kernel (NatTrans.rightDerived α n)) =
      {n | n = 0 ∧ ∃ X : C, ¬ IsZero ((kernel α).obj X)} := by
  ext n
  constructor
  · intro hn
    have hn0 : n = 0 := by
      by_contra hne
      obtain ⟨X, hX⟩ := hn
      exact hX ((rightDerived_kernel_vanishesAbove_zero α)
        n (Nat.pos_of_ne_zero hne) X)
    subst n
    exact ⟨rfl, (zero_mem_rightDerived_kernel_support_iff α).mp hn⟩
  · rintro ⟨rfl, hX⟩
    exact (zero_mem_rightDerived_kernel_support_iff α).mpr hX

/-- **Complete cokernel support.** For $α:F\to G$, the family
$n\mapsto\operatorname{coker}\mathrm R^nα$ has support
$\{n:n=0\text{ and }(\operatorname{coker}α)(X)\ne0\text{ for some }X\in C\}$.

**Hypotheses.** Abelian $C,D$, enough injectives in $C$, additive left exact
$F,G:C\to D$, and $G$ preserving finite colimits.

**Source.** Positive cokernel vanishing and the original boundary defect.

Source: derived here. -/
theorem rightDerived_cokernel_support_eq_boundary
    [PreservesFiniteColimits G] (α : F ⟶ G) :
    FunctorFamily.support (fun n => cokernel (NatTrans.rightDerived α n)) =
      {n | n = 0 ∧ ∃ X : C, ¬ IsZero ((cokernel α).obj X)} := by
  ext n
  constructor
  · intro hn
    have hn0 : n = 0 := by
      by_contra hne
      obtain ⟨X, hX⟩ := hn
      exact hX ((rightDerived_cokernel_vanishesAbove_zero α)
        n (Nat.pos_of_ne_zero hne) X)
    subst n
    exact ⟨rfl, (zero_mem_rightDerived_cokernel_support_iff α).mp hn⟩
  · rintro ⟨rfl, hX⟩
    exact (zero_mem_rightDerived_cokernel_support_iff α).mpr hX

/-- **Complete kernel dimension.** For $α:F\to G$ and $d\ge0$,
$n\mapsto\ker\mathrm R^nα$ has exact dimension $d$ iff $d=0$ and
$(\ker α)(X)\ne0$ for some $X\in C$.

**Hypotheses.** Abelian $C,D$, enough injectives in $C$, additive left exact
$F,G:C\to D$, and $F$ preserving finite colimits.

**Source.** Complete support and uniform positive kernel vanishing.

Source: derived here. -/
theorem rightDerived_kernel_hasDimension_iff
    [PreservesFiniteColimits F] (α : F ⟶ G) (d : ℕ) :
    FunctorFamily.HasDimension (fun n => kernel (NatTrans.rightDerived α n)) d ↔
      d = 0 ∧ ∃ X : C, ¬ IsZero ((kernel α).obj X) := by
  constructor
  · intro hd
    have hmem := hd.2
    rw [rightDerived_kernel_support_eq_boundary α] at hmem
    exact hmem
  · rintro ⟨rfl, hX⟩
    exact ⟨rightDerived_kernel_vanishesAbove_zero α,
      (zero_mem_rightDerived_kernel_support_iff α).mpr hX⟩

/-- **Complete cokernel dimension.** For $α:F\to G$ and $d\ge0$,
$n\mapsto\operatorname{coker}\mathrm R^nα$ has exact dimension $d$ iff $d=0$
and $(\operatorname{coker}α)(X)\ne0$ for some $X\in C$.

**Hypotheses.** Abelian $C,D$, enough injectives in $C$, additive left exact
$F,G:C\to D$, and $G$ preserving finite colimits.

**Source.** Complete support and uniform positive cokernel vanishing.

Source: derived here. -/
theorem rightDerived_cokernel_hasDimension_iff
    [PreservesFiniteColimits G] (α : F ⟶ G) (d : ℕ) :
    FunctorFamily.HasDimension (fun n => cokernel (NatTrans.rightDerived α n)) d ↔
      d = 0 ∧ ∃ X : C, ¬ IsZero ((cokernel α).obj X) := by
  constructor
  · intro hd
    have hmem := hd.2
    rw [rightDerived_cokernel_support_eq_boundary α] at hmem
    exact hmem
  · rintro ⟨rfl, hX⟩
    exact ⟨rightDerived_cokernel_vanishesAbove_zero α,
      (zero_mem_rightDerived_cokernel_support_iff α).mpr hX⟩

end Boundary

end CategoryTheory.NatTrans
