/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationLift
import Mathlib.Tactic.Abel

/-!
**Regular Principal Presentation Fibres.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. A primed pair has $s'a=br'$. The fibre
variables $k,e$ are elements of $R$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/-- **Principal Quotient Map eq of middle difference.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. A primed pair has $s'a=br'$. The fibre
variables $k,e$ are elements of $R$.

If $s'=s+bk$ for $k\in R$, then $q_{r,s}=q_{r',s'}$.

Source: derived here.
-/
theorem principalQuotientMap_eq_of_middle_difference
    (a b r s r' s' k : R) (h : s * a = b * r) (h' : s' * a = b * r')
    (hs : s' = s + b * k) :
    principalQuotientMap.{u, v} R a b r s h =
      principalQuotientMap.{u, v} R a b r' s' h' := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a))).1
  simp only [principalQuotientMap_π]
  rw [hs, leftMultiplication_add, Preadditive.add_comp]
  rw [← leftMultiplication_comp R k b, Category.assoc, cokernel.condition,
    Preadditive.comp_zero, add_zero]

/-- **Principal Quotient Map kernel parameter zero.**

Let $R$ be a ring and $a,b,e\in R$. The residual pair $(e,0)$ defines $q_{e,0}:R/aR\to R/bR$
when $be=0$.

If $be=0$, then $q_{e,0}=0$.

Source: derived here.
-/
theorem principalQuotientMap_kernel_parameter_zero (a b e : R) (he : b * e = 0) :
    principalQuotientMap.{u, v} R a b e 0 (by rw [zero_mul, he]) = 0 := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a))).1
  simp only [principalQuotientMap_π, leftMultiplication_zero,
    Preadditive.zero_comp, Preadditive.comp_zero]

/-- **Principal Quotient Map fibre parameters.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. A primed pair has $s'a=br'$. The fibre
variables $k,e$ are elements of $R$.

Equality of the quotient maps yields $k,e\in R$ with $be=0$, $r'=r+ka+e$ and $s'=s+bk$.

Source: derived here.
-/
theorem principalQuotientMap_fibre_parameters (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (hq : principalQuotientMap.{u, v} R a b r s h =
      principalQuotientMap.{u, v} R a b r' s' h') :
    ∃ k e : R, b * e = 0 ∧ r' = r + k * a + e ∧ s' = s + b * k := by
  letI : Projective (rightRegular.{u, v} R) := inferInstance
  let sigma : rightRegular.{u, v} R ⟶ rightRegular.{u, v} R :=
    leftMultiplication.{u, v} R s' - leftMultiplication.{u, v} R s
  have hz : sigma ≫ cokernel.π (leftMultiplication.{u, v} R b) = 0 := by
    change (leftMultiplication.{u, v} R s' - leftMultiplication.{u, v} R s) ≫
      cokernel.π (leftMultiplication.{u, v} R b) = 0
    rw [Preadditive.sub_comp, ← principalQuotientMap_π R a b r' s' h',
      ← principalQuotientMap_π R a b r s h, hq, sub_self]
  let kappa : rightRegular.{u, v} R ⟶ rightRegular.{u, v} R :=
    (ShortComplex.cokernelSequence_exact
      (leftMultiplication.{u, v} R b)).liftFromProjective sigma hz
  have hkappa : kappa ≫ leftMultiplication.{u, v} R b = sigma :=
    (ShortComplex.cokernelSequence_exact
      (leftMultiplication.{u, v} R b)).liftFromProjective_comp _ _
  obtain ⟨k, hk, _⟩ := leftMultiplication_exists_unique.{u, v} R kappa
  have hs : b * k = s' - s := by
    apply leftMultiplication_scalar_injective.{u, v} R
    rw [← leftMultiplication_comp R k b, leftMultiplication_sub, hk]
    exact hkappa
  let e := r' - r - k * a
  have he : b * e = 0 := by
    change b * (r' - r - k * a) = 0
    rw [mul_sub, mul_sub, ← h', ← h, ← sub_mul, ← hs, mul_assoc, sub_self]
  have hr : r' = r + k * a + e := by
    dsimp [e]
    abel
  have hsm : s' = s + b * k := by
    rw [hs]
    abel
  exact ⟨k, e, he, hr, hsm⟩

/-- **Full fibre of a right quotient map.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. A primed pair has $s'a=br'$. The fibre
variables $k,e$ are elements of $R$.

The equality $q_{r,s}=q_{r',s'}$ holds exactly when such $k,e$ exist with $be=0$, $r'=r+ka+e$,
$s'=s+bk$.

Source: derived here.
-/
theorem principalQuotientMap_eq_iff_fibre_parameters (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') :
    principalQuotientMap.{u, v} R a b r s h =
        principalQuotientMap.{u, v} R a b r' s' h' ↔
      ∃ k e : R, b * e = 0 ∧ r' = r + k * a + e ∧ s' = s + b * k := by
  constructor
  · exact principalQuotientMap_fibre_parameters.{u, v} R a b r s r' s' h h'
  · rintro ⟨k, e, _he, _hr, hs⟩
    exact principalQuotientMap_eq_of_middle_difference.{u, v} R a b r s r' s' k h h' hs

/-- **Principal Quotient Map eq iff middle difference.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. A primed pair has $s'a=br'$. The fibre
variables $k,e$ are elements of $R$.

The equality $q_{r,s}=q_{r',s'}$ holds exactly when $s'-s\in bR$, or $s'=s+bk$ for some $k\in
R$.

Source: derived here.
-/
theorem principalQuotientMap_eq_iff_middle_difference (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') :
    principalQuotientMap.{u, v} R a b r s h =
        principalQuotientMap.{u, v} R a b r' s' h' ↔
      ∃ k : R, s' = s + b * k := by
  constructor
  · intro hq
    obtain ⟨k, e, _he, _hr, hs⟩ :=
      principalQuotientMap_fibre_parameters.{u, v} R a b r s r' s' h h' hq
    exact ⟨k, hs⟩
  · rintro ⟨k, hs⟩
    exact principalQuotientMap_eq_of_middle_difference.{u, v} R a b r s r' s' k h h' hs

/-- **Principal Quotient Map eq iff null parameters.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. A primed pair has $s'a=br'$. The fibre
variables $k,e$ are elements of $R$.

If $b$ is left-regular, equality is equivalent to $r'=r+ka$, $s'=s+bk$ for some $k\in R$.

Source: derived here.
-/
theorem principalQuotientMap_eq_iff_null_parameters (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') (hb : IsLeftRegular b) :
    principalQuotientMap.{u, v} R a b r s h =
        principalQuotientMap.{u, v} R a b r' s' h' ↔
      ∃ k : R, r' = r + k * a ∧ s' = s + b * k := by
  constructor
  · intro hq
    obtain ⟨k, e, he, hr, hs⟩ :=
      principalQuotientMap_fibre_parameters.{u, v} R a b r s r' s' h h' hq
    have he0 : e = 0 := hb (by rw [he, mul_zero])
    refine ⟨k, ?_, hs⟩
    simpa only [he0, add_zero] using hr
  · rintro ⟨k, _hr, hs⟩
    exact principalQuotientMap_eq_of_middle_difference.{u, v} R a b r s r' s' k h h' hs

/-- **Principal Presentation left parameter unique.**

Let $R$ be a ring and $a,b,r,r',s\in R$ with $sa=br$ and $sa=br'$.

If $b$ is left-regular and $sa=br=br'$, then $r=r'$.

Source: derived here.
-/
theorem principalPresentation_left_parameter_unique (a b r r' s : R)
    (h : s * a = b * r) (h' : s * a = b * r') (hb : IsLeftRegular b) : r = r' :=
  hb (h.symm.trans h')

end ModuleCat.RegularElement
