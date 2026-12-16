/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationCompositionFibres
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationModelFibres

/-!
**Regular Principal Presentation Derived Fibres.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.LeftDerivedDelta CochainComplex.HomComplex

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

section Tensor

variable (N : ModuleCat.{max u v} R)

/-- **Right Derived Principal Presentation fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$.

For every $n\in\mathbb N$ and the fibre conditions, $L_nT_N(q_{r,s})=L_nT_N(q_{r',s'})$.

Source: derived here.
-/
theorem rightDerivedPrincipalPresentation_fibre (n : ℕ) (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    ((rightTensorGroup R N).leftDerived n).map (principalQuotientMap R a b r s h) =
      ((rightTensorGroup R N).leftDerived n).map (principalQuotientMap R a b r' s' h') := by
  rw [(principalQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
    ⟨k, e, he, hr, hs⟩]

/-- **Right Derived Principal Presentation coefficient fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$.

For every $n\in\mathbb N$ and left-linear $g:N\to N'$, the derived coefficient transformation
commutes with two explicit fibre representatives.

Source: derived here.
-/
theorem rightDerivedPrincipalPresentation_coefficient_fibre (n : ℕ)
    (a b r s r' s' k e : R) (h : s * a = b * r) (h' : s' * a = b * r')
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k)
    {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) n).app
        (quotient R a) ≫
      ((rightTensorGroup R N').leftDerived n).map (principalQuotientMap R a b r' s' h') =
      ((rightTensorGroup R N).leftDerived n).map (principalQuotientMap R a b r s h) ≫
        (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) n).app
          (quotient R b) := by
  have hq := (principalQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
    ⟨k, e, he, hr, hs⟩
  rw [← hq]
  exact ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) n).
    naturality (principalQuotientMap R a b r s h)).symm

/-- **Right Derived Principal Presentation comp.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $N$ be a left $R$-module and put
$T_N(X)=X\otimes_R N$ as an additive group. Put $C_c=R/cR$. Scalars $t,z\in R$ satisfy $zb=ct$
and define $q_{t,z}:C_b\to C_c$.

For $sa=br$ and $zb=ct$, $L_nT_N(q_{t,z})\circ L_nT_N(q_{r,s})=L_nT_N(q_{tr,zs})$ for every
$n\in\mathbb N$.

Source: derived here.
-/
theorem rightDerivedPrincipalPresentation_comp (n : ℕ) (a b c r s t z : R)
    (h : s * a = b * r) (h' : z * b = c * t) :
    ((rightTensorGroup R N).leftDerived n).map (principalQuotientMap R a b r s h) ≫
        ((rightTensorGroup R N).leftDerived n).map (principalQuotientMap R b c t z h') =
      ((rightTensorGroup R N).leftDerived n).map
        (principalQuotientMap R a c (t * r) (z * s)
          (principalPresentation_comp_condition R a b c r s t z h h')) := by
  rw [← Functor.map_comp, principalQuotientMap_comp]

/-- **Right Derived Principal Model fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $P_\bullet\to C_a$ and
$Q_\bullet\to C_b$ be supplied projective resolutions, and let $\phi,\psi:P_\bullet\to
Q_\bullet$ lift $q_{r,s}$ and $q_{r',s'}$. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$. Coefficients $N,N'$ are left $R$-modules.

For a left coefficient module $N$ and the fibre conditions, $\phi,\psi$ induce equal maps on
$H_n(P_\bullet\otimes_R N)$ for every $n\in\mathbb N$.

Source: derived here.
-/
theorem rightDerivedPrincipalModel_fibre (n : ℕ) (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h))
    (ψ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r' s' h'))
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    resolutionHomologyMap (rightTensorGroup R N) P Q φ.hom n =
      resolutionHomologyMap (rightTensorGroup R N) P Q ψ.hom n := by
  have hcφ : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ principalQuotientMap R a b r s h := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  have hcψ : ψ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ principalQuotientMap R a b r' s' h' := by
    simpa only [ChainComplex.single₀_map_f_zero] using ψ.hom_f_zero_comp_π_f_zero
  have hφ := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (principalQuotientMap R a b r s h) P Q φ.hom hcφ (rightTensorGroup R N) n
  have hψ := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (principalQuotientMap R a b r' s' h') P Q ψ.hom hcψ (rightTensorGroup R N) n
  have hq := (principalQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
    ⟨k, e, he, hr, hs⟩
  apply (cancel_epi (P.isoLeftDerivedObj (rightTensorGroup R N) n).hom).1
  rw [← hφ, ← hψ, hq]

end Tensor

section Ext

variable (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/--
**Ext Principal Presentation fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $M$ be a right $R$-module;
$q_{r,s}^*$ denotes pullback on $\operatorname{Ext}_R^n(-,M)$. For scalars $r',s',k,e\in R$,
assume $s'a=br'$, $be=0$, $r'=r+ka+e$ and $s'=s+bk$. Here $n\in\mathbb N$, and $q_{r,s}^*$
denotes pullback in degree $n$.

For every $n\in\mathbb N$ and the fibre conditions, $q_{r,s}^*=q_{r',s'}^*$ on
$\operatorname{Ext}_R^n(-,M)$.

Source: derived here.
-/
theorem extPrincipalPresentation_fibre (n : ℕ) (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    ((extFunctor n).map (principalQuotientMap R a b r s h).op).app M =
      ((extFunctor n).map (principalQuotientMap R a b r' s' h').op).app M := by
  rw [(principalQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
    ⟨k, e, he, hr, hs⟩]

/--
**Ext Principal Presentation coefficient fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $M$ be a right $R$-module;
$q_{r,s}^*$ denotes pullback on $\operatorname{Ext}_R^n(-,M)$. For scalars $r',s',k,e\in R$,
assume $s'a=br'$, $be=0$, $r'=r+ka+e$ and $s'=s+bk$. Here $n\in\mathbb N$, and $q_{r,s}^*$
denotes pullback in degree $n$.

For every $n\in\mathbb N$ and right-linear $g:M\to M'$, coefficient naturality commutes with the
two explicit fibre representatives.

Source: derived here.
-/
theorem extPrincipalPresentation_coefficient_fibre (n : ℕ) (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k)
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    ((extFunctor n).obj (op (quotient R b))).map g ≫
        ((extFunctor n).map (principalQuotientMap R a b r' s' h').op).app M' =
      ((extFunctor n).map (principalQuotientMap R a b r s h).op).app M ≫
        ((extFunctor n).obj (op (quotient R a))).map g := by
  have hq := (principalQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
    ⟨k, e, he, hr, hs⟩
  rw [← hq]
  exact ((extFunctor n).map (principalQuotientMap R a b r s h).op).naturality g

/--
**Ext Principal Presentation comp.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $M$ be a right $R$-module;
$q_{r,s}^*$ denotes pullback on $\operatorname{Ext}_R^n(-,M)$. Put $C_c=R/cR$. Scalars $t,z\in
R$ satisfy $zb=ct$ and define $q_{t,z}:C_b\to C_c$. Here $n\in\mathbb N$, and $q_{r,s}^*$
denotes pullback in degree $n$.

For $sa=br$ and $zb=ct$, $q_{r,s}^*\circ q_{t,z}^*=q_{tr,zs}^*$ on degree-$n$ Ext.

Source: derived here.
-/
theorem extPrincipalPresentation_comp (n : ℕ) (a b c r s t z : R)
    (h : s * a = b * r) (h' : z * b = c * t) :
    ((extFunctor n).map (principalQuotientMap R b c t z h').op).app M ≫
        ((extFunctor n).map (principalQuotientMap R a b r s h).op).app M =
      ((extFunctor n).map
        (principalQuotientMap R a c (t * r) (z * s)
          (principalPresentation_comp_condition R a b c r s t z h h')).op).app M := by
  simp only [← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, principalQuotientMap_comp]

/-- **Ext Principal Model fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $P_\bullet\to C_a$ and
$Q_\bullet\to C_b$ be supplied projective resolutions, and let $\phi,\psi:P_\bullet\to
Q_\bullet$ lift $q_{r,s}$ and $q_{r',s'}$. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$. Coefficients $M,M'$ are right $R$-modules.

For a right coefficient module $M$ and the fibre conditions, $\phi^*=\psi^*$ on
$H^n\operatorname{Hom}_R(Q_\bullet,M)$.

Source: derived here.
-/
theorem extPrincipalModel_fibre (n : ℕ) (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h))
    (ψ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r' s' h'))
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    (AddCommGrpCat.ofHom (CohomologyClass.precompMap φ.hom') :
        rightExtResolutionGroup R M b Q n ⟶ rightExtResolutionGroup R M a P n) =
      AddCommGrpCat.ofHom (CohomologyClass.precompMap ψ.hom') := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨ξ, rfl⟩ := Q.extEquivCohomologyClass.surjective x
  change CohomologyClass.precompMap φ.hom' (Q.extEquivCohomologyClass ξ) =
    CohomologyClass.precompMap ψ.hom' (Q.extEquivCohomologyClass ξ)
  rw [ProjectiveResolution.extEquivCohomologyClass_precomp,
    ProjectiveResolution.extEquivCohomologyClass_precomp]
  rw [(principalQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
    ⟨k, e, he, hr, hs⟩]

end Ext

end ModuleCat.RegularElement
