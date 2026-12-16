/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationClassLaws
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalTorResolution
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalExtResolution

/-!
**Regular Principal Presentation Model Fibres.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $P_\bullet\to C_a$ and
$Q_\bullet\to C_b$ be supplied projective resolutions, and let $\phi,\psi:P_\bullet\to
Q_\bullet$ lift $q_{r,s}$ and $q_{r',s'}$. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta
open CochainComplex.HomComplex

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/-- **Homotopy between supplied fibre lifts.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $P_\bullet\to C_a$ and
$Q_\bullet\to C_b$ be supplied projective resolutions, and let $\phi,\psi:P_\bullet\to
Q_\bullet$ lift $q_{r,s}$ and $q_{r',s'}$. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$.

If $be=0$, $r'=r+ka+e$, $s'=s+bk$, a chain homotopy $H:\phi\simeq\psi$ connects the supplied
lifts.

Source: derived here.
-/
def principalResolutionFibreHomotopy (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h))
    (ψ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r' s' h'))
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    _root_.Homotopy φ.hom ψ.hom := by
  have hq := (principalQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
    ⟨k, e, he, hr, hs⟩
  apply ProjectiveResolution.liftHomotopy (principalQuotientMap R a b r s h) φ.hom ψ.hom
  · exact φ.hom_comp_π
  · rw [hq]
    exact ψ.hom_comp_π

section Tor

variable (N : ModuleCat.{max u v} R)

private theorem rightTorResolutionMap_eq_of_quotient_eq {a b : R}
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    {f g : quotient.{u, v} R a ⟶ quotient.{u, v} R b}
    (φ : ProjectiveResolution.Hom P Q f) (ψ : ProjectiveResolution.Hom P Q g)
    (hfg : f = g) : rightTorResolutionMap R N P Q φ = rightTorResolutionMap R N P Q ψ := by
  have hcφ : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  have hcψ : ψ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ g := by
    simpa only [ChainComplex.single₀_map_f_zero] using ψ.hom_f_zero_comp_π_f_zero
  have hφ := ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ.hom hcφ
    (rightTensorGroup R N) 1
  have hψ := ProjectiveResolution.isoLeftDerivedObj_hom_naturality g P Q ψ.hom hcψ
    (rightTensorGroup R N) 1
  dsimp only [rightTorResolutionMap]
  apply (cancel_epi (P.isoLeftDerivedObj (rightTensorGroup R N) 1).hom).1
  rw [← hφ, ← hψ, hfg]

/-- **Right Tor Resolution Map fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $P_\bullet\to C_a$ and
$Q_\bullet\to C_b$ be supplied projective resolutions, and let $\phi,\psi:P_\bullet\to
Q_\bullet$ lift $q_{r,s}$ and $q_{r',s'}$. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$. Coefficients $N,N'$ are left $R$-modules.

For a left $R$-module $N$ and the explicit fibre conditions, $H_1(\phi\otimes_R
N)=H_1(\psi\otimes_R N)$.

Source: derived here.
-/
theorem rightTorResolutionMap_fibre (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h))
    (ψ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r' s' h'))
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    rightTorResolutionMap R N P Q φ = rightTorResolutionMap R N P Q ψ := by
  apply rightTorResolutionMap_eq_of_quotient_eq R N P Q φ ψ
  exact (principalQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
    ⟨k, e, he, hr, hs⟩

/-- **Right Tor Resolution Coefficient Map fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $P_\bullet\to C_a$ and
$Q_\bullet\to C_b$ be supplied projective resolutions, and let $\phi,\psi:P_\bullet\to
Q_\bullet$ lift $q_{r,s}$ and $q_{r',s'}$. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$. Coefficients $N,N'$ are left $R$-modules.

For a left-linear $g:N\to N'$ and the fibre conditions, $H_1(1_P\otimes g)$ followed by
$H_1(\psi\otimes N')$ equals $H_1(\phi\otimes N)$ followed by $H_1(1_Q\otimes g)$.

Source: derived here.
-/
theorem rightTorResolutionCoefficientMap_fibre (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h))
    (ψ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r' s' h'))
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k)
    {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    rightTorResolutionCoefficientMap R N a P g ≫ rightTorResolutionMap R N' P Q ψ =
      rightTorResolutionMap R N P Q φ ≫ rightTorResolutionCoefficientMap R N b Q g := by
  rw [← rightTorResolutionMap_fibre R N' a b r s r' s' k e h h' P Q φ ψ he hr hs]
  let α := (ModuleCat.BalancedTensor.groupBifunctor R).flip.map g
  have hn := (NatTrans.mapHomologicalComplex α (.down ℕ)).naturality φ.hom
  have hh := congrArg
    (fun f => (HomologicalComplex.homologyFunctor AddCommGrpCat.{max u v} (.down ℕ) 1).map f)
    hn.symm
  simpa only [Functor.map_comp, rightTorResolutionCoefficientMap,
    rightTorResolutionMap, resolutionHomologyMap] using hh

end Tor

section Ext

variable (M : ModuleCat.{max u v} Rᵐᵒᵖ)

private theorem rightExtResolutionMap_eq_of_quotient_eq {a b : R}
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    {f g : quotient.{u, v} R a ⟶ quotient.{u, v} R b}
    (φ : ProjectiveResolution.Hom P Q f) (ψ : ProjectiveResolution.Hom P Q g)
    (hfg : f = g) : rightExtResolutionMap R M P Q φ = rightExtResolutionMap R M P Q ψ := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨e, rfl⟩ := Q.extEquivCohomologyClass.surjective x
  change CohomologyClass.precompMap φ.hom' (Q.extEquivCohomologyClass e) =
    CohomologyClass.precompMap ψ.hom' (Q.extEquivCohomologyClass e)
  rw [ProjectiveResolution.extEquivCohomologyClass_precomp,
    ProjectiveResolution.extEquivCohomologyClass_precomp, hfg]

/-- **Right Ext Resolution Map fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $P_\bullet\to C_a$ and
$Q_\bullet\to C_b$ be supplied projective resolutions, and let $\phi,\psi:P_\bullet\to
Q_\bullet$ lift $q_{r,s}$ and $q_{r',s'}$. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$. Coefficients $M,M'$ are right $R$-modules.

For a right $R$-module $M$ and the fibre conditions, $\phi^*=\psi^*$ on
$H^1\operatorname{Hom}_R(Q_\bullet,M)$.

Source: derived here.
-/
theorem rightExtResolutionMap_fibre (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h))
    (ψ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r' s' h'))
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k) :
    rightExtResolutionMap R M P Q φ = rightExtResolutionMap R M P Q ψ := by
  apply rightExtResolutionMap_eq_of_quotient_eq R M P Q φ ψ
  exact (principalQuotientMap_eq_iff_fibre_parameters R a b r s r' s' h h').2
    ⟨k, e, he, hr, hs⟩

/-- **Right Ext Resolution Coefficient Map fibre.**

Let $R$ be a ring and let $C_a=R/aR$, $C_b=R/bR$ be right $R$-modules. Scalars $r,s\in R$ with
$sa=br$ define $q_{r,s}:C_a\to C_b$ by $[x]\mapsto[sx]$. Let $P_\bullet\to C_a$ and
$Q_\bullet\to C_b$ be supplied projective resolutions, and let $\phi,\psi:P_\bullet\to
Q_\bullet$ lift $q_{r,s}$ and $q_{r',s'}$. For scalars $r',s',k,e\in R$, assume $s'a=br'$,
$be=0$, $r'=r+ka+e$ and $s'=s+bk$. Coefficients $M,M'$ are right $R$-modules.

For right-linear $g:M\to M'$ and the fibre conditions, coefficient postcomposition commutes with
precomposition by the two supplied lifts.

Source: derived here.
-/
theorem rightExtResolutionCoefficientMap_fibre (a b r s r' s' k e : R)
    (h : s * a = b * r) (h' : s' * a = b * r')
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h))
    (ψ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r' s' h'))
    (he : b * e = 0) (hr : r' = r + k * a + e) (hs : s' = s + b * k)
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    rightExtResolutionCoefficientMap R M b Q g ≫ rightExtResolutionMap R M' P Q ψ =
      rightExtResolutionMap R M P Q φ ≫ rightExtResolutionCoefficientMap R M a P g := by
  rw [← rightExtResolutionMap_fibre R M' a b r s r' s' k e h h' P Q φ ψ he hr hs]
  apply AddCommGrpCat.ext
  intro x
  change CohomologyClass.precompMap φ.hom'
      (CohomologyClass.postcompMap
        ((CochainComplex.singleFunctor (ModuleCat.{max u v} Rᵐᵒᵖ) 0).map g) x) =
    CohomologyClass.postcompMap
      ((CochainComplex.singleFunctor (ModuleCat.{max u v} Rᵐᵒᵖ) 0).map g)
      (CohomologyClass.precompMap φ.hom' x)
  exact (DFunLike.congr_fun (CohomologyClass.precompMap_postcompMap φ.hom'
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} Rᵐᵒᵖ) 0).map g)) x).symm

end Ext

end ModuleCat.RegularElement
