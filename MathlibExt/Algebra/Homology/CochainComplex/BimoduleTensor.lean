/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.FGModuleCat.BimoduleTensor
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The original cochain tensor of a noncommutative bimodule

The degreewise functor is the canonical prolongation of the existing
left-module balanced tensor. Terms, differentials and cochain maps retain
the original quotient and its actual commuting outer action. Its raw
carrier formulas have independent ring, coefficient and module universes.

The existing integral Tor₁ criterion earns exactness in its original
common-universe module categories. Canonical preservation of kernels and
cokernels gives the homology comparison and preservation of actual
quasi-isomorphisms. No homology comparison or derived outcome is an input.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe uR uS uE uM u

attribute [local instance] ModuleCat.BalancedTensor.Left.additive

namespace ModuleCat

section OriginalCarriers

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]
  (E : Type uE) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
  [SMulCommClass S Rᵐᵒᵖ E]

/-- **Tensoring cochain complexes in the original carrier universes.**

Let \(R,S\) be rings in independent universes \(u_R,u_S\), and let \(E\), in universe
\(u_E\), have commuting left \(S\) and right \(R\) actions on an additive commutative group.
For module carrier universe \(u_M\), set \(H=\max(u_E,u_M)\), \(\mathcal
T_E=E\otimes_R-:\mathsf{Mod}_R^{u_M}\to\mathsf{Mod}_S^{H}\), and let \(C_E\) be its
degreewise integer-cochain functor.

\[
C_E : \operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^{u_M}) \longrightarrow
\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_S^{H}).
\]

The functor applies the original balanced tensor to every term and differential.

Source: derived here. -/
abbrev bimoduleTensorCochain :
    CochainComplex (ModuleCat.{uM} R) ℤ ⥤
      CochainComplex (ModuleCat.{max uE uM} S) ℤ :=
  (BalancedTensor.Left.functor ℤ R S E).mapHomologicalComplex (.up ℤ)

/-- **The original tensor in each cochain term.**

Let \(R,S\) be rings in independent universes \(u_R,u_S\), and let \(E\), in universe
\(u_E\), have commuting left \(S\) and right \(R\) actions on an additive commutative group.
For module carrier universe \(u_M\), set \(H=\max(u_E,u_M)\), \(\mathcal
T_E=E\otimes_R-:\mathsf{Mod}_R^{u_M}\to\mathsf{Mod}_S^{H}\), and let \(C_E\) be its
degreewise integer-cochain functor.

Let \(K\) be an integer cochain complex over \(R\), and let \(j\in\mathbb Z\).

\[
(C_EK)^j=\mathcal T_E(K^j).
\]

The outer S-action is the given bimodule action.

Source: derived here. -/
theorem bimoduleTensorCochain_obj_X (K : CochainComplex (ModuleCat.{uM} R) ℤ) (j : ℤ) :
    ((bimoduleTensorCochain (S := S) E).obj K).X j =
      (BalancedTensor.Left.functor ℤ R S E).obj (K.X j) := rfl

/-- **The original tensor of each cochain differential.**

Let \(R,S\) be rings in independent universes \(u_R,u_S\), and let \(E\), in universe
\(u_E\), have commuting left \(S\) and right \(R\) actions on an additive commutative group.
For module carrier universe \(u_M\), set \(H=\max(u_E,u_M)\), \(\mathcal
T_E=E\otimes_R-:\mathsf{Mod}_R^{u_M}\to\mathsf{Mod}_S^{H}\), and let \(C_E\) be its
degreewise integer-cochain functor.

Let \(K\) be an integer cochain complex over \(R\), and \(i,j\in\mathbb Z\).

\[
d_{i,j}^{C_EK}=\mathcal T_E(d_{i,j}^{K}):E\otimes_R K^i\longrightarrow E\otimes_R K^j.
\]

The construction retains the actual original differential.

Source: derived here. -/
theorem bimoduleTensorCochain_obj_d (K : CochainComplex (ModuleCat.{uM} R) ℤ) (i j : ℤ) :
    ((bimoduleTensorCochain (S := S) E).obj K).d i j =
      (BalancedTensor.Left.functor ℤ R S E).map (K.d i j) := rfl

/-- **The original tensor of each cochain-map component.**

Let \(R,S\) be rings in independent universes \(u_R,u_S\), and let \(E\), in universe
\(u_E\), have commuting left \(S\) and right \(R\) actions on an additive commutative group.
For module carrier universe \(u_M\), set \(H=\max(u_E,u_M)\), \(\mathcal
T_E=E\otimes_R-:\mathsf{Mod}_R^{u_M}\to\mathsf{Mod}_S^{H}\), and let \(C_E\) be its
degreewise integer-cochain functor.

Let \(f:K\to L\) be a map of integer cochain complexes over \(R\), and let \(j\in\mathbb
Z\).

\[
(C_Ef)^j=\mathcal T_E(f^j):E\otimes_R K^j\longrightarrow E\otimes_R L^j.
\]

The map uses the actual balanced quotient of the original module component.

Source: derived here. -/
theorem bimoduleTensorCochain_map_f {K L : CochainComplex (ModuleCat.{uM} R) ℤ}
    (f : K ⟶ L) (j : ℤ) :
    ((bimoduleTensorCochain (S := S) E).map f).f j =
      (BalancedTensor.Left.functor ℤ R S E).map (f.f j) := rfl

/-- **The cochain differential on an ordered pure tensor.**

Let \(R,S\) be rings in independent universes \(u_R,u_S\), and let \(E\), in universe
\(u_E\), have commuting left \(S\) and right \(R\) actions on an additive commutative group.
For module carrier universe \(u_M\), set \(H=\max(u_E,u_M)\), \(\mathcal
T_E=E\otimes_R-:\mathsf{Mod}_R^{u_M}\to\mathsf{Mod}_S^{H}\), and let \(C_E\) be its
degreewise integer-cochain functor.

Let \(K\) be an integer cochain complex, \(i,j\in\mathbb Z\), \(e\in E\), and \(x\in K^i\),
with the native integer actions induced from \(R\).

\[
d_{i,j}^{C_EK}([e,x])=[e,d_{i,j}^{K}(x)]\in E\otimes_R K^j.
\]

The coefficient factor is retained in its original position.

Source: derived here. -/
theorem bimoduleTensorCochain_d_mk (K : CochainComplex (ModuleCat.{uM} R) ℤ)
    (i j : ℤ) (e : E) (x : K.X i) :
    letI : Module ℤ (K.X i) := Module.compHom (K.X i) (algebraMap ℤ R)
    letI : Module ℤ (K.X j) := Module.compHom (K.X j) (algebraMap ℤ R)
    (((bimoduleTensorCochain (S := S) E).obj K).d i j).hom
        (TensorProduct.Balanced.mk ℤ R E (K.X i) e x) =
      TensorProduct.Balanced.mk ℤ R E (K.X j) e ((K.d i j).hom x) := by
  let : Module ℤ (K.X i) := Module.compHom (K.X i) (algebraMap ℤ R)
  let : Module ℤ (K.X j) := Module.compHom (K.X j) (algebraMap ℤ R)
  exact BalancedTensor.Left.map_mk ℤ R S E (K.d i j) e x

/-- **A cochain map on an ordered pure tensor.**

Let \(R,S\) be rings in independent universes \(u_R,u_S\), and let \(E\), in universe
\(u_E\), have commuting left \(S\) and right \(R\) actions on an additive commutative group.
For module carrier universe \(u_M\), set \(H=\max(u_E,u_M)\), \(\mathcal
T_E=E\otimes_R-:\mathsf{Mod}_R^{u_M}\to\mathsf{Mod}_S^{H}\), and let \(C_E\) be its
degreewise integer-cochain functor.

Let \(f:K\to L\), \(j\in\mathbb Z\), \(e\in E\), and \(x\in K^j\), with the native integer
actions on the module factors.

\[
(C_Ef)^j([e,x])=[e,f^j(x)]\in E\otimes_R L^j.
\]

Only the original module-map component acts on the second factor.

Source: derived here. -/
theorem bimoduleTensorCochain_map_mk {K L : CochainComplex (ModuleCat.{uM} R) ℤ}
    (f : K ⟶ L) (j : ℤ) (e : E) (x : K.X j) :
    letI : Module ℤ (K.X j) := Module.compHom (K.X j) (algebraMap ℤ R)
    letI : Module ℤ (L.X j) := Module.compHom (L.X j) (algebraMap ℤ R)
    (((bimoduleTensorCochain (S := S) E).map f).f j).hom
        (TensorProduct.Balanced.mk ℤ R E (K.X j) e x) =
      TensorProduct.Balanced.mk ℤ R E (L.X j) e ((f.f j).hom x) := by
  let : Module ℤ (K.X j) := Module.compHom (K.X j) (algebraMap ℤ R)
  let : Module ℤ (L.X j) := Module.compHom (L.X j) (algebraMap ℤ R)
  exact BalancedTensor.Left.map_mk ℤ R S E (f.f j) e x

/-- **The original tensor cochain of zero is zero.**

Let \(R,S\) be rings in independent universes \(u_R,u_S\), and let \(E\), in universe
\(u_E\), have commuting left \(S\) and right \(R\) actions on an additive commutative group.
For module carrier universe \(u_M\), set \(H=\max(u_E,u_M)\), \(\mathcal
T_E=E\otimes_R-:\mathsf{Mod}_R^{u_M}\to\mathsf{Mod}_S^{H}\), and let \(C_E\) be its
degreewise integer-cochain functor.

\[
C_E(0)\quad\text{is a zero object of }\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_S^{H}).
\]

This uses the original additive tensor functor and requires no Tor-vanishing hypothesis.

Source: derived here. -/
theorem bimoduleTensorCochain_zero :
    IsZero ((bimoduleTensorCochain (R := R) (S := S) E).obj
      (0 : CochainComplex (ModuleCat.{uM} R) ℤ)) :=
  (bimoduleTensorCochain (R := R) (S := S) E).map_isZero (isZero_zero _)

end OriginalCarriers

section RightFlat

variable {R S : Type u} [Ring R] [Ring S]
  (E : Type u) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
  [SMulCommClass S Rᵐᵒᵖ E]
  (hE : ∀ N : ModuleCat.{u} R,
    IsZero (((BalancedTensor.torFirst R 1).obj (ModuleCat.of Rᵐᵒᵖ E)).obj N))

include hE

/-- **The stated Tor-one criterion gives homology preservation.**

Let \(R,S,E\) be in a common universe \(u\), with rings \(R,S\) and commuting left \(S\),
right \(R\) actions on the additive commutative group \(E\). Put \(\mathcal
T_E=E\otimes_R-\) and let \(C_E\) be its integer-cochain prolongation. Assume the stated
native Tor criterion \(\operatorname{Tor}_1^R(E,N)=0\) for every \(N\in\mathsf{Mod}_R^u\).

\[
\mathcal T_E:\mathsf{Mod}_R^u\longrightarrow\mathsf{Mod}_S^u\quad\text{preserves homology}.
\]

The native tensor exactness and homology comparison follow from the declared criterion.

Source: derived here. -/
theorem bimoduleTensor_preservesHomology :
    (BalancedTensor.Left.functor ℤ R S E :
      ModuleCat.{u} R ⥤ ModuleCat.{u} S).PreservesHomology := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := BalancedTensor.Left.functor ℤ R S E
  let : PreservesFiniteLimits F := bimoduleTensor_preservesFiniteLimits_of_torFirst_one E hE
  let : PreservesFiniteColimits F := bimoduleTensor_preservesFiniteColimits E
  infer_instance

/-- **Homology commutes with the actual degreewise tensor.**

Let \(R,S,E\) be in a common universe \(u\), with rings \(R,S\) and commuting left \(S\),
right \(R\) actions on the additive commutative group \(E\). Put \(\mathcal
T_E=E\otimes_R-\) and let \(C_E\) be its integer-cochain prolongation. Assume the stated
native Tor criterion \(\operatorname{Tor}_1^R(E,N)=0\) for every \(N\in\mathsf{Mod}_R^u\).

Let \(K\in\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\), and \(j\in\mathbb Z\).

\[
\chi_{K,j}:H^j(C_EK)\cong E\otimes_R H^j(K)\quad\text{in }\mathsf{Mod}_S^u.
\]

The isomorphism is the canonical comparison for the actual tensor functor.

Source: derived here. -/
def bimoduleTensorCochainHomologyIso (K : CochainComplex (ModuleCat.{u} R) ℤ) (j : ℤ) :
    ((bimoduleTensorCochain (S := S) E).obj K).homology j ≅
      (BalancedTensor.Left.functor ℤ R S E).obj (K.homology j) := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := BalancedTensor.Left.functor ℤ R S E
  let : F.PreservesHomology := bimoduleTensor_preservesHomology E hE
  exact (K.sc j).mapHomologyIso F

/-- **Naturality of the actual tensor homology comparison.**

Let \(R,S,E\) be in a common universe \(u\), with rings \(R,S\) and commuting left \(S\),
right \(R\) actions on the additive commutative group \(E\). Put \(\mathcal
T_E=E\otimes_R-\) and let \(C_E\) be its integer-cochain prolongation. Assume the stated
native Tor criterion \(\operatorname{Tor}_1^R(E,N)=0\) for every \(N\in\mathsf{Mod}_R^u\).

Let \(f:K\to L\) be an original cochain map, \(j\in\mathbb Z\), and use
\(\chi_{K,j},\chi_{L,j}\) for the native homology comparisons.

\[
\chi_{L,j}\circ H^j(C_Ef)=\mathcal T_E(H^j(f))\circ\chi_{K,j}.
\]

Every map comes from the original cochain component and its native homology map.

Source: derived here. -/
theorem bimoduleTensorCochainHomologyIso_hom_naturality
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) (j : ℤ) :
    HomologicalComplex.homologyMap ((bimoduleTensorCochain (S := S) E).map f) j ≫
        (bimoduleTensorCochainHomologyIso E hE L j).hom =
      (bimoduleTensorCochainHomologyIso E hE K j).hom ≫
        (BalancedTensor.Left.functor ℤ R S E).map (HomologicalComplex.homologyMap f j) := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := BalancedTensor.Left.functor ℤ R S E
  let : F.PreservesHomology := bimoduleTensor_preservesHomology E hE
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} R) (.up ℤ) j).map f) F

/-- **Tensor preserves a quasi-isomorphism at a specified degree.**

Let \(R,S,E\) be in a common universe \(u\), with rings \(R,S\) and commuting left \(S\),
right \(R\) actions on the additive commutative group \(E\). Put \(\mathcal
T_E=E\otimes_R-\) and let \(C_E\) be its integer-cochain prolongation. Assume the stated
native Tor criterion \(\operatorname{Tor}_1^R(E,N)=0\) for every \(N\in\mathsf{Mod}_R^u\).

Let \(f:K\to L\), let \(j\in\mathbb Z\), and assume that \(H^j(f)\) is an isomorphism.

\[
H^j(C_Ef)\quad\text{is an isomorphism}.
\]

This retains the specified original integer degree and the stated Tor-one criterion.

Source: derived here. -/
theorem bimoduleTensorCochain_quasiIsoAt
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) (j : ℤ) [QuasiIsoAt f j] :
    QuasiIsoAt ((bimoduleTensorCochain (S := S) E).map f) j := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := BalancedTensor.Left.functor ℤ R S E
  let : F.PreservesHomology := bimoduleTensor_preservesHomology E hE
  exact HomologicalComplex.quasiIsoAt_map_of_preservesHomology f F j

/-- **Tensor preserves original quasi-isomorphisms.**

Let \(R,S,E\) be in a common universe \(u\), with rings \(R,S\) and commuting left \(S\),
right \(R\) actions on the additive commutative group \(E\). Put \(\mathcal
T_E=E\otimes_R-\) and let \(C_E\) be its integer-cochain prolongation. Assume the stated
native Tor criterion \(\operatorname{Tor}_1^R(E,N)=0\) for every \(N\in\mathsf{Mod}_R^u\).

Let \(f:K\to L\) be an original cochain quasi-isomorphism.

\[
C_E(f):C_EK\longrightarrow C_EL\quad\text{is a quasi-isomorphism}.
\]

The result follows degreewise from the actual tensor homology comparisons.

Source: derived here. -/
theorem bimoduleTensorCochain_quasiIso
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((bimoduleTensorCochain (S := S) E).map f) := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := BalancedTensor.Left.functor ℤ R S E
  let : F.PreservesHomology := bimoduleTensor_preservesHomology E hE
  exact HomologicalComplex.quasiIso_map_of_preservesHomology f F

end RightFlat

end ModuleCat

end
