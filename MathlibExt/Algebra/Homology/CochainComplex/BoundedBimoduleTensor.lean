/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainComplex.BimoduleTensor
public import MathlibExt.Algebra.Homology.CochainComplex.BoundedFunctor

/-!
# The original bounded finite-module bimodule tensor

The objects are the existing finite-support cochains of finite left
modules. Tensoring uses the existing finite-module functor in each
original degree. Forgetting finite generation gives the original ambient
cochain tensor with the same differentials and component maps.

The canonical right-flatness criterion earns preservation of ambient
quasi-isomorphisms. Original invertible bimodule contractions earn the
finite coefficients and give the actual bounded Morita equivalence.
Neither the bounded objects nor their ambient weak equivalences require
the finite-module categories to be abelian or their rings Noetherian.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

namespace CochainComplex.Bounded

variable (R : Type u) [Ring R]

/-- **The ambient inclusion of bounded finite-module cochains.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

\[
\iota_R:\mathcal B_R\longrightarrow\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u).
\]

It forgets finite generation in the actual original terms and retains their maps.

Source: derived here. -/
abbrev fgModuleAmbient :
    Bounded (FGModuleCat.{u} R) ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  ι (FGModuleCat.{u} R) ⋙
    (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).mapHomologicalComplex (.up ℤ)

/-- **Ambient quasi-isomorphisms of bounded finite-module cochains.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

\[
\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f)).
\]

This defines the weak-equivalence class using ambient module homology.

Source: derived here. -/
abbrev fgModuleQuasiIsomorphisms : MorphismProperty (Bounded (FGModuleCat.{u} R)) :=
  (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ)).inverseImage (fgModuleAmbient R)

/-- **The literal ambient quasi-isomorphism criterion.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(f:K\to L\) be a morphism in \(\mathcal B_R\).

\[
\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f)).
\]

The criterion uses the given bounded cochain map, without another model of its homology.

Source: derived here. -/
theorem fgModuleQuasiIsomorphisms_iff {K L : Bounded (FGModuleCat.{u} R)} (f : K ⟶ L) :
    fgModuleQuasiIsomorphisms R f ↔ QuasiIso ((fgModuleAmbient R).map f) := Iff.rfl

variable {R}
variable {S : Type u} [Ring S]
  (E : Type u) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
  [SMulCommClass S Rᵐᵒᵖ E] [Module.Finite S E]

/-- **The bounded tensor of finite-module cochains.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

\[
T_E^b:\mathcal B_R\longrightarrow\mathcal B_S.
\]

The original finite-module tensor is prolonged termwise and restricted to its actual bounded
objects.

Source: derived here. -/
abbrev bimoduleTensor : Bounded (FGModuleCat.{u} R) ⥤ Bounded (FGModuleCat.{u} S) :=
  (FGModuleCat.bimoduleTensor (R := R) (S := S) E).mapCochainComplexBounded

/-- **The underlying module of a bounded tensor term.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(K\in\mathcal B_R\) and \(j\in\mathbb Z\).

\[
(T_E^bK)^j=E\otimes_R K^j\quad\text{as an ambient }S\text{-module}.
\]

The displayed equality reads the actual underlying finite-module term.

Source: derived here. -/
theorem bimoduleTensor_obj_X_obj (K : Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    (((bimoduleTensor (S := S) E).obj K).obj.X j).obj =
      (ModuleCat.BalancedTensor.Left.functor ℤ R S E).obj ((K.obj.X j).obj) := rfl

/-- **The underlying bounded tensor differential.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(K\in\mathcal B_R\) and \(i,j\in\mathbb Z\).

\[
d_{i,j}^{T_E^bK}=\mathcal T_E(d_{i,j}^{K}):E\otimes_R K^i\longrightarrow E\otimes_R K^j.
\]

The equality is the underlying original module morphism.

Source: derived here. -/
theorem bimoduleTensor_obj_d_hom (K : Bounded (FGModuleCat.{u} R)) (i j : ℤ) :
    (((bimoduleTensor (S := S) E).obj K).obj.d i j).hom =
      (ModuleCat.BalancedTensor.Left.functor ℤ R S E).map ((K.obj.d i j).hom) := rfl

/-- **The underlying component of a bounded tensor map.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(f:K\to L\) in \(\mathcal B_R\), and \(j\in\mathbb Z\).

\[
(T_E^bf)^j=\mathcal T_E(f^j):E\otimes_R K^j\longrightarrow E\otimes_R L^j.
\]

The actual original module component is mapped by the balanced tensor functor.

Source: derived here. -/
theorem bimoduleTensor_map_f_hom {K L : Bounded (FGModuleCat.{u} R)} (f : K ⟶ L) (j : ℤ) :
    (((bimoduleTensor (S := S) E).map f).hom.f j).hom =
      (ModuleCat.BalancedTensor.Left.functor ℤ R S E).map ((f.hom.f j).hom) := rfl

/-- **Each bounded tensor term is finitely generated over the target ring.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(K\in\mathcal B_R\) and \(j\in\mathbb Z\).

\[
E\otimes_R K^j\quad\text{is finitely generated over }S.
\]

The stated finite generation of E and of the input term gives the native output finiteness.

Source: derived here. -/
theorem bimoduleTensor_obj_finite (K : Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    Module.Finite S (((bimoduleTensor (S := S) E).obj K).obj.X j) := inferInstance

/-- **The original bounded support window is preserved.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(K\in\mathcal B_R\), \(a,b,j\in\mathbb Z\), and assume \(K^j=0\) outside \([a,b]\),
with the chosen \(j\) outside that interval.

\[
(T_E^bK)^j\quad\text{is a zero object}.
\]

The given original support window is retained term by term.

Source: derived here. -/
theorem bimoduleTensor_obj_isZero_outside (K : Bounded (FGModuleCat.{u} R)) (a b : ℤ)
    (hK : ∀ j : ℤ, j < a ∨ b < j → IsZero (K.obj.X j)) (j : ℤ)
    (hj : j < a ∨ b < j) : IsZero (((bimoduleTensor (S := S) E).obj K).obj.X j) :=
  (FGModuleCat.bimoduleTensor (R := R) (S := S) E).map_isZero (hK j hj)

/-- **A bounded tensor differential on a pure class.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(K\in\mathcal B_R\), \(i,j\in\mathbb Z\), \(e\in E\), and \(x\in K^i\), with native
integer actions.

\[
d_{i,j}^{T_E^bK}([e,x])=[e,d_{i,j}^{K}(x)]\in E\otimes_R K^j.
\]

The ordered coefficient factor is unchanged.

Source: derived here. -/
theorem bimoduleTensor_d_mk (K : Bounded (FGModuleCat.{u} R)) (i j : ℤ)
    (e : E) (x : K.obj.X i) :
    letI : Module ℤ (K.obj.X i) := Module.compHom (K.obj.X i) (algebraMap ℤ R)
    letI : Module ℤ (K.obj.X j) := Module.compHom (K.obj.X j) (algebraMap ℤ R)
    (((bimoduleTensor (S := S) E).obj K).obj.d i j).hom.hom
        (TensorProduct.Balanced.mk ℤ R E (K.obj.X i) e x) =
      TensorProduct.Balanced.mk ℤ R E (K.obj.X j) e ((K.obj.d i j).hom.hom x) := by
  let : Module ℤ (K.obj.X i) := Module.compHom (K.obj.X i) (algebraMap ℤ R)
  let : Module ℤ (K.obj.X j) := Module.compHom (K.obj.X j) (algebraMap ℤ R)
  exact FGModuleCat.bimoduleTensor_map_mk (R := R) (S := S) E (K.obj.d i j) e x

/-- **A bounded cochain map on a pure tensor class.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(f:K\to L\) in \(\mathcal B_R\), \(j\in\mathbb Z\), \(e\in E\), and \(x\in K^j\).

\[
(T_E^bf)^j([e,x])=[e,f^j(x)]\in E\otimes_R L^j.
\]

Only the original module factor is changed by the given cochain map.

Source: derived here. -/
theorem bimoduleTensor_map_mk {K L : Bounded (FGModuleCat.{u} R)}
    (f : K ⟶ L) (j : ℤ) (e : E) (x : K.obj.X j) :
    letI : Module ℤ (K.obj.X j) := Module.compHom (K.obj.X j) (algebraMap ℤ R)
    letI : Module ℤ (L.obj.X j) := Module.compHom (L.obj.X j) (algebraMap ℤ R)
    (((bimoduleTensor (S := S) E).map f).hom.f j).hom.hom
        (TensorProduct.Balanced.mk ℤ R E (K.obj.X j) e x) =
      TensorProduct.Balanced.mk ℤ R E (L.obj.X j) e ((f.hom.f j).hom.hom x) := by
  let : Module ℤ (K.obj.X j) := Module.compHom (K.obj.X j) (algebraMap ℤ R)
  let : Module ℤ (L.obj.X j) := Module.compHom (L.obj.X j) (algebraMap ℤ R)
  exact FGModuleCat.bimoduleTensor_map_mk (R := R) (S := S) E (f.hom.f j) e x

/-- **The ambient square for bounded tensor.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(C_E\) be the original integer-cochain tensor functor on ambient modules.

\[
\alpha_E:\iota_S\circ T_E^b\cong C_E\circ\iota_R.
\]

This is the native forgetting square, prolonged from the original finite-module tensor.

Source: derived here. -/
def bimoduleTensorAmbientIso :
    bimoduleTensor (R := R) (S := S) E ⋙ fgModuleAmbient S ≅
      fgModuleAmbient R ⋙ ModuleCat.bimoduleTensorCochain (S := S) E := Iso.refl _

/-- **Each ambient comparison term is the original identity.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(K\in\mathcal B_R\), \(j\in\mathbb Z\), and let \(\alpha_E\) be the bounded-to-ambient
tensor comparison.

\[
(\alpha_{E,K})^j=1_{E\otimes_R K^j}.
\]

The comparison retains the whole original tensor term.

Source: derived here. -/
theorem bimoduleTensorAmbientIso_hom_app_f (K : Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    ((bimoduleTensorAmbientIso (S := S) E).hom.app K).f j =
      𝟙 ((ModuleCat.BalancedTensor.Left.functor ℤ R S E).obj ((K.obj.X j).obj)) := rfl

section RightFlat

variable (hE : ∀ N : ModuleCat.{u} R,
  IsZero (((ModuleCat.BalancedTensor.torFirst R 1).obj (ModuleCat.of Rᵐᵒᵖ E)).obj N))

include hE

/-- **Ambient homology of the bounded tensor.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Assume
the stated native condition \(\operatorname{Tor}_1^R(E,N)=0\) for every ambient \(R\)-module
\(N\) in universe \(u\). Define \(\mathcal
W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use the
corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(K\in\mathcal B_R\) and \(j\in\mathbb Z\).

\[
\chi_{K,j}^{b}:H^j(\iota_S T_E^bK)\cong E\otimes_R H^j(\iota_RK).
\]

The canonical tensor homology comparison is applied in the ambient module category.

Source: derived here. -/
def bimoduleTensorAmbientHomologyIso (K : Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    ((fgModuleAmbient S).obj ((bimoduleTensor (S := S) E).obj K)).homology j ≅
      (ModuleCat.BalancedTensor.Left.functor ℤ R S E).obj
        (((fgModuleAmbient R).obj K).homology j) :=
  ModuleCat.bimoduleTensorCochainHomologyIso E hE ((fgModuleAmbient R).obj K) j

/-- **Naturality of the bounded ambient homology comparison.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Assume
the stated native condition \(\operatorname{Tor}_1^R(E,N)=0\) for every ambient \(R\)-module
\(N\) in universe \(u\). Define \(\mathcal
W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use the
corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(f:K\to L\) in \(\mathcal B_R\), \(j\in\mathbb Z\), and use \(\chi^b\) for the actual
ambient comparison.

\[
\chi_{L,j}^{b}\circ H^j(\iota_S T_E^bf)=\mathcal T_E\bigl(H^j(\iota_Rf)\bigr)\circ\chi_{K,j}^{b}.
\]

The equality retains the original bounded map and its ambient homology map.

Source: derived here. -/
theorem bimoduleTensorAmbientHomologyIso_hom_naturality
    {K L : Bounded (FGModuleCat.{u} R)} (f : K ⟶ L) (j : ℤ) :
    HomologicalComplex.homologyMap
        ((fgModuleAmbient S).map ((bimoduleTensor (S := S) E).map f)) j ≫
        (bimoduleTensorAmbientHomologyIso E hE L j).hom =
      (bimoduleTensorAmbientHomologyIso E hE K j).hom ≫
        (ModuleCat.BalancedTensor.Left.functor ℤ R S E).map
          (HomologicalComplex.homologyMap ((fgModuleAmbient R).map f) j) :=
  ModuleCat.bimoduleTensorCochainHomologyIso_hom_naturality E hE
    ((fgModuleAmbient R).map f) j

/-- **Bounded tensor preserves ambient quasi-isomorphisms.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Assume
the stated native condition \(\operatorname{Tor}_1^R(E,N)=0\) for every ambient \(R\)-module
\(N\) in universe \(u\). Define \(\mathcal
W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use the
corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(f:K\to L\) in \(\mathcal B_R\), and assume \(\iota_R(f)\) is a quasi-isomorphism.

\[
\iota_S(T_E^b(f))\quad\text{is a quasi-isomorphism}.
\]

The stated Tor-one criterion supplies the actual ambient homology comparison.

Source: derived here. -/
theorem bimoduleTensor_ambientQuasiIso {K L : Bounded (FGModuleCat.{u} R)} (f : K ⟶ L)
    (hf : QuasiIso ((fgModuleAmbient R).map f)) :
    QuasiIso ((fgModuleAmbient S).map ((bimoduleTensor (S := S) E).map f)) := by
  let : QuasiIso ((fgModuleAmbient R).map f) := hf
  exact ModuleCat.bimoduleTensorCochain_quasiIso E hE ((fgModuleAmbient R).map f)

/-- **Bounded tensor maps the declared weak-equivalence classes.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Assume
the stated native condition \(\operatorname{Tor}_1^R(E,N)=0\) for every ambient \(R\)-module
\(N\) in universe \(u\). Define \(\mathcal
W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use the
corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

\[
\mathcal W_R\subseteq(T_E^b)^{-1}(\mathcal W_S).
\]

This is forward preservation of the original ambient quasi-isomorphisms.

Source: derived here. -/
theorem bimoduleTensor_map_quasiIsomorphisms :
    fgModuleQuasiIsomorphisms R ≤
      (fgModuleQuasiIsomorphisms S).inverseImage (bimoduleTensor (S := S) E) := by
  intro K L f hf
  exact bimoduleTensor_ambientQuasiIso E hE f hf

end RightFlat

end CochainComplex.Bounded

namespace CochainComplex.Bounded

variable (R : Type u) [Ring R]

/-- **Tensoring bounded cochains with the regular bimodule.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Use \(R\) itself as the regular \(R\)-\(R\) bimodule.


Here \(T_R^b:\mathcal B_R\to\mathcal B_R\) is the bounded termwise tensor with the regular
\(R\)-\(R\) bimodule.
\[
\mu^b:T_R^b\cong1_{\mathcal B_R}.
\]

The native finite-module tensor unitor is prolonged and restricted to bounded cochains.

Source: derived here. -/
def bimoduleTensorRegularIso :
    bimoduleTensor (R := R) (S := R) R ≅ 𝟭 (Bounded (FGModuleCat.{u} R)) :=
  NatIso.mapCochainComplexBounded (FGModuleCat.bimoduleTensorUnitNatIso R) ≪≫
    Functor.mapCochainComplexBoundedIdIso

/-- **The regular tensor unitor at each bounded term.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(K\in\mathcal B_R\), \(j\in\mathbb Z\), and let \(\mu_M:R\otimes_R M\cong M\) be the
native finite-module unitor.


Here \(T_R^b:\mathcal B_R\to\mathcal B_R\) is the bounded regular tensor, and
\(\mu^b:T_R^b\cong1_{\mathcal B_R}\) is its actual unitor. The finite-module unitor
\(\mu_M:R\otimes_R M\cong M\) is unchanged.
\[
(\mu_K^b)^j=\mu_{K^j}:R\otimes_R K^j\longrightarrow K^j.
\]

The component is precisely the original regular module comparison.

Source: derived here. -/
theorem bimoduleTensorRegularIso_hom_app_f (K : Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    ((bimoduleTensorRegularIso R).hom.app K).hom.f j =
      (FGModuleCat.bimoduleTensorUnitIso R (K.obj.X j)).hom := by
  simp [bimoduleTensorRegularIso, Functor.mapCochainComplexBoundedIdIso,
    NatIso.mapCochainComplexBounded, NatTrans.mapCochainComplexBounded,
    FGModuleCat.bimoduleTensorUnitNatIso]

/-- **The regular tensor unitor on a pure bounded term.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(K\in\mathcal B_R\), \(j\in\mathbb Z\), \(r\in R\), and \(x\in K^j\), with their native
integer actions.


Here \(T_R^b:\mathcal B_R\to\mathcal B_R\) is the bounded regular tensor and
\(\mu^b:T_R^b\cong1_{\mathcal B_R}\) its actual unitor.
\[
(\mu_K^b)^j([r,x])=r\cdot x\in K^j.
\]

This retains the original regular coefficient and module element.

Source: derived here. -/
theorem bimoduleTensorRegularIso_mk (K : Bounded (FGModuleCat.{u} R)) (j : ℤ)
    (r : R) (x : K.obj.X j) :
    letI : Module ℤ R := AddCommGroup.toIntModule R
    letI : Module ℤ (K.obj.X j) := Module.compHom (K.obj.X j) (algebraMap ℤ R)
    (((bimoduleTensorRegularIso R).hom.app K).hom.f j).hom.hom
        (TensorProduct.Balanced.mk ℤ R R (K.obj.X j) r x) = r • x := by
  rw [bimoduleTensorRegularIso_hom_app_f]
  exact FGModuleCat.bimoduleTensorUnitIso_mk R (K.obj.X j) r x

variable {R}
variable {S : Type u} [Ring S]
  {E E' : Type u} [AddCommGroup E] [AddCommGroup E']
  [Module S E] [Module S E'] [Module Rᵐᵒᵖ E] [Module Rᵐᵒᵖ E']
  [SMulCommClass S Rᵐᵒᵖ E] [SMulCommClass S Rᵐᵒᵖ E']
  [Module.Finite S E] [Module.Finite S E']

/-- **A coefficient transformation of bounded tensor.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(E'\) have the same finite bimodule structures, and let \(f:E\to E'\) be \(S\)-linear
with \(f(er)=f(e)r\) for every \(r\in R\).

\[
\tau_f^b:T_E^b\Rightarrow T_{E\prime}^b.
\]

The actual coefficient map gives the original termwise bounded natural transformation.

Source: derived here. -/
def bimoduleTensorTransformation (f : E →ₗ[S] E')
    (hR : ∀ (r : R) (e : E), f (MulOpposite.op r • e) = MulOpposite.op r • f e) :
    bimoduleTensor (R := R) (S := S) E ⟶ bimoduleTensor (R := R) (S := S) E' :=
  NatTrans.mapCochainComplexBounded (FGModuleCat.bimoduleTensorTransformation f hR)

/-- **Each bounded coefficient component is the original quotient map.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(E'\) be an additive commutative S-R bimodule with commuting actions and finite
generation over S. Let \(f:E\to E'\) be S-linear with \(f(xr)=f(x)r\) for \(x\in E,r\in R\).
Let \(K\in\mathcal B_R\), \(j\in\mathbb Z\).

\[
(\tau_{f,K}^b)^j:E\otimes_R K^j\longrightarrow E'\otimes_R K^j,\qquad[e,x]\longmapsto[f(e),x].
\]

This is the original finite-module coefficient component.

Source: derived here. -/
theorem bimoduleTensorTransformation_app_f (f : E →ₗ[S] E')
    (hR : ∀ (r : R) (e : E), f (MulOpposite.op r • e) = MulOpposite.op r • f e)
    (K : Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    ((bimoduleTensorTransformation f hR).app K).hom.f j =
      FGModuleCat.bimoduleTensorCoefficientComponent f hR (K.obj.X j) := rfl

/-- **A coefficient isomorphism of bounded tensor.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(E'\) have the same finite bimodule structures, and let \(e:E\cong E'\) be an
\(S\)-linear equivalence compatible with the right-R action.

\[
\beta_e^b:T_E^b\cong T_{E\prime}^b.
\]

The original coefficient equivalence and its actual inverse are prolonged to bounded
cochains.

Source: derived here. -/
def bimoduleTensorCoefficientIso (e : E ≃ₗ[S] E')
    (hR : ∀ (r : R) (x : E), e (MulOpposite.op r • x) = MulOpposite.op r • e x) :
    bimoduleTensor (R := R) (S := S) E ≅ bimoduleTensor (R := R) (S := S) E' :=
  NatIso.mapCochainComplexBounded (FGModuleCat.bimoduleTensorIso e hR)

/-- **The original coefficient isomorphism on each bounded term.**

Let \(R\) be a ring in universe \(u\). Write \(\mathcal B_R\) for bounded integer cochain
complexes of finitely generated \(R\)-modules, and \(\iota_R:\mathcal
B_R\to\operatorname{Cochain}_{\mathbb Z}(\mathsf{Mod}_R^u)\) for the actual ambient
inclusion. Homology and quasi-isomorphisms are read in the ambient module category. Let
\(S\) be a ring in the same universe and let \(E\) be an additive commutative group with
commuting left \(S\), right \(R\) actions and finite generation over \(S\). Write \(\mathcal
T_E=E\otimes_R-\) and \(T_E^b:\mathcal B_R\to\mathcal B_S\) for the bounded tensor. Define
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\); for \(S\), use
the corresponding \(\mathcal B_S,\iota_S,\mathcal W_S\) whenever that ring is present.

Let \(E'\) be an additive commutative S-R bimodule with commuting actions and finite
generation over S. Let \(e:E\cong E'\) be an S-linear equivalence with \(e(xr)=e(x)r\) for
\(x\in E,r\in R\). Let \(K\in\mathcal B_R\), \(j\in\mathbb Z\).

\[
(\beta_{e,K}^b)^j:E\otimes_R K^j\longrightarrow E'\otimes_R K^j,\qquad[x,m]\longmapsto[e(x),m].
\]

This is the original finite-module coefficient isomorphism component.

Source: derived here. -/
theorem bimoduleTensorCoefficientIso_hom_app_f (e : E ≃ₗ[S] E')
    (hR : ∀ (r : R) (x : E), e (MulOpposite.op r • x) = MulOpposite.op r • e x)
    (K : Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    ((bimoduleTensorCoefficientIso e hR).hom.app K).hom.f j =
      (FGModuleCat.bimoduleTensorIso e hR).hom.app (K.obj.X j) := rfl

end CochainComplex.Bounded

namespace CochainComplex.Bounded

variable {R S T : Type u} [Ring R] [Ring S] [Ring T]
  (E F : Type u) [AddCommGroup E] [AddCommGroup F]
  [Module S E] [Module Rᵐᵒᵖ E] [SMulCommClass S Rᵐᵒᵖ E] [Module.Finite S E]
  [Module T F] [Module Sᵐᵒᵖ F] [SMulCommClass T Sᵐᵒᵖ F] [Module.Finite T F]

/-- **The composite coefficient on bounded cochains.**

Let \(R,S,T\) be rings in universe \(u\), let \(E\) be an \(S\)-\(R\) bimodule finitely
generated over \(S\), and let \(F\) be a \(T\)-\(S\) bimodule finitely generated over \(T\),
with commuting actions. Write \(\mathcal B_A\) for bounded finite-module cochains over a
ring \(A\), and \(T_E^b,T_F^b\) for the actual bounded tensor functors.

\[
T_{F\otimes_S E}^{b}:\mathcal B_R\longrightarrow\mathcal B_T.
\]

The existing composite finite-module tensor is prolonged and restricted to bounded objects.

Source: derived here. -/
abbrev bimoduleTensorComposite : Bounded (FGModuleCat.{u} R) ⥤ Bounded (FGModuleCat.{u} T) :=
  Functor.mapCochainComplexBounded
    (FGModuleCat.bimoduleTensorCompositeFunctor (R := R) (S := S) (T := T) E F)

/-- **The actual bounded tensor associator.**

Let \(R,S,T\) be rings in universe \(u\), let \(E\) be an \(S\)-\(R\) bimodule finitely
generated over \(S\), and let \(F\) be a \(T\)-\(S\) bimodule finitely generated over \(T\),
with commuting actions. Write \(\mathcal B_A\) for bounded finite-module cochains over a
ring \(A\), and \(T_E^b,T_F^b\) for the actual bounded tensor functors.

\[
a^b:T_{F\otimes_S E}^{b}\cong T_F^b\circ T_E^b.
\]

The native finite-module associator supplies the comparison in every original degree.

Source: derived here. -/
def bimoduleTensorCompIso :
    bimoduleTensorComposite (R := R) (S := S) (T := T) E F ≅
      bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F :=
  NatIso.mapCochainComplexBounded
    (FGModuleCat.bimoduleTensorCompNatIso (R := R) (S := S) (T := T) E F) ≪≫
      (Functor.mapCochainComplexBoundedCompIso
        (FGModuleCat.bimoduleTensor (R := R) (S := S) E)
        (FGModuleCat.bimoduleTensor (R := S) (S := T) F)).symm

/-- **The finite-module associator in each bounded term.**

Let \(R,S,T\) be rings in universe \(u\), let \(E\) be an \(S\)-\(R\) bimodule finitely
generated over \(S\), and let \(F\) be a \(T\)-\(S\) bimodule finitely generated over \(T\),
with commuting actions. Write \(\mathcal B_A\) for bounded finite-module cochains over a
ring \(A\), and \(T_E^b,T_F^b\) for the actual bounded tensor functors.

Let \(K\in\mathcal B_R\), \(j\in\mathbb Z\), and use \(a^b\) for the bounded associator.

\[
(a_K^b)^j : (F\otimes_S E)\otimes_R K^j \longrightarrow  F\otimes_S(E\otimes_R K^j) ,  \qquad
[[f , e] , x] \longmapsto [f , [e , x]].
\]

The component is the actual original finite-module tensor associator.

Source: derived here. -/
theorem bimoduleTensorCompIso_hom_app_f (K : Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    ((bimoduleTensorCompIso (R := R) (S := S) (T := T) E F).hom.app K).hom.f j =
      (FGModuleCat.bimoduleTensorCompIso (R := R) (S := S) (T := T) E F (K.obj.X j)).hom := by
  simp [bimoduleTensorCompIso, Functor.mapCochainComplexBoundedCompIso,
    NatIso.mapCochainComplexBounded, NatTrans.mapCochainComplexBounded,
    FGModuleCat.bimoduleTensorCompNatIso]

end CochainComplex.Bounded

namespace CochainComplex.Bounded

variable (R S P Q : Type u) [Ring R] [Ring S]
  [AddCommGroup P] [AddCommGroup Q]
  [Module R P] [Module Sᵐᵒᵖ P] [SMulCommClass R Sᵐᵒᵖ P]
  [Module S Q] [Module Rᵐᵒᵖ Q] [SMulCommClass S Rᵐᵒᵖ Q]
  (a : letI := TensorProduct.Balanced.leftModule ℤ S R P Q
    letI := TensorProduct.Balanced.rightModule ℤ S R P Q
    TensorProduct.Balanced ℤ S P Q ≃ₗ[Rᵐᵒᵖ] R)
  (ha : letI := TensorProduct.Balanced.leftModule ℤ S R P Q
    letI := TensorProduct.Balanced.rightModule ℤ S R P Q
    ∀ (r : R) (x : TensorProduct.Balanced ℤ S P Q), a (r • x) = r * a x)
  (b : letI := TensorProduct.Balanced.leftModule ℤ R S Q P
    letI := TensorProduct.Balanced.rightModule ℤ R S Q P
    TensorProduct.Balanced ℤ R Q P ≃ₗ[Sᵐᵒᵖ] S)
  (hb : letI := TensorProduct.Balanced.leftModule ℤ R S Q P
    letI := TensorProduct.Balanced.rightModule ℤ R S Q P
    ∀ (s : S) (x : TensorProduct.Balanced ℤ R Q P), b (s • x) = s * b x)

local notation "e₀" => ModuleCat.bimoduleTensorMoritaEquivalence R S P Q a ha b hb

/-- **The actual Morita equivalence of bounded finite-module cochains.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. For \(A=R,S\), let \(\iota_A\) be the ambient cochain inclusion and \(\mathcal
W_A(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_A(f))\).

\[
\mathscr E^b:\mathcal B_R\simeq\mathcal B_S.
\]

The given native bimodule contractions earn the finite-module equivalence and its bounded
prolongation.

Source: derived here. -/
def bimoduleTensorMoritaEquivalence :
    Bounded (FGModuleCat.{u} R) ≌ Bounded (FGModuleCat.{u} S) :=
  (e₀).fgModuleCatEquivalence.mapCochainComplexBounded

/-- **The forward bounded Morita functor is tensor with Q.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. For \(A=R,S\), let \(\iota_A\) be the ambient cochain inclusion and \(\mathcal
W_A(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_A(f))\).


Here \(T_Q^b:\mathcal B_R\to\mathcal B_S\) is the bounded termwise Q tensor, using finite
generation of Q earned from the original Morita contractions.
\[
(\mathscr E^b)_{\mathrm{forward}}=T_Q^b:\mathcal B_R\longrightarrow\mathcal B_S.
\]

Finite generation of Q is supplied by the original Morita properties.

Source: derived here. -/
theorem bimoduleTensorMoritaEquivalence_functor :
    (bimoduleTensorMoritaEquivalence R S P Q a ha b hb).functor =
      letI := (ModuleCat.bimoduleTensorMorita_properties R S P Q a ha b hb).2.1
      bimoduleTensor (R := R) (S := S) Q := rfl

/-- **The inverse bounded Morita functor is tensor with P.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. For \(A=R,S\), let \(\iota_A\) be the ambient cochain inclusion and \(\mathcal
W_A(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_A(f))\).


Here \(T_P^b:\mathcal B_S\to\mathcal B_R\) is the bounded termwise P tensor, using finite
generation of P earned from the original Morita contractions.
\[
(\mathscr E^b)_{\mathrm{inverse}}=T_P^b:\mathcal B_S\longrightarrow\mathcal B_R.
\]

Finite generation of P is supplied by the same original Morita properties.

Source: derived here. -/
theorem bimoduleTensorMoritaEquivalence_inverse :
    (bimoduleTensorMoritaEquivalence R S P Q a ha b hb).inverse =
      letI := (ModuleCat.bimoduleTensorMorita_properties R S P Q a ha b hb).1
      bimoduleTensor (R := S) (S := R) P := rfl

/-- **The bounded Morita unit at each finite-module term.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. For \(A=R,S\), let \(\iota_A\) be the ambient cochain inclusion and \(\mathcal
W_A(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_A(f))\).

Let \(K\in\mathcal B_R\) and \(j\in\mathbb Z\).


Here \(T_Q=Q\otimes_R-\) and \(T_P=P\otimes_S-\) are the actual finite-module tensor
functors in the Morita unit component.
\[
(\eta_K^b)^j=\eta_{K^j}^{fg}:K^j\longrightarrow T_P T_Q(K^j).
\]

This is the original finite-module Morita unit component.

Source: derived here. -/
theorem bimoduleTensorMoritaEquivalence_unitIso_hom_app_f
    (K : Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    ((bimoduleTensorMoritaEquivalence R S P Q a ha b hb).unitIso.hom.app K).hom.f j =
      (e₀).fgModuleCatEquivalence.unitIso.hom.app (K.obj.X j) :=
  Equivalence.mapCochainComplexBounded_unitIso_hom_app_f _ K j

/-- **The bounded Morita counit at each finite-module term.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. For \(A=R,S\), let \(\iota_A\) be the ambient cochain inclusion and \(\mathcal
W_A(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_A(f))\).

Let \(K\in\mathcal B_S\) and \(j\in\mathbb Z\).


Here \(T_Q=Q\otimes_R-\) and \(T_P=P\otimes_S-\) are the actual finite-module tensor
functors in the Morita counit component.
\[
(\epsilon_K^b)^j=\epsilon_{K^j}^{fg}:T_Q T_P(K^j)\longrightarrow K^j.
\]

This is the original finite-module Morita counit component.

Source: derived here. -/
theorem bimoduleTensorMoritaEquivalence_counitIso_hom_app_f
    (K : Bounded (FGModuleCat.{u} S)) (j : ℤ) :
    ((bimoduleTensorMoritaEquivalence R S P Q a ha b hb).counitIso.hom.app K).hom.f j =
      (e₀).fgModuleCatEquivalence.counitIso.hom.app (K.obj.X j) :=
  Equivalence.mapCochainComplexBounded_counitIso_hom_app_f _ K j

/-- **The underlying module of the bounded Morita unit.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. For \(A=R,S\), let \(\iota_A\) be the ambient cochain inclusion and \(\mathcal
W_A(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_A(f))\).

Let \(K\in\mathcal B_R\) and \(j\in\mathbb Z\).

\[
\bigl((\eta_K^b)^j\bigr)_{\mathrm{ambient}}=\eta_{K^j}^{mod}.
\]

Forgetting finite generation gives the actual ambient module-equivalence unit.

Source: derived here. -/
theorem bimoduleTensorMoritaEquivalence_unitIso_module
    (K : Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    (((bimoduleTensorMoritaEquivalence R S P Q a ha b hb).unitIso.hom.app K).hom.f j).hom =
      (e₀).eqv.unitIso.hom.app ((K.obj.X j).obj) := by
  rw [bimoduleTensorMoritaEquivalence_unitIso_hom_app_f]
  rfl

/-- **The underlying module of the bounded Morita counit.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. For \(A=R,S\), let \(\iota_A\) be the ambient cochain inclusion and \(\mathcal
W_A(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_A(f))\).

Let \(K\in\mathcal B_S\) and \(j\in\mathbb Z\).

\[
\bigl((\epsilon_K^b)^j\bigr)_{\mathrm{ambient}}=\epsilon_{K^j}^{mod}.
\]

Forgetting finite generation gives the actual ambient module-equivalence counit.

Source: derived here. -/
theorem bimoduleTensorMoritaEquivalence_counitIso_module
    (K : Bounded (FGModuleCat.{u} S)) (j : ℤ) :
    (((bimoduleTensorMoritaEquivalence R S P Q a ha b hb).counitIso.hom.app K).hom.f j).hom =
      (e₀).eqv.counitIso.hom.app ((K.obj.X j).obj) := by
  rw [bimoduleTensorMoritaEquivalence_counitIso_hom_app_f]
  rfl

/-- **The forward Morita tensor preserves ambient quasi-isomorphisms.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. For \(A=R,S\), let \(\iota_A\) be the ambient cochain inclusion and \(\mathcal
W_A(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_A(f))\).


Here \(T_Q^b:\mathcal B_R\to\mathcal B_S\) is the bounded termwise Q tensor with its earned
finite generation and right-flatness criterion.
\[
\mathcal W_R\subseteq(T_Q^b)^{-1}(\mathcal W_S).
\]

The required right-flatness criterion is earned from the original contraction data.

Source: derived here. -/
theorem bimoduleTensorMoritaEquivalence_map_quasiIsomorphisms :
    fgModuleQuasiIsomorphisms R ≤ (fgModuleQuasiIsomorphisms S).inverseImage
      (bimoduleTensorMoritaEquivalence R S P Q a ha b hb).functor := by
  let H := ModuleCat.bimoduleTensorMorita_properties R S P Q a ha b hb
  let : Module.Finite S Q := H.2.1
  exact bimoduleTensor_map_quasiIsomorphisms (R := R) (S := S) Q H.2.2.2

/-- **The inverse Morita tensor preserves ambient quasi-isomorphisms.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. For \(A=R,S\), let \(\iota_A\) be the ambient cochain inclusion and \(\mathcal
W_A(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_A(f))\).


Here \(T_P^b:\mathcal B_S\to\mathcal B_R\) is the bounded termwise P tensor with its earned
finite generation and right-flatness criterion.
\[
\mathcal W_S\subseteq(T_P^b)^{-1}(\mathcal W_R).
\]

The actual inverse tensor uses the flatness and finiteness earned from the same
contractions.

Source: derived here. -/
theorem bimoduleTensorMoritaEquivalence_inverse_map_quasiIsomorphisms :
    fgModuleQuasiIsomorphisms S ≤ (fgModuleQuasiIsomorphisms R).inverseImage
      (bimoduleTensorMoritaEquivalence R S P Q a ha b hb).inverse := by
  let H := ModuleCat.bimoduleTensorMorita_properties R S P Q a ha b hb
  let : Module.Finite R P := H.1
  exact bimoduleTensor_map_quasiIsomorphisms (R := S) (S := R) P H.2.2.1

end CochainComplex.Bounded

end
