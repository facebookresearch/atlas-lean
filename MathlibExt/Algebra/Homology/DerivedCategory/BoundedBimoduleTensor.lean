/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainComplex.BoundedBimoduleTensor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# Derived bounded bimodule tensor functors

The bounded derived category localizes bounded finite-module cochains at
ambient module quasi-isomorphisms. Exact tensor functors preserve this
localizer. Invertible bimodule contractions give bounded tensor functors
and their return isomorphisms, which descend to an equivalence.

The bounded cochains also map to the ambient derived category. Their tensor
comparison is induced by the exact derived functor and ambient tensor
square.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CategoryTheory.Functor

universe u wR wS

attribute [local instance] ModuleCat.BalancedTensor.Left.additive

namespace CochainComplex.Bounded

variable (R : Type u) [Ring R]

/-- **The bounded finite-module localization at ambient quasi-isomorphisms.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization.

\[
\mathcal D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}].
\]

The model uses the stated ambient weak-equivalence class on the actual bounded category.

Source: derived here. -/
abbrev FGModuleDerived := (fgModuleQuasiIsomorphisms R).Localization

/-- **The canonical bounded finite-module localization functor.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization.

\[
Q_R:\mathcal B_R\longrightarrow\mathcal D_R^{fg}.
\]

This is the original localization functor of the declared weak-equivalence class.

Source: derived here. -/
abbrev fgModuleDerivedQ : Bounded (FGModuleCat.{u} R) ⥤ FGModuleDerived R :=
  (fgModuleQuasiIsomorphisms R).Q

variable {R}
variable {S : Type u} [Ring S]
  (E : Type u) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
  [SMulCommClass S Rᵐᵒᵖ E] [Module.Finite S E]
  (hE : ∀ N : ModuleCat.{u} R,
    IsZero (((ModuleCat.BalancedTensor.torFirst R 1).obj (ModuleCat.of Rᵐᵒᵖ E)).obj N))

/-- **The bounded tensor is a localizer morphism.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization. Let \(S\) be a ring in the same universe, with the analogous
\(\mathcal B_S,\mathcal W_S,Q_S\), and let \(E\) have commuting left \(S\), right \(R\)
actions and finite generation over \(S\). Assume \(\operatorname{Tor}_1^R(E,N)=0\) for every
ambient \(R\)-module \(N\) in universe \(u\). Let \(T_E^b\) be the actual bounded tensor.

\[
(T_E^b , \, \mathcal W_R \subseteq (T_E^b)^{-1}\mathcal W_S) \in
\operatorname{LocalizerMorphism}(\mathcal W_R , \mathcal W_S).
\]

The stated Tor-one criterion supplies forward preservation of ambient quasi-isomorphisms.

Source: derived here. -/
abbrev bimoduleTensorLocalizer :
    LocalizerMorphism (fgModuleQuasiIsomorphisms R) (fgModuleQuasiIsomorphisms S) where
  functor := bimoduleTensor (R := R) (S := S) E
  map := bimoduleTensor_map_quasiIsomorphisms E hE

/-- **The native localization of the bounded tensor.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization. Let \(S\) be a ring in the same universe, with the analogous
\(\mathcal B_S,\mathcal W_S,Q_S\), and let \(E\) have commuting left \(S\), right \(R\)
actions and finite generation over \(S\). Assume \(\operatorname{Tor}_1^R(E,N)=0\) for every
ambient \(R\)-module \(N\) in universe \(u\). Let \(T_E^b\) be the actual bounded tensor.

\[
\mathbf T_E:\mathcal D_R^{fg}\longrightarrow\mathcal D_S^{fg}.
\]

The original bounded tensor descends through the actual canonical localizations.

Source: derived here. -/
abbrev bimoduleTensorDerived : FGModuleDerived R ⥤ FGModuleDerived S :=
  (bimoduleTensorLocalizer (R := R) (S := S) E hE).localizedFunctor
    (fgModuleDerivedQ R) (fgModuleDerivedQ S)

/-- **The canonical lifting of the bounded tensor.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization. Let \(S\) be a ring in the same universe, with the analogous
\(\mathcal B_S,\mathcal W_S,Q_S\), and let \(E\) have commuting left \(S\), right \(R\)
actions and finite generation over \(S\). Assume \(\operatorname{Tor}_1^R(E,N)=0\) for every
ambient \(R\)-module \(N\) in universe \(u\). Let \(T_E^b\) be the actual bounded tensor.

Let \(\mathbf T_E\) be the native localized tensor functor.

\[
\mathbf T_E\circ Q_R\cong Q_S\circ T_E^b.
\]

The registered lifting is the canonical localization construction for the given functors.

Source: derived here. -/
instance bimoduleTensorDerivedLifting :
    Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      (bimoduleTensor (R := R) (S := S) E ⋙ fgModuleDerivedQ S)
      (bimoduleTensorDerived (S := S) E hE) :=
  LocalizerMorphism.liftingLocalizedFunctor
    (bimoduleTensorLocalizer (R := R) (S := S) E hE)
    (fgModuleDerivedQ R) (fgModuleDerivedQ S)

/-- **The original localization square for bounded tensor.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization. Let \(S\) be a ring in the same universe, with the analogous
\(\mathcal B_S,\mathcal W_S,Q_S\), and let \(E\) have commuting left \(S\), right \(R\)
actions and finite generation over \(S\). Assume \(\operatorname{Tor}_1^R(E,N)=0\) for every
ambient \(R\)-module \(N\) in universe \(u\). Let \(T_E^b\) be the actual bounded tensor.

Let \(\mathbf T_E\) be the actual localized tensor.

\[
\lambda_E:\mathbf T_E\circ Q_R\cong Q_S\circ T_E^b.
\]

The square retains the original bounded functor and the original localization maps.

Source: derived here. -/
def bimoduleTensorDerivedFactors :
    fgModuleDerivedQ R ⋙ bimoduleTensorDerived (S := S) E hE ≅
      bimoduleTensor (R := R) (S := S) E ⋙ fgModuleDerivedQ S :=
  Lifting.iso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    (bimoduleTensor (R := R) (S := S) E ⋙ fgModuleDerivedQ S)
    (bimoduleTensorDerived (S := S) E hE)

/-- **Naturality of the original bounded tensor localization square.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization. Let \(S\) be a ring in the same universe, with the analogous
\(\mathcal B_S,\mathcal W_S,Q_S\), and let \(E\) have commuting left \(S\), right \(R\)
actions and finite generation over \(S\). Assume \(\operatorname{Tor}_1^R(E,N)=0\) for every
ambient \(R\)-module \(N\) in universe \(u\). Let \(T_E^b\) be the actual bounded tensor.

Let \(f:K\to L\) in \(\mathcal B_R\), and let \(\lambda_E\) be the actual factorization.

\[
\lambda_{E,L}\circ\mathbf T_E(Q_R(f))=Q_S(T_E^b(f))\circ\lambda_{E,K}.
\]

Every map is the image of the same original bounded cochain morphism.

Source: derived here. -/
theorem bimoduleTensorDerivedFactors_hom_naturality
    {K L : Bounded (FGModuleCat.{u} R)} (f : K ⟶ L) :
    (bimoduleTensorDerived (S := S) E hE).map ((fgModuleDerivedQ R).map f) ≫
        (bimoduleTensorDerivedFactors E hE).hom.app L =
      (bimoduleTensorDerivedFactors E hE).hom.app K ≫
        (fgModuleDerivedQ S).map ((bimoduleTensor (S := S) E).map f) :=
  (bimoduleTensorDerivedFactors E hE).hom.naturality f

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

local notation "eB" => bimoduleTensorMoritaEquivalence R S P Q a ha b hb

/-- **The forward bounded Morita tensor is a localizer morphism.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

\[
(F , \, \mathcal W_R \subseteq  F^{-1}\mathcal W_S) \in
\operatorname{LocalizerMorphism}(\mathcal W_R , \mathcal W_S).
\]

The original contractions supply the actual forward weak-equivalence preservation.

Source: derived here. -/
abbrev bimoduleTensorMoritaLocalizer :
    LocalizerMorphism (fgModuleQuasiIsomorphisms R) (fgModuleQuasiIsomorphisms S) where
  functor := (eB).functor
  map := bimoduleTensorMoritaEquivalence_map_quasiIsomorphisms R S P Q a ha b hb

/-- **The inverse bounded Morita tensor is a localizer morphism.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

\[
(G , \, \mathcal W_S \subseteq  G^{-1}\mathcal W_R) \in
\operatorname{LocalizerMorphism}(\mathcal W_S , \mathcal W_R).
\]

The actual inverse tensor has the corresponding earned weak-equivalence preservation.

Source: derived here. -/
abbrev bimoduleTensorMoritaInverseLocalizer :
    LocalizerMorphism (fgModuleQuasiIsomorphisms S) (fgModuleQuasiIsomorphisms R) where
  functor := (eB).inverse
  map := bimoduleTensorMoritaEquivalence_inverse_map_quasiIsomorphisms R S P Q a ha b hb

/-- **The actual localized forward Morita tensor.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

\[
D:\mathcal D_R^{fg}\longrightarrow\mathcal D_S^{fg}.
\]

The canonical localizer construction descends the original bounded tensor with Q.

Source: derived here. -/
abbrev bimoduleTensorMoritaDerivedFunctor : FGModuleDerived R ⥤ FGModuleDerived S :=
  (bimoduleTensorMoritaLocalizer R S P Q a ha b hb).localizedFunctor
    (fgModuleDerivedQ R) (fgModuleDerivedQ S)

/-- **The actual localized inverse Morita tensor.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

\[
D^{\vee}:\mathcal D_S^{fg}\longrightarrow\mathcal D_R^{fg}.
\]

The canonical inverse localizer construction descends the original bounded tensor with P.

Source: derived here. -/
abbrev bimoduleTensorMoritaDerivedInverseFunctor : FGModuleDerived S ⥤ FGModuleDerived R :=
  (bimoduleTensorMoritaInverseLocalizer R S P Q a ha b hb).localizedFunctor
    (fgModuleDerivedQ S) (fgModuleDerivedQ R)

local notation "D" => bimoduleTensorMoritaDerivedFunctor R S P Q a ha b hb
local notation "D'" => bimoduleTensorMoritaDerivedInverseFunctor R S P Q a ha b hb

/-- **The native lifting of the forward Morita tensor.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

\[
D\circ Q_R\cong Q_S\circ F.
\]

The lifting relates the actual forward bounded tensor and its native localization.

Source: derived here. -/
instance bimoduleTensorMoritaDerivedFunctorLifting :
    Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      ((eB).functor ⋙ fgModuleDerivedQ S) D :=
  LocalizerMorphism.liftingLocalizedFunctor
    (bimoduleTensorMoritaLocalizer R S P Q a ha b hb)
    (fgModuleDerivedQ R) (fgModuleDerivedQ S)

/-- **The native lifting of the inverse Morita tensor.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

\[
D^{\vee}\circ Q_S\cong Q_R\circ G.
\]

This is the corresponding original inverse localization square.

Source: derived here. -/
instance bimoduleTensorMoritaDerivedInverseFunctorLifting :
    Lifting (fgModuleDerivedQ S) (fgModuleQuasiIsomorphisms S)
      ((eB).inverse ⋙ fgModuleDerivedQ R) D' :=
  LocalizerMorphism.liftingLocalizedFunctor
    (bimoduleTensorMoritaInverseLocalizer R S P Q a ha b hb)
    (fgModuleDerivedQ S) (fgModuleDerivedQ R)

/-- **The forward Morita localization factorization.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

\[
\lambda_F:D\circ Q_R\cong Q_S\circ F.
\]

The native factorization retains the original bounded forward functor.

Source: derived here. -/
def bimoduleTensorMoritaDerivedFactors :
    fgModuleDerivedQ R ⋙ D ≅ (eB).functor ⋙ fgModuleDerivedQ S :=
  Lifting.iso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    ((eB).functor ⋙ fgModuleDerivedQ S) D

/-- **The inverse Morita localization factorization.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

\[
\lambda_G:D^{\vee}\circ Q_S\cong Q_R\circ G.
\]

The native factorization retains the original bounded inverse functor.

Source: derived here. -/
def bimoduleTensorMoritaDerivedInverseFactors :
    fgModuleDerivedQ S ⋙ D' ≅ (eB).inverse ⋙ fgModuleDerivedQ R :=
  Lifting.iso (fgModuleDerivedQ S) (fgModuleQuasiIsomorphisms S)
    ((eB).inverse ⋙ fgModuleDerivedQ R) D'

local notation "qF" => bimoduleTensorMoritaDerivedFactors R S P Q a ha b hb
local notation "qG" => bimoduleTensorMoritaDerivedInverseFactors R S P Q a ha b hb

/-- **The original left return family before localization.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

Use the inverse factorization and the inverse of the bounded Morita unit.

\[
\ell:D^{\vee}\circ Q_S\circ F\cong Q_R.
\]

The actual return family is constructed on original bounded representatives.

Source: derived here. -/
def bimoduleTensorMoritaDerivedLeftSourceIso :
    ((eB).functor ⋙ fgModuleDerivedQ S) ⋙ D' ≅ fgModuleDerivedQ R :=
  Functor.associator _ _ _ ≪≫ isoWhiskerLeft (eB).functor qG ≪≫
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (eB).unitIso.symm (fgModuleDerivedQ R) ≪≫
        Functor.leftUnitor _

/-- **The original right return family before localization.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

Use the forward factorization and the bounded Morita counit.

\[
r:D\circ Q_R\circ G\cong Q_S.
\]

The actual original bounded return family gives the right localization input.

Source: derived here. -/
def bimoduleTensorMoritaDerivedRightSourceIso :
    ((eB).inverse ⋙ fgModuleDerivedQ R) ⋙ D ≅ fgModuleDerivedQ S :=
  Functor.associator _ _ _ ≪≫ isoWhiskerLeft (eB).inverse qF ≪≫
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (eB).counitIso (fgModuleDerivedQ S) ≪≫
        Functor.leftUnitor _

/-- **The actual equivalence of the two bounded-derived models.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

Use the native left and right return families supplied by the bounded Morita unit and
counit.

\[
\mathbf E : \mathcal D_R^{fg} \simeq \mathcal D_S^{fg} ,  \qquad \mathbf E_{\mathrm{forward}} =
D ,  \quad \mathbf E_{\mathrm{inverse}} = D^{\vee}.
\]

Canonical localization descends both original bounded tensors and their actual return
families.

Source: derived here. -/
def bimoduleTensorMoritaDerivedEquivalence : FGModuleDerived R ≌ FGModuleDerived S :=
  Localization.equivalence
    (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    (fgModuleDerivedQ S) (fgModuleQuasiIsomorphisms S)
    ((eB).functor ⋙ fgModuleDerivedQ S) D
    ((eB).inverse ⋙ fgModuleDerivedQ R) D'
    (bimoduleTensorMoritaDerivedLeftSourceIso R S P Q a ha b hb)
    (bimoduleTensorMoritaDerivedRightSourceIso R S P Q a ha b hb)

/-- **The forward functor of the localized Morita equivalence.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

Let \(\mathbf E\) be the native localized equivalence.

\[
\mathbf E_{\mathrm{forward}}=D:\mathcal D_R^{fg}\longrightarrow\mathcal D_S^{fg}.
\]

The whole functor is the actual localized tensor with Q.

Source: derived here. -/
theorem bimoduleTensorMoritaDerivedEquivalence_functor :
    (bimoduleTensorMoritaDerivedEquivalence R S P Q a ha b hb).functor = D := rfl

/-- **The inverse functor of the localized Morita equivalence.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

Let \(\mathbf E\) be the native localized equivalence.

\[
\mathbf E_{\mathrm{inverse}}=D^{\vee}:\mathcal D_S^{fg}\longrightarrow\mathcal D_R^{fg}.
\]

The whole inverse is the actual localized tensor with P.

Source: derived here. -/
theorem bimoduleTensorMoritaDerivedEquivalence_inverse :
    (bimoduleTensorMoritaDerivedEquivalence R S P Q a ha b hb).inverse = D' := rfl

/-- **The forward localized functor is the earned right-flat tensor.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

Use the finite generation and Tor-one vanishing of Q proved by the original Morita
properties.


Here \(\mathbf T_Q:\mathcal D_R^{fg}\to\mathcal D_S^{fg}\) is the canonical localization of
the bounded Q tensor, using its earned finite generation and Tor-one vanishing criterion.
\[
D=\mathbf T_Q:\mathcal D_R^{fg}\longrightarrow\mathcal D_S^{fg}.
\]

The equality uses those earned properties in the original bounded tensor localization.

Source: derived here. -/
theorem bimoduleTensorMoritaDerivedFunctor_eq :
    D = let H := ModuleCat.bimoduleTensorMorita_properties R S P Q a ha b hb
      letI : Module.Finite S Q := H.2.1
      bimoduleTensorDerived (R := R) (S := S) Q H.2.2.2 := rfl

/-- **The inverse localized functor is the earned right-flat tensor.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

Use the finite generation and Tor-one vanishing of P proved by the original Morita
properties.


Here \(\mathbf T_P:\mathcal D_S^{fg}\to\mathcal D_R^{fg}\) is the canonical localization of
the bounded P tensor, using its earned finite generation and Tor-one vanishing criterion.
\[
D^{\vee}=\mathbf T_P:\mathcal D_S^{fg}\longrightarrow\mathcal D_R^{fg}.
\]

The actual inverse uses the same original contraction data.

Source: derived here. -/
theorem bimoduleTensorMoritaDerivedInverseFunctor_eq :
    D' = let H := ModuleCat.bimoduleTensorMorita_properties R S P Q a ha b hb
      letI : Module.Finite R P := H.1
      bimoduleTensorDerived (R := S) (S := R) P H.2.2.1 := rfl

/-- **The chosen localized Morita unit is the native refinement.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

Let \(\ell:D^{\vee}Q_SF\cong Q_R\), \(r:DQ_RG\cong Q_S\), and let \(\overline{\ell^{-1}}\),
\(\overline r\) be their canonical localized families.

\[
\eta = \operatorname{adjointify}_{\eta}(\overline{\ell^{-1}} , \overline r) : 1_{\mathcal
D_R^{fg}} \cong  D^{\vee} \circ  D.
\]

The unit is the actual adjointification of the two original localized return families.

Source: derived here. -/
theorem bimoduleTensorMoritaDerivedEquivalence_unitIso :
    (bimoduleTensorMoritaDerivedEquivalence R S P Q a ha b hb).unitIso =
      Equivalence.adjointifyη
        (Localization.liftNatIso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
          (fgModuleDerivedQ R) (((eB).functor ⋙ fgModuleDerivedQ S) ⋙ D')
          (𝟭 (FGModuleDerived R)) (D ⋙ D')
          (bimoduleTensorMoritaDerivedLeftSourceIso R S P Q a ha b hb).symm)
        (Localization.liftNatIso (fgModuleDerivedQ S) (fgModuleQuasiIsomorphisms S)
          (((eB).inverse ⋙ fgModuleDerivedQ R) ⋙ D) (fgModuleDerivedQ S)
          (D' ⋙ D) (𝟭 (FGModuleDerived S))
          (bimoduleTensorMoritaDerivedRightSourceIso R S P Q a ha b hb)) := rfl

/-- **The localized Morita counit on an original bounded representative.**

Let \(R,S,P,Q\) be in universe \(u\), with rings \(R,S\), an \(R\)-\(S\) bimodule \(P\), and
an \(S\)-\(R\) bimodule \(Q\), with commuting actions. Assume the displayed right-linear
contractions \(a:P\otimes_S Q\cong R\), \(b:Q\otimes_R P\cong S\), and the outer left-action
laws \(a(r\cdot z)=r\cdot a(z)\), \(b(s\cdot z)=s\cdot b(z)\). Let \(\mathcal B_R,\mathcal
B_S\) be bounded cochains of finitely generated modules, with ambient quasi-isomorphism
classes \(\mathcal W_R,\mathcal W_S\). Write \(\mathscr E^{fg}\) for the native
finite-module Morita equivalence and \(\mathscr E^{mod}\) for its ambient module
equivalence. Let \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) and \(Q_S:\mathcal B_S\to\mathcal
D_S^{fg}\) be the canonical localizations. Write \(F=T_Q^b\) and \(G=T_P^b\) for the forward
and inverse bounded Morita tensors, and \(D,D^{\vee}\) for their native localized functors.

Let \(K\in\mathcal B_S\), let \(r:DQ_RG\cong Q_S\) be the actual right return family, and
let \(\lambda_K:DD^{\vee}(Q_SK)\cong DQ_RG(K)\) be the native lifting comparison.

\[
\epsilon_{Q_SK}=r_K\circ\lambda_K:DD^{\vee}(Q_SK)\cong Q_SK.
\]

The formula evaluates the actual counit at the original bounded localization representative.

Source: derived here. -/
theorem bimoduleTensorMoritaDerivedEquivalence_counitIso_app_Q
    (K : Bounded (FGModuleCat.{u} S)) :
    (bimoduleTensorMoritaDerivedEquivalence R S P Q a ha b hb).counitIso.app
        ((fgModuleDerivedQ S).obj K) =
      (Lifting.iso (fgModuleDerivedQ S) (fgModuleQuasiIsomorphisms S)
        (((eB).inverse ⋙ fgModuleDerivedQ R) ⋙ D) (D' ⋙ D)).app K ≪≫
        (bimoduleTensorMoritaDerivedRightSourceIso R S P Q a ha b hb).app K :=
  Localization.equivalence_counitIso_app _ _ _ _ _ _ _ _ _ _ K

end CochainComplex.Bounded

namespace ModuleCat

variable {R S : Type u} [Ring R] [Ring S]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  [HasDerivedCategory.{wS} (ModuleCat.{u} S)]
  (E : Type u) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
  [SMulCommClass S Rᵐᵒᵖ E]
  (hE : ∀ N : ModuleCat.{u} R,
    IsZero (((BalancedTensor.torFirst R 1).obj (ModuleCat.of Rᵐᵒᵖ E)).obj N))

include hE

/-- **The ambient derived functor of the actual right-flat tensor.**

Let \(R,S,E\) be in a common universe \(u\), with rings \(R,S\) and commuting left \(S\),
right \(R\) actions on the additive commutative group \(E\). Assume
\(\operatorname{Tor}_1^R(E,N)=0\) for every \(N\in\mathsf{Mod}_R^u\), and the stated
\(\operatorname{HasDerivedCategory}^{w_R}(\mathsf{Mod}_R^u)\) and
\(\operatorname{HasDerivedCategory}^{w_S}(\mathsf{Mod}_S^u)\) instances. Let \(C_E\) be the
actual cochain tensor and \(Q_R^{amb},Q_S^{amb}\) the ambient derived localizations.

\[
\mathbf L_E : \mathcal D_R^{amb} \longrightarrow \mathcal D_S^{amb} ,  \qquad \mathcal D_A^{amb}
= \operatorname{DerivedCategory}(\mathsf{Mod}_A^u).
\]

The stated Tor-one criterion gives the exact original module tensor used by the canonical
derived functor.

Source: derived here. -/
abbrev bimoduleTensorDerivedCategory :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S) := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := BalancedTensor.Left.functor ℤ R S E
  let : PreservesFiniteLimits F := bimoduleTensor_preservesFiniteLimits_of_torFirst_one E hE
  let : PreservesFiniteColimits F := bimoduleTensor_preservesFiniteColimits E
  exact F.mapDerivedCategory

/-- **The canonical ambient derived tensor factorization.**

Let \(R,S,E\) be in a common universe \(u\), with rings \(R,S\) and commuting left \(S\),
right \(R\) actions on the additive commutative group \(E\). Assume
\(\operatorname{Tor}_1^R(E,N)=0\) for every \(N\in\mathsf{Mod}_R^u\), and the stated
\(\operatorname{HasDerivedCategory}^{w_R}(\mathsf{Mod}_R^u)\) and
\(\operatorname{HasDerivedCategory}^{w_S}(\mathsf{Mod}_S^u)\) instances. Let \(C_E\) be the
actual cochain tensor and \(Q_R^{amb},Q_S^{amb}\) the ambient derived localizations.

Let \(\mathbf L_E\) be the actual ambient derived tensor.

\[
\mathbf L_E\circ Q_R^{amb}\cong Q_S^{amb}\circ C_E.
\]

The native exact-functor factorization uses the original ambient cochain tensor.

Source: derived here. -/
def bimoduleTensorDerivedCategoryFactors :
    DerivedCategory.Q ⋙ bimoduleTensorDerivedCategory (R := R) (S := S) E hE ≅
      bimoduleTensorCochain (R := R) (S := S) E ⋙ DerivedCategory.Q := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := BalancedTensor.Left.functor ℤ R S E
  let : PreservesFiniteLimits F := bimoduleTensor_preservesFiniteLimits_of_torFirst_one E hE
  let : PreservesFiniteColimits F := bimoduleTensor_preservesFiniteColimits E
  exact F.mapDerivedCategoryFactors

/-- **The actual ambient derived tensor is triangulated.**

Let \(R,S,E\) be in a common universe \(u\), with rings \(R,S\) and commuting left \(S\),
right \(R\) actions on the additive commutative group \(E\). Assume
\(\operatorname{Tor}_1^R(E,N)=0\) for every \(N\in\mathsf{Mod}_R^u\), and the stated
\(\operatorname{HasDerivedCategory}^{w_R}(\mathsf{Mod}_R^u)\) and
\(\operatorname{HasDerivedCategory}^{w_S}(\mathsf{Mod}_S^u)\) instances. Let \(C_E\) be the
actual cochain tensor and \(Q_R^{amb},Q_S^{amb}\) the ambient derived localizations.

Let \(\mathbf L_E\) be the canonical derived functor of the original exact tensor.


For \(A=R,S\), the ambient category is \(\mathcal
D_A^{amb}=\operatorname{DerivedCategory}(\mathsf{Mod}_A^u)\).
\[
\mathbf L_E:\mathcal D_R^{amb}\longrightarrow\mathcal D_S^{amb}\quad\text{is triangulated}.
\]

This is the native triangulated-functor result under the stated derived-category and Tor-one
hypotheses.

Source: derived here. -/
theorem bimoduleTensorDerivedCategory_isTriangulated :
    (bimoduleTensorDerivedCategory (R := R) (S := S) E hE).IsTriangulated := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} S := BalancedTensor.Left.functor ℤ R S E
  let : PreservesFiniteLimits F := bimoduleTensor_preservesFiniteLimits_of_torFirst_one E hE
  let : PreservesFiniteColimits F := bimoduleTensor_preservesFiniteColimits E
  change F.mapDerivedCategory.IsTriangulated
  infer_instance

end ModuleCat

namespace CochainComplex.Bounded

variable (R : Type u) [Ring R] [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- **The bounded ambient inclusion inverts the declared weak maps.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization. Assume
\(\operatorname{HasDerivedCategory}^{w_R}(\mathsf{Mod}_R^u)\). Write \(\mathcal D_R^{amb}\)
for this ambient derived category and \(Q_R^{amb}\) for its cochain localization.

Let \(f:K\to L\) in \(\mathcal B_R\) and assume \(\mathcal W_R(f)\).

\[
Q_R^{amb}(\iota_R(f))\quad\text{is an isomorphism in }\mathcal D_R^{amb}.
\]

This is the forward inversion assertion used by the canonical localization lift.

Source: derived here. -/
theorem fgModuleAmbient_Q_inverts :
    (fgModuleQuasiIsomorphisms R).IsInvertedBy (fgModuleAmbient R ⋙ DerivedCategory.Q) := by
  intro K L f hf
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
    ((fgModuleAmbient R).map f) hf

/-- **The bounded-derived functor into the ambient derived category.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization. Assume
\(\operatorname{HasDerivedCategory}^{w_R}(\mathsf{Mod}_R^u)\). Write \(\mathcal D_R^{amb}\)
for this ambient derived category and \(Q_R^{amb}\) for its cochain localization.

\[
j_R:\mathcal D_R^{fg}\longrightarrow\mathcal D_R^{amb}.
\]

The canonical localization lift factors the actual bounded ambient inclusion.

Source: derived here. -/
abbrev fgModuleDerivedAmbient : FGModuleDerived R ⥤ DerivedCategory (ModuleCat.{u} R) :=
  Localization.lift (fgModuleAmbient R ⋙ DerivedCategory.Q)
    (fgModuleAmbient_Q_inverts R) (fgModuleDerivedQ R)

/-- **The actual bounded-to-ambient localization square.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization. Assume
\(\operatorname{HasDerivedCategory}^{w_R}(\mathsf{Mod}_R^u)\). Write \(\mathcal D_R^{amb}\)
for this ambient derived category and \(Q_R^{amb}\) for its cochain localization.

Let \(j_R\) be the canonical functor induced by the bounded ambient inclusion.

\[
\alpha_R:j_R\circ Q_R\cong Q_R^{amb}\circ\iota_R.
\]

This is a factorization of the original bounded functor through the stated localization.

Source: derived here. -/
def fgModuleDerivedAmbientFactors :
    fgModuleDerivedQ R ⋙ fgModuleDerivedAmbient R ≅ fgModuleAmbient R ⋙ DerivedCategory.Q :=
  Lifting.iso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    (fgModuleAmbient R ⋙ DerivedCategory.Q) (fgModuleDerivedAmbient R)

/-- **Naturality of the bounded-to-ambient derived square.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization. Assume
\(\operatorname{HasDerivedCategory}^{w_R}(\mathsf{Mod}_R^u)\). Write \(\mathcal D_R^{amb}\)
for this ambient derived category and \(Q_R^{amb}\) for its cochain localization.

Let \(f:K\to L\) in \(\mathcal B_R\), and use \(\alpha_R\) for the actual factorization.

\[
\alpha_{R,L}\circ j_R(Q_R(f))=Q_R^{amb}(\iota_R(f))\circ\alpha_{R,K}.
\]

The equation retains every original bounded cochain component through the actual ambient
localization.

Source: derived here. -/
theorem fgModuleDerivedAmbientFactors_hom_naturality
    {K L : Bounded (FGModuleCat.{u} R)} (f : K ⟶ L) :
    (fgModuleDerivedAmbient R).map ((fgModuleDerivedQ R).map f) ≫
        (fgModuleDerivedAmbientFactors R).hom.app L =
      (fgModuleDerivedAmbientFactors R).hom.app K ≫
        DerivedCategory.Q.map ((fgModuleAmbient R).map f) :=
  (fgModuleDerivedAmbientFactors R).hom.naturality f

variable {R}
variable {S : Type u} [Ring S] [HasDerivedCategory.{wS} (ModuleCat.{u} S)]
  (E : Type u) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
  [SMulCommClass S Rᵐᵒᵖ E] [Module.Finite S E]
  (hE : ∀ N : ModuleCat.{u} R,
    IsZero (((ModuleCat.BalancedTensor.torFirst R 1).obj (ModuleCat.of Rᵐᵒᵖ E)).obj N))

/-- **The bounded derived tensor commutes with the ambient derived tensor.**

Let \(R\) be a ring in universe \(u\). Let \(\mathcal B_R\) be bounded integer cochains of
finitely generated \(R\)-modules, \(\iota_R\) their ambient module-cochain inclusion, and
\(\mathcal W_R(f)\Longleftrightarrow\operatorname{QuasiIso}(\iota_R(f))\). Write \(\mathcal
D_R^{fg}=\mathcal B_R[\mathcal W_R^{-1}]\) and \(Q_R:\mathcal B_R\to\mathcal D_R^{fg}\) for
the canonical localization. Let \(S\) be a ring in the same universe, with the analogous
\(\mathcal B_S,\mathcal W_S,Q_S\), and let \(E\) have commuting left \(S\), right \(R\)
actions and finite generation over \(S\). Assume \(\operatorname{Tor}_1^R(E,N)=0\) for every
ambient \(R\)-module \(N\) in universe \(u\). Let \(T_E^b\) be the actual bounded tensor.
Assume the stated derived-category instances at independent localization universes
\(w_R,w_S\) for the ambient module categories. Write \(j_R,j_S\) for the actual
bounded-derived ambient functors and \(\mathbf L_E\) for the native ambient derived tensor.

Let \(\mathbf T_E\) be the actual bounded tensor localization.


For \(A=R,S\), the ambient target category is \(\mathcal
D_A^{amb}=\operatorname{DerivedCategory}(\mathsf{Mod}_A^u)\).
\[
j_S\circ\mathbf T_E\cong\mathbf L_E\circ j_R:\mathcal D_R^{fg}\longrightarrow\mathcal D_S^{amb}.
\]

The given finite generation and Tor-one hypotheses compare these actual functors and their
original localization squares.

Source: derived here. -/
def bimoduleTensorDerivedAmbientIso :
    bimoduleTensorDerived (S := S) E hE ⋙ fgModuleDerivedAmbient S ≅
      fgModuleDerivedAmbient R ⋙ ModuleCat.bimoduleTensorDerivedCategory (S := S) E hE := by
  let B := bimoduleTensor (R := R) (S := S) E
  let T := ModuleCat.bimoduleTensorCochain (R := R) (S := S) E
  let DT := ModuleCat.bimoduleTensorDerivedCategory (R := R) (S := S) E hE
  let U₁ := B ⋙ fgModuleAmbient S ⋙ DerivedCategory.Q
  let U₂ := fgModuleAmbient R ⋙ T ⋙ DerivedCategory.Q
  let : Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R) U₁
      (bimoduleTensorDerived (S := S) E hE ⋙ fgModuleDerivedAmbient S) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (bimoduleTensorDerivedFactors E hE) (fgModuleDerivedAmbient S) ≪≫
        Functor.associator _ _ _ ≪≫ isoWhiskerLeft B (fgModuleDerivedAmbientFactors S)⟩
  let : Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R) U₂
      (fgModuleDerivedAmbient R ⋙ DT) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (fgModuleDerivedAmbientFactors R) DT ≪≫
        Functor.associator _ _ _ ≪≫
          isoWhiskerLeft (fgModuleAmbient R) (ModuleCat.bimoduleTensorDerivedCategoryFactors E hE)⟩
  let e : U₁ ≅ U₂ :=
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (bimoduleTensorAmbientIso (S := S) E) DerivedCategory.Q ≪≫
        Functor.associator _ _ _
  exact Localization.liftNatIso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    U₁ U₂ _ _ e

end CochainComplex.Bounded

end
