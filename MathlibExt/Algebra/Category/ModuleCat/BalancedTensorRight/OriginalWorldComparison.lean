/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensorRight.UniverseLongExact
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.TransportComparison

/-!
# Tor comparisons from the original source category

The original right-module category is assumed to have projective resolutions,
and its actual native universe lift is assumed to preserve projective objects.
These are the capabilities used by source precomposition. Ring smallness in the
original carrier universe is not required here. The established sufficient-world
comparisons retain their smallness hypotheses and are not changed by this module.

The comparison is the composition of exact target postcomposition, derivation of
the actual whole-output tensor isomorphism, and native source precomposition.
Its augmentation, connecting morphism and coefficient squares use those same
three comparisons. The outer ring needs no smallness or projective resolutions;
the coefficient module need not be projective.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe zGlobal rGlobal sGlobal vGlobal

namespace ModuleCat.BalancedTensorRight

variable (R : Type rGlobal) (S : Type sGlobal) [Ring R] [Ring S]
  (B : Type vGlobal) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
  [SMulCommClass R Sᵐᵒᵖ B]

section TensorCoefficients

variable (B' : Type vGlobal) [AddCommGroup B'] [Module R B'] [Module Sᵐᵒᵖ B']
  [SMulCommClass R Sᵐᵒᵖ B']
  (f : B →ₗ[R] B') (hf : ∀ (sGlobal : Sᵐᵒᵖ) (x : B), f (sGlobal • x) = sGlobal • f x)

/-- **Naturality of the tensor comparison in the coefficient.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Here \(\mathcal T_B(A)=A\otimes_R B\) is the original
right-module tensor functor, and \(\mathcal T_B^H\) is its native working tensor
construction.

Let \(B'\) have the same carrier universe and bimodule structures, and let \(f:B\to B'\) be
\(R\)-linear with \(f(bs)=f(b)s\) for every \(s\in S\). Let \(\alpha_f\) and \(\alpha_f^H\)
be the original and working coefficient transformations, and \(e_B:\mathcal T_B^H\cong
U_S\circ\mathcal T_B\) the underived comparison.

\[
e_{B'} \circ \alpha_f^H = U_S(\alpha_f) \circ  e_B \qquad \text{in }\operatorname{Nat}(\mathcal
C_R , \mathsf{Mod}_{S^{\mathrm{op}}}^{H}).
\]

The equation retains the actual coefficient map and the whole output functors.

Source: derived here. -/
theorem tensorOriginalLiftIsoAt_natural_coefficient.{z, r, s, v} (R : Type r) (S : Type s) [Ring R] [Ring S]
    (B : Type v) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
    [SMulCommClass R Sᵐᵒᵖ B]
    (B' : Type v) [AddCommGroup B'] [Module R B'] [Module Sᵐᵒᵖ B']
    [SMulCommClass R Sᵐᵒᵖ B'] (f : B →ₗ[R] B')
    (hf : ∀ (s : Sᵐᵒᵖ) (x : B), f (s • x) = s • f x) :
    tensorCoefficientTransformationAt.{z, r, s, v, v} R S B B' f hf ≫
        (tensorOriginalLiftIsoAt.{z, r, s, v} R S B').hom =
      (tensorOriginalLiftIsoAt.{z, r, s, v} R S B).hom ≫
        Functor.whiskerRight (tensorCoefficientTransformation R S B B' f hf)
          (ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ) := by
  apply NatTrans.ext
  funext X
  apply ModuleCat.hom_ext
  apply LinearMap.toAddMonoidHom_injective
  apply TensorProduct.Balanced.addHom_ext ℤ R
    (ULift.{max r v z} X) (ULift.{max r v z} B)
  intro x y
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  change (tensorOutputLiftIsoAt R S B' X).hom.hom
      (((tensorCoefficientTransformationAt R S B B' f hf).app X).hom
        (TensorProduct.Balanced.mk ℤ R (ULift.{max r v z} X)
          (ULift.{max r v z} B) (ULift.up x) (ULift.up y))) =
    ((ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ).map
      ((tensorCoefficientTransformation R S B B' f hf).app X)).hom
        ((tensorOutputLiftIsoAt R S B X).hom.hom
          (TensorProduct.Balanced.mk ℤ R (ULift.{max r v z} X)
            (ULift.{max r v z} B) (ULift.up x) (ULift.up y)))
  rw [tensorCoefficientTransformationAt_mk, tensorOutputLiftIsoAt_hom_mk,
    tensorOutputLiftIsoAt_hom_mk]
  change ULift.up (TensorProduct.Balanced.mk ℤ R X B' x (f y)) =
    ULift.up ((tensorCoefficientMap R S B B' f hf X).hom
      (TensorProduct.Balanced.mk ℤ R X B x y))
  rw [tensorCoefficientMap_mk]
  rfl

end TensorCoefficients

section OriginalWindows

variable [HasProjectiveResolutions (ModuleCat.{vGlobal} Rᵐᵒᵖ)]

/-- **A morphism of original Tor windows.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Here
\(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and \(\mathcal
T_B^H\) is its native working tensor construction.

Let \(n\in\mathbb N\), let \(Q,Q'\) be short exact complexes in \(\mathcal C_R\), and let
\(\varphi:Q\to Q'\) be a morphism of short complexes. Let \(\mathcal L_n^B(Q)\) denote the
six-term window formed from \(T_{n+1}^B,T_n^B\) and the native connecting map.

\[
\mathcal L_n^B(\varphi):\mathcal L_n^B(Q)\longrightarrow\mathcal L_n^B(Q\prime).
\]

The native derived input maps supply all components of this actual window morphism.

Source: derived here. -/
def originalTorLongSequenceMap (n : ℕ)
    (Q Q' : ShortComplex (ModuleCat.{vGlobal} Rᵐᵒᵖ)) (φ : Q ⟶ Q')
    (hQ : Q.ShortExact) (hQ' : Q'.ShortExact) :
    LeftDerivedDelta.LDlongSequence (tensorFunctor R S B) n Q hQ ⟶
      LeftDerivedDelta.LDlongSequence (tensorFunctor R S B) n Q' hQ' := by
  let F := tensorFunctor R S B
  refine ComposableArrows.homMk₅
    ((F.leftDerived (n + 1)).map φ.τ₁)
    ((F.leftDerived (n + 1)).map φ.τ₂)
    ((F.leftDerived (n + 1)).map φ.τ₃)
    ((F.leftDerived n).map φ.τ₁)
    ((F.leftDerived n).map φ.τ₂)
    ((F.leftDerived n).map φ.τ₃) ?_ ?_ ?_ ?_ ?_
  · change (F.leftDerived (n + 1)).map Q.f ≫
        (F.leftDerived (n + 1)).map φ.τ₂ =
      (F.leftDerived (n + 1)).map φ.τ₁ ≫ (F.leftDerived (n + 1)).map Q'.f
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₁₂]
  · change (F.leftDerived (n + 1)).map Q.g ≫
        (F.leftDerived (n + 1)).map φ.τ₃ =
      (F.leftDerived (n + 1)).map φ.τ₂ ≫ (F.leftDerived (n + 1)).map Q'.g
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₂₃]
  · exact (LeftDerivedDelta.LDdelta_natural F n Q' Q φ hQ' hQ).symm
  · change (F.leftDerived n).map Q.f ≫ (F.leftDerived n).map φ.τ₂ =
      (F.leftDerived n).map φ.τ₁ ≫ (F.leftDerived n).map Q'.f
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₁₂]
  · change (F.leftDerived n).map Q.g ≫ (F.leftDerived n).map φ.τ₃ =
      (F.leftDerived n).map φ.τ₂ ≫ (F.leftDerived n).map Q'.g
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₂₃]

variable (B' : Type vGlobal) [AddCommGroup B'] [Module R B'] [Module Sᵐᵒᵖ B']
  [SMulCommClass R Sᵐᵒᵖ B']
  (f : B →ₗ[R] B') (hf : ∀ (sGlobal : Sᵐᵒᵖ) (x : B), f (sGlobal • x) = sGlobal • f x)

/-- **A coefficient morphism of original Tor windows.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Here
\(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and \(\mathcal
T_B^H\) is its native working tensor construction.

Let \(B'\) have the same carrier universe and bimodule structures, and let \(f:B\to B'\) be
\(R\)-linear with \(f(bs)=f(b)s\) for every \(s\in S\). Let \(n\in\mathbb N\) and let \(Q\)
be a short exact complex in \(\mathcal C_R\). Write \(\mathcal L_n^B(Q)\) for its original
six-term derived tensor window.

\[
\alpha_{f,n}^{\mathcal L}(Q):\mathcal L_n^B(Q)\longrightarrow\mathcal L_n^{B\prime}(Q).
\]

The actual derived coefficient transformation supplies every component, including the
connecting square.

Source: derived here. -/
def originalTorLongSequenceCoefficientMap (n : ℕ)
    (Q : ShortComplex (ModuleCat.{vGlobal} Rᵐᵒᵖ)) (hQ : Q.ShortExact) :
    LeftDerivedDelta.LDlongSequence (tensorFunctor R S B) n Q hQ ⟶
      LeftDerivedDelta.LDlongSequence (tensorFunctor R S B') n Q hQ := by
  let α := torCoefficientTransformation R S B B' f hf (n + 1)
  let β := torCoefficientTransformation R S B B' f hf n
  refine ComposableArrows.homMk₅ (α.app Q.X₁) (α.app Q.X₂) (α.app Q.X₃)
    (β.app Q.X₁) (β.app Q.X₂) (β.app Q.X₃) ?_ ?_ ?_ ?_ ?_
  · exact α.naturality Q.f
  · exact α.naturality Q.g
  · exact (LeftDerivedDelta.LDdelta_natural_functor
      (tensorCoefficientTransformation R S B B' f hf) n Q hQ).symm
  · exact β.naturality Q.f
  · exact β.naturality Q.g

end OriginalWindows

section ProjectiveLift

variable [HasProjectiveResolutions (ModuleCat.{vGlobal} Rᵐᵒᵖ)]
  [(ModuleCat.uliftFunctor.{max rGlobal vGlobal zGlobal, vGlobal} Rᵐᵒᵖ).PreservesProjectiveObjects]

/-- **Comparison with Tor in the working universe.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Assume
also that the source lift \(U_R\) preserves projective objects. Write \(T_n^{B,H}\) for the
working Tor functor and \(E_n^B:U_S\circ T_n^B\cong T_n^{B,H}\) for the native comparison.
Here \(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and
\(\mathcal T_B^H\) is its native working tensor construction.

For \(n\in\mathbb N\), compare the original Tor output lifted by \(U_S\) with the Tor
construction using the lifted source and coefficient.

\[
E_n^B:U_S\circ T_n^B\cong T_n^{B,H}:\mathcal C_R\longrightarrow\mathsf{Mod}_{S^{\mathrm{op}}}^{H}.
\]

The source projective-resolution and projective-preservation hypotheses are the ones stated
in the declaration.

Source: derived here. -/
def torOriginalWorldIsoAt.{z, r, s, v} (R : Type r) (S : Type s) [Ring R] [Ring S]
    (B : Type v) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
    [SMulCommClass R Sᵐᵒᵖ B]
    [HasProjectiveResolutions (ModuleCat.{v} Rᵐᵒᵖ)]
    [(ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ).PreservesProjectiveObjects] (n : ℕ) :
    torFunctor R S B n ⋙ ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ ≅
      torFunctorAt.{z, r, s, v, v} R S B n := by
  letI : HasProjectiveResolutions (ModuleCat.{max r v z} Rᵐᵒᵖ) := inferInstance
  let F := tensorFunctor R S B
  let G := largeTensorFunctorAt.{z, r, s, v, v} R S B
  let U := ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ
  let V := ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ
  letI : U.PreservesHomology := Functor.preservesHomologyOfExact U
  letI : V.PreservesHomology := Functor.preservesHomologyOfExact V
  exact Functor.leftDerivedTransportIso U V F G
    (tensorOriginalLiftIsoAt.{z, r, s, v} R S B) n


/-- **Factorization of the original Tor comparison.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Assume
also that the source lift \(U_R\) preserves projective objects. Write \(T_n^{B,H}\) for the
working Tor functor and \(E_n^B:U_S\circ T_n^B\cong T_n^{B,H}\) for the native comparison.
Here \(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and
\(\mathcal T_B^H\) is its native working tensor construction.

For \(n\in\mathbb N\), let \(a_n\) be the native derived postcomposition comparison, \(b_n\)
the derived inverse of the tensor comparison, and \(c_n\) the source-precomposition
comparison, in their declared order.

\[
(E_n^B)^{\mathrm{hom}}=c_n\circ b_n\circ a_n:U_S\circ T_n^B\Rightarrow T_n^{B,H}.
\]

The displayed factorization is the actual composite of the three canonical comparison
morphisms.

Source: derived here. -/
theorem torOriginalWorldIsoAt_hom.{z, r, s, v} (R : Type r) (S : Type s) [Ring R] [Ring S]
    (B : Type v) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
    [SMulCommClass R Sᵐᵒᵖ B]
    [HasProjectiveResolutions (ModuleCat.{v} Rᵐᵒᵖ)]
    [(ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ).PreservesProjectiveObjects] (n : ℕ) :
    letI : HasProjectiveResolutions (ModuleCat.{max r v z} Rᵐᵒᵖ) := inferInstance
    let F := tensorFunctor R S B
    let G := largeTensorFunctorAt.{z, r, s, v, v} R S B
    let U := ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ
    let V := ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ
    letI : U.PreservesHomology := Functor.preservesHomologyOfExact U
    letI : V.PreservesHomology := Functor.preservesHomologyOfExact V
    (torOriginalWorldIsoAt.{z, r, s, v} R S B n).hom =
      (F.leftDerivedCompIsoOfPreservesHomology V n).hom ≫
        (NatIso.leftDerived (tensorOriginalLiftIsoAt R S B).symm n).hom ≫
          (Functor.leftDerivedPrecompIso U G n).hom := rfl

/-- **Compatibility of the Tor comparison with augmentation.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Assume
also that the source lift \(U_R\) preserves projective objects. Write \(T_n^{B,H}\) for the
working Tor functor and \(E_n^B:U_S\circ T_n^B\cong T_n^{B,H}\) for the native comparison.
Here \(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and
\(\mathcal T_B^H\) is its native working tensor construction.

Write \(\theta_B:T_0^B\cong\mathcal T_B\), \(\theta_B^H:T_0^{B,H}\cong\mathcal T_B^H\), and
\(e_B:\mathcal T_B^H\cong U_S\circ\mathcal T_B\) for the native degree-zero and tensor
comparisons.

\[
e_B\circ\theta_B^H\circ E_0^B=U_S(\theta_B):U_S\circ T_0^B\Rightarrow U_S\circ\mathcal T_B.
\]

Both sides use the original tensor augmentation.

Source: derived here. -/
theorem torOriginalWorldIsoAt_hom_zero.{z, r, s, v} (R : Type r) (S : Type s) [Ring R] [Ring S]
    (B : Type v) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
    [SMulCommClass R Sᵐᵒᵖ B]
    [HasProjectiveResolutions (ModuleCat.{v} Rᵐᵒᵖ)]
    [(ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ).PreservesProjectiveObjects] :
    (torOriginalWorldIsoAt.{z, r, s, v} R S B 0).hom ≫
        (torZeroIsoAt.{z, r, s, v, v} R S B).hom ≫
          (tensorOriginalLiftIsoAt.{z, r, s, v} R S B).hom =
      Functor.whiskerRight (torZeroIso R S B).hom
        (ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ) := by
  let : HasProjectiveResolutions (ModuleCat.{max r v z} Rᵐᵒᵖ) := inferInstance
  let F := tensorFunctor R S B
  let G := largeTensorFunctorAt.{z, r, s, v, v} R S B
  let U := ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ
  let V := ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ
  let : U.PreservesHomology := Functor.preservesHomologyOfExact U
  let : V.PreservesHomology := Functor.preservesHomologyOfExact V
  let e := tensorOriginalLiftIsoAt.{z, r, s, v} R S B
  change (Functor.leftDerivedTransportIso U V F G e 0).hom ≫
    Functor.whiskerLeft U G.fromLeftDerivedZero ≫ e.hom = Functor.whiskerRight F.fromLeftDerivedZero V
  have h := congrArg (fun α => α ≫ e.hom)
    (Functor.leftDerivedTransportIso_hom_fromLeftDerivedZero U V F G e)
  exact (Category.assoc (Functor.leftDerivedTransportIso U V F G e 0).hom
      (Functor.whiskerLeft U G.fromLeftDerivedZero) e.hom).symm.trans
    (h.trans ((Category.assoc (Functor.whiskerRight F.fromLeftDerivedZero V) e.inv e.hom).trans
      ((congrArg (fun α => Functor.whiskerRight F.fromLeftDerivedZero V ≫ α) e.inv_hom_id).trans
        (Category.comp_id _))))


/-- **Compatibility of the Tor comparison with connecting maps.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Assume
also that the source lift \(U_R\) preserves projective objects. Write \(T_n^{B,H}\) for the
working Tor functor and \(E_n^B:U_S\circ T_n^B\cong T_n^{B,H}\) for the native comparison.
Here \(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and
\(\mathcal T_B^H\) is its native working tensor construction.

Let \(n\in\mathbb N\) and let \(Q\) be a short exact complex in \(\mathcal C_R\). Let
\(\delta_n^B:T_{n+1}^B(Q_3)\to T_n^B(Q_1)\) and \(\delta_n^{B,H}\) be its original and
working connecting maps.

\[
\delta_n^{B,H}\circ E_{n+1}^B(Q_3)=E_n^B(Q_1)\circ U_S(\delta_n^B).
\]

The source lift compares the actual connecting morphisms without changing their signs.

Source: derived here. -/
theorem torOriginalWorldIsoAt_hom_delta.{z, r, s, v} (R : Type r) (S : Type s) [Ring R] [Ring S]
    (B : Type v) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
    [SMulCommClass R Sᵐᵒᵖ B]
    [HasProjectiveResolutions (ModuleCat.{v} Rᵐᵒᵖ)]
    [(ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ).PreservesProjectiveObjects] (n : ℕ)
    (Q : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) (hQ : Q.ShortExact) :
    (torOriginalWorldIsoAt.{z, r, s, v} R S B (n + 1)).hom.app Q.X₃ ≫
        torDeltaAt.{z, r, s, v, v} R S B n Q hQ =
      (ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ).map
        (LeftDerivedDelta.LDdelta (tensorFunctor R S B) n Q hQ) ≫
          (torOriginalWorldIsoAt.{z, r, s, v} R S B n).hom.app Q.X₁ := by
  let : HasProjectiveResolutions (ModuleCat.{max r v z} Rᵐᵒᵖ) := inferInstance
  let F := tensorFunctor R S B
  let G := largeTensorFunctorAt.{z, r, s, v, v} R S B
  let U := ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ
  let V := ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ
  let : U.PreservesHomology := Functor.preservesHomologyOfExact U
  let : V.PreservesHomology := Functor.preservesHomologyOfExact V
  let e := tensorOriginalLiftIsoAt.{z, r, s, v} R S B
  exact Functor.leftDerivedTransportIso_hom_LDdelta U V F G e n Q hQ


/-- **An isomorphism of original and working Tor windows.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Assume
also that the source lift \(U_R\) preserves projective objects. Write \(T_n^{B,H}\) for the
working Tor functor and \(E_n^B:U_S\circ T_n^B\cong T_n^{B,H}\) for the native comparison.
Here \(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and
\(\mathcal T_B^H\) is its native working tensor construction.

Let \(n\in\mathbb N\) and let \(Q\) be a short exact complex in \(\mathcal C_R\). Write
\(\mathcal L_n^B(Q)\) and \(\mathcal L_n^{B,H}(Q)\) for the original and working six-term
windows.

\[
\mathbf E_n^B(Q):U_S\circ\mathcal L_n^B(Q)\cong\mathcal L_n^{B,H}(Q).
\]

Its six components are the same degree-n and degree-(n+1) comparison isomorphisms.

Source: derived here. -/
def torOriginalWorldLongSequenceIsoAt.{z, r, s, v} (R : Type r) (S : Type s) [Ring R] [Ring S]
    (B : Type v) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
    [SMulCommClass R Sᵐᵒᵖ B]
    [HasProjectiveResolutions (ModuleCat.{v} Rᵐᵒᵖ)]
    [(ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ).PreservesProjectiveObjects] (n : ℕ)
    (Q : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) (hQ : Q.ShortExact) :
    LeftDerivedDelta.LDlongSequence (tensorFunctor R S B) n Q hQ ⋙
        ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ ≅
      torLongSequenceAt.{z, r, s, v, v} R S B n Q hQ := by
  let α := torOriginalWorldIsoAt.{z, r, s, v} R S B (n + 1)
  let β := torOriginalWorldIsoAt.{z, r, s, v} R S B n
  refine ComposableArrows.isoMk₅ (α.app Q.X₁) (α.app Q.X₂) (α.app Q.X₃)
    (β.app Q.X₁) (β.app Q.X₂) (β.app Q.X₃) ?_ ?_ ?_ ?_ ?_
  · exact α.hom.naturality Q.f
  · exact α.hom.naturality Q.g
  · exact (torOriginalWorldIsoAt_hom_delta R S B n Q hQ).symm
  · exact β.hom.naturality Q.f
  · exact β.hom.naturality Q.g

/-- **Compatibility of the boundary into tensor with the original world.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Assume
also that the source lift \(U_R\) preserves projective objects. Write \(T_n^{B,H}\) for the
working Tor functor and \(E_n^B:U_S\circ T_n^B\cong T_n^{B,H}\) for the native comparison.
Here \(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and
\(\mathcal T_B^H\) is its native working tensor construction.

Let \(Q\) be a short exact complex in \(\mathcal C_R\). Let
\(\partial_Q^H:T_1^{B,H}(Q_3)\to\mathcal T_B^H(Q_1)\) be the working boundary, and let
\(\theta_B,e_B\) denote the original degree-zero and tensor comparisons.


Here \(\delta_0^B:T_1^B(Q_3)\to T_0^B(Q_1)\) is the original native connecting map;
\(\theta_B:T_0^B\cong\mathcal T_B\) and \(e_B:\mathcal T_B^H\cong U_S\circ\mathcal T_B\) are
the actual degree-zero and tensor comparisons.
\[
e_B(Q_1)\circ\partial_Q^H\circ E_1^B(Q_3)=U_S\bigl(\theta_B(Q_1)\circ\delta_0^B\bigr).
\]

The equality retains the original boundary sign and the original tensor target.

Source: derived here. -/
theorem torOriginalWorldBoundaryToTensorAt.{z, r, s, v} (R : Type r) (S : Type s) [Ring R] [Ring S]
    (B : Type v) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
    [SMulCommClass R Sᵐᵒᵖ B]
    [HasProjectiveResolutions (ModuleCat.{v} Rᵐᵒᵖ)]
    [(ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ).PreservesProjectiveObjects]
    (Q : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) (hQ : Q.ShortExact) :
    (torOriginalWorldIsoAt.{z, r, s, v} R S B 1).hom.app Q.X₃ ≫
        torBoundaryToTensorAt.{z, r, s, v, v} R S B Q hQ ≫
          (tensorOriginalLiftIsoAt.{z, r, s, v} R S B).hom.app Q.X₁ =
      (ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ).map
        (LeftDerivedDelta.LDdelta (tensorFunctor R S B) 0 Q hQ ≫
          (torZeroIso R S B).hom.app Q.X₁) := by
  let V := ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ
  have hDelta := torOriginalWorldIsoAt_hom_delta.{z, r, s, v} R S B 0 Q hQ
  have hZero := congrArg (fun α => α.app Q.X₁)
    (torOriginalWorldIsoAt_hom_zero.{z, r, s, v} R S B)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hZero
  unfold torBoundaryToTensorAt
  let α := (torOriginalWorldIsoAt.{z, r, s, v} R S B 1).hom.app Q.X₃
  let δ := torDeltaAt.{z, r, s, v, v} R S B 0 Q hQ
  let ε := (torOriginalWorldIsoAt.{z, r, s, v} R S B 0).hom.app Q.X₁
  let q := (torZeroIsoAt.{z, r, s, v, v} R S B).hom.app Q.X₁
  let e := (tensorOriginalLiftIsoAt.{z, r, s, v} R S B).hom.app Q.X₁
  let d := V.map (LeftDerivedDelta.LDdelta (tensorFunctor R S B) 0 Q hQ)
  change α ≫ (δ ≫ q) ≫ e = _
  have hΔ : α ≫ δ = d ≫ ε := hDelta
  have h₀ : (ε ≫ q) ≫ e = V.map ((torZeroIso R S B).hom.app Q.X₁) := hZero
  exact (congrArg (fun f => f ≫ e) (Category.assoc α δ q).symm).trans
    ((congrArg (fun f => (f ≫ q) ≫ e) hΔ).trans
      ((congrArg (fun f => f ≫ e) (Category.assoc d ε q)).trans
        ((Category.assoc d (ε ≫ q) e).trans
          ((congrArg (fun f => d ≫ f) h₀).trans (V.map_comp _ _).symm))))

/-- **Naturality of the world comparison in a short exact sequence.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Assume
also that the source lift \(U_R\) preserves projective objects. Write \(T_n^{B,H}\) for the
working Tor functor and \(E_n^B:U_S\circ T_n^B\cong T_n^{B,H}\) for the native comparison.
Here \(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and
\(\mathcal T_B^H\) is its native working tensor construction.

Let \(n\in\mathbb N\), let \(Q,Q'\) be short exact complexes, and let \(\varphi:Q\to Q'\) be
a morphism of short complexes. Use \(\mathbf E_n^B\) for the six-term window comparison.


Write \(\mathcal L_n^B(Q),\mathcal L_n^B(Q\prime)\) and \(\mathcal L_n^{B,H}(Q),\mathcal
L_n^{B,H}(Q\prime)\) for the original and working six-term windows. Their actual comparison
is \(\mathbf E_n^B(Q):U_S\circ\mathcal L_n^B(Q)\cong\mathcal L_n^{B,H}(Q)\), and likewise at
\(Q\prime\).
\[
\mathbf E_n^B(Q\prime) \circ  U_S\bigl(\mathcal L_n^B(\varphi)\bigr) = \mathcal L_n^{B ,
H}(\varphi) \circ \mathbf E_n^B(Q).
\]

All six components are the actual original and working sequence maps.

Source: derived here. -/
theorem torOriginalWorldLongSequenceIsoAt_natural_sequence.{z, r, s, v} (R : Type r) (S : Type s) [Ring R] [Ring S]
    (B : Type v) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
    [SMulCommClass R Sᵐᵒᵖ B]
    [HasProjectiveResolutions (ModuleCat.{v} Rᵐᵒᵖ)]
    [(ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ).PreservesProjectiveObjects] (n : ℕ)
    (Q Q' : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) (φ : Q ⟶ Q')
    (hQ : Q.ShortExact) (hQ' : Q'.ShortExact) :
    Functor.whiskerRight (originalTorLongSequenceMap R S B n Q Q' φ hQ hQ')
        (ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ) ≫
          (torOriginalWorldLongSequenceIsoAt.{z, r, s, v} R S B n Q' hQ').hom =
      (torOriginalWorldLongSequenceIsoAt.{z, r, s, v} R S B n Q hQ).hom ≫
        torLongSequenceMapAt.{z, r, s, v, v} R S B n Q Q' φ hQ hQ' := by
  apply ComposableArrows.hom_ext₅
  · exact (torOriginalWorldIsoAt R S B (n + 1)).hom.naturality φ.τ₁
  · exact (torOriginalWorldIsoAt R S B (n + 1)).hom.naturality φ.τ₂
  · exact (torOriginalWorldIsoAt R S B (n + 1)).hom.naturality φ.τ₃
  · exact (torOriginalWorldIsoAt R S B n).hom.naturality φ.τ₁
  · exact (torOriginalWorldIsoAt R S B n).hom.naturality φ.τ₂
  · exact (torOriginalWorldIsoAt R S B n).hom.naturality φ.τ₃

section Coefficients

variable (B' : Type vGlobal) [AddCommGroup B'] [Module R B'] [Module Sᵐᵒᵖ B']
  [SMulCommClass R Sᵐᵒᵖ B']
  (f : B →ₗ[R] B') (hf : ∀ (sGlobal : Sᵐᵒᵖ) (x : B), f (sGlobal • x) = sGlobal • f x)

/-- **Naturality of the Tor comparison in the coefficient.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Assume
also that the source lift \(U_R\) preserves projective objects. Write \(T_n^{B,H}\) for the
working Tor functor and \(E_n^B:U_S\circ T_n^B\cong T_n^{B,H}\) for the native comparison.
Here \(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and
\(\mathcal T_B^H\) is its native working tensor construction.

Let \(B'\) have the same carrier universe and bimodule structures, and let \(f:B\to B'\) be
\(R\)-linear with \(f(bs)=f(b)s\) for every \(s\in S\). Let \(n\in\mathbb N\), and let
\(\alpha_{f,n},\alpha_{f,n}^H\) be the original and working derived coefficient
transformations.

\[
E_n^{B\prime}\circ U_S(\alpha_{f,n})=\alpha_{f,n}^H\circ E_n^B.
\]

The right-S compatibility of the given coefficient map is retained explicitly.

Source: derived here. -/
theorem torOriginalWorldIsoAt_natural_coefficient.{z, r, s, v} (R : Type r) (S : Type s) [Ring R] [Ring S]
    (B : Type v) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
    [SMulCommClass R Sᵐᵒᵖ B]
    (B' : Type v) [AddCommGroup B'] [Module R B'] [Module Sᵐᵒᵖ B']
    [SMulCommClass R Sᵐᵒᵖ B'] (f : B →ₗ[R] B')
    (hf : ∀ (s : Sᵐᵒᵖ) (x : B), f (s • x) = s • f x)
    [HasProjectiveResolutions (ModuleCat.{v} Rᵐᵒᵖ)]
    [(ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ).PreservesProjectiveObjects] (n : ℕ) :
    Functor.whiskerRight (torCoefficientTransformation R S B B' f hf n)
        (ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ) ≫
          (torOriginalWorldIsoAt.{z, r, s, v} R S B' n).hom =
      (torOriginalWorldIsoAt.{z, r, s, v} R S B n).hom ≫
        torCoefficientTransformationAt.{z, r, s, v, v} R S B B' f hf n := by
  let : HasProjectiveResolutions (ModuleCat.{max r v z} Rᵐᵒᵖ) := inferInstance
  let F := tensorFunctor R S B
  let G := largeTensorFunctorAt.{z, r, s, v, v} R S B
  let U := ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ
  let V := ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ
  let : U.PreservesHomology := Functor.preservesHomologyOfExact U
  let : V.PreservesHomology := Functor.preservesHomologyOfExact V
  let e := tensorOriginalLiftIsoAt.{z, r, s, v} R S B
  let F' := tensorFunctor R S B'
  let G' := largeTensorFunctorAt.{z, r, s, v, v} R S B'
  let α := tensorCoefficientTransformation R S B B' f hf
  let β := largeTensorCoefficientTransformationAt.{z, r, s, v, v} R S B B' f hf
  let e' := tensorOriginalLiftIsoAt.{z, r, s, v} R S B'
  exact Functor.leftDerivedTransportIso_naturality U V F G e α β e'
    (tensorOriginalLiftIsoAt_natural_coefficient R S B B' f hf) n


/-- **Naturality of the window comparison in the coefficient.**

Let \(R,S\) be rings in independent universe levels \(r,s\), and let \(B\) have an additive
commutative group structure, commuting left \(R\) and right \(S\) actions, and carrier
universe \(v\). Write \(\mathcal C_R=\mathsf{Mod}_{R^{\mathrm{op}}}^{v}\), \(\mathcal
C_S=\mathsf{Mod}_{S^{\mathrm{op}}}^{v}\), and \(H=\max(r,v,z)\). Let \(U_R,U_S\) be the
native carrier lifts to height \(H\). Assume the original category \(\mathcal C_R\) has
projective resolutions, and write \(T_n^B\) for the original derived tensor functor. Assume
also that the source lift \(U_R\) preserves projective objects. Write \(T_n^{B,H}\) for the
working Tor functor and \(E_n^B:U_S\circ T_n^B\cong T_n^{B,H}\) for the native comparison.
Here \(\mathcal T_B(A)=A\otimes_R B\) is the original right-module tensor functor, and
\(\mathcal T_B^H\) is its native working tensor construction.

Let \(B'\) have the same carrier universe and bimodule structures, and let \(f:B\to B'\) be
\(R\)-linear with \(f(bs)=f(b)s\) for every \(s\in S\). Let \(n\in\mathbb N\) and let \(Q\)
be a short exact complex. Use \(\alpha_{f,n}^{\mathcal L}(Q)\) and its working version for
the actual coefficient maps of the six-term windows.


For \(C=B,B\prime\), let \(\mathcal L_n^C(Q)\) and \(\mathcal L_n^{C,H}(Q)\) be the original
and working six-term windows, with actual comparison \(\mathbf E_n^C(Q):U_S\circ\mathcal
L_n^C(Q)\cong\mathcal L_n^{C,H}(Q)\). The original and working coefficient-window
transformations remain the given maps.
\[
\mathbf E_n^{B\prime}(Q) \circ  U_S\bigl(\alpha_{f , n}^{\mathcal L}(Q)\bigr) = \alpha_{f ,
n}^{\mathcal L , H}(Q) \circ \mathbf E_n^B(Q).
\]

This compares the entire window, including the connecting square, in the original
coefficient worlds.

Source: derived here. -/
theorem torOriginalWorldLongSequenceIsoAt_natural_coefficient.{z, r, s, v} (R : Type r) (S : Type s) [Ring R] [Ring S]
    (B : Type v) [AddCommGroup B] [Module R B] [Module Sᵐᵒᵖ B]
    [SMulCommClass R Sᵐᵒᵖ B]
    (B' : Type v) [AddCommGroup B'] [Module R B'] [Module Sᵐᵒᵖ B']
    [SMulCommClass R Sᵐᵒᵖ B'] (f : B →ₗ[R] B')
    (hf : ∀ (s : Sᵐᵒᵖ) (x : B), f (s • x) = s • f x)
    [HasProjectiveResolutions (ModuleCat.{v} Rᵐᵒᵖ)]
    [(ModuleCat.uliftFunctor.{max r v z, v} Rᵐᵒᵖ).PreservesProjectiveObjects] (n : ℕ)
    (Q : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) (hQ : Q.ShortExact) :
    Functor.whiskerRight (originalTorLongSequenceCoefficientMap R S B B' f hf n Q hQ)
        (ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ) ≫
          (torOriginalWorldLongSequenceIsoAt.{z, r, s, v} R S B' n Q hQ).hom =
      (torOriginalWorldLongSequenceIsoAt.{z, r, s, v} R S B n Q hQ).hom ≫
        torLongSequenceCoefficientMapAt.{z, r, s, v, v} R S B B' f hf n Q hQ := by
  have h (m : ℕ) (X : ModuleCat.{v} Rᵐᵒᵖ) :
      (ModuleCat.uliftFunctor.{max r v z, v} Sᵐᵒᵖ).map
          ((torCoefficientTransformation R S B B' f hf m).app X) ≫
        (torOriginalWorldIsoAt R S B' m).hom.app X =
      (torOriginalWorldIsoAt R S B m).hom.app X ≫
        (torCoefficientTransformationAt R S B B' f hf m).app X := by
    have h' := congrArg (fun α => α.app X)
      (torOriginalWorldIsoAt_natural_coefficient R S B B' f hf m)
    simpa only [NatTrans.comp_app, Functor.whiskerRight_app] using h'
  apply ComposableArrows.hom_ext₅
  · exact h (n + 1) Q.X₁
  · exact h (n + 1) Q.X₂
  · exact h (n + 1) Q.X₃
  · exact h n Q.X₁
  · exact h n Q.X₂
  · exact h n Q.X₃

end Coefficients
end ProjectiveLift
end ModuleCat.BalancedTensorRight
