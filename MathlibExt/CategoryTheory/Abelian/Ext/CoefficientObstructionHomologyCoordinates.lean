/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionHomology

/-!
# Original cokernel descent and native homology kernel coordinates

The actual quotient-module complex gives its original cokernel-to-right-object
map. Original complex morphisms give a functor of these arrows by native
cokernel descent. Native homology is identified with the kernel of this actual
arrow, retaining its original cokernel boundary rather than omitting it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)

/-- **The original coefficient complex has its actual cokernel-to-right-object descent.**
For original `S` and degree `m`, the map is
\(d_S:\operatorname{coker}Q_r^m(S.f)\to Q_r^m(S.X_3)\), descending the actual
`Q_r^m(S.g)` by the original zero-composition equation.

Source: the earned module complex and native cokernel descent.
-/
def coefficientCokernelDesc
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ) :
    cokernel (coefficientMap r S.f m) ⟶ coefficientObject r S.X₃ m :=
  cokernel.desc (coefficientMap r S.f m) (coefficientMap r S.g m)
    (S.map (coefficientFunctor r m)).zero

/-- **The original descent retains its actual cokernel projection equation.**
For original `S,m`, \(d_S\pi_S=Q_r^m(S.g)\).

Source: the actual native cokernel descent factorization.
-/
theorem coefficientCokernelDesc_projection
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ) :
    cokernel.π (coefficientMap r S.f m) ≫ coefficientCokernelDesc r S m =
      coefficientMap r S.g m :=
  cokernel.π_desc _ _ _

/-- **The actual coefficient cokernel descents form a functor of original complex maps.**
For original `b:S→T`, the left leg is the native cokernel map of the original first
square, the right leg is `Q_r^m(b.τ₃)`, and their arrow square is native `map_desc`.

Source: original coefficient complex squares and native cokernel-map descent coherence.
-/
def coefficientCokernelDescFunctor (m : ℕ) :
    ShortComplex (CoefficientObstructionDiagram C A) ⥤ Arrow (ModuleCat.{w} A) where
  obj S := Arrow.mk (coefficientCokernelDesc r S m)
  map {S T} b := Arrow.homMk
    ((ShortComplex.fFunctor ⋙ coefficientCokernelFunctor r m).map b)
    (coefficientMap r b.τ₃ m) (by
      exact cokernel.map_desc (coefficientMap r S.f m) (coefficientMap r S.g m)
        (S.map (coefficientFunctor r m)).zero
        (coefficientMap r T.f m) (coefficientMap r T.g m)
        (T.map (coefficientFunctor r m)).zero
        (coefficientMap r b.τ₁ m) (coefficientMap r b.τ₂ m) (coefficientMap r b.τ₃ m)
        ((coefficientFunctor r m).mapShortComplex.map b).comm₁₂.symm
        ((coefficientFunctor r m).mapShortComplex.map b).comm₂₃.symm)
  map_id S := by
    apply Arrow.hom_ext
    · exact (ShortComplex.fFunctor ⋙ coefficientCokernelFunctor r m).map_id S
    · exact (coefficientFunctor r m).map_id S.X₃
  map_comp b c := by
    apply Arrow.hom_ext
    · exact (ShortComplex.fFunctor ⋙ coefficientCokernelFunctor r m).map_comp b c
    · exact (coefficientFunctor r m).map_comp b.τ₃ c.τ₃

/-- **Original complex maps retain the actual cokernel descent square.**
For original `b:S→T`, \(d_T C(b)=Q_r^m(b.\tau_3)d_S\).

Source: the native arrow square of the actual cokernel-descent functor.
-/
theorem coefficientCokernelDesc_naturality
    {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ) :
    (ShortComplex.fFunctor ⋙ coefficientCokernelFunctor r m).map b ≫
        coefficientCokernelDesc r T m =
      coefficientCokernelDesc r S m ≫ coefficientMap r b.τ₃ m :=
  ((coefficientCokernelDescFunctor r m).map b).w

/-- **Native homology has its earned kernel coordinate at the actual cokernel descent.**
For original `S,m`,
\(H(Q_r^m(S))\cong\ker(d_S)\), where `d_S` is the actual native cokernel descent
of the original second coefficient map. No target isomorphism is a premise.

Source: native `homologyIsoKernelDesc` on the earned module-valued complex.
-/
def coefficientHomologyKernelIso
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ) :
    (coefficientHomologyFunctor r m).obj S ≅ kernel (coefficientCokernelDesc r S m) :=
  (S.map (coefficientFunctor r m)).homologyIsoKernelDesc

/-- **An original nonzero kernel-of-descent vector gives actual nonzero native homology.**
For original `S,m` and `k` in the actual `ker(d_S)`, the inverse native coordinate
chart sends `k≠0` to a nonzero homology vector. The input is a genuine kernel vector,
not a desired homology outcome.

Source: the earned native homology kernel coordinate and its actual inverse identity.
-/
theorem coefficientHomologyKernel_witness_nonzero
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)
    (k : kernel (coefficientCokernelDesc r S m)) (hk : k ≠ 0) :
    (coefficientHomologyKernelIso r S m).inv.hom k ≠ 0 := by
  intro h
  have hi : (coefficientHomologyKernelIso r S m).hom.hom
      ((coefficientHomologyKernelIso r S m).inv.hom k) = k := by
    exact congrArg (fun f : kernel (coefficientCokernelDesc r S m) ⟶
      kernel (coefficientCokernelDesc r S m) => f.hom k)
      (coefficientHomologyKernelIso r S m).inv_hom_id
  have h' := congrArg (fun z => (coefficientHomologyKernelIso r S m).hom.hom z) h
  rw [hi, (coefficientHomologyKernelIso r S m).hom.hom.map_zero] at h'
  exact hk h'

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
