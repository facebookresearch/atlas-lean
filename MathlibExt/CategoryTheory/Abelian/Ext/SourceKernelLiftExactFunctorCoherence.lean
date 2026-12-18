/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelImageObstruction
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelBoundaryNaturality

/-!
# Exact-functor coherence of actual kernel and image-stage lift witnesses

The actual coefficient-image lifts and cokernel-boundary witnesses transport
under exact additive functors. Iterated coefficient transport retains the
original factors, and an equality of image-stage classes earns a transported
first-stage difference lift. Every map is the already-defined kernel map;
there is no new lift, image, or coefficient factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelExact

universe uC vC wC uD vD wD uE vE wE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y)

/-- **An actual coefficient lift transports through the original exact functor.**
For independent C/D worlds, exact additive `F`, original `r`, `g : A ⟶ B`,
and \(C_g(a)=b\),
\(C_{F(g)}(F_*^{\ker}a)=F_*^{\ker}b\).
The equation is the original lift witness.

Source: the public native kernel exact-functor coefficient square.
-/
theorem coefficient_lift_mapExactFunctor {A B : C} {n : ℕ} (g : A ⟶ B)
    (a : sourceKernel r n A) (b : sourceKernel r n B)
    (ha : sourceKernelCoefficient r n g a = b) :
    sourceKernelCoefficient (r.map F) n (F.map g) (sourceKernelMapExactFunctor F r n a) =
      sourceKernelMapExactFunctor F r n b := by
  calc
    _ = sourceKernelMapExactFunctor F r n (sourceKernelCoefficient r n g a) :=
      (sourceKernelMapExactFunctor_coefficient F r n g a).symm
    _ = _ := congrArg (sourceKernelMapExactFunctor F r n) ha

/-- **Two actual exact functors retain the same original transported coefficient witness.**
For independent C/D/E worlds, exact additive `F,H` and actual \(C_g(a)=b\),
\(C_{H(F(g))}(H_*^{\ker}F_*^{\ker}a)=H_*^{\ker}F_*^{\ker}b\).
No comparison of invented derived maps is required.

Source: the actual coefficient witness square applied twice.
-/
theorem coefficient_lift_mapExactFunctor_twice
    (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {A B : C} {n : ℕ} (g : A ⟶ B)
    (a : sourceKernel r n A) (b : sourceKernel r n B)
    (ha : sourceKernelCoefficient r n g a = b) :
    sourceKernelCoefficient ((r.map F).map H) n (H.map (F.map g))
        (sourceKernelMapExactFunctor H (r.map F) n (sourceKernelMapExactFunctor F r n a)) =
      sourceKernelMapExactFunctor H (r.map F) n (sourceKernelMapExactFunctor F r n b) :=
  coefficient_lift_mapExactFunctor H (r.map F) (F.map g)
    (sourceKernelMapExactFunctor F r n a) (sourceKernelMapExactFunctor F r n b)
    (coefficient_lift_mapExactFunctor F r g a b ha)

/-- **The actual image-stage cokernel witness transports through the exact functor.**
For actual short exact `S`, original `p : B ⟶ S.X₁`, `n+1=m`,
and \(a[S]=C_p(k)\),
\((F_*^{\ker}a)[F(S)]=C_{F(p)}(F_*^{\ker}k)\).
The mapped short exact sequence is native `hS.map_of_exact F`.

Source: actual boundary and coefficient transport squares.
-/
theorem image_boundary_witness_mapExactFunctor {S : ShortComplex C} (hS : S.ShortExact)
    {B : C} (p : B ⟶ S.X₁) {n m : ℕ} (h : n + 1 = m)
    (a : sourceKernel r n S.X₃) (k : sourceKernel r m B)
    (ha : sourceKernelRightComp r n hS.extClass h a = sourceKernelCoefficient r m p k) :
    sourceKernelRightComp (r.map F) n (hS.map_of_exact F).extClass h
        (sourceKernelMapExactFunctor F r n a) =
      sourceKernelCoefficient (r.map F) m (F.map p) (sourceKernelMapExactFunctor F r m k) := by
  calc
    _ = sourceKernelMapExactFunctor F r m (sourceKernelCoefficient r m p k) :=
      boundary_lift_mapExactFunctor F r hS h a (sourceKernelCoefficient r m p k) ha
    _ = _ := sourceKernelMapExactFunctor_coefficient F r m p k

/-- **Equal original image-stage classes earn an actual transported difference lift.**
For actual short exact `S`, `k,ℓ ∈ K_rⁿ(S.X₂)` and
\(C_{S.g}k=C_{S.g}\ell\), there is an original `a ∈ K_rⁿ(S.X₁)` with
\(C_{S.f}a=k-\ell\) and
\(C_{F(S.f)}(F_*^{\ker}a)=F_*^{\ker}k-F_*^{\ker}\ell\).
The lift is derived from the native exact sequence.

Source: the earned coefficient-image lift and actual exact-functor transport.
-/
theorem image_difference_lift_mapExactFunctor {S : ShortComplex C} (hS : S.ShortExact)
    {n : ℕ} (k ℓ : sourceKernel r n S.X₂)
    (hkℓ : sourceKernelCoefficient r n S.g k = sourceKernelCoefficient r n S.g ℓ) :
    ∃ a : sourceKernel r n S.X₁,
      sourceKernelCoefficient r n S.f a = k - ℓ ∧
        sourceKernelCoefficient (r.map F) n (F.map S.f) (sourceKernelMapExactFunctor F r n a) =
          sourceKernelMapExactFunctor F r n k - sourceKernelMapExactFunctor F r n ℓ := by
  have hd : sourceKernelCoefficient r n S.g (k - ℓ) = 0 := by
    rw [(sourceKernelCoefficient r n S.g).map_sub, hkℓ, sub_self]
  obtain ⟨a, ha⟩ := coefficient_lift r hS (k - ℓ) hd
  refine ⟨a, ha, ?_⟩
  have hf := coefficient_lift_mapExactFunctor F r S.f a (k - ℓ) ha
  simpa only [(sourceKernelMapExactFunctor F r n).map_sub] using hf

end CategoryTheory.Abelian.Ext.SourceKernelExact
