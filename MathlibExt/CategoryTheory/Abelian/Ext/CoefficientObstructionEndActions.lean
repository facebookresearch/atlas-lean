/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionKernelCokernel

/-!
# Actual noncommutative End actions on coefficient kernels and cokernels

The original arrow endomorphism ring acts through the canonical additive-functor
End ring maps. The action uses the actual left and right coefficient-module
maps. Products, commutators and nilpotence retain native End multiplication;
componentwise vanishing criteria use original maps, not expected output actions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  (a : Arrow (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **The actual arrow End action retains the original left component on the native kernel.**
For `e:End a`, its kernel action satisfies
\(\iota_a K(e)=Q(e.left)\iota_a\), using the canonical additive-functor End map.

Source: the actual original arrow square and native kernel inclusion equation.
-/
theorem kernelEndAction_inclusion (e : End a) :
    ((coefficientKernelFunctor r m).mapEndRingHom a e).asHom ≫
        kernel.ι (coefficientMap r a.hom m) =
      kernel.ι (coefficientMap r a.hom m) ≫ coefficientMap r e.asHom.left m :=
  coefficientKernelFunctor_inclusion r m e.asHom

/-- **The actual arrow End action retains the original right component on the native cokernel.**
For `e:End a`, \(C(e)\pi_a=\pi_aQ(e.right)\), using the same original commuting square.

Source: canonical additive-functor End transport and native cokernel projection.
-/
theorem cokernelEndAction_projection (e : End a) :
    cokernel.π (coefficientMap r a.hom m) ≫
        ((coefficientCokernelFunctor r m).mapEndRingHom a e).asHom =
      coefficientMap r e.asHom.right m ≫ cokernel.π (coefficientMap r a.hom m) :=
  coefficientCokernelFunctor_projection r m e.asHom

/-- **The actual kernel End action commutes with the original module scalars.**
For `e:End a`, `c:A`, and `k` in the native kernel,
\(K(e)(c k)=cK(e)(k)\); no centrality of `c` in a separate End ring is assumed.

Source: the actual native `A`-linear kernel morphism.
-/
theorem kernelEndAction_smul (e : End a) (c : A)
    (k : (coefficientKernelFunctor r m).obj a) :
    ((coefficientKernelFunctor r m).mapEndRingHom a e).asHom.hom (c • k) =
      c • ((coefficientKernelFunctor r m).mapEndRingHom a e).asHom.hom k :=
  (((coefficientKernelFunctor r m).mapEndRingHom a e).asHom.hom).map_smul c k

/-- **The actual cokernel End action commutes with the original module scalars.**
For `e:End a`, `c:A`, and an actual cokernel class `z`,
\(C(e)(c z)=cC(e)(z)\).

Source: the actual native `A`-linear cokernel morphism.
-/
theorem cokernelEndAction_smul (e : End a) (c : A)
    (z : (coefficientCokernelFunctor r m).obj a) :
    ((coefficientCokernelFunctor r m).mapEndRingHom a e).asHom.hom (c • z) =
      c • ((coefficientCokernelFunctor r m).mapEndRingHom a e).asHom.hom z :=
  (((coefficientCokernelFunctor r m).mapEndRingHom a e).asHom.hom).map_smul c z

/-- **Kernel End products retain the actual noncommutative native order.**
For original `e,d:End a`, \(K(ed)(k)=K(e)(K(d)(k))\); no commutation is assumed.

Source: canonical ring-map multiplication and native End multiplication order.
-/
theorem kernelEndAction_product (e d : End a)
    (k : (coefficientKernelFunctor r m).obj a) :
    ((coefficientKernelFunctor r m).mapEndRingHom a (e * d)).asHom.hom k =
      ((coefficientKernelFunctor r m).mapEndRingHom a e).asHom.hom
        (((coefficientKernelFunctor r m).mapEndRingHom a d).asHom.hom k) := by
  rw [map_mul] <;> rfl

/-- **Cokernel End products retain the actual noncommutative native order.**
For original `e,d:End a`, \(C(ed)(z)=C(e)(C(d)(z))\).

Source: canonical ring-map multiplication and native End multiplication order.
-/
theorem cokernelEndAction_product (e d : End a)
    (z : (coefficientCokernelFunctor r m).obj a) :
    ((coefficientCokernelFunctor r m).mapEndRingHom a (e * d)).asHom.hom z =
      ((coefficientCokernelFunctor r m).mapEndRingHom a e).asHom.hom
        (((coefficientCokernelFunctor r m).mapEndRingHom a d).asHom.hom z) := by
  rw [map_mul] <;> rfl

/-- **Kernel actions carry the original noncommutative commutator to its actual commutator.**
For original `e,d`, \(K(ed-de)(k)=K(e)K(d)(k)-K(d)K(e)(k)\).

Source: the canonical ring map on the actual arrow End ring.
-/
theorem kernelEndAction_commutator (e d : End a)
    (k : (coefficientKernelFunctor r m).obj a) :
    ((coefficientKernelFunctor r m).mapEndRingHom a (e * d - d * e)).asHom.hom k =
      ((coefficientKernelFunctor r m).mapEndRingHom a e).asHom.hom
          (((coefficientKernelFunctor r m).mapEndRingHom a d).asHom.hom k) -
        ((coefficientKernelFunctor r m).mapEndRingHom a d).asHom.hom
          (((coefficientKernelFunctor r m).mapEndRingHom a e).asHom.hom k) := by
  rw [map_sub, map_mul, map_mul] <;> rfl

/-- **Original nilpotence gives actual kernel and cokernel action bounds.**
For `e:End a` and an original equality \(e^s=0\), both induced native End actions
satisfy the same power-zero equality. No vanishing of the kernel or cokernel is asserted.

Source: canonical ring maps applied to the original nilpotent endomorphism equation.
-/
theorem kernel_cokernel_EndAction_nilpotent (e : End a) (s : ℕ) (he : e ^ s = 0) :
    ((coefficientKernelFunctor r m).mapEndRingHom a e) ^ s = 0 ∧
      ((coefficientCokernelFunctor r m).mapEndRingHom a e) ^ s = 0 := by
  constructor
  · simpa only [map_pow, map_zero] using
      congrArg ((coefficientKernelFunctor r m).mapEndRingHom a) he
  · simpa only [map_pow, map_zero] using
      congrArg ((coefficientCokernelFunctor r m).mapEndRingHom a) he

/-- **An original zero left component kills the native kernel action.**
For `e:End a` with actual original `e.left=0`, the induced kernel End map is zero.
No zero kernel or expected output action is a hypothesis.

Source: original component vanishing, additive quotient transport, and native kernel map.
-/
theorem kernelEndAction_zero_of_left (e : End a) (he : e.asHom.left = 0) :
    (coefficientKernelFunctor r m).mapEndRingHom a e = 0 := by
  apply End.ext
  change kernel.map ((coefficientFunctor r m).map a.hom)
    ((coefficientFunctor r m).map a.hom) ((coefficientFunctor r m).map e.asHom.left)
    ((coefficientFunctor r m).map e.asHom.right) _ = 0
  rw [he, Functor.map_zero] <;> apply kernel.map_zero

/-- **An original zero right component kills the native cokernel action.**
For `e:End a` with actual original `e.right=0`, the induced cokernel End map is zero.

Source: original component vanishing, additive quotient transport, and native cokernel map.
-/
theorem cokernelEndAction_zero_of_right (e : End a) (he : e.asHom.right = 0) :
    (coefficientCokernelFunctor r m).mapEndRingHom a e = 0 := by
  apply End.ext
  change cokernel.map ((coefficientFunctor r m).map a.hom)
    ((coefficientFunctor r m).map a.hom) ((coefficientFunctor r m).map e.asHom.left)
    ((coefficientFunctor r m).map e.asHom.right) _ = 0
  rw [he, Functor.map_zero] <;> apply cokernel.map_zero

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
