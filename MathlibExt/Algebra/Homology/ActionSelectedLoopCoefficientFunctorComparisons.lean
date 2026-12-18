/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ActionSelectedLoopDefectFamilies

/-!
# Actual additive coefficient functors map defects and give native kernel/cokernel comparisons

Native mapAction and actual additive coefficient functors retain the
original defect family. Kernel/cokernel comparisons are native maps with
exact readers; they are not assumed to preserve kernels or be isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uM vC vD

namespace MathlibExt.ActionCentralLoop

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
variable {M : Type uM} [Monoid M]

local notation "C" => ModuleCat.{vC} R
local notation "D" => ModuleCat.{vD} S
local notation "U" => Action.forget C M

/-- **An actual additive coefficient functor retains the mapped loop defect.**
Let \(R,S\) be rings, \(M\) a monoid, and \(C=\mathrm{Mod}_R,D=\mathrm{Mod}_S\) in independent
carrier worlds. The coefficient functor \(H:C\to D\) is actually additive.

For \(H:\mathrm{Mod}_R\to\mathrm{Mod}_S\) additive and \(z\in M\), native
mapAction gives \(H(D_z(X))=D_z(H(X))\), including the actual action morphisms.
Only addition and identity preservation are used; kernel preservation is not assumed.

Source: derived here.
-/
theorem selectedLoopDefect_mapAction (H : C ⥤ D) [H.Additive] (z : M) :
    whiskerRight (selectedLoopDefectFamily z) H =
      whiskerLeft (H.mapAction M) (selectedLoopDefectFamily (R := S) z) := by
  apply NatTrans.ext'
  funext X
  change H.map ((X.ρ z).asHom - 𝟙 X.V) = H.map (X.ρ z).asHom - 𝟙 (H.obj X.V)
  rw [H.map_sub, H.map_id]

/-- **The actual action-parameter coefficient whiskering preserves zero maps.**
Let \(R,S\) be rings, \(M\) a monoid, and \(C=\mathrm{Mod}_R,D=\mathrm{Mod}_S\) in independent
carrier worlds. The coefficient functor \(H:C\to D\) is actually additive.

For additive \(H:\mathrm{Mod}_R\to\mathrm{Mod}_S\), the native right-whiskering
functor on action-parameter diagrams sends each zero coefficient to zero.
This law follows pointwise from the actual \(H.\mathrm{map\_zero}\).

Source: derived here.
-/
theorem actionCoefficientWhiskering_preservesZero (H : C ⥤ D) [H.Additive] :
    ((whiskeringRight (Action C M) C D).obj H).PreservesZeroMorphisms := by
  constructor
  intro F G
  apply NatTrans.ext'
  funext X
  change H.map (0 : F.obj X ⟶ G.obj X) = 0
  exact H.map_zero

attribute [local instance] actionCoefficientWhiskering_preservesZero

/-- **The actual coefficient functor gives the native parameter-kernel comparison.**
Let \(R,S\) be rings, \(M\) a monoid, and \(C=\mathrm{Mod}_R,D=\mathrm{Mod}_S\) in independent
carrier worlds. The coefficient functor \(H:C\to D\) is actually additive.

For \(H,z\), the native map is
\(H(\ker D_z)\to\ker(H(D_z))\), as a natural transformation on the original
action parameters. It is not asserted to be invertible or epic.

Source: derived here.
-/
def actionSelectedLoopKernelComparison (H : C ⥤ D) [H.Additive] (z : M) :
    kernel (selectedLoopDefectFamily z) ⋙ H ⟶
      kernel (whiskerRight (selectedLoopDefectFamily z) H) :=
  kernelComparison (selectedLoopDefectFamily z) ((whiskeringRight (Action C M) C D).obj H)

/-- **The actual coefficient functor gives the native parameter-cokernel comparison.**
Let \(R,S\) be rings, \(M\) a monoid, and \(C=\mathrm{Mod}_R,D=\mathrm{Mod}_S\) in independent
carrier worlds. The coefficient functor \(H:C\to D\) is actually additive.

For the same \(H,z\), the native direction is
\(\operatorname{coker}(H(D_z))\to H(\operatorname{coker}D_z)\), on the original
action parameters and quotient objects, without a cokernel-preservation hypothesis.

Source: derived here.
-/
def actionSelectedLoopCokernelComparison (H : C ⥤ D) [H.Additive] (z : M) :
    cokernel (whiskerRight (selectedLoopDefectFamily z) H) ⟶
      cokernel (selectedLoopDefectFamily z) ⋙ H :=
  cokernelComparison (selectedLoopDefectFamily z) ((whiskeringRight (Action C M) C D).obj H)

/-- **The actual kernel comparison keeps its original inclusion square.**
Let \(R,S\) be rings, \(M\) a monoid, and \(C=\mathrm{Mod}_R,D=\mathrm{Mod}_S\) in independent
carrier worlds. The coefficient functor \(H:C\to D\) is actually additive.

For an action parameter \(X\), the comparison \(\kappa_X\) satisfies
\(\kappa_X(\iota_{H(D_z)})_X=H((\iota_{D_z})_X)\), as actual module morphisms.

Source: derived here.
-/
theorem actionSelectedLoopKernelComparison_ι (H : C ⥤ D) [H.Additive]
    (z : M) (X : Action C M) :
    (actionSelectedLoopKernelComparison H z).app X ≫
        (kernel.ι (whiskerRight (selectedLoopDefectFamily z) H)).app X =
      H.map ((kernel.ι (selectedLoopDefectFamily z)).app X) := by
  exact NatTrans.congr_app
    (kernelComparison_comp_ι (selectedLoopDefectFamily z)
      ((whiskeringRight (Action C M) C D).obj H)) X

/-- **The actual cokernel comparison keeps the original projection square.**
Let \(R,S\) be rings, \(M\) a monoid, and \(C=\mathrm{Mod}_R,D=\mathrm{Mod}_S\) in independent
carrier worlds. The coefficient functor \(H:C\to D\) is actually additive.

For \(H,z,X\), one has
\((\pi_{H(D_z)})_X\gamma_X=H((\pi_{D_z})_X)\), retaining actual quotient classes.

Source: derived here.
-/
theorem actionSelectedLoopCokernelComparison_π (H : C ⥤ D) [H.Additive]
    (z : M) (X : Action C M) :
    (cokernel.π (whiskerRight (selectedLoopDefectFamily z) H)).app X ≫
        (actionSelectedLoopCokernelComparison H z).app X =
      H.map ((cokernel.π (selectedLoopDefectFamily z)).app X) := by
  exact NatTrans.congr_app
    (π_comp_cokernelComparison (selectedLoopDefectFamily z)
      ((whiskeringRight (Action C M) C D).obj H)) X

end MathlibExt.ActionCentralLoop
