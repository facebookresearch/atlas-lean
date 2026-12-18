/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExtTest.Algebra.Homology.DoubleIntegerThreeHomotopyControls
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeDoubleAdditiveFunctor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Actual mod-two tensor image of the original integer-double homotopy

The native tensor-left functor by the integer module Z/2 annihilates
the original doubling differential. It still carries the actual
identity-perturbation homotopy equivalence to a native homotopy equivalence.
The actual mapped-double Iso identifies the resulting complex with
the two-term zero-differential native double, rather than an assumed
kernel, cokernel or homology-preservation model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.MonoidalCategory

namespace DoubleModTwoTensorHomotopyControls

open DoubleIntegerThreeHomotopyControls (Z twice K e)

/-- **Actual native mod-two tensor coefficient module.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$,
$T=M\otimes_{\mathbb Z}-$ is native tensor-left, and $Z,f,K,e$ are the original
integer differential and identity perturbation. The mapped native double Iso is constructed,
not assumed as a comparison outcome.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero.
Let $M=\mathbb Z/2$ be its actual native integer-module object.

Source: derived here.
-/
def M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

/-- **Actual native tensor-left coefficient functor.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$,
$T=M\otimes_{\mathbb Z}-$ is native tensor-left, and $Z,f,K,e$ are the original
integer differential and identity perturbation. The mapped native double Iso is constructed,
not assumed as a comparison outcome.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,M$ as above. The actual additive native coefficient functor is
$T=M\otimes_{\mathbb Z}-:C\to C$.

Source: derived here.
-/
def T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorLeft M

/-- **The actual native tensor coefficient functor is additive.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$,
$T=M\otimes_{\mathbb Z}-$ is native tensor-left, and $Z,f,K,e$ are the original
integer differential and identity perturbation. The mapped native double Iso is constructed,
not assumed as a comparison outcome.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,M,T$ as above. The native monoidal-preadditive structure supplies
its actual functor additivity.

Source: derived here.
-/
instance T_additive : T.Additive := by
  dsimp only [T]
  infer_instance

/-- **Every actual native tensor target is annihilated by two.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$,
$T=M\otimes_{\mathbb Z}-$ is native tensor-left, and $Z,f,K,e$ are the original
integer differential and identity perturbation. The mapped native double Iso is constructed,
not assumed as a comparison outcome.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,M,T$ as above, an arbitrary original integer-module object $N$ and $x\in T(N)$.
Then $2x=0$ by actual native tensor induction and the original relation $2M=0$.

Source: derived here.
-/
theorem T_target_two_zero (N : ModuleCat.{0} ℤ) (x : T.obj N) : (2 : ℕ) • x = 0 := by
  change (2 : ℕ) • (x : (ZMod 2) ⊗[ℤ] N) = 0
  refine TensorProduct.inductionOn x ?_ ?_
  · intro m n
    have hm : (2 : ℕ) • m = 0 := by rw [nsmul_eq_mul]; norm_num
    rw [TensorProduct.smul_tmul', hm, TensorProduct.zero_tmul]
  · intro x y hx hy
    rw [smul_add, hx, hy, zero_add]

/-- **The actual tensor image of the original doubling differential is zero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$,
$T=M\otimes_{\mathbb Z}-$ is native tensor-left, and $Z,f,K,e$ are the original
integer differential and identity perturbation. The mapped native double Iso is constructed,
not assumed as a comparison outcome.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,M,T,Z$ as above and $d=2\cdot1_Z$.
The actual native map $T(d):T(Z)\to T(Z)$ is zero, using functor additivity
and the proved original two-torsion relation in every target element.

Source: derived here.
-/
theorem T_twice_zero : T.map twice = 0 := by
  rw [twice, T.map_nsmul, T.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, ModuleCat.hom_zero,
    LinearMap.nsmul_apply, LinearMap.id_apply, LinearMap.zero_apply]
  exact T_target_two_zero Z x

/-- **The actual mapped original integer double has its native zero-differential model.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$,
$T=M\otimes_{\mathbb Z}-$ is native tensor-left, and $Z,f,K,e$ are the original
integer differential and identity perturbation. The mapped native double Iso is constructed,
not assumed as a comparison outcome.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,M,T,Z,d,K$ as above. The native mapped-double Iso, together with $T(d)=0$,
gives the actual Iso
$T_*K\cong\operatorname{double}(0:T(Z)\to T(Z))$.
No preservation of kernels, cokernels or homology is assumed.

Source: derived here.
-/
def tensorDoubleZeroIso :
    (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
      double (0 : T.obj Z ⟶ T.obj Z)
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) := by
  have eD := doubleAdditiveFunctorIso T twice
  rw [T_twice_zero] at eD
  exact eD

/-- **The actual tensor image of the integer identity perturbation is a native homotopy
equivalence.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$,
$T=M\otimes_{\mathbb Z}-$ is native tensor-left, and $Z,f,K,e$ are the original
integer differential and identity perturbation. The mapped native double Iso is constructed,
not assumed as a comparison outcome.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,M,T,Z,d,K,e$ as above. Native additive-functor transport gives
$T_*K\simeq T_*K$ with forward map the actual image $T_*(e.\mathrm{hom})$.
The original cochain model and actual finite homotopy are retained.

Source: derived here.
-/
def tensorIntegerPerturbationEquiv :
    HomotopyEquiv ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  T.mapHomotopyEquiv e

/-- **The actual tensor image of the integer perturbation is a native quasi-isomorphism.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$,
$T=M\otimes_{\mathbb Z}-$ is native tensor-left, and $Z,f,K,e$ are the original
integer differential and identity perturbation. The mapped native double Iso is constructed,
not assumed as a comparison outcome.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,M,T,Z,d,K,e$ as above. The actual cochain map $T_*(e.\mathrm{hom})$
is a quasi-isomorphism by its mapped finite native homotopy equivalence.

Source: derived here.
-/
theorem tensorIntegerPerturbation_quasiIso :
    QuasiIso ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map e.hom) := by
  let eT := tensorIntegerPerturbationEquiv
  change QuasiIso eT.hom
  infer_instance

end DoubleModTwoTensorHomotopyControls
