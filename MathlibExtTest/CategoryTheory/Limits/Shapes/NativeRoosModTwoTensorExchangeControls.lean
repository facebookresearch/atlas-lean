/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosBackFunctorExchange
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalFunctorHomotopies
public import MathlibExtTest.CategoryTheory.Limits.Shapes.CofinalModTwoCoefficientControl
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Actual nonflat mod-two tensor functor and original cofinal Roos exchange

The native tensor-left functor by the mod-two integer module loses
injectivity of the original doubling bond, with a genuine nonzero tensor
kernel word. The actual mapped cofinal native cochain map is nevertheless
a quasi-isomorphism by its constructed finite homotopy equivalence. The
original functor-comparison quasi-isomorphism criterion is cofinal-invariant.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory

namespace NativeRoosModTwoTensorExchangeControls

open CofinalIntegerCokernel (Z twice tower evenIndex even_monotone even_cofinal)
open CofinalModTwoCoefficientControl (M tensorWord)

/-- **The actual native mod-two tensor-left integer-module functor.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

Define the actual native functor $T:C\to C$ by tensoring on the left with $M$.

Source: derived here.
-/
def T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorLeft M

/-- **The actual native tensor functor is additive.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

The native monoidal-preadditive structure gives $T(f+g)=T(f)+T(g)$.

Source: derived here.
-/
instance T_additive : T.Additive := by
  dsimp only [T]
  infer_instance

/-- **Every actual native tensor target is annihilated by two.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

For every integer-module object $N$ and $x\in T(N)$, $2x=0$.
Native tensor induction uses the actual relation $2M=0$.

Source: derived here.
-/
theorem T_object_two_zero (N : ModuleCat.{0} ℤ) (x : T.obj N) : (2 : ℕ) • x = 0 := by
  change (2 : ℕ) • (x : (ZMod 2) ⊗[ℤ] N) = 0
  refine TensorProduct.inductionOn x ?_ ?_
  · intro m n
    have hm : (2 : ℕ) • m = 0 := by
      rw [nsmul_eq_mul]
      norm_num
    rw [TensorProduct.smul_tmul', hm, TensorProduct.zero_tmul]
  · intro x y hx hy
    rw [smul_add, hx, hy, zero_add]

/-- **The actual native tensor functor kills every original twice-multiple morphism.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

For arbitrary $f:N\to P$ in $C$, $T(2f)=0:T(N)\to T(P)$.
This uses native additivity and the proved relation $2T(P)=0$.

Source: derived here.
-/
theorem T_map_twice_zero {N P : ModuleCat.{0} ℤ} (f : N ⟶ P) : T.map ((2 : ℕ) • f) = 0 := by
  rw [T.map_nsmul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_nsmul, LinearMap.nsmul_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact T_object_two_zero P ((T.map f).hom x)

/-- **The actual native tensor functor has the original doubling tensor-map readout.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

The actual image $T(2)$ is the published tensor map
$1_M\otimes2$ on $M\otimes_{\mathbb Z}\mathbb Z$.

Source: derived here.
-/
theorem T_twice_readout : (T.map twice).hom = CofinalModTwoCoefficientControl.tensorTwice := rfl

/-- **The actual native tensor functor kills the genuine original tensor word.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

The actual native map satisfies $T(2)(w)=0$ for the genuine nonzero word $w$.

Source: derived here.
-/
theorem T_twice_kills_word : (T.map twice).hom tensorWord = 0 := by
  rw [T_twice_readout]
  exact CofinalModTwoCoefficientControl.tensorTwice_kills_word

/-- **The actual native tensor functor fails to retain the original injective bond.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

The original bond $2:\mathbb Z\to\mathbb Z$ is injective, while
$T(2)$ is not injective, $w\ne0$ and $T(2)(w)=0$.

Source: derived here.
-/
theorem actual_nonflat_native_functor_control : Function.Injective twice.hom ∧
    ¬ Function.Injective (T.map twice).hom ∧ tensorWord ≠ 0 ∧ (T.map twice).hom tensorWord = 0 := by
  rw [T_twice_readout]
  exact ⟨CofinalModTwoCoefficientControl.integer_twice_injective,
    CofinalModTwoCoefficientControl.tensorTwice_not_injective,
    CofinalModTwoCoefficientControl.tensorWord_nonzero,
    CofinalModTwoCoefficientControl.tensorTwice_kills_word⟩

/-- **The actual nonflat tensor functor retains the cofinal native homotopy equivalence.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

The actual mapped even restriction $T_*(\rho_s)$ is a native quasi-isomorphism,
using its constructed finite homotopy equivalence despite the lost bond injectivity.

Source: derived here.
-/
theorem actual_nonflat_mapped_cofinal_quasiIso :
    HomologicalComplex.QuasiIso
      ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (nativeRoosRestriction evenIndex even_monotone tower)) :=
  nativeRoosMappedCofinal_quasiIso T evenIndex even_monotone even_cofinal tower

/-- **The actual nonflat tensor functor satisfies the native original cofinal exchange square.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

The actual native square is
$T_*(\rho_s);c_{T,s^*A}=c_{T,A};\rho_s^{AT}$.

Source: derived here.
-/
theorem actual_nonflat_native_cofinal_exchange :
    (T.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (nativeRoosRestriction evenIndex even_monotone tower) ≫
      originalRoosFunctorComparison T (even_monotone.functor.op ⋙ tower) =
    originalRoosFunctorComparison T tower ≫
      nativeRoosRestriction evenIndex even_monotone (tower ⋙ T) :=
  nativeRoosCofinalFunctor_exchange T evenIndex even_monotone tower

/-- **The actual nonflat tensor functor has the cofinal comparison quasi-isomorphism criterion.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

The actual $c_{T,A}$ is a quasi-isomorphism iff $c_{T,s^*A}$ is one.
This is a criterion; neither horizontal comparison is assumed an Iso.

Source: derived here.
-/
theorem actual_nonflat_functor_comparison_cofinal_criterion :
    HomologicalComplex.QuasiIso (originalRoosFunctorComparison T tower) ↔
      HomologicalComplex.QuasiIso
        (originalRoosFunctorComparison T (even_monotone.functor.op ⋙ tower)) :=
  nativeRoosFunctorComparison_quasiIso_cofinal_iff T evenIndex even_monotone even_cofinal tower

/-- **The actual nonflat tensor functor carries both original finite return homotopies.**
Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, $M=\mathbb Z/2$ and
$T=M\otimes_{\mathbb Z}-$ as the native tensor-left functor. The original tower $A_n=\mathbb Z$
has bond $2$, $s(n)=2n$ is the even schedule and $w=\overline1\otimes1\ne0\in T(\mathbb Z)$.
Write $\rho_s$, $c_{T,A}$, $\Phi_{T,A}$ and $H_A,H_{s^*A}$ for its native restriction,
complex/product comparisons and positive/negative finite returns.

Both actual signed return maps satisfy
$T(H_A);\Phi_{T,A}=\Phi_{T,A};H_{AT}$ and
$T(H_{s^*A});\Phi_{T,s^*A}=\Phi_{T,s^*A};H_{(s^*A)T}$.

Source: derived here.
-/
theorem actual_nonflat_both_return_homotopies :
    T.map (nativeCofinalSourceReturnHomotopy evenIndex even_monotone even_cofinal tower) ≫
        SequentialRoos.productComparison T tower =
      SequentialRoos.productComparison T tower ≫
        nativeCofinalSourceReturnHomotopy evenIndex even_monotone even_cofinal (tower ⋙ T) ∧
    T.map (nativeCofinalSelectedReturnHomotopy evenIndex even_monotone even_cofinal tower) ≫
        SequentialRoos.productComparison T (even_monotone.functor.op ⋙ tower) =
      SequentialRoos.productComparison T (even_monotone.functor.op ⋙ tower) ≫
        nativeCofinalSelectedReturnHomotopy evenIndex even_monotone even_cofinal (tower ⋙ T) :=
  ⟨nativeCofinalSourceReturnHomotopy_functor T evenIndex even_monotone even_cofinal tower,
    nativeCofinalSelectedReturnHomotopy_functor T evenIndex even_monotone even_cofinal tower⟩

end NativeRoosModTwoTensorExchangeControls
