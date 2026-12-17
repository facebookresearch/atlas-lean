/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionExtComposition
public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionPrincipalResolution
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic

/-!
**Nonflat polynomial-matrix extension with nonzero and zero Ext stages.**

Let $R=M_2(\mathbb Z[X])$, $S=M_2((\mathbb Z/4)[X])$ and
$T=M_2((\mathbb Z/2)[X])$, with entrywise coefficient reduction $f:R\to S$, $g:S\to T$.
The scalar $a=XI$ remains left regular over all three rings, although both
coefficient reductions are nonflat.

Take the right $S$-module $N=M_2(\mathbb Z/4)$ through entrywise evaluation at zero,
and the right $R$-module $M=U_fN$. The positive first Ext class represented by
$m=2E_{21}$ is nonzero. Its image after $f$ is detected by the constructed
extension–restriction counit and remains nonzero. Its next image after $g$ is zero,
because $g(2)=0$ and the coefficient unit is right-linear through $g$.
The direct $(g\circ f)$ extension agrees through the tensor composition comparison.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement.ScalarExtensionPolynomialMatrixChain

private theorem matrix_X_leftRegular (k : Type*) [CommRing k] :
    IsLeftRegular ((Polynomial.X : Polynomial k) •
      (1 : Matrix (Fin 2) (Fin 2) (Polynomial k))) := by
  intro A B h
  apply Matrix.ext
  intro i j
  have hp : (Polynomial.X : Polynomial k) * A i j = Polynomial.X * B i j := by
    simpa only [smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun C : Matrix (Fin 2) (Fin 2) (Polynomial k) => C i j) h
  apply Polynomial.ext
  intro n
  simpa only [Polynomial.coeff_X_mul] using
    congrArg (fun p : Polynomial k => p.coeff (n + 1)) hp

/-- **Integral polynomial matrix source.**

The source ring is $R=M_2(\mathbb Z[X])$.

Source: derived here.
-/
abbrev R := Matrix (Fin 2) (Fin 2) (Polynomial ℤ)

/-- **Characteristic-four polynomial matrix intermediate ring.**

The intermediate ring is $S=M_2((\mathbb Z/4)[X])$.

Source: derived here.
-/
abbrev S := Matrix (Fin 2) (Fin 2) (Polynomial (ZMod 4))

/-- **Characteristic-two polynomial matrix target.**

The target ring is $T=M_2((\mathbb Z/2)[X])$.

Source: derived here.
-/
abbrev T := Matrix (Fin 2) (Fin 2) (Polynomial (ZMod 2))

/-- **First entrywise coefficient reduction.**

For the three polynomial matrix rings, $f:R\to S$ reduces integral coefficients modulo four.

Source: derived here.
-/
def f : R →+* S := (Polynomial.mapRingHom (Int.castRingHom (ZMod 4))).mapMatrix

/-- **Second entrywise coefficient reduction.**

For the polynomial matrix rings, $g:S\to T$ reduces coefficients modulo two.

Source: derived here.
-/
def g : S →+* T :=
  (Polynomial.mapRingHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))).mapMatrix

/-- **Regular scalar in the integral source.**

In $R=M_2(\mathbb Z[X])$, put $a=XI$.

Source: derived here.
-/
def a : R := (Polynomial.X : Polynomial ℤ) • (1 : R)

/-- **Regular scalar in the characteristic-four ring.**

In $S=M_2((\mathbb Z/4)[X])$, put $b=XI$.

Source: derived here.
-/
def b : S := (Polynomial.X : Polynomial (ZMod 4)) • (1 : S)

/-- **Regular scalar in the characteristic-two ring.**

In $T=M_2((\mathbb Z/2)[X])$, put $c=XI$.

Source: derived here.
-/
def c : T := (Polynomial.X : Polynomial (ZMod 2)) • (1 : T)

/-- **First reduction preserves the principal scalar.**

For coefficient reduction $f:R\to S$, $f(XI)=XI=b$.

Source: derived here.
-/
theorem f_a : f a = b := by
  ext i j
  by_cases hij : i = j <;> simp [f, a, b, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij]

/-- **Second reduction preserves the principal scalar.**

For coefficient reduction $g:S\to T$, $g(XI)=XI=c$.

Source: derived here.
-/
theorem g_b : g b = c := by
  ext i j
  by_cases hij : i = j <;> simp [g, b, c, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij]

/-- **Integral source regularity.**

The scalar $a=XI$ is left regular in $M_2(\mathbb Z[X])$, by coefficient shifting.

Source: derived here.
-/
theorem a_leftRegular : IsLeftRegular a := matrix_X_leftRegular ℤ

/-- **Characteristic-four regularity of the mapped scalar.**

The scalar $f(a)=XI$ is left regular in $M_2((\mathbb Z/4)[X])$,
even though the coefficient ring has zero divisors.

Source: derived here.
-/
theorem fa_leftRegular : IsLeftRegular (f a) := by
  rw [f_a]
  exact matrix_X_leftRegular (ZMod 4)

/-- **Characteristic-two regularity of the twice-mapped scalar.**

The scalar $g(f(a))=XI$ is left regular in $M_2((\mathbb Z/2)[X])$.

Source: derived here.
-/
theorem gfa_leftRegular : IsLeftRegular (g (f a)) := by
  rw [f_a, g_b]
  exact matrix_X_leftRegular (ZMod 2)

/-- **Constant target coefficient ring.**

Let $K=M_2(\mathbb Z/4)$ be the constant matrix coefficient ring.

Source: derived here.
-/
abbrev K := Matrix (Fin 2) (Fin 2) (ZMod 4)

/-- **Entrywise evaluation at zero.**

For $S=M_2((\mathbb Z/4)[X])$, the map $e:S\to K$ evaluates each polynomial entry at zero.

Source: derived here.
-/
def e : S →+* K := (Polynomial.evalRingHom (0 : ZMod 4)).mapMatrix

/-- **Right characteristic-four polynomial action on constants.**

The coefficient $K$ is a right $S$-module through $e:S\to K$,
with action $m\cdot s=m e(s)$.

Source: derived here.
-/
instance constantRightModule : Module Sᵐᵒᵖ K := Module.compHom K e.op

/-- **Characteristic-four right coefficient.**

Let $N$ be $K=M_2(\mathbb Z/4)$ as a right $S$-module through entrywise evaluation at zero.

Source: derived here.
-/
def N : ModuleCat.{0} Sᵐᵒᵖ := ModuleCat.of Sᵐᵒᵖ K

/-- **Integral right coefficient by restriction.**

For coefficient reduction $f:R\to S$ and constant right coefficient $N$,
put $M=U_fN$. Its right $R$-action is $m\cdot r=m e(f(r))$.

Source: derived here.
-/
abbrev M := (ModuleCat.restrictScalars f.op).obj N

/-- **Primitive matrix coefficient.**

In $M=U_fN$, put $m_0=E_{21}$.

Source: derived here.
-/
def m₀ : M := Matrix.single 1 0 1

/-- **Doubled nonzero matrix coefficient.**

In $M=U_fN$, put $m=2E_{21}$.

Source: derived here.
-/
def m : M := Matrix.single 1 0 2

/-- **Evaluation kills the regular principal scalar.**

For $f:R\to S$, $a=XI$ and evaluation $e:S\to K$, $e(f(a))=0$.

Source: derived here.
-/
theorem evaluation_fa_zero : e (f a) = 0 := by
  rw [f_a]
  ext i j
  by_cases hij : i = j <;> simp [e, b, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij]

/-- **The source coefficient action is zero.**

For $M=U_fN$ and $a=XI$, right multiplication by $a$ on the coefficient
is zero because $e(f(a))=0$.

Source: derived here.
-/
theorem source_action_zero : coefficientRightAction R a M = 0 := by
  apply AddMonoidHom.ext
  intro n
  change n * e (f a) = 0
  rw [evaluation_fa_zero, mul_zero]

/-- **The intermediate coefficient action is zero.**

For $N$ the constant right $S$-module, right multiplication by $f(a)=XI$
is zero under entrywise evaluation at zero.

Source: derived here.
-/
theorem intermediate_action_zero : coefficientRightAction S (f a) N = 0 := by
  apply AddMonoidHom.ext
  intro n
  change n * e (f a) = 0
  rw [evaluation_fa_zero, mul_zero]

/-- **Nonzero doubled matrix coefficient.**

For $m=2E_{21}$ in the characteristic-four coefficient, entry $(2,1)$ is $2\ne0$.

Source: derived here.
-/
theorem m_ne_zero : m ≠ 0 := by
  intro h
  have he := congrArg (fun x : M => x 1 0) h
  change (2 : ZMod 4) = 0 at he
  exact (by decide : (2 : ZMod 4) ≠ 0) he

/-- **Doubled coefficient as a scalar action.**

For the integral coefficient $M=U_fN$, $m=2E_{21}$ is $m_0\cdot2$.

Source: derived here.
-/
theorem m_double : m = op (2 : R) • m₀ := by
  change (Matrix.single 1 0 2 : K) = (Matrix.single 1 0 1 : K) * e (f (2 : R))
  rw [map_ofNat, map_ofNat]
  decide

/-- **Positive source Ext class.**

For the regular source principal quotient $R/aR$ and coefficient $M=U_fN$,
let $\xi$ be the positive Yoneda class represented by $m=2E_{21}$.

Source: derived here.
-/
def ξ : Ext.{0} (quotient.{0, 0} R a) M 1 := quotientExtOneClass R M a a_leftRegular m

/-- **First positive scalar-extension image.**

For $R=M_2(\mathbb Z[X])$, $S=M_2((\mathbb Z/4)[X])$ and coefficient reduction
$f:R\to S$, take $a=XI$, $N=M_2(\mathbb Z/4)$ by evaluation at zero and $M=U_fN$.
Let $\xi$ be the positive source class of $m=2E_{21}$ and put $\eta=\beta_f(\xi)$
in first Ext from $S/f(a)S$ to $E_f(M)$. Its coefficient is $m\otimes1$.

Source: derived here.
-/
def η : Ext.{0} (quotient.{0, 0} S (f a)) ((principalScalarExtension R S f).obj M) 1 :=
  principalScalarExtensionExtOneMap R S f M a a_leftRegular fa_leftRegular ξ

/-- **Second positive scalar-extension image.**

For the coefficient reductions $f:M_2(\mathbb Z[X])\to M_2((\mathbb Z/4)[X])$ and
$g:M_2((\mathbb Z/4)[X])\to M_2((\mathbb Z/2)[X])$, take $a=XI$ and
$M=U_f(M_2(\mathbb Z/4))$ by evaluation at zero. Let $\xi$ be the positive source
class of $m=2E_{21}$ and $\eta=\beta_f(\xi)$. Define $\theta=\beta_g(\eta)$
in first Ext from $T/g(f(a))T$ to $E_gE_f(M)$.

Source: derived here.
-/
def θ : Ext.{0} (quotient.{0, 0} T (g (f a)))
    ((principalScalarExtension S T g).obj ((principalScalarExtension R S f).obj M)) 1 :=
  principalScalarExtensionExtOneMap S T g ((principalScalarExtension R S f).obj M)
    (f a) fa_leftRegular gfa_leftRegular η

/-- **Nonzero original positive class.**

For $a=XI$ and $m=2E_{21}$, the class $\xi$ is nonzero because the
coefficient right-$a$ action is zero and $m\ne0$.

Source: derived here.
-/
theorem ξ_ne_zero : ξ ≠ 0 :=
  quotientExtOneClass_ne_zero_of_action_zero R M a a_leftRegular source_action_zero m m_ne_zero

/-- **Counit detects the first extended coefficient unit.**

For coefficient reduction $f:M_2(\mathbb Z[X])\to M_2((\mathbb Z/4)[X])$,
let $N=M_2(\mathbb Z/4)$ by evaluation at zero, $M=U_fN$ and $m=2E_{21}$.
The counit $E_f(U_fN)\to N$ sends $m\otimes1$ to $m$, by the right triangle identity.

Source: derived here.
-/
theorem counit_unit_m :
    ((principalScalarExtensionRestrictionAdjunction R S f).counit.app N).hom
        ((principalScalarExtensionUnit R S f M).hom m) = m := by
  have h := (principalScalarExtensionRestrictionAdjunction R S f).right_triangle_components N
  rw [principalScalarExtensionRestrictionAdjunction_unit] at h
  have he := ConcreteCategory.congr_hom h m
  change ((principalScalarExtensionRestrictionAdjunction R S f).counit.app N).hom
    ((principalScalarExtensionUnit R S f M).hom m) = m at he
  exact he

/-- **Counit reads the positive first image class.**

For coefficient reduction $f:R=M_2(\mathbb Z[X])\to S=M_2((\mathbb Z/4)[X])$,
take $a=XI$, $N=M_2(\mathbb Z/4)$ by evaluation at zero and $M=U_fN$.
If $\xi$ is the positive source class of $m=2E_{21}$ and $\eta=\beta_f(\xi)$,
postcomposition by the counit sends $\eta$ to the positive class of $m$ in $N$.

Source: derived here.
-/
theorem η_counit_read :
    quotientExtOneCoefficientMap S ((principalScalarExtension R S f).obj M) (f a)
      ((principalScalarExtensionRestrictionAdjunction R S f).counit.app N) η =
        quotientExtOneClass S N (f a) fa_leftRegular m := by
  rw [η, ξ, principalScalarExtensionExtOneMap_class, quotientExtOneClass_coefficient,
    counit_unit_m]

/-- **Nonzero first positive image.**

For $f:R=M_2(\mathbb Z[X])\to S=M_2((\mathbb Z/4)[X])$, take $a=XI$,
$N=M_2(\mathbb Z/4)$ by evaluation at zero, $M=U_fN$ and the positive source
class $\xi$ of $2E_{21}$. The image $\eta=\beta_f(\xi)$ is nonzero because its
counit readout is the nonzero positive class of $2E_{21}$ in $N$.

Source: derived here.
-/
theorem η_ne_zero : η ≠ 0 := by
  intro h
  have hn := quotientExtOneClass_ne_zero_of_action_zero S N (f a) fa_leftRegular
    intermediate_action_zero m m_ne_zero
  have hr := η_counit_read
  rw [h, map_zero] at hr
  exact hn hr.symm

/-- **Second coefficient reduction kills two.**

For $g:S\to T$, $g(2I)=0$ because $T$ has characteristic two.

Source: derived here.
-/
theorem g_two_zero : g (2 : S) = 0 := by
  simpa only [map_ofNat] using (show (2 : T) = 0 by decide)

/-- **The first coefficient unit retains doubling.**

For $m=m_0\cdot2$, the first coefficient unit satisfies
$j_M^f(m)=j_M^f(m_0)\cdot2$ in $E_f(M)$.

Source: derived here.
-/
theorem first_unit_double :
    (principalScalarExtensionUnit R S f M).hom m =
      op (2 : S) • (principalScalarExtensionUnit R S f M).hom m₀ := by
  rw [m_double, principalScalarExtensionUnit_smul, map_ofNat]

/-- **The successive coefficient unit is zero.**

The first unit preserves $m=m_0\cdot2$, while the next unit acts through $g$.
Since $g(2)=0$, $(m\otimes1_S)\otimes1_T=0$.

Source: derived here.
-/
theorem successive_unit_zero :
    (principalScalarExtensionUnit S T g ((principalScalarExtension R S f).obj M)).hom
      ((principalScalarExtensionUnit R S f M).hom m) = 0 := by
  rw [first_unit_double, principalScalarExtensionUnit_smul, g_two_zero,
    MulOpposite.op_zero, zero_smul]

/-- **Zero second positive image.**

For the reductions $f:R=M_2(\mathbb Z[X])\to S=M_2((\mathbb Z/4)[X])$ and
$g:S\to T=M_2((\mathbb Z/2)[X])$, let $a=XI$, $M=U_f(M_2(\mathbb Z/4))$ by
evaluation at zero, $\xi$ the positive source class of $2E_{21}$ and $\eta=\beta_f(\xi)$.
The second class $\theta=\beta_g(\eta)$ is zero, represented by the zero successive unit.

Source: derived here.
-/
theorem θ_zero : θ = 0 := by
  rw [θ, η, ξ, principalScalarExtensionExtOneMap_class,
    principalScalarExtensionExtOneMap_class, successive_unit_zero, quotientExtOneClass_zero]

/-- **The direct composite coefficient unit is zero.**

The comparison $E_fE_g\simeq E_{gf}$ sends the zero successive coefficient
unit of $m=2E_{21}$ to $j_M^{gf}(m)$, so the direct composite unit is zero.

Source: derived here.
-/
theorem direct_unit_zero : (principalScalarExtensionUnit R T (g.comp f) M).hom m = 0 := by
  have h := principalScalarExtensionCompIso_unit_apply R S T f g M m
  rw [successive_unit_zero, map_zero] at h
  exact h.symm

/-- **Zero direct positive composite image.**

For $f:R=M_2(\mathbb Z[X])\to S=M_2((\mathbb Z/4)[X])$ and
$g:S\to T=M_2((\mathbb Z/2)[X])$, let $a=XI$ and $M=U_f(M_2(\mathbb Z/4))$ by
evaluation at zero. The direct $(g\circ f)$ principal Ext image of the positive
source class $\xi$ represented by $2E_{21}$ is zero.

Source: derived here.
-/
theorem direct_Ext_zero :
    principalScalarExtensionExtOneMap R T (g.comp f) M a a_leftRegular gfa_leftRegular ξ = 0 := by
  rw [ξ, principalScalarExtensionExtOneMap_class, direct_unit_zero, quotientExtOneClass_zero]

end ModuleCat.RegularElement.ScalarExtensionPolynomialMatrixChain
