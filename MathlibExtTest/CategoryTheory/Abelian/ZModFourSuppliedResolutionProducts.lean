/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExtTest.CategoryTheory.Abelian.ZModFourPositiveYonedaProducts
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
**The original positive products in any supplied native residue resolution.**

Let $R=\mathbb Z/4$, $k=\mathbb Z/2$, and let $P$ be any actual native
projective resolution of $k$. A supplied native augmented morphism
$\phi:P\to Q$ over $1_k$, with $Q$ the original periodic resolution,
pulls the original degree-$n+1$ representative back to the actual term of $P$.
Native resolution precomposition identifies its Ext class with the original
$\chi_n(x)$.

Thus different supplied resolutions and different actual comparison morphisms
retain the original positive Yoneda products and nonzero unit classes. No
expected resolution isomorphism, class equality or coefficient vanishing
is required as an input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open MathlibExtTest.ZModFourPeriodic

namespace MathlibExtTest.ZModFourPositiveYoneda

variable (P : ProjectiveResolution residue)
  (φ : ProjectiveResolution.Hom P resolution (𝟙 residue))

/-- **The actual comparison term gives an original cycle representative.**

For $n\ge0$ and $x\in k$, the coefficient
$\phi_{n+1};e_{n+1};\operatorname{rep}(x)$ on $P_{n+1}$ is a cycle.
Here $e_{n+1}$ is the original periodic free-term chart, and the native
comparison's chain square carries the original zero differential equation to $P$.

Source: derived here.
-/
theorem suppliedResolutionRepresentative_cycle (n : ℕ) (x : k) :
    P.complex.d (n + 2) (n + 1) ≫
        (φ.hom.f (n + 1) ≫ (termIso (n + 1)).hom ≫ representative x) = 0 := by
  have hQ := complex_d_comp_hom (n + 1)
    ((termIso (n + 1)).hom ≫ representative x)
  have hcomm := congrArg
    (fun f => f ≫ ((termIso (n + 1)).hom ≫ representative x))
    (φ.hom.comm (n + 2) (n + 1)).symm
  calc
    _ = φ.hom.f (n + 2) ≫
        (resolution.complex.d (n + 2) (n + 1) ≫
          ((termIso (n + 1)).hom ≫ representative x)) := by
      simpa only [Category.assoc] using hcomm
    _ = 0 := by rw [hQ, comp_zero]

/-- **The original positive representative in a supplied native resolution.**

The actual native coefficient term from $\phi$ defines a degree-$n+1$
Ext class using $P.\operatorname{extMk}$ and its earned cycle certificate.

Source: derived here.
-/
def suppliedResolutionPositiveClass (n : ℕ) (x : k) : Ext.{0} residue residue (n + 1) :=
  P.extMk (φ.hom.f (n + 1) ≫ (termIso (n + 1)).hom ≫ representative x) (n + 2) rfl
    (suppliedResolutionRepresentative_cycle P φ n x)

/-- **The supplied-resolution class is the original periodic class.**

The native augmented comparison lies over $1_k$, so native identity
source pullback identifies its original $P$ representative with $\chi_n(x)$.

Source: derived here.
-/
theorem suppliedResolutionPositiveClass_eq_original (n : ℕ) (x : k) :
    suppliedResolutionPositiveClass P φ n x = positiveClass n x := by
  have h : (Ext.mk₀ (𝟙 residue)).comp (positiveClass n x) (zero_add (n + 1)) =
      suppliedResolutionPositiveClass P φ n x := by
    exact ProjectiveResolution.mk₀_comp_extMk
      ((termIso (n + 1)).hom ≫ representative x) (n + 2) rfl
      (complex_d_comp_hom (n + 1) _) φ
  simpa only [Ext.mk₀_id_comp] using h.symm

/-- **Every supplied resolution retains the original nonzero positive unit class.**

For $x=1$, the native comparison representative in $P$ gives a nonzero
class in every original positive degree.

Source: derived here.
-/
theorem suppliedResolutionPositiveClass_one_nonzero (n : ℕ) :
    suppliedResolutionPositiveClass P φ n 1 ≠ 0 := by
  rw [suppliedResolutionPositiveClass_eq_original]
  exact positiveClass_one_ne_zero n

/-- **Two actual supplied comparison morphisms give the same original positive class.**

For another native resolution $Q'$ and another augmented comparison over
$1_k$, the actual degree-$n+1$ representatives define the same intrinsic
class $\chi_n(x)$.

Source: derived here.
-/
theorem suppliedResolutionPositiveClass_independent (Q : ProjectiveResolution residue)
    (ψ : ProjectiveResolution.Hom Q resolution (𝟙 residue)) (n : ℕ) (x : k) :
    suppliedResolutionPositiveClass P φ n x = suppliedResolutionPositiveClass Q ψ n x := by
  rw [suppliedResolutionPositiveClass_eq_original, suppliedResolutionPositiveClass_eq_original]

/-- **Original positive products are retained by any two supplied native resolutions.**

For actual native $P,Q$ and comparisons over $1_k$, the original degree
$p+1$ and $q+1$ representatives multiply to the original coefficient product
class in degree $p+q+2$, represented in $P$ by its actual comparison terms.

Source: derived here.
-/
theorem suppliedResolutionPositiveClass_comp (Q : ProjectiveResolution residue)
    (ψ : ProjectiveResolution.Hom Q resolution (𝟙 residue)) (p q : ℕ) (x y : k) :
    (suppliedResolutionPositiveClass P φ p x).comp
        (suppliedResolutionPositiveClass Q ψ q y)
          (show (p + 1) + (q + 1) = p + q + 2 by omega) =
      suppliedResolutionPositiveClass P φ (p + q + 1) (x * y) := by
  rw [suppliedResolutionPositiveClass_eq_original, suppliedResolutionPositiveClass_eq_original,
    positiveClass_comp_positiveClass, suppliedResolutionPositiveClass_eq_original]

/-- **The actual supplied coefficient term cannot vanish for the original residue unit.**

If $\phi_{n+1};e_{n+1};\operatorname{rep}(1)$ were zero, native
$P.\operatorname{extMk}$ would be zero, contradicting the original nonzero unit class.

Source: derived here.
-/
theorem suppliedResolutionRepresentative_one_nonzero (n : ℕ) :
    φ.hom.f (n + 1) ≫ (termIso (n + 1)).hom ≫ representative 1 ≠ 0 := by
  intro h
  apply suppliedResolutionPositiveClass_one_nonzero P φ n
  simp only [suppliedResolutionPositiveClass, h, ProjectiveResolution.extMk_zero]

end MathlibExtTest.ZModFourPositiveYoneda
