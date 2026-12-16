/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntegerHorseshoeExtension

/-!
# Original morphisms detected by the integer horseshoe augmentation

The resolution-degree-zero augmentation is epic in every original integer
degree. It detects vanishing of morphisms out of the original term. The
original differential is its literal chain-map square, so a nonzero original
differential gives a nonzero differential in that row. No totalization or
homology comparison is an input.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex.IntegerCartanEilenberg.Data

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (P : Data A)

/-- **Epic degree-zero augmentation.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The map $u_p:Q_{p,0}\to A_p$ is epic for every
$p\in\mathbb Z$.

Source: derived here. -/
instance integerAugmentation_f_epi (p : ℤ) : Epi (P.integerAugmentation.f p) := by
  rw [P.integerAugmentation_f]
  infer_instance

/-- **Detection of vanishing maps.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. For $f:A_p\to Y$, one has $f\circ u_p=0$ if and only
if $f=0$.

Source: derived here. -/
theorem integerAugmentation_comp_eq_zero_iff (p : ℤ) {Y : C} (f : A.X p ⟶ Y) :
    P.integerAugmentation.f p ≫ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply (cancel_epi (P.integerAugmentation.f p)).1
    simpa only [comp_zero] using h
  · intro h
    rw [h, comp_zero]

/-- **Nonzero maps detected by augmentation.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. A nonzero $f:A_p\to Y$ has nonzero composite $f\circ
u_p$.

Source: derived here. -/
theorem integerAugmentation_comp_ne_zero (p : ℤ) {Y : C} (f : A.X p ⟶ Y)
    (hf : f ≠ 0) : P.integerAugmentation.f p ≫ f ≠ 0 :=
  fun h => hf ((P.integerAugmentation_comp_eq_zero_iff p f).1 h)

/-- **Differential augmentation square.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. For chosen projective resolutions of $B_p(A)$ and $H_p(A)$,
the two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Let
$Q_{p,r}$ be the integer extension in resolution degree $r$, and let $u_p:Q_{p,0}\to A_p$ be
its augmentation. The row differential and the complex differential satisfy $u_q\circ
d^Q_{p,q}=d^A_{p,q}\circ u_p$.

Source: derived here. -/
@[reassoc]
theorem integerAugmentation_original_d (p q : ℤ) :
    (P.integerBicomplex.flip.X 0).d p q ≫ P.integerAugmentation.f q =
      P.integerAugmentation.f p ≫ A.d p q :=
  (P.integerAugmentation.comm p q).symm

/-- **Detection of a zero differential.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. If $d^Q_{p,q}=0$ in resolution degree zero, then
$d^A_{p,q}=0$.

Source: derived here. -/
theorem original_d_eq_zero_of_row_zero (p q : ℤ)
    (h : (P.integerBicomplex.flip.X 0).d p q = 0) : A.d p q = 0 := by
  apply (P.integerAugmentation_comp_eq_zero_iff p (A.d p q)).1
  rw [← P.integerAugmentation_original_d p q, h, zero_comp]

/-- **Nonzero lifted differential.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. If $d^A_{p,q}\ne0$, then the resolution-degree-zero
differential $d^Q_{p,q}$ is nonzero.

Source: derived here. -/
theorem row_zero_d_ne_zero (p q : ℤ) (h : A.d p q ≠ 0) :
    (P.integerBicomplex.flip.X 0).d p q ≠ 0 :=
  fun w => h (P.original_d_eq_zero_of_row_zero p q w)

/-- **Nonzero resolution term.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. A nonzero term $A_p$ has nonzero degree-zero
resolution term $Q_{p,0}$.

Source: derived here. -/
theorem row_zero_not_isZero (p : ℤ) (h : ¬ IsZero (A.X p)) :
    ¬ IsZero ((P.integerBicomplex.X p).X 0) := by
  intro hz
  exact h (IsZero.of_epi (P.integerAugmentation.f p) hz)

end HomologicalComplex.IntegerCartanEilenberg.Data
