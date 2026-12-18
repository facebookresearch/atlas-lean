/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveBoundaryCoefficientReflection
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientHomologyReadout
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Original projective boundary equations under scalar restriction

Restriction of scalars is natively exact and faithful for independent ring and
module-carrier universes. An incoming boundary of an original cycle from a projective
module can therefore be recovered as a linear primitive over the original ring.
The restricted source need not be projective. The linear-map formulation exposes the
actual carrier equation rather than replacing the restricted primitive with a
presumed lift through a full functor.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uR uS v

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
  (r : R →+* S) (P : ModuleCat.{v} S) [Projective P]
  (K : CochainComplex (ModuleCat.{v} S) ℤ) (n : ℤ)

/-- **A restricted incoming primitive gives an original linear primitive.**
Fix rings $R:\mathrm{Type}\,u_R$, $S:\mathrm{Type}\,u_S$, $r:R\to S$, arbitrary
module-carrier world $v$, projective $S$-module $P$, integer complex $K$ of
$S$-modules and $n\in\mathbb Z$. For a cycle $f:P\to K^n$,
an $R$-linear $g:\operatorname{res}_r P\to\operatorname{res}_r K^{n-1}$ with
$g;\operatorname{res}_r(d)=\operatorname{res}_r(f)$ exists if and only if an
original $S$-linear $b:P\to K^{n-1}$ satisfies $b;d=f$. Native exactness and
faithfulness of restriction give the result without projectivity of
$\operatorname{res}_r P$, fullness of restriction, or a universe equality.

Source: derived here. -/
lemma scalarRestriction_projective_boundary_iff (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) :
    (∃ g : (ModuleCat.restrictScalars.{v} r).obj P ⟶
        (ModuleCat.restrictScalars.{v} r).obj (K.X (n - 1)),
      g ≫ (ModuleCat.restrictScalars.{v} r).map (K.d (n - 1) n) =
        (ModuleCat.restrictScalars.{v} r).map f) ↔
      ∃ b : P ⟶ K.X (n - 1), b ≫ K.d (n - 1) n = f :=
  projectiveCycle_exactFaithful_boundary_iff
    (ModuleCat.restrictScalars.{v} r) P K n f hf

/-- **The same reflection uses actual linear-map composition on the carriers.**
For rings $R,S$ with independent worlds, $r:R\to S$, carrier world $v$, projective
$S$-module $P$, integer complex $K$ and $n\in\mathbb Z$, let $f:P\to K^n$ be a
cycle. Put $d_R=(\operatorname{res}_r(d^{n-1,n})).\mathrm{hom}$ and
$f_R=(\operatorname{res}_r f).\mathrm{hom}$. Then
$\exists g:P_R\to_R K_R^{n-1},\ d_R\circ g=f_R$ if and only if
$\exists b:P\to_S K^{n-1},\ d_S\circ b=f_S$.
Both equations are the native linear maps underlying the original morphisms.

Source: derived here. -/
lemma scalarRestriction_projective_linear_primitive_iff (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) :
    (∃ g : (ModuleCat.restrictScalars.{v} r).obj P →ₗ[R]
        (ModuleCat.restrictScalars.{v} r).obj (K.X (n - 1)),
      ((ModuleCat.restrictScalars.{v} r).map (K.d (n - 1) n)).hom.comp g =
        ((ModuleCat.restrictScalars.{v} r).map f).hom) ↔
      ∃ b : P →ₗ[S] K.X (n - 1), (K.d (n - 1) n).hom.comp b = f.hom := by
  constructor
  · rintro ⟨g, hg⟩
    have hgc : ModuleCat.ofHom g ≫
        (ModuleCat.restrictScalars.{v} r).map (K.d (n - 1) n) =
        (ModuleCat.restrictScalars.{v} r).map f := by
      apply ModuleCat.hom_ext
      exact hg
    obtain ⟨b, hb⟩ := (scalarRestriction_projective_boundary_iff r P K n f hf).1
      ⟨ModuleCat.ofHom g, hgc⟩
    exact ⟨b.hom, congrArg (fun h : P ⟶ K.X n => h.hom) hb⟩
  · rintro ⟨b, hb⟩
    have hbc : ModuleCat.ofHom b ≫ K.d (n - 1) n = f := by
      apply ModuleCat.hom_ext
      exact hb
    obtain ⟨g, hg⟩ := (scalarRestriction_projective_boundary_iff r P K n f hf).2
      ⟨ModuleCat.ofHom b, hbc⟩
    exact ⟨g.hom, congrArg (fun h : (ModuleCat.restrictScalars.{v} r).obj P ⟶
      (ModuleCat.restrictScalars.{v} r).obj (K.X n) => h.hom) hg⟩

end CochainComplex.HomComplex
