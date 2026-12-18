/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowActualReadoutImages

/-!
# Original source and complex maps on actual coefficient readout ranges

The original source and complex naturality of the readout gives additive maps on
its actual range. The original class characteristic retains the same maps, and
kernel preservation follows without fullness or mapped projectivity. Actual split
coefficient-arrow range maps commute with these source/complex range maps on their
original generators, so the image comparison retains its functoriality.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
  (τ : Φ ⟶ Ψ) {P P' : C} [Projective P] [Projective P']
  {K L : CochainComplex C ℤ} (g : P' ⟶ P) (q : K ⟶ L) (n : ℤ)

/-- **The original source-complex rectangle retains the actual coefficient readout.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau:\Phi\to\Psi$, original projective $P',P$, $g:P'\to P$, integer
complexes $K,L$, $q:K\to L$, $n\in\mathbb Z$ and original class $x$.
Then $r_{P',L}(q_*g^*x)=(\Phi(g);r_{P,K}(x));H^n(\Psi q)$.
The existing native source and original complex naturality prove the equation,
without projectivity of any mapped source.

Source: derived here. -/
lemma coefficientReadout_source_complex_rectangle
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P' L n
        (CohomologyClass.postcompAddHom q
          (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) =
      (Φ.map g ≫ coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n := by
  rw [← coefficientHomologyReadout_complex_naturality,
    coefficientHomologyReadout_source_naturality]

/-- **Original source and complex maps preserve the actual readout kernel.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P',P$, $g:P'\to P$, integer complexes
$K,L$, $q:K\to L$, $n\in\mathbb Z$ and original $x$ with $r_{P,K}(x)=0$,
the actual class $q_*g^*x$ lies in $\ker r_{P',L}$. The original rectangle
preserves zero through actual morphisms; no mapped-projectivity hypothesis is used.

Source: derived here. -/
lemma coefficientReadout_source_complex_kernel
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n)
    (hx : coefficientHomologyReadout Φ Ψ τ P K n x = 0) :
    coefficientHomologyReadout Φ Ψ τ P' L n
      (CohomologyClass.postcompAddHom q
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) = 0 := by
  rw [coefficientReadout_source_complex_rectangle, hx, comp_zero, zero_comp]

/-- **The actual source-complex morphisms give an additive map between native readout ranges.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P',P$, $g:P'\to P$, integer complexes
$K,L$, $q:K\to L$ and $n\in\mathbb Z$.
The native range map sends $z\in\operatorname{range}(r_{P,K})$ to
$(\Phi(g);z);H^n(\Psi q)\in\operatorname{range}(r_{P',L})$.
An actual original class witness proves target membership.

Source: derived here. -/
def coefficientReadout_source_complex_range :
    (coefficientHomologyReadout Φ Ψ τ P K n).range →+
      (coefficientHomologyReadout Φ Ψ τ P' L n).range where
  toFun z := ⟨(Φ.map g ≫ z.val) ≫
      HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n, by
    obtain ⟨x, hx⟩ := z.property
    refine ⟨CohomologyClass.postcompAddHom q
      (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x), ?_⟩
    rw [coefficientReadout_source_complex_rectangle, hx]⟩
  map_zero' := by
    apply Subtype.ext
    change (Φ.map g ≫ 0) ≫ _ = 0
    rw [comp_zero, zero_comp]
  map_add' z z' := by
    apply Subtype.ext
    change (Φ.map g ≫ (z.val + z'.val)) ≫ _ = _
    rw [comp_add, add_comp]

/-- **The actual range map retains the original source-complex class generator.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective sources and original maps $g,q$,
$n\in\mathbb Z$ and class $x$, the native range map sends
$r_{P,K}^{\mathrm{range}}(x)$ to $r_{P',L}^{\mathrm{range}}(q_*g^*x)$.
This is the characteristic of the actual map on native ranges.

Source: derived here. -/
lemma coefficientReadout_source_complex_range_original
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientReadout_source_complex_range Φ Ψ τ g q n
        ((coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x) =
      (coefficientHomologyReadout Φ Ψ τ P' L n).rangeRestrict
        (CohomologyClass.postcompAddHom q
          (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) := by
  apply Subtype.ext
  exact (coefficientReadout_source_complex_rectangle Φ Ψ τ g q n x).symm

end CochainComplex.HomComplex
