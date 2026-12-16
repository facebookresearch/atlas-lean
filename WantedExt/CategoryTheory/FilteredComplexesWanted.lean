/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.Filtration.Basic
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.FilteredComplexesWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

/-- The degreewise submodule specified by a filtration of a chain complex. -/
def filtrationPiece {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (F : Filtration C ℤ) (p n : ℤ) : Submodule R (C.X n) :=
  LinearMap.range ((F.ι.app p).f n).hom

/-- The associated graded complex in filtration degree `p`, using the existing
interval-quotient construction. -/
abbrev gradedComplex {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (F : Filtration C ℤ) (p : ℤ) : ChainComplex (ModuleCat.{v} R) ℤ :=
  (Abelian.SpectralObject.intervalQuotientFunctor F.diagram).obj
    (ComposableArrows.mk₁ (homOfLE (show p - 1 ≤ p by omega)))

/-- The canonical projection onto the consecutive quotient complex. -/
def gradedProjection {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (F : Filtration C ℤ) (p : ℤ) : F.obj p ⟶ gradedComplex F p :=
  cokernel.π (F.diagram.map (homOfLE (show p - 1 ≤ p by omega)))

/-- The representatives in filtration degree `p` whose boundary lies `r` levels lower. -/
def pageCycles {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (F : Filtration C ℤ) (r p n : ℤ) : Submodule R (C.X n) :=
  filtrationPiece F p n ⊓
    (filtrationPiece F (p - r) (n - 1)).comap (C.d n (n - 1)).hom

/-- The relations on page `r ≥ 1`: lower-filtration `(r - 1)`-cycles and boundaries
of elements at filtration level `p + r - 1`, restricted to the representative submodule. -/
def pageRelations {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (F : Filtration C ℤ) (r p n : ℤ) : Submodule R (pageCycles F r p n) :=
  (pageCycles F (r - 1) (p - 1) n ⊔
    (filtrationPiece F p n ⊓
      (filtrationPiece F (p + r - 1) (n + 1)).map (C.d (n + 1) n).hom)).comap
    (pageCycles F r p n).subtype

/-- The homological spectral sequence of an increasing filtration of an integer-indexed
chain complex of modules over an arbitrary ring. A `Filtration C ℤ` consists of nested
subcomplexes, so the differential preserves each level. The consecutive quotient complexes
are the associated graded, and `E⁰_{p,q}` is their degree-`p + q` object, with its induced
differential; `E¹_{p,q}` is their degree-`p + q` homology.

For every `r ≥ 1`, the surjective representative map has kernel `pageRelations`, giving
`Eʳ_{p,q} = Zʳ_{p,p+q} / (Zʳ⁻¹_{p-1,p+q} + Bʳ⁻¹_{p,p+q})`. Its differential, of bidegree
`(-r, r - 1)`, sends a representative to its boundary. The page-one identification and
successor-page homology isomorphisms agree with these representative maps. Vanishing of
the differential is equivalent to adjusting the representative, without changing its page
class, so its boundary lies one level lower. No boundedness or convergence is assumed.

Sources: Weibel, *An Introduction to Homological Algebra*, Chapter 5,
https://doi.org/10.1017/CBO9781139644136.006; Stacks Project, Section 12.24,
Definition 12.24.1 and Lemma 12.24.2, https://stacks.math.columbia.edu/tag/012K,
revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, with cochain indexing reversed.
-/
public def_wanted filtered_complex_spectral_sequence
    {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : Filtration C ℤ) :
    { E : SpectralSequence (ModuleCat.{v} R)
        (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 0 //
      ∃ e₀ : ∀ p q : ℤ, (E.page 0).X (p, q) ≅ (gradedComplex F p).X (p + q),
      ∃ e₁ : ∀ p q : ℤ, (E.page 1).X (p, q) ≅ (gradedComplex F p).homology (p + q),
      ∃ π : ∀ (r p q : ℤ) (hr : 1 ≤ r),
          ModuleCat.of R (pageCycles F r p (p + q)) ⟶
            (E.page r (by omega)).X (p, q),
        (∀ p q : ℤ,
          (E.page 0).d (p, q) (p, q - 1) ≫ (e₀ p (q - 1)).hom =
            (e₀ p q).hom ≫ (gradedComplex F p).d (p + q) (p + (q - 1))) ∧
        (∀ (r p q : ℤ) (hr : 1 ≤ r),
          Function.Surjective (π r p q hr) ∧
            LinearMap.ker (π r p q hr).hom = pageRelations F r p (p + q)) ∧
        (∀ (p q : ℤ) (x : pageCycles F 1 p (p + q)),
          ∃ (a : (F.obj p).X (p + q))
            (z : (gradedComplex F p).cycles (p + q))
            (w : (E.page 0).cycles (p, q)),
            (F.ι.app p).f (p + q) a = x.val ∧
            (gradedProjection F p).f (p + q) a =
              (gradedComplex F p).iCycles (p + q) z ∧
            (e₀ p q).hom ((E.page 0).iCycles (p, q) w) =
              (gradedProjection F p).f (p + q) a ∧
            (e₁ p q).hom (π 1 p q (by omega) x) =
              (gradedComplex F p).homologyπ (p + q) z ∧
            (E.iso 0 1 (p, q)).hom ((E.page 0).homologyπ (p, q) w) =
              π 1 p q (by omega) x) ∧
        (∀ (r p q : ℤ) (hr : 1 ≤ r) (x : pageCycles F r p (p + q)),
          ∃ y : pageCycles F r (p - r) ((p - r) + (q + r - 1)),
            y.val = C.d (p + q) ((p - r) + (q + r - 1)) x.val ∧
            (E.page r (by omega)).d (p, q) (p - r, q + r - 1) (π r p q hr x) =
              π r (p - r) (q + r - 1) hr y) ∧
        (∀ (r p q : ℤ) (hr : 1 ≤ r) (x : pageCycles F (r + 1) p (p + q)),
          ∃ (y : pageCycles F r p (p + q))
            (z : (E.page r (by omega)).cycles (p, q)),
            x.val = y.val ∧
            (E.page r (by omega)).iCycles (p, q) z = π r p q hr y ∧
            (E.iso r (r + 1) (p, q) rfl (by omega)).hom
                ((E.page r (by omega)).homologyπ (p, q) z) =
              π (r + 1) p q (by omega) x) ∧
        (∀ (r p q : ℤ) (hr : 1 ≤ r) (x : pageCycles F r p (p + q)),
          (E.page r (by omega)).d (p, q) (p - r, q + r - 1) (π r p q hr x) = 0 ↔
            ∃ x' : pageCycles F r p (p + q),
              π r p q hr x' = π r p q hr x ∧
              C.d (p + q) (p + q - 1) x'.val ∈
                filtrationPiece F (p - r - 1) (p + q - 1)) }

end MathlibExt.CategoryTheory.FilteredComplexesWanted
