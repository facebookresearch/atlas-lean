/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimensions of homology of complexes of vector spaces

* `ModuleCat.isSeparator_self`, `ModuleCat.isFinitelyPresentable_self`: a ring `R` is a finitely
  presentable separator of `ModuleCat R`. (Mathlib's `ModuleCat.isSeparator` is stated for
  `Shrink R`.)
* `CategoryTheory.ShortComplex.finrank_homology_add_finrank_range`: for a short complex
  `X₁ → X₂ → X₃` of vector spaces with `X₂` finite-dimensional, `dim H + dim im f = dim ker g`.
* `HomologicalComplex.finrank_homology_eq_of_quasiIso`: quasi-isomorphisms preserve the
  dimensions of homology.
* `Matrix.finrank_ker_toLin'`: rank–nullity for matrices, in the form used for simplicial chains.
-/

@[expose] public section

open CategoryTheory Limits

namespace ModuleCat

variable (R : Type) [Ring R]

/-- The functor of morphisms out of `R` is the forgetful functor of `R`-modules: a morphism
`f : R ⟶ M` corresponds to `f 1 ∈ M`. -/
noncomputable def coyonedaSelfIsoForget :
    coyoneda.obj (Opposite.op (ModuleCat.of R R)) ≅ forget (ModuleCat.{0} R) :=
  NatIso.ofComponents
    (fun M => Equiv.toIso
      { toFun := fun f => f.hom (1 : R)
        invFun := fun a => ModuleCat.ofHom (LinearMap.toSpanSingleton R M a)
        left_inv := fun f => by
          apply ModuleCat.hom_ext
          ext
          simp
        right_inv := fun a => by simp })
    (fun {M N} f => by
      ext g
      rfl)

/-- The ring `R`, as a module over itself, is finitely presentable in `ModuleCat R`: morphisms out
of it commute with filtered colimits. -/
noncomputable instance isFinitelyPresentable_self :
    IsFinitelyPresentable.{0} (ModuleCat.of R R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_natIso (coyonedaSelfIsoForget R).symm

/-- The ring `R`, as a module over itself, is a separator of `ModuleCat R`. -/
theorem isSeparator_self : IsSeparator (ModuleCat.of R R) := by
  intro A B f g h
  ext a
  have := h _ (by simp) (ModuleCat.ofHom (LinearMap.toSpanSingleton R A a))
  simpa using congrArg (fun φ => φ.hom (1 : R)) this

variable {K : Type} [Field K]

/-- An epimorphism between finite-dimensional vector spaces of the same dimension is an
isomorphism. -/
theorem isIso_of_epi_of_finrank_eq {A B : ModuleCat.{0} K} (f : A ⟶ B) [Epi f]
    [FiniteDimensional K A] [FiniteDimensional K B]
    (h : Module.finrank K A = Module.finrank K B) : IsIso f := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hs := (ModuleCat.epi_iff_surjective f).1 inferInstance
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.hom) h).2 hs, hs⟩

/-- A finite-dimensional vector space of dimension $0$ is a zero object of `ModuleCat K`. -/
theorem isZero_of_finrank_eq_zero {A : ModuleCat.{0} K} [FiniteDimensional K A]
    (h : Module.finrank K A = 0) : IsZero A := by
  have : Subsingleton A := Module.finrank_zero_iff.1 h
  exact ModuleCat.isZero_of_subsingleton A

end ModuleCat

namespace CategoryTheory.ShortComplex

variable {K : Type} [Field K]

/-- For a short complex $X_1 \xrightarrow{f} X_2 \xrightarrow{g} X_3$ of vector spaces with $X_2$
finite-dimensional, $\dim H + \dim \operatorname{im} f = \dim \ker g$. -/
theorem finrank_homology_add_finrank_range (S : ShortComplex (ModuleCat.{0} K))
    [FiniteDimensional K S.X₂] :
    Module.finrank K S.homology + Module.finrank K (LinearMap.range S.f.hom) =
      Module.finrank K (LinearMap.ker S.g.hom) := by
  have e := (S.moduleCatHomologyIso).toLinearEquiv
  rw [e.finrank_eq]
  simp only [ShortComplex.moduleCatLeftHomologyData_H]
  have h1 : Module.finrank K (LinearMap.range S.moduleCatToCycles) =
      Module.finrank K (LinearMap.range S.f.hom) := by
    have : LinearMap.range S.f.hom =
        (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype := by
      rw [LinearMap.range_eq_map, LinearMap.range_eq_map, ← Submodule.map_comp]
      rfl
    rw [this, Submodule.finrank_map_subtype_eq]
  rw [← h1, Submodule.finrank_quotient_add_finrank]

/-- The homology of a short complex of vector spaces with finite-dimensional middle term is
finite-dimensional. -/
theorem finiteDimensional_homology (S : ShortComplex (ModuleCat.{0} K))
    [FiniteDimensional K S.X₂] : FiniteDimensional K S.homology := by
  have e := (S.moduleCatHomologyIso).toLinearEquiv
  have : FiniteDimensional K S.moduleCatLeftHomologyData.H := by
    simp only [ShortComplex.moduleCatLeftHomologyData_H]; infer_instance
  exact LinearEquiv.finiteDimensional e.symm

end CategoryTheory.ShortComplex

namespace HomologicalComplex

/-- A quasi-isomorphism of complexes of vector spaces preserves the dimension of homology in
every degree. -/
theorem finrank_homology_eq_of_quasiIso {K : Type} [Field K] {ι : Type*} {c : ComplexShape ι}
    {K₁ K₂ : HomologicalComplex (ModuleCat.{0} K) c} (f : K₁ ⟶ K₂) [QuasiIso f] (n : ι) :
    Module.finrank K (K₁.homology n) = Module.finrank K (K₂.homology n) :=
  (asIso (HomologicalComplex.homologyMap f n)).toLinearEquiv.finrank_eq

end HomologicalComplex

namespace Matrix

/-- **Rank–nullity for matrices.** For a matrix $A$ over a field $K$ with rows indexed by a finite
type $m$ and columns indexed by a finite type $n$, the kernel of the linear map
$K^n \to K^m$ of $A$ has dimension $\# n - \operatorname{rank} A$ (as an integer). -/
theorem finrank_ker_toLin' {K : Type} [Field K] {m n : Type} [Finite m] [Fintype n]
    [DecidableEq n]
    (A : Matrix m n K) : (Module.finrank K (LinearMap.ker (Matrix.toLin' A)) : ℤ) =
      Fintype.card n - A.rank := by
  have := Fintype.ofFinite m
  have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  rw [Module.finrank_fintype_fun_eq_card] at this
  change A.rank + _ = _ at this
  omega

end Matrix
