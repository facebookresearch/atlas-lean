/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.AdditiveComparison
public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientHomProbes

/-!
# Native derived Hom operators and actual nonzero support

For an additive functor, native right derivation is additive and hence
integer-linear on source-object morphisms. Its native mapLinearMap can be
composed with fixed Hom maps on both sides. These are actual derived Hom
operators, distinct from the derived assignment on coefficient transformations.

Their full identity probes detect zero, strict bounds, and nonzero boundary
degrees of the original derived source map. No piecewise replacement family,
expected comparison isomorphism, or flat source module is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace MathlibExt.DerivedHom

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ E) [F.Additive]

/-- **An actual native derived Hom sandwich is integer-linear.**
For \(u:U\to R^nF(X)\), \(v:R^nF(Y)\to V\), the map sends
\(f:X\to Y\) to \((u\gg R^nF(f))\gg v\).

**Context.** Both categories are abelian and the source has injective
resolutions. Native right-derived additivity supplies its native linear
map on source morphisms; coefficient-map additivity is not substituted.

Source: derived here. -/
def sandwichLinear (n : ℕ) (X Y : C) (U V : E)
    (u : U ⟶ (F.rightDerived n).obj X) (v : (F.rightDerived n).obj Y ⟶ V) :
    (X ⟶ Y) →ₗ[ℤ] (U ⟶ V) :=
  (CategoryTheory.Linear.rightComp ℤ U v).comp
    ((CategoryTheory.Linear.leftComp ℤ ((F.rightDerived n).obj Y) u).comp
      ((F.rightDerived n).mapLinearMap ℤ))

/-- **The derived Hom sandwich retains its ordered native map.**
Its value at \(f\) is \((u\gg R^nF(f))\gg v\), with the original
objects and the original native functor on source morphisms.

Source: derived here. -/
@[simp] theorem sandwichLinear_apply (n : ℕ) (X Y : C) (U V : E)
    (u : U ⟶ (F.rightDerived n).obj X) (v : (F.rightDerived n).obj Y ⟶ V)
    (f : X ⟶ Y) : sandwichLinear F n X Y U V u v f =
      (u ≫ (F.rightDerived n).map f) ≫ v := rfl

/-- **Actual derived Hom sandwiches preserve integer linear combinations.**
For \(a,b\in\mathbb Z\), one has
\(S(af+bg)=aS(f)+bS(g)\).

**Context.** The native derived functor is additive, the fixed \(u,v\)
are arbitrary, and the scalar action is the canonical integer hom action.

Source: derived here. -/
theorem sandwichLinear_combination (n : ℕ) (X Y : C) (U V : E)
    (u : U ⟶ (F.rightDerived n).obj X) (v : (F.rightDerived n).obj Y ⟶ V)
    (a b : ℤ) (f g : X ⟶ Y) :
    sandwichLinear F n X Y U V u v (a • f + b • g) =
      a • sandwichLinear F n X Y U V u v f +
        b • sandwichLinear F n X Y U V u v g := by
  rw [map_add, map_smul, map_smul]

/-- **Identity sandwich probes detect an actual derived source map.**
The map \(R^nF(f)\) is zero if and only if \(S_{u,v}(f)=0\) for
every \(U,V,u,v\).

**Context.** \(X,Y\) need not be projective, injective, or flat. The
reverse implication chooses the two native derived objects and their identities.

Source: derived here. -/
theorem map_eq_zero_iff_sandwiches (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (F.rightDerived n).map f = 0 ↔ ∀ (U V : E)
      (u : U ⟶ (F.rightDerived n).obj X) (v : (F.rightDerived n).obj Y ⟶ V),
        sandwichLinear F n X Y U V u v f = 0 := by
  constructor
  · intro h U V u v
    change (u ≫ (F.rightDerived n).map f) ≫ v = 0
    rw [h, comp_zero, zero_comp]
  · intro h
    simpa only [sandwichLinear_apply, Category.id_comp, Category.comp_id] using
      h ((F.rightDerived n).obj X) ((F.rightDerived n).obj Y) (𝟙 _) (𝟙 _)

/-- **Actual derived nonzero Hom support.**
The support of \(f:X\to Y\) is \(\{n\mid R^nF(f)\ne0\}\).

**Context.** \(F\) is additive between abelian categories and the
source has injective resolutions. This uses every native derived degree.

Source: derived here. -/
def nonzeroSupport {X Y : C} (f : X ⟶ Y) : Set ℕ :=
  {n | (F.rightDerived n).map f ≠ 0}

/-- **A nonzero derived source map has an actual Hom witness.**
One has \(n\in\operatorname{Supp}_F(f)\) if and only if some actual
sandwich \(S_{u,v}(f)\) in degree \(n\) is nonzero.

**Context.** The test-object universes are the native target universes,
and the witness is earned by identity probes, not supplied as a desired outcome.

Source: derived here. -/
theorem mem_nonzeroSupport_iff_sandwich (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    n ∈ nonzeroSupport F f ↔ ∃ (U V : E)
      (u : U ⟶ (F.rightDerived n).obj X) (v : (F.rightDerived n).obj Y ⟶ V),
        sandwichLinear F n X Y U V u v f ≠ 0 := by
  constructor
  · intro h
    refine ⟨(F.rightDerived n).obj X, (F.rightDerived n).obj Y, 𝟙 _, 𝟙 _, ?_⟩
    simpa only [sandwichLinear_apply, Category.id_comp, Category.comp_id] using h
  · rintro ⟨U, V, u, v, h⟩ hz
    exact h ((map_eq_zero_iff_sandwiches F n f).mp hz U V u v)

/-- **Strict derived Hom bounds are exactly bounds on all sandwiches.**
The condition \(R^nF(f)=0\) for all \(n>d\) is equivalent to zero
of every actual Hom sandwich in those degrees.

**Context.** \(d\) is arbitrary and no bound is assumed in advance.
The same native coefficient functor and source map are retained.

Source: derived here. -/
theorem holdsAbove_iff_sandwiches {X Y : C} (f : X ⟶ Y) (d : ℕ) :
    (∀ n : ℕ, d < n → (F.rightDerived n).map f = 0) ↔
      ∀ n : ℕ, d < n → ∀ (U V : E)
        (u : U ⟶ (F.rightDerived n).obj X) (v : (F.rightDerived n).obj Y ⟶ V),
          sandwichLinear F n X Y U V u v f = 0 := by
  constructor
  · intro h n hn
    exact (map_eq_zero_iff_sandwiches F n f).mp (h n hn)
  · intro h n hn
    exact (map_eq_zero_iff_sandwiches F n f).mpr (h n hn)

/-- **Nonzero composite Hom support has a common factor witness.**
For \(f:X\to Y\), \(g:Y\to Z\), the actual support of \(f\gg g\)
is contained in \(\operatorname{Supp}_F(f)\cap\operatorname{Supp}_F(g)\).

**Context.** Both factors are tested in the same native degree. The
statement does not combine nonzero witnesses from unrelated degrees.

Source: derived here. -/
theorem nonzeroSupport_comp_subset {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    nonzeroSupport F (f ≫ g) ⊆ nonzeroSupport F f ∩ nonzeroSupport F g := by
  intro n hn
  change (F.rightDerived n).map (f ≫ g) ≠ 0 at hn
  constructor
  · intro h
    exact hn (by rw [Functor.map_comp, h, zero_comp])
  · intro h
    exact hn (by rw [Functor.map_comp, h, comp_zero])

/-- **A mono native derived postfactor cancels support pointwise.**
If \(R^nF(g)\) is mono, then \(R^nF(fg)\ne0\) exactly when
\(R^nF(f)\ne0\).

**Context.** The monomorphism is the actual map in the stated degree,
not inferred from a source mono by an unproved exactness assumption.

Source: derived here. -/
theorem mem_nonzeroSupport_comp_iff_of_mono (n : ℕ) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Mono ((F.rightDerived n).map g)] :
    n ∈ nonzeroSupport F (f ≫ g) ↔ n ∈ nonzeroSupport F f := by
  change (F.rightDerived n).map (f ≫ g) ≠ 0 ↔ (F.rightDerived n).map f ≠ 0
  rw [Functor.map_comp]
  constructor
  · intro h hf
    exact h (by rw [hf, zero_comp])
  · intro h hfg
    apply h
    apply (cancel_mono ((F.rightDerived n).map g)).mp
    rw [hfg, zero_comp]

end MathlibExt.DerivedHom
