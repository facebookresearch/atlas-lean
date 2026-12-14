/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FibreAutomorphismFintype
public import MathlibExt.AlgebraicGeometry.FiniteEtaleGroupSepClosed

/-!
# The geometric fibre functor with values in finite sets

Let `x : Spec K ⟶ X` be a point of a scheme `X` with values in a field `K`. The fibre
`geometricFibre x Y` of a finite étale covering `Y` of `X`, the set of lifts of `x` to `Y`, is
finite: it is the set of `K`-rational points of the base change `Y ×_X Spec K`, a finite scheme
over `Spec K`. So the fibre functor `fibreFunctor x` takes values in finite sets:
`fintypeFibreFunctor x` is a functor to `FintypeCat` whose composite with the inclusion of finite
sets into types is `fibreFunctor x`.

For an algebraically closed `K`, the automorphism group of `fintypeFibreFunctor x`, with Mathlib's
profinite topology, is the arithmetic fundamental group `ArithmeticFundamentalGroup x` as a
topological group (`autFintypeFibreFunctorContinuousMulEquiv`), by an isomorphism that restricts
automorphisms along the inclusion of finite sets into types
(`exists_continuousMulEquiv_autFintypeFibreFunctor`).

Source: [The Stacks project authors, *The Stacks Project* (Tag 0BL6)][stacks-project], the
functor `F_x̄ : U ↦ |U_x̄|` and its description by lifts of `x̄`, and the proof of
[The Stacks project authors, *The Stacks Project* (Tag 0BNB)][stacks-project], where `F_x̄` is the
base change along `x̄`;
[The Stacks project authors, *The Stacks Project* (Tag 0BNC)][stacks-project].
-/

@[expose] public noncomputable section

open CategoryTheory Limits
open _root_.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsFinite

/-- A finite scheme over a field `K` has only finitely many `K`-rational points: sections of its
structure morphism. -/
theorem finite_sections {K : Type u} [Field K] {P : Scheme.{u}} (p : P ⟶ Spec (.of K))
    [IsFinite p] : Finite {t : Spec (.of K) ⟶ P // t ≫ p = 𝟙 _} := by
  let := p.sectionsAlgebra ⊤
  have : IsFinite (Over.mk p).hom := ‹IsFinite p›
  have : Module.Finite K Γ(P, ⊤) := Scheme.finite_sectionsAlgebra (Over.mk p)
  have : IsAffine P := isAffine_of_isAffineHom p
  let e := Scheme.ΓSpecIso (.of K)
  have h0 : p.appLE ⊤ ⊤ le_top = p.appTop := by
    simp only [Scheme.Hom.appLE, TopologicalSpace.Opens.map_top, homOfLE_refl, op_id,
      CategoryTheory.Functor.map_id, Scheme.Hom.appTop]
    exact Category.comp_id _
  -- A section `t` gives the `K`-algebra map `t.appTop` from `Γ(P, ⊤)` to `Γ(Spec K, ⊤) ≅ K`.
  have key (t : {t : Spec (.of K) ⟶ P // t ≫ p = 𝟙 _}) :
      e.inv ≫ p.appLE ⊤ ⊤ le_top ≫ t.1.appTop ≫ e.hom = 𝟙 _ := by
    have h : p.appLE ⊤ ⊤ le_top ≫ t.1.appTop = 𝟙 _ := by
      rw [h0, ← Scheme.Hom.comp_appTop, t.2, Scheme.Hom.id_appTop]
    rw [reassoc_of% h]
    exact e.inv_hom_id
  let φ (t : {t : Spec (.of K) ⟶ P // t ≫ p = 𝟙 _}) : Γ(P, ⊤) →ₐ[K] K :=
    { toRingHom := (t.1.appTop ≫ e.hom).hom
      commutes' r := congrArg (fun f ↦ f.hom r) (key t) }
  refine Finite.of_injective φ fun t₁ t₂ h ↦ Subtype.ext (ext_of_isAffine ?_)
  have h' : t₁.1.appTop ≫ e.hom = t₂.1.appTop ≫ e.hom :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)
  simpa using congrArg (· ≫ e.inv) h'

end AlgebraicGeometry.IsFinite

namespace MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- The fibre of a finite étale covering of `X` at a point `x : Spec K ⟶ X`, over any field `K`,
is finite: it is the set of `K`-rational points of the base change of the covering along `x`. -/
theorem finite_geometricFibre (x : Spec (.of K) ⟶ X) (Y : FiniteEtaleOver X) :
    Finite (geometricFibre x Y) := by
  have : IsFinite Y.hom := Y.prop.1
  have := IsFinite.finite_sections (pullback.snd Y.hom x)
  refine Finite.of_injective
    (β := {t : Spec (.of K) ⟶ pullback Y.hom x // t ≫ pullback.snd Y.hom x = 𝟙 _})
    (fun s ↦ ⟨pullback.lift s.1 (𝟙 _) (by simp [s.2]), pullback.lift_snd _ _ _⟩) ?_
  intro s₁ s₂ h
  apply Subtype.ext
  simpa using congrArg (fun t ↦ t.1 ≫ pullback.fst Y.hom x) h

/-- **The geometric fibre functor on finite étale coverings, with values in finite sets.** For a
point `x : Spec K ⟶ X`, it sends a finite étale covering `Y` of `X` to the finite set
`geometricFibre x Y` of lifts of `x` to `Y`, and a morphism `f` over `X` to composition with `f`;
its composite with the inclusion of finite sets into types is `fibreFunctor x`
(`fintypeFibreFunctor_comp_incl`). -/
def fintypeFibreFunctor (x : Spec (.of K) ⟶ X) : FiniteEtaleOver X ⥤ FintypeCat.{u} :=
  ObjectProperty.lift _ (fibreFunctor x) (finite_geometricFibre x)

/-- Composed with the inclusion of finite sets into types, `fintypeFibreFunctor x` is
`fibreFunctor x`. -/
theorem fintypeFibreFunctor_comp_incl (x : Spec (.of K) ⟶ X) :
    fintypeFibreFunctor x ⋙ FintypeCat.incl = fibreFunctor x :=
  rfl

/-- **Fibre-functor automorphisms form the arithmetic fundamental group of any scheme.** For a
geometric point `x : Spec K ⟶ X`, restriction along the inclusion of finite sets into types is an
isomorphism of topological groups from `Aut (fintypeFibreFunctor x)`, with Mathlib's profinite
topology, onto the arithmetic fundamental group `ArithmeticFundamentalGroup x`, the automorphism
group of `fibreFunctor x` with the fibre automorphism topology. No connectedness of `X` is needed.
-/
def autFintypeFibreFunctorContinuousMulEquiv [IsAlgClosed K] (x : Spec (.of K) ⟶ X) :
    Aut (fintypeFibreFunctor x) ≃ₜ* ArithmeticFundamentalGroup x :=
  autContinuousMulEquivIncl (fintypeFibreFunctor x)

/-- `autFintypeFibreFunctorContinuousMulEquiv x` does not change the action on any fibre. -/
@[simp]
theorem autFintypeFibreFunctorContinuousMulEquiv_apply_asIso_hom_app [IsAlgClosed K]
    (x : Spec (.of K) ⟶ X) (σ : Aut (fintypeFibreFunctor x)) (Y : FiniteEtaleOver X) :
    (autFintypeFibreFunctorContinuousMulEquiv x σ).asIso.hom.app Y =
      FintypeCat.incl.map (σ.asIso.hom.app Y) :=
  rfl

/-- **The arithmetic fundamental group is the automorphism group of the fibre functor.** For a
geometric point `x : Spec K ⟶ X`, with `K` algebraically closed, there is an isomorphism of
topological groups `e` from `Aut (fintypeFibreFunctor x)`, with Mathlib's profinite topology, onto
the arithmetic fundamental group `ArithmeticFundamentalGroup x`, the automorphism group of
`fibreFunctor x` with the fibre automorphism topology, that restricts automorphisms along the
inclusion of finite sets into types: for every automorphism `σ` and every finite étale covering
`Y`, `(e σ).asIso.hom.app Y = FintypeCat.incl.map (σ.asIso.hom.app Y)`, so `e σ` acts on each
fibre as `σ` does. No connectedness of `X` is needed.

Source: The Stacks Project, Definition 58.6.1
([Tag 0BNC](https://stacks.math.columbia.edu/tag/0BNC)), for connected schemes.
The comparison for arbitrary schemes is derived here. -/
theorem exists_continuousMulEquiv_autFintypeFibreFunctor [IsAlgClosed K]
    (x : Spec (.of K) ⟶ X) :
    ∃ e : Aut (fintypeFibreFunctor x) ≃ₜ* ArithmeticFundamentalGroup x,
      ∀ (σ : Aut (fintypeFibreFunctor x)) (Y : FiniteEtaleOver X),
        (e σ).asIso.hom.app Y = FintypeCat.incl.map (σ.asIso.hom.app Y) :=
  ⟨autFintypeFibreFunctorContinuousMulEquiv x,
    autFintypeFibreFunctorContinuousMulEquiv_apply_asIso_hom_app x⟩

end MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
