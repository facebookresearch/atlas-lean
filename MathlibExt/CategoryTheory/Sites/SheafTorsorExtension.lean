/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import MathlibExt.CategoryTheory.Sites.SheafTorsorExtensionPresheaf

/-!
# The extension of the constant sheaf by `M` attached to an `M`-torsor

Let `M` be a sheaf of `R`-modules on a site and `P` an `M`-torsor
(`CategoryTheory.SheafTorsor`). Sheafifying the presheaf sequence
`M ⟶ extensionPresheaf ⟶ R` of `CategoryTheory.SheafTorsor.extensionPresheafSequence` gives a
short exact sequence of sheaves of `R`-modules `0 → M → E_P → R → 0`, where `R` is the constant
sheaf.

* `CategoryTheory.SheafTorsor.extension`: the sheaf `E_P`;
* `CategoryTheory.SheafTorsor.extensionSequence`: the short complex `M ⟶ E_P ⟶ R`;
* `CategoryTheory.SheafTorsor.extensionSequence_shortExact`: it is short exact.

The presheaf sequence is exact and its first map is injective; its second map, the augmentation, is
surjective over every `U` with `P(U)` nonempty, so it is locally surjective, as `P` is locally
nonempty. Sheafification is exact, and the sheafification of a locally surjective map is an
epimorphism. The modules live in the universe `max u v` of the site, as for the small étale site,
so that sheafification is compatible with the forgetful functor.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Opposite Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]
  {M : Sheaf J (ModuleCat.{max u v} R)}

namespace SheafTorsor

variable (T : SheafTorsor M)

-- The augmentation is locally surjective, as `P` is locally nonempty.
lemma extensionPresheafπ_isLocallySurjective :
    Presheaf.IsLocallySurjective J T.extensionPresheafπ where
  imageSieve_mem {X} s := by
    refine J.superset_covering ?_ (T.locallyNonempty X)
    rintro Y g ⟨p⟩
    refine ⟨(Submodule.Quotient.mk ((0 : M.obj.obj (op Y)), Finsupp.single p (s : R)) :
      T.Sections (op Y)), ?_⟩
    change T.augmentation (op Y) _ = s
    simp

-- `M ⟶ extensionPresheaf` is a monomorphism.
instance : Mono T.extensionPresheafι := by
  have (U : Cᵒᵖ) : Mono (T.extensionPresheafι.app U) :=
    (ModuleCat.mono_iff_injective _).mpr (T.extensionPresheafι_app_injective U)
  exact NatTrans.mono_of_mono_app _

variable [HasSheafify J (ModuleCat.{max u v} R)]

/-- The sheaf `E_P`: the sheafification of `extensionPresheaf`. -/
noncomputable abbrev extension : Sheaf J (ModuleCat.{max u v} R) :=
  (presheafToSheaf J _).obj T.extensionPresheaf

/-- The map `M ⟶ E_P`, sheafifying `m ↦ (m, 0)`, after the isomorphism `M ≅ sheafify M` of
`sheafificationIso`. -/
noncomputable def extensionι : M ⟶ T.extension :=
  (sheafificationIso M).hom ≫ (presheafToSheaf J _).map T.extensionPresheafι

/-- The map `E_P ⟶ R` to the constant sheaf, sheafifying the augmentation. -/
noncomputable def extensionπ :
    T.extension ⟶ (constantSheaf J (ModuleCat.{max u v} R)).obj (ModuleCat.of R R) :=
  (presheafToSheaf J _).map T.extensionPresheafπ

-- The composite `M ⟶ E_P ⟶ R` is zero.
lemma extensionι_π : T.extensionι ≫ T.extensionπ = 0 := by
  rw [extensionι, extensionπ, Category.assoc, ← Functor.map_comp, T.extensionPresheafι_π,
    Functor.map_zero, comp_zero]

/-- The short complex `M ⟶ E_P ⟶ R` of sheaves of `R`-modules attached to an `M`-torsor `P`. Its
first map is the sheafification of `m ↦ [(m, 0)]`, preceded by the isomorphism `M ≅ sheafify M`
of `sheafificationIso` (the inverse of the counit), and its second map is the sheafification of
the augmentation `[(m, Σ r_q [q])] ↦ Σ r_q`. -/
noncomputable def extensionSequence : ShortComplex (Sheaf J (ModuleCat.{max u v} R)) :=
  ShortComplex.mk T.extensionι T.extensionπ T.extensionι_π

/-- The sheafified presheaf sequence is `extensionSequence`: the comparison is the inverse of
`sheafificationIso M` on `M`, and the identity on `E_P` and on `R`. -/
noncomputable def extensionSequenceIso :
    T.extensionPresheafSequence.map (presheafToSheaf J _) ≅ T.extensionSequence :=
  ShortComplex.isoMk (sheafificationIso M).symm (Iso.refl _) (Iso.refl _)
    (by simp [extensionSequence, extensionι, extensionPresheafSequence])
    (by simp [extensionSequence, extensionπ, extensionPresheafSequence])

-- `M ⟶ E_P` is a monomorphism.
instance : Mono T.extensionι := by
  rw [extensionι]
  infer_instance

variable [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
  [J.PreservesSheafification (forget (ModuleCat.{max u v} R))]

-- `E_P ⟶ R` is an epimorphism.
instance : Epi T.extensionπ := by
  have := T.extensionPresheafπ_isLocallySurjective
  have := Presheaf.isLocallySurjective_toSheafify' J
    ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R))
  have : Presheaf.IsLocallySurjective J
      (toSheafify J T.extensionPresheaf ≫ (sheafToPresheaf J _).map T.extensionπ) := by
    rw [show toSheafify J T.extensionPresheaf ≫ (sheafToPresheaf J _).map T.extensionπ =
        T.extensionPresheafπ ≫ toSheafify J _ from (toSheafify_naturality J _).symm]
    exact Presheaf.isLocallySurjective_comp J _ _
  have h₁ : Presheaf.IsLocallySurjective J ((sheafToPresheaf J _).map T.extensionπ) :=
    Presheaf.isLocallySurjective_of_isLocallySurjective J
      (toSheafify J T.extensionPresheaf) ((sheafToPresheaf J _).map T.extensionπ)
  have := (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff T.extensionπ).mp h₁
  exact Sheaf.epi_of_isLocallySurjective _

/-- **The extension of a torsor.** For an `M`-torsor `P`, the sequence `0 → M → E_P → R → 0` of
sheaves of `R`-modules (`extensionSequence`), with `R` the constant sheaf, is short exact. -/
theorem extensionSequence_shortExact : T.extensionSequence.ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_iso T.extensionSequenceIso (T.extensionPresheafSequence_exact.map _))
    (inferInstanceAs (Mono T.extensionι)) (inferInstanceAs (Epi T.extensionπ))

end SheafTorsor

end CategoryTheory
