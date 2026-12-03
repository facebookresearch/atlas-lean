/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RootsSheafRepresentable
public import MathlibExt.AlgebraicGeometry.KummerExactnessEtale

/-!
# The Kummer sequence and the finite étale group scheme `μ_l`

For `l ≥ 1` invertible on `X`, the Kummer sequence is exact on `X_et`, and main's `rootsSheaf X G l`
is represented, as a sheaf of groups, by `μ_{l,X} = X ×_ℤ Spec ℤ[t]/(tˡ - 1)`
(`kummerExactness_and_rootsSheaf_representedBy`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
  _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonObj
  MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

variable (X : Scheme.{0}) (G : MultiplicativeNormalization X) (l : ℕ)

-- Mathlib's evaluation of sheaves on the small étale site of `X` at an étale `X`-scheme `U`.
local macro "sec(" X:term ", " U:term ")" : term =>
  `((sheafSections (Scheme.smallEtaleTopology $X) (ModuleCat.{1} Scalar)).obj (op $U))

-- The identification of sections with roots of unity is additive-to-multiplicative.
lemma rootsSheafSectionsEquiv_add (U : X.Etale)
    (s t : sec(X, U).obj (rootsSheaf X G l)) : rootsSheafSectionsEquiv X G l U (s + t) =
      rootsSheafSectionsEquiv X G l U s * rootsSheafSectionsEquiv X G l U t := by
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coe_rootsSheafSectionsEquiv]
  exact (congrArg (fun y => ((unitOf X (U := U) y : (Γ(U.left, ⊤))ˣ) : Γ(U.left, ⊤)))
    (map_add (ConcreteCategory.hom ((kernel.ι (powerMap X G l)).hom.app (op U))) s t)).trans rfl

variable [NeZero l]

-- Morphisms to `μ_{l,X}` from sections, read back as roots of unity.
lemma homEquiv_sectionsEquivHom (U : X.Etale) (s : sec(X, U).obj (rootsSheaf X G l)) :
    homEquivRootsOfUnity X l ((Scheme.Etale.forget X).obj U)
      (rootsSheafSectionsEquivHom X G l U s) = rootsSheafSectionsEquiv X G l U s :=
  (homEquivRootsOfUnity X l _).apply_symm_apply _

-- Precomposition corresponds to the map of roots of unity on global sections.
lemma homEquivRootsOfUnity_comp {U U' : Over X} (h : U' ⟶ U) (φ : U ⟶ rootsOfUnityOver X l) :
    homEquivRootsOfUnity X l U' (h ≫ φ) =
      restrictRootsOfUnity h.left.appTop.hom l (homEquivRootsOfUnity X l U φ) :=
  (representableBy X l).homEquiv_comp h φ

-- The bijection of `X`-morphisms to `μ_{l,X}` with roots of unity is multiplicative.
lemma homEquivRootsOfUnity_mul (U : Over X) (f g : U ⟶ rootsOfUnityOver X l) :
    homEquivRootsOfUnity X l U (f * g) =
      homEquivRootsOfUnity X l U f * homEquivRootsOfUnity X l U g := by
  have h2 : homEquivRootsOfUnity X l _ μ[rootsOfUnityOver X l] =
      homEquivRootsOfUnity X l _ (fst _ _) * homEquivRootsOfUnity X l _ (snd _ _) :=
    Equiv.apply_symm_apply _ _
  rw [Hom.mul_def, homEquivRootsOfUnity_comp, h2, map_mul, ← homEquivRootsOfUnity_comp,
    ← homEquivRootsOfUnity_comp, lift_fst, lift_snd]

-- The bijection of sections with morphisms to `μ_{l,X}` is additive-to-multiplicative.
lemma sectionsEquivHom_add (U : X.Etale) (s t : sec(X, U).obj (rootsSheaf X G l)) :
    rootsSheafSectionsEquivHom X G l U (s + t) =
      rootsSheafSectionsEquivHom X G l U s * rootsSheafSectionsEquivHom X G l U t := by
  apply (homEquivRootsOfUnity X l _).injective
  rw [homEquivRootsOfUnity_mul, homEquiv_sectionsEquivHom, homEquiv_sectionsEquivHom,
    homEquiv_sectionsEquivHom]
  exact rootsSheafSectionsEquiv_add X G l U s t

-- The bijection of sections with morphisms to `μ_{l,X}` is natural.
lemma sectionsEquivHom_map {U V : X.Etale} (f : V ⟶ U)
    (s : sec(X, U).obj (rootsSheaf X G l)) :
    rootsSheafSectionsEquivHom X G l V ((rootsSheaf X G l).obj.map f.op s) =
      (Scheme.Etale.forget X).map f ≫ rootsSheafSectionsEquivHom X G l U s := by
  apply (homEquivRootsOfUnity X l _).injective
  rw [homEquivRootsOfUnity_comp, homEquiv_sectionsEquivHom, homEquiv_sectionsEquivHom]
  exact rootsSheafSectionsEquiv_map X G l f s

/-- The sections of main's `μ_l` over `U`, as a group: the `X`-morphisms `U → μ_{l,X}`. -/
def rootsSheafSectionsAddEquiv (U : X.Etale) : sec(X, U).obj (rootsSheaf X G l) ≃+
    Additive ((Scheme.Etale.forget X).obj U ⟶ rootsOfUnityOver X l) where
  toEquiv := (rootsSheafSectionsEquivHom X G l U).trans Additive.ofMul
  map_add' s t := congrArg Additive.ofMul (sectionsEquivHom_add X G l U s t)

/-- **The Kummer sequence is exact on the étale site, and `μ_l` is represented by a finite étale
group scheme.** For a scheme `X` and `l ≥ 1` invertible on `X`, the Kummer sequence
`0 → μ_l → 𝔾_m → 𝔾_m → 0` on the small étale site is short exact (`kummerExactness_of_isUnit`), and
the scheme `μ_{l,X} = X ×_ℤ Spec ℤ[t]/(tˡ - 1)` of `l`-th roots of unity is finite étale over `X`, a
commutative group object in `X`-schemes, and represents main's `rootsSheaf X G l` as a sheaf of
groups on `X_et`: sections over `U` are group-isomorphic to `U → μ_{l,X}`, naturally. -/
theorem kummerExactness_and_rootsSheaf_representedBy (hl : IsUnit (l : Γ(X, ⊤))) :
    KummerExactness X G l ∧
    IsFinite (rootsOfUnitySchemeHom X l) ∧ Etale (rootsOfUnitySchemeHom X l) ∧
      ∀ {U V : X.Etale} (f : V ⟶ U) (s : sec(X, U).obj (rootsSheaf X G l)),
        rootsSheafSectionsAddEquiv X G l V ((rootsSheaf X G l).obj.map f.op s) = Additive.ofMul
          ((Scheme.Etale.forget X).map f ≫ Additive.toMul (rootsSheafSectionsAddEquiv X G l U s)) :=
  ⟨kummerExactness_of_isUnit X G hl, (isFinite_and_etale_rootsOfUnitySchemeHom X l hl).1,
    (isFinite_and_etale_rootsOfUnitySchemeHom X l hl).2,
    fun f s => congrArg Additive.ofMul (sectionsEquivHom_map X G l f s)⟩

end MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
