/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ConcreteCokernelNaturality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# An actual degree-two norm reader for an element whose cube is one

For trivial coefficients, the sum of a two-cochain at (1,g), (g,g), and
(g²,g) sends a coboundary to three times its value at g. Passing to the
native coefficient cokernel therefore gives a map from actual H². Native
H² cokernel data, rather than a prescribed cohomology chart, supplies the
factorization. Coefficients are lifted before the factorization so scalar
and coefficient universes remain independent.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The native boundary inclusion whose cokernel projection is H2π. -/
private abbrev h2BoundaryMap (A : Rep.{v} k G) :
    ModuleCat.of k (coboundaries₂ A) ⟶ ModuleCat.of k (cocycles₂ A) :=
  ModuleCat.ofHom (coboundariesToCocycles₂ A)

private lemma h2BoundaryExact (A : Rep.{v} k G) :
    Function.Exact (h2BoundaryMap A).hom (H2π A).hom := by
  intro z
  change H2π A z = 0 ↔ ∃ b : coboundaries₂ A, coboundariesToCocycles₂ A b = z
  rw [H2π_eq_zero_iff]
  constructor
  · intro hz
    exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  · rintro ⟨b, hb⟩
    rw [← hb]
    exact b.property

private def h2BoundaryCofork (A : Rep.{v} k G) : CokernelCofork (h2BoundaryMap A) :=
  CokernelCofork.ofπ (H2π A) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    exact (h2BoundaryExact A).apply_apply_eq_zero b)

private def h2BoundaryIsColimit (A : Rep.{v} k G) : IsColimit (h2BoundaryCofork A) :=
  ModuleCat.isColimitCokernelCofork (h2BoundaryMap A) (H2π A)
    (h2BoundaryExact A) ((ModuleCat.epi_iff_surjective _).mp inferInstance)

variable (V : ModuleCat.{v} k)

/-- Multiplication by three on the original coefficient module. -/
abbrev threeCoefficientMap : V ⟶ V := (3 : ℕ) • 𝟙 V

/-- The concrete coefficient quotient used by the norm reader. -/
abbrev threeCoefficientQuotient : ModuleCat.{v} k :=
  (ModuleCat.cokernelCocone (threeCoefficientMap V)).pt

/-- The three actual pair evaluations, as a linear map. -/
def threeCochainNorm (g : G) : (G × G → V) →ₗ[k] V where
  toFun z := z (1, g) + z (g, g) + z (g ^ 2, g)
  map_add' z z' := by simp only [Pi.add_apply]; abel
  map_smul' a z := by simp only [Pi.smul_apply, smul_add]

/-- The telescoping boundary equation uses precisely the relation g³ = 1. -/
lemma threeCochainNorm_boundary (g : G) (hg : g ^ 3 = 1) (b : G → V) :
    threeCochainNorm V g ((d₁₂ (Rep.trivial k G V)).hom b) = (3 : ℕ) • b g := by
  have hg3 : g ^ 2 * g = 1 := (pow_succ g 2).symm.trans hg
  change (b g - b (1 * g) + b 1) + (b g - b (g * g) + b g) +
    (b g - b (g ^ 2 * g) + b (g ^ 2)) = (3 : ℕ) • b g
  simp only [one_mul, ← pow_two, hg3, succ_nsmul, zero_nsmul, zero_add]
  abel

private lemma threeCoefficientProjection_zero (x : V) :
    (ModuleCat.cokernelCocone (threeCoefficientMap V)).π.hom ((3 : ℕ) • x) = 0 := by
  have h := congrArg
    (fun f : V ⟶ threeCoefficientQuotient V => f.hom x)
    (ModuleCat.cokernelCocone (threeCoefficientMap V)).condition
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, threeCoefficientMap,
    ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h

/-- The original cochain norm followed by the lifted concrete quotient projection. -/
def threeNormProjection (g : G) :
    ModuleCat.of k (cocycles₂ (Rep.trivial k G V)) ⟶
      (ModuleCat.uliftFunctor.{u, v} k).obj (threeCoefficientQuotient V) :=
  ModuleCat.ofHom
    (((ModuleCat.uliftFunctor.{u, v} k).map
      (ModuleCat.cokernelCocone (threeCoefficientMap V)).π).hom.comp
        (ULift.moduleEquiv.symm.toLinearMap.comp
          ((threeCochainNorm V g).comp (cocycles₂ (Rep.trivial k G V)).subtype)))

@[simp]
lemma threeNormProjection_apply (g : G) (z : cocycles₂ (Rep.trivial k G V)) :
    (threeNormProjection V g).hom z =
      ULift.up ((ModuleCat.cokernelCocone (threeCoefficientMap V)).π.hom
        (threeCochainNorm V g z.val)) := rfl

private lemma threeNormProjection_boundary (g : G) (hg : g ^ 3 = 1) :
    h2BoundaryMap (Rep.trivial k G V) ≫ threeNormProjection V g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  obtain ⟨a, ha⟩ := b.property
  change ULift.up ((ModuleCat.cokernelCocone (threeCoefficientMap V)).π.hom
    (threeCochainNorm V g b.val)) = 0
  rw [← ha, threeCochainNorm_boundary V g hg]
  simpa only using congrArg ULift.up (threeCoefficientProjection_zero V (a g))

/-- The actual H² norm-to-cokernel map, earned from its native boundary cofork. -/
def threeNormH2 (g : G) (hg : g ^ 3 = 1) :
    H2 (Rep.trivial k G V) ⟶
      (ModuleCat.uliftFunctor.{u, v} k).obj (threeCoefficientQuotient V) :=
  (h2BoundaryIsColimit (Rep.trivial k G V)).desc
    (CokernelCofork.ofπ (threeNormProjection V g) (threeNormProjection_boundary V g hg))

@[reassoc]
lemma threeNormH2_π (g : G) (hg : g ^ 3 = 1) :
    H2π (Rep.trivial k G V) ≫ threeNormH2 V g hg = threeNormProjection V g :=
  (h2BoundaryIsColimit (Rep.trivial k G V)).fac
    (CokernelCofork.ofπ (threeNormProjection V g) (threeNormProjection_boundary V g hg))
      WalkingParallelPair.one

lemma threeNormH2_π_apply (g : G) (hg : g ^ 3 = 1)
    (z : cocycles₂ (Rep.trivial k G V)) :
    ((threeNormH2 V g hg).hom ((H2π (Rep.trivial k G V)).hom z)).down =
      (ModuleCat.cokernelCocone (threeCoefficientMap V)).π.hom
        (threeCochainNorm V g z.val) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, threeNormProjection_apply] using
    congrArg
      (fun f : ModuleCat.of k (cocycles₂ (Rep.trivial k G V)) ⟶
        (ModuleCat.uliftFunctor.{u, v} k).obj (threeCoefficientQuotient V) => (f.hom z).down)
      (threeNormH2_π V g hg)

variable {V} {W : ModuleCat.{v} k}

lemma threeCoefficientMap_square (f : V ⟶ W) :
    threeCoefficientMap V ≫ f = f ≫ threeCoefficientMap W := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f.hom ((3 : ℕ) • x) = (3 : ℕ) • f.hom x
  exact f.hom.map_nsmul x 3

/-- The original coefficient morphism induces the original concrete norm quotient map. -/
abbrev threeCoefficientQuotientMap (f : V ⟶ W) :
    threeCoefficientQuotient V ⟶ threeCoefficientQuotient W :=
  ModuleCat.concreteCokernelMap (threeCoefficientMap V) (threeCoefficientMap W)
    f f (threeCoefficientMap_square f)

lemma threeNormProjection_naturality (f : V ⟶ W) (g : G) :
    threeNormProjection V g ≫ (ModuleCat.uliftFunctor.{u, v} k).map
        (threeCoefficientQuotientMap f) =
      mapCocycles₂ (MonoidHom.id G) ((Rep.trivialFunctor k G).map f) ≫
        threeNormProjection W g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  change (threeCoefficientQuotientMap f).hom
      ((threeCoefficientMap V).hom.range.mkQ (threeCochainNorm V g z.val)) =
    (threeCoefficientMap W).hom.range.mkQ
      (threeCochainNorm W g (mapCocycles₂ (MonoidHom.id G)
        ((Rep.trivialFunctor k G).map f) z).val)
  rw [ModuleCat.concreteCokernelMap_apply_mkQ]
  congr 1
  change f.hom (z (1, g) + z (g, g) + z (g ^ 2, g)) =
    f.hom (z (1, g)) + f.hom (z (g, g)) + f.hom (z (g ^ 2, g))
  rw [map_add, map_add]

/-- The actual native H² map and the concrete coefficient factor satisfy the norm square. -/
lemma threeNormH2_naturality (f : V ⟶ W) (g : G) (hg : g ^ 3 = 1) :
    threeNormH2 V g hg ≫ (ModuleCat.uliftFunctor.{u, v} k).map
        (threeCoefficientQuotientMap f) =
      map (MonoidHom.id G) ((Rep.trivialFunctor k G).map f) 2 ≫ threeNormH2 W g hg := by
  apply (cancel_epi (H2π (Rep.trivial k G V))).1
  rw [← Category.assoc, threeNormH2_π, threeNormProjection_naturality]
  rw [← Category.assoc, H2π_comp_map, Category.assoc, threeNormH2_π]

end groupCohomology
