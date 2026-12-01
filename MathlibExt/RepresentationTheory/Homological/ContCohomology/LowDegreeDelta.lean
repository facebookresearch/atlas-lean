/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.H1Cocycles
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# The connecting map of continuous cohomology on cocycles

Let `0 → X₁ → X₂ → X₃ → 0` be a short complex of topological representations of a locally compact
group `G` satisfying `TopRep.ContShortExact`. The connecting map `ContinuousCohomology.δ` is
computed on cocycles by the usual recipe: lift a cocycle of `X₃` to a cochain of `X₂`, apply the
differential, and pull the result back along `X₁ → X₂`.

* `ContinuousCohomology.δ_apply`: the recipe in every degree.
* `ContinuousCohomology.δ₀_apply`: degree `0`, through Mathlib's identification
  `ContinuousCohomology.zeroIso` of `H⁰(G, X₃)` with the invariants; `z` invariant with lift `y`
  goes to the class of `(a, b) ↦ b • y - a • y`.
* `ContinuousCohomology.δ₁_apply`: degree `1`; a lift `y` of a `1`-cocycle goes to the class of
  `(a, b, e) ↦ y b e - y a e + y a b`.

Cochains are homogeneous: a cochain of degree `n` is a `G`-invariant element of
`C(G, C(G, …, C(G, X)))` with `n + 1` arguments. In degree two, the inhomogeneous value at
`(g, h)` is the homogeneous value at `(1, g, g * h)`. With this convention the two low-degree
formulas are Mathlib's discrete `d₀₁` and `d₁₂`.
-/

@[expose] public section

universe u v

open CategoryTheory Limits TopRep

namespace ContinuousCohomology

section Forget

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms] [S.HasHomology]
  [F.PreservesLeftHomologyOf S]

-- The projection to homology commutes with `mapCyclesIso` and `mapHomologyIso`.
private lemma homologyπ_mapHomologyIso_hom [(S.map F).HasHomology] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  rw [S.homologyData.left.mapHomologyIso_eq F, S.homologyData.left.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
    ShortComplex.LeftHomologyData.map_π, ← F.map_comp, ← F.map_comp,
    ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]

private lemma mapCyclesIso_inv_homologyπ [(S.map F).HasHomology] :
    (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ =
      F.map S.homologyπ ≫ (S.mapHomologyIso F).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← homologyπ_mapHomologyIso_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private lemma mapCyclesIso_inv_iCycles :
    (S.mapCyclesIso F).inv ≫ (S.map F).iCycles = F.map S.iCycles := by
  rw [Iso.inv_comp_eq, ShortComplex.mapCyclesIso_hom_iCycles]

end Forget

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

-- `toModuleCatHomologyIso` on the class of a cocycle.
private lemma toModuleCatHomologyIso_hom_π (A : TopRep k G) (n : ℕ) (z : cocycles A n) :
    (toModuleCatHomologyIso A n).hom (π A n z) =
      ((cochainsModuleCatFunctor k G).obj A).homologyπ n
        ((((homogeneousCochains A).sc n).mapCyclesIso
          (forget₂ (TopModuleCat k) (ModuleCat k))).inv z) :=
  (ConcreteCategory.congr_hom (mapCyclesIso_inv_homologyπ ((homogeneousCochains A).sc n)
    (forget₂ (TopModuleCat k) (ModuleCat k))) z).symm

-- The cocycle of the forgotten complex attached to a cocycle has the same underlying cochain.
private lemma iCycles_mapCyclesIso_inv (A : TopRep k G) (n : ℕ) (z : cocycles A n) :
    ((cochainsModuleCatFunctor k G).obj A).iCycles n
        ((((homogeneousCochains A).sc n).mapCyclesIso
          (forget₂ (TopModuleCat k) (ModuleCat k))).inv z) =
      (homogeneousCochains A).iCycles n z :=
  ConcreteCategory.congr_hom (mapCyclesIso_inv_iCycles ((homogeneousCochains A).sc n)
    (forget₂ (TopModuleCat k) (ModuleCat k))) z

variable [LocallyCompactSpace G] {S : ShortComplex (TopRep k G)} (hS : ContShortExact S)

/-- **The connecting map on cocycles.** Let `0 → X₁ → X₂ → X₃ → 0` be a short complex of
topological representations of a locally compact group `G` satisfying `TopRep.ContShortExact`, and
let `j = i + 1`. Let `z` be a continuous homogeneous `i`-cocycle of `X₃`, let `y` be a continuous
homogeneous `i`-cochain of `X₂` whose image under `X₂ → X₃` is the cochain of `z`, and let `x` be a
continuous homogeneous `j`-cocycle of `X₁` whose cochain is sent by `X₁ → X₂` to the differential
of `y`. Then the connecting map `ContinuousCohomology.δ` sends the class of `z` to the class of `x`.
Here a homogeneous cochain of degree `n` is a `G`-invariant element of `C(G, C(G, …, C(G, X)))`
with `n + 1` arguments. In degree two, the inhomogeneous value at `(g, h)` is the homogeneous
value at `(1, g, g * h)`. -/
theorem δ_apply {i j : ℕ} (hij : i + 1 = j) (z : cocycles S.X₃ i)
    (y : (homogeneousCochains S.X₂).X i)
    (hy : (cochainsMap (.id G) S.g).f i y = (homogeneousCochains S.X₃).iCycles i z)
    (x : cocycles S.X₁ j)
    (hx : (cochainsMap (.id G) S.f).f j ((homogeneousCochains S.X₁).iCycles j x) =
      (homogeneousCochains S.X₂).d i j y) :
    δ hS i j hij (π S.X₃ i z) = π S.X₁ j x := by
  have hS' := map_cochainsModuleCatFunctor_shortExact hS
  have hz : (homogeneousCochains S.X₃).d i j ((homogeneousCochains S.X₃).iCycles i z) = 0 :=
    ConcreteCategory.congr_hom ((homogeneousCochains S.X₃).iCycles_d i j) z
  have key : hS'.δ i j hij (((cochainsModuleCatFunctor k G).obj S.X₃).homologyπ i
      (((cochainsModuleCatFunctor k G).obj S.X₃).cyclesMk
        ((homogeneousCochains S.X₃).iCycles i z) j (by simp [← hij]) hz)) =
      ((cochainsModuleCatFunctor k G).obj S.X₁).homologyπ j
        (((cochainsModuleCatFunctor k G).obj S.X₁).cyclesMk
          ((homogeneousCochains S.X₁).iCycles j x) (j + 1) (by simp)
            (hS'.d_eq_zero_of_f_eq_d_apply _ _ y _ hx _)) :=
    hS'.δ_apply i j hij _ hz y hy _ hx (j + 1) (by simp)
  have e₃ : ((cochainsModuleCatFunctor k G).obj S.X₃).cyclesMk
      ((homogeneousCochains S.X₃).iCycles i z) j (by simp [← hij]) hz =
      (((homogeneousCochains S.X₃).sc i).mapCyclesIso
        (forget₂ (TopModuleCat k) (ModuleCat k))).inv z :=
    (ModuleCat.mono_iff_injective (((cochainsModuleCatFunctor k G).obj S.X₃).iCycles i)).1
      inferInstance ((HomologicalComplex.i_cyclesMk (C := ModuleCat k) _ _ _ _ _).trans
        (iCycles_mapCyclesIso_inv S.X₃ i z).symm)
  have e₁ : ((cochainsModuleCatFunctor k G).obj S.X₁).cyclesMk
      ((homogeneousCochains S.X₁).iCycles j x) (j + 1) (by simp)
        (hS'.d_eq_zero_of_f_eq_d_apply _ _ y _ hx _) =
      (((homogeneousCochains S.X₁).sc j).mapCyclesIso
        (forget₂ (TopModuleCat k) (ModuleCat k))).inv x :=
    (ModuleCat.mono_iff_injective (((cochainsModuleCatFunctor k G).obj S.X₁).iCycles j)).1
      inferInstance ((HomologicalComplex.i_cyclesMk (C := ModuleCat k) _ _ _ _ _).trans
        (iCycles_mapCyclesIso_inv S.X₁ j x).symm)
  change (toModuleCatHomologyIso S.X₁ j).inv
    (hS'.δ i j hij ((toModuleCatHomologyIso S.X₃ i).hom (π S.X₃ i z))) = _
  rw [toModuleCatHomologyIso_hom_π, ← e₃, key, e₁, ← toModuleCatHomologyIso_hom_π]
  exact Iso.hom_inv_id_apply _ _

-- Degree `0`: for `z` invariant in `X₃` and `y` in `X₂` over `z`, the connecting map sends the
-- class of `z` (through `zeroIso`) to the class of a `1`-cocycle `x` of `X₁` with
-- `f (x a b) = b • y - a • y`.
theorem δ₀_apply (z : S.X₃.ρ.invariants) (y : S.X₂) (hy : S.g y = z) (x : cocycles S.X₁ 1)
    (hx : ∀ a b : G, S.f (((homogeneousCochains S.X₁).iCycles 1 x).1 a b) =
      S.X₂.ρ b y - S.X₂.ρ a y) :
    δ hS 0 1 rfl ((zeroIso S.X₃).inv z) = π S.X₁ 1 x := by
  have hc : (cocycles₀Iso S.X₃).inv ≫ (homogeneousCochains S.X₃).iCycles 0 =
      TopModuleCat.kerι ((homogeneousCochains S.X₃).d 0 1) := (Iso.inv_comp_eq _).2 rfl
  let τ : (homogeneousCochains S.X₂).X 0 :=
    ⟨⟨fun a ↦ S.X₂.ρ a y, hS.continuous_smul.comp (continuous_id.prodMk continuous_const)⟩,
      (ContRepresentation.mem_invariants _).2 fun g ↦ ContinuousMap.ext fun a ↦ by
        rw [ContRepresentation.coind₁_apply_apply]
        change S.X₂.ρ g (S.X₂.ρ (g⁻¹ * a) y) = S.X₂.ρ a y
        rw [ContRepresentation.apply_apply, mul_inv_cancel_left]⟩
  refine δ_apply hS rfl ((cocycles₀Iso S.X₃).inv ((d₀kerIso S.X₃).symm z)) τ ?_ x ?_
  · refine Subtype.ext (ContinuousMap.ext fun a ↦ ?_)
    have e : (homogeneousCochains S.X₃).iCycles 0
        ((cocycles₀Iso S.X₃).inv ((d₀kerIso S.X₃).symm z)) =
        TopModuleCat.kerι _ ((d₀kerIso S.X₃).symm z) := by
      rw [← hc]
      rfl
    rw [e]
    exact (S.g.hom.isIntertwining a y).trans
      ((congrArg _ hy).trans ((ContRepresentation.mem_invariants _).1 z.2 a))
  · refine Subtype.ext ?_
    rw [homogeneousCochains.d_apply]
    ext a b
    rw [d_one_apply]
    exact hx a b

-- Degree `1`: for a `1`-cocycle `c` of `X₃` and a cochain `y` of `X₂` over it, the connecting
-- map sends the class of `c` to the class of a `2`-cocycle `x` of `X₁` with
-- `f (x a b e) = y b e - y a e + y a b`.
theorem δ₁_apply (c : cocycles S.X₃ 1) (y : (homogeneousCochains S.X₂).X 1)
    (hy : ∀ a b : G, S.g (y.1 a b) = ((homogeneousCochains S.X₃).iCycles 1 c).1 a b)
    (x : cocycles S.X₁ 2)
    (hx : ∀ a b e : G, S.f (((homogeneousCochains S.X₁).iCycles 2 x).1 a b e) =
      y.1 b e - y.1 a e + y.1 a b) :
    δ hS 1 2 rfl (π S.X₃ 1 c) = π S.X₁ 2 x := by
  refine δ_apply hS rfl c y
    (Subtype.ext (ContinuousMap.ext fun a ↦ ContinuousMap.ext fun b ↦ hy a b)) x ?_
  refine Subtype.ext ?_
  rw [homogeneousCochains.d_apply]
  ext a b e
  rw [d_two_apply]
  exact hx a b e

end ContinuousCohomology
