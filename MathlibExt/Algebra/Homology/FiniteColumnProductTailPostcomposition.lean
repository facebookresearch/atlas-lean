/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FiniteColumnProductTotalPostcomposition
public import MathlibExt.Algebra.Homology.ResolutionProductTailCommonBoundary

/-!
# Exact target comparison of finite-column product tails

The original coordinate fan of each chosen product tail has finite support.
Its preserved fan gives the target comparison, with all original cutoff
projections. The monic tail inclusion and the full-total comparison prove
cochain compatibility, and exact target functors retain the tail-to-total homology map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Limits.FiniteSupportProducts
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe uD vD uE vE

namespace HomologicalComplex₂

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H]
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
  (b : ℤ) (hupper : ∀ q r : ℤ, b ≤ r → IsZero ((K.X q).X r))

local notation "KH" => H.op.mapBicomplexInt K
local instance : KH.HasTotal (.down ℤ) := hasTotal_map_of_finiteColumns K H hz b hupper

/-- The original tail coordinate fan is preserved using its finite column support. -/
def mappedTailDegreeFanIsLimit (p n : ℤ) :
    IsLimit (Fan.mk (H.obj ((K.dualResolutionTail p).X n))
      (fun m : ℕ => H.map (K.dualResolutionTailDegreeProjection p
        (n - (p + (m : ℤ))) (p + (m : ℤ)) n (by omega)))) := by
  apply mappedFanIsLimit (K.dualResolutionTailDegreeRowFamily p n)
    (Finset.range (b - p).toNat) H _ _ (K.dualResolutionTailDegreeFanIsLimit p n)
  intro m hm
  have hm' : ¬ m < (b - p).toNat := by simpa only [Finset.mem_range] using hm
  have hmn := Nat.le_of_not_gt hm'
  have hb : b ≤ p + (m : ℤ) := by
    by_cases hp : p ≤ b
    · have hc : ((b - p).toNat : ℤ) = b - p := Int.toNat_of_nonneg (by omega)
      omega
    · omega
  exact (hupper (n - (p + (m : ℤ))) (p + (m : ℤ)) hb).unop

/-- The comparison uses the same chosen product-tail objects at every degree. -/
def finiteColumnTailDegreeIso (p n : ℤ) :
    H.obj ((K.dualResolutionTail p).X n) ≅ (KH.dualResolutionTail p).X n :=
  IsLimit.conePointUniqueUpToIso (mappedTailDegreeFanIsLimit K H b hupper p n)
    (KH.dualResolutionTailDegreeFanIsLimit p n)

@[reassoc]
theorem finiteColumnTailDegreeIso_positive_projection (p n : ℤ) (m : ℕ) :
    (finiteColumnTailDegreeIso K H hz b hupper p n).hom ≫
      KH.dualResolutionTailDegreeProjection p (n - (p + (m : ℤ)))
        (p + (m : ℤ)) n (by omega) =
      H.map (K.dualResolutionTailDegreeProjection p (n - (p + (m : ℤ)))
        (p + (m : ℤ)) n (by omega)) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk m)

/-- All original diagonal coordinates, including those below the cutoff, are retained. -/
@[reassoc]
theorem finiteColumnTailDegreeIso_projection (p q r n : ℤ) (h : q + r = n) :
    (finiteColumnTailDegreeIso K H hz b hupper p n).hom ≫
      KH.dualResolutionTailDegreeProjection p q r n h =
        H.map (K.dualResolutionTailDegreeProjection p q r n h) := by
  by_cases hr : p ≤ r
  · obtain ⟨m, rfl⟩ := Int.le.dest hr
    have hq : q = n - (p + (m : ℤ)) := by omega
    subst q
    exact finiteColumnTailDegreeIso_positive_projection K H hz b hupper p n m
  · simp only [KH.dualResolutionTailDegreeProjection_eq_zero p q r n h (by omega),
      K.dualResolutionTailDegreeProjection_eq_zero p q r n h (by omega),
      Functor.map_zero, comp_zero]

/-- The degree comparisons commute with the actual tail inclusion into the chosen total. -/
theorem finiteColumnTailDegreeIso_inclusion (p n : ℤ) :
    (finiteColumnTailDegreeIso K H hz b hupper p n).hom ≫
        (KH.dualResolutionTailInclusion p).f n =
      H.map ((K.dualResolutionTailInclusion p).f n) ≫
        (finiteColumnTotalDegreeIso K H hz b hupper n).hom := by
  apply (KH.oppositeTotalPositiveFanIsLimit
    (fun q r hr => H.op.map_isZero (hz q r hr)) n).hom_ext
  rintro ⟨m⟩
  simp only [Category.assoc]
  rw [dualResolutionTailInclusion_projection, finiteColumnTailDegreeIso_projection,
    finiteColumnTotalDegreeIso_projection, ← Functor.map_comp,
    dualResolutionTailInclusion_projection]

/-- The monic native inclusion transfers full-total cochain compatibility to each tail. -/
theorem finiteColumnTailDegreeIso_comm (p n : ℤ) :
    (finiteColumnTailDegreeIso K H hz b hupper p n).hom ≫
        (KH.dualResolutionTail p).d n (n + 1) =
      H.map ((K.dualResolutionTail p).d n (n + 1)) ≫
        (finiteColumnTailDegreeIso K H hz b hupper p (n + 1)).hom := by
  letI : Mono ((KH.dualResolutionTailInclusion p).f (n + 1)) := by
    change Mono ((HomologicalComplex.eval E (.up ℤ) (n + 1)).map
      (KH.dualResolutionTailInclusion p))
    infer_instance
  apply (cancel_mono ((KH.dualResolutionTailInclusion p).f (n + 1))).1
  calc
    _ = (finiteColumnTailDegreeIso K H hz b hupper p n).hom ≫
        (KH.dualResolutionTailInclusion p).f n ≫ KH.oppositeTotalComplex.d n (n + 1) := by
      rw [Category.assoc, ← (KH.dualResolutionTailInclusion p).comm n (n + 1)]
    _ = H.map ((K.dualResolutionTailInclusion p).f n) ≫
        (finiteColumnTotalDegreeIso K H hz b hupper n).hom ≫
          KH.oppositeTotalComplex.d n (n + 1) := by
      rw [← Category.assoc, finiteColumnTailDegreeIso_inclusion, Category.assoc]
    _ = H.map ((K.dualResolutionTailInclusion p).f n) ≫
        H.map (K.oppositeTotalComplex.d n (n + 1)) ≫
          (finiteColumnTotalDegreeIso K H hz b hupper (n + 1)).hom := by
      rw [finiteColumnTotalDegreeIso_comm K H hz b hupper n]
    _ = H.map ((K.dualResolutionTail p).d n (n + 1)) ≫
        H.map ((K.dualResolutionTailInclusion p).f (n + 1)) ≫
          (finiteColumnTotalDegreeIso K H hz b hupper (n + 1)).hom := by
      rw [← Category.assoc, ← Functor.map_comp,
        (K.dualResolutionTailInclusion p).comm n (n + 1), Functor.map_comp, Category.assoc]
    _ = _ := by
      rw [← finiteColumnTailDegreeIso_inclusion K H hz b hupper p (n + 1), ← Category.assoc]

/-- The original chosen product-tail comparison is an earned cochain isomorphism. -/
def finiteColumnProductTailIso (p : ℤ) :
    (H.mapHomologicalComplex (.up ℤ)).obj (K.dualResolutionTail p) ≅ KH.dualResolutionTail p :=
  HomologicalComplex.Hom.isoOfComponents (finiteColumnTailDegreeIso K H hz b hupper p)
    (fun i j hij => by
      have h : i + 1 = j := hij
      subst j
      exact finiteColumnTailDegreeIso_comm K H hz b hupper p i)

/-- The cochain isomorphisms retain the same native tail-to-total inclusion. -/
@[reassoc]
theorem finiteColumnProductTailIso_inclusion (p : ℤ) :
    (H.mapHomologicalComplex (.up ℤ)).map (K.dualResolutionTailInclusion p) ≫
        (finiteColumnProductTotalIso K H hz b hupper).hom =
      (finiteColumnProductTailIso K H hz b hupper p).hom ≫ KH.dualResolutionTailInclusion p := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (finiteColumnTailDegreeIso_inclusion K H hz b hupper p n).symm

/-- The comparison preserves every original nested-tail cutoff map. -/
@[reassoc]
theorem finiteColumnProductTailIso_cut (p s : ℤ) (hps : p ≤ s) :
    (H.mapHomologicalComplex (.up ℤ)).map (K.dualResolutionTailMap p s hps) ≫
        (finiteColumnProductTailIso K H hz b hupper p).hom =
      (finiteColumnProductTailIso K H hz b hupper s).hom ≫ KH.dualResolutionTailMap p s hps := by
  apply (cancel_mono (KH.dualResolutionTailInclusion p)).1
  simp only [Category.assoc]
  rw [← finiteColumnProductTailIso_inclusion K H hz b hupper p,
    KH.dualResolutionTailMap_inclusion p s hps,
    ← finiteColumnProductTailIso_inclusion K H hz b hupper s,
    ← Category.assoc, ← Functor.map_comp, K.dualResolutionTailMap_inclusion p s hps]

variable [PreservesFiniteColimits H]

/-- Exact target transport computes the homology of each original chosen product tail. -/
def finiteColumnProductTailHomologyIso (p n : ℤ) :
    H.obj ((K.dualResolutionTail p).homology n) ≅ (KH.dualResolutionTail p).homology n :=
  (((K.dualResolutionTail p).sc n).mapHomologyIso H).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℤ) n).mapIso
      (finiteColumnProductTailIso K H hz b hupper p)

/-- The physical homology diagram commutes with the original tail-to-total maps. -/
@[reassoc]
theorem finiteColumnProductTailHomologyIso_toTotal (p n : ℤ) :
    H.map (toTotal K p n) ≫ (finiteColumnProductTotalHomologyIso K H hz b hupper n).hom =
      (finiteColumnProductTailHomologyIso K H hz b hupper p n).hom ≫ toTotal KH p n := by
  have hnat : H.map (homologyMap (K.dualResolutionTailInclusion p) n) ≫
        ((K.oppositeTotalComplex.sc n).mapHomologyIso H).inv =
      (((K.dualResolutionTail p).sc n).mapHomologyIso H).inv ≫
        homologyMap ((H.mapHomologicalComplex (.up ℤ)).map (K.dualResolutionTailInclusion p)) n := by
    simpa only [HomologicalComplex.homologyMap] using
      CategoryTheory.ShortComplex.mapHomologyIso_inv_naturality
        ((HomologicalComplex.shortComplexFunctor D (.up ℤ) n).map (K.dualResolutionTailInclusion p)) H
  simp only [toTotal, finiteColumnProductTotalHomologyIso, finiteColumnProductTailHomologyIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, hnat, Category.assoc, ← homologyMap_comp,
    finiteColumnProductTailIso_inclusion K H hz b hupper p, homologyMap_comp]

end HomologicalComplex₂
