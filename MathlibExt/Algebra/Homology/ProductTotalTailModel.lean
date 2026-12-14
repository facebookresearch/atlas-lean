/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeTail
public import MathlibExt.Algebra.Homology.ResolutionProductTail

/-!
# The original resolution tails are the native prefix kernels

Both tail constructions retain the same chosen unop total. The original
resolution-tail degree fan lifts every map whose finite prefix is zero.
Its original ambient inclusion then identifies it with the native kernel
of the computed prefix projection. These isomorphisms preserve all actual
cutoff maps by uniqueness through the ambient inclusion.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The original tail inclusion retains each native original total projection. -/
@[reassoc (attr := simp)]
theorem productTotalTailInclusion_projection (p i r n : ℤ) (hin : i + r = n) :
    (M.dualResolutionTailInclusion p).f n ≫ productTotalProjection M i r n hin =
      M.dualResolutionTailDegreeProjection p i r n hin := by
  letI := M.hasTotal_resolutionTail p
  change ((total.map (M.resolutionTailProjection p) (.down ℤ)).f n).unop ≫
      (M.ιTotal (.down ℤ) i r n hin).unop =
    (((M.resolutionTailProjection p).f i).f r ≫
      (M.resolutionTail p).ιTotal (.down ℤ) i r n hin).unop
  rw [← CategoryTheory.unop_comp, ιTotal_map]

/-- The original limiting tail fan lifts the original total coordinates
at and above its cutoff. No chain-map section is asserted. -/
def productTotalTailDegreeLift (p n : ℤ) {Z : C} (f : Z ⟶ M.dualResolutionTotal.X n) :
    Z ⟶ (M.dualResolutionTail p).X n :=
  (M.dualResolutionTailDegreeFanIsLimit p n).lift
    (Fan.mk Z (fun k => f ≫ productTotalProjection M (n - (p + (k : ℤ)))
      (p + (k : ℤ)) n (by omega)))

/-- Every lifted tail coordinate is the literal original total coordinate. -/
@[reassoc (attr := simp)]
theorem productTotalTailDegreeLift_projection (p n : ℤ) {Z : C}
    (f : Z ⟶ M.dualResolutionTotal.X n) (k : ℕ) :
    productTotalTailDegreeLift M p n f ≫
        M.dualResolutionTailDegreeProjection p (n - (p + (k : ℤ))) (p + (k : ℤ)) n (by omega) =
      f ≫ productTotalProjection M (n - (p + (k : ℤ))) (p + (k : ℤ)) n (by omega) :=
  (M.dualResolutionTailDegreeFanIsLimit p n).fac _ (Discrete.mk k)

variable (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local instance productTotalModelFamily_hasProduct (n : ℤ) :
    HasProduct (productTotalNatFamily M n) :=
  productTotalNatHasProduct M hneg n

local notation "K" => M.dualResolutionTotal
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg

/-- The computed original prefix projection, using only its actual total coordinates. -/
def productTotalTailPrefixProjection (p : ℤ) :
    K ⟶ countableProductPrefix K X χ b a hr p.toNat :=
  countableProductPrefixProjection K X χ b a hr p.toNat

/-- The original resolution tail has zero original finite prefix. -/
@[reassoc (attr := simp)]
theorem productTotalTailInclusion_prefix (p : ℤ) :
    M.dualResolutionTailInclusion p ≫ productTotalTailPrefixProjection M hneg p = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  change (M.dualResolutionTailInclusion p).f n ≫
      ((χ n).hom ≫ Pi.finitePrefixProjection p.toNat (X n)) = 0
  apply Pi.hom_ext
  intro r
  simp only [Category.assoc, Pi.finitePrefixProjection, Pi.map'_comp_π,
    Category.comp_id, zero_comp, productTotalNatTermIso_hom_π, productTotalNatTermIso_hom_π_assoc]
  rw [productTotalNatProjection, productTotalTailInclusion_projection]
  exact M.dualResolutionTailDegreeProjection_eq_zero p (n - (r.val : ℤ)) (r.val : ℤ) n
    (by omega) (by omega)

/-- A zero original prefix makes the lifted original tail recover the whole input map. -/
theorem productTotalTailDegreeLift_inclusion (p n : ℤ) {Z : C}
    (f : Z ⟶ K.X n) (hf : f ≫ (productTotalTailPrefixProjection M hneg p).f n = 0) :
    productTotalTailDegreeLift M p n f ≫ (M.dualResolutionTailInclusion p).f n = f := by
  apply (cancel_mono (χ n).hom).1
  apply Pi.hom_ext
  intro r
  simp only [Category.assoc, productTotalNatTermIso_hom_π,
    productTotalNatTermIso_hom_π_assoc]
  rw [productTotalNatProjection, productTotalTailInclusion_projection]
  by_cases hpr : p ≤ (r : ℤ)
  · let k := ((r : ℤ) - p).toNat
    have hkr : p + (k : ℤ) = (r : ℤ) := by dsimp only [k]; omega
    simpa only [hkr] using productTotalTailDegreeLift_projection M p n f k
  · have hrp : (r : ℤ) < p := by omega
    rw [M.dualResolutionTailDegreeProjection_eq_zero p (n - (r : ℤ)) (r : ℤ) n
      (by omega) hrp, comp_zero]
    have hN : r < p.toNat := by omega
    have h := congrArg (fun t => t ≫ Pi.π (fun k : Fin p.toNat => X n k.val) ⟨r, hN⟩) hf
    have hz : f ≫ productTotalNatProjection M n r = 0 := by
      simpa only [productTotalTailPrefixProjection, countableProductPrefixProjection_f,
        Category.assoc, Pi.finitePrefixProjection, Pi.map'_comp_π, Category.comp_id,
        productTotalNatTermIso_hom_π, productTotalNatTermIso_hom_π_assoc, zero_comp] using h
    exact hz.symm

private theorem productTotalPrefix_zero_component {L : CochainComplex C ℤ}
    (p : ℤ) (f : L ⟶ K) (hf : f ≫ productTotalTailPrefixProjection M hneg p = 0) (n : ℤ) :
    f.f n ≫ (productTotalTailPrefixProjection M hneg p).f n = 0 := by
  simpa only [comp_f, zero_f] using congrArg (fun t => t.f n) hf

private instance productTotalTailInclusion_f_mono (p n : ℤ) :
    Mono ((M.dualResolutionTailInclusion p).f n) :=
  inferInstanceAs (Mono ((HomologicalComplex.eval C (.up ℤ) n).map
    (M.dualResolutionTailInclusion p)))

/-- The actual degreewise lifted coordinates form a cochain lift
through the original resolution tail, forced by the ambient inclusion. -/
def productTotalTailLift {L : CochainComplex C ℤ} (p : ℤ) (f : L ⟶ K)
    (hf : f ≫ productTotalTailPrefixProjection M hneg p = 0) : L ⟶ M.dualResolutionTail p where
  f n := productTotalTailDegreeLift M p n (f.f n)
  comm' n n' _ := by
    let μ := M.dualResolutionTailInclusion p
    have hn := productTotalPrefix_zero_component M hneg p f hf n
    have hn' := productTotalPrefix_zero_component M hneg p f hf n'
    apply (cancel_mono (μ.f n')).1
    calc
      _ = f.f n ≫ K.d n n' := by
        rw [Category.assoc, ← μ.comm, ← Category.assoc,
          productTotalTailDegreeLift_inclusion M hneg p n (f.f n) hn]
      _ = L.d n n' ≫ f.f n' := f.comm n n'
      _ = _ := by
        rw [Category.assoc, productTotalTailDegreeLift_inclusion M hneg p n' (f.f n') hn']

/-- The computed cochain lift recovers the original ambient map. -/
@[reassoc (attr := simp)]
theorem productTotalTailLift_inclusion {L : CochainComplex C ℤ} (p : ℤ) (f : L ⟶ K)
    (hf : f ≫ productTotalTailPrefixProjection M hneg p = 0) :
    productTotalTailLift M hneg p f hf ≫ M.dualResolutionTailInclusion p = f := by
  apply HomologicalComplex.hom_ext
  intro n
  exact productTotalTailDegreeLift_inclusion M hneg p n (f.f n)
    (productTotalPrefix_zero_component M hneg p f hf n)

/-- The original tail inclusion is the native kernel of the computed original prefix. -/
def productTotalTailPrefixIsKernel (p : ℤ) :
    IsLimit (KernelFork.ofι (M.dualResolutionTailInclusion p)
      (productTotalTailInclusion_prefix M hneg p)) := by
  refine KernelFork.IsLimit.ofι' _ (productTotalTailInclusion_prefix M hneg p) ?_
  intro L f hf
  exact ⟨productTotalTailLift M hneg p f hf, productTotalTailLift_inclusion M hneg p f hf⟩

/-- The two actual tail models are isomorphic through their original ambient inclusions. -/
def productTotalTailModelIso (p : ℤ) :
    M.dualResolutionTail p ≅ (productTotalNativeTailFunctor M hneg).obj (p : OrderDual ℤ) :=
  IsLimit.conePointUniqueUpToIso (productTotalTailPrefixIsKernel M hneg p)
    (kernelIsKernel (productTotalTailPrefixProjection M hneg p))

/-- The actual model comparison preserves the original ambient cochain inclusion. -/
@[reassoc (attr := simp)]
theorem productTotalTailModelIso_hom_ι (p : ℤ) :
    (productTotalTailModelIso M hneg p).hom ≫ kernel.ι (productTotalTailPrefixProjection M hneg p) =
      M.dualResolutionTailInclusion p :=
  IsLimit.conePointUniqueUpToIso_hom_comp (productTotalTailPrefixIsKernel M hneg p)
    (kernelIsKernel (productTotalTailPrefixProjection M hneg p)) WalkingParallelPair.zero

/-- The original native kernel-tail map retains its original ambient inclusion. -/
@[reassoc (attr := simp)]
theorem productTotalNativeTailFunctor_map_ι (p s : ℤ) (hps : p ≤ s) :
    (productTotalNativeTailFunctor M hneg).map
        (homOfLE (show (s : OrderDual ℤ) ≤ (p : OrderDual ℤ) from hps)) ≫
        kernel.ι (productTotalTailPrefixProjection M hneg p) =
      kernel.ι (productTotalTailPrefixProjection M hneg s) := by
  simpa only [productTotalNativeTailFunctor, countableProductTailFunctor,
    productTotalTailPrefixProjection] using
    countableProductTailMap_ι K X χ b a hr p.toNat s.toNat (by omega)

/-- All original cutoff maps commute with the computed tail-model isomorphisms. -/
@[reassoc]
theorem productTotalTailModelIso_naturality (p s : ℤ) (hps : p ≤ s) :
    M.dualResolutionTailMap p s hps ≫ (productTotalTailModelIso M hneg p).hom =
      (productTotalTailModelIso M hneg s).hom ≫
        (productTotalNativeTailFunctor M hneg).map
          (homOfLE (show (s : OrderDual ℤ) ≤ (p : OrderDual ℤ) from hps)) := by
  apply (cancel_mono (kernel.ι (productTotalTailPrefixProjection M hneg p))).1
  simp only [Category.assoc, productTotalTailModelIso_hom_ι,
    productTotalTailModelIso_hom_ι_assoc, productTotalNativeTailFunctor_map_ι,
    dualResolutionTailMap_inclusion]

end HomologicalComplex₂
