/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarHomologyMaps
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# The native scalar-extension map on homology endomorphism rings

The actual earned comparison gives a ring homomorphism between the
endomorphism rings of original and extended native homology. It sends
an original endomorphism with a chain representative to that actual
extended homology map. An original scalar becomes its image under the
scalar ring homomorphism.

This ring homomorphism is not asserted to be injective. For example,
extension along the nonflat integral reduction kills multiplication
by two while preserving the identity of nonzero free homology.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  (f : R →+* S) (K : ChainComplex (ModuleCat.{max u v w} R) ℕ)
  (hX : ∀ n : ℕ, Module.Flat R (K.X n))
  (hH : ∀ n : ℕ, Module.Flat R (K.homology n))

/-- The actual scalar-extension homomorphism of native homology endomorphism rings. -/
def scalarEndomorphismRingHom (n : ℕ) :
    Module.End R (K.homology n) →+* Module.End S (((extension f).obj K).homology n) where
  toFun g := (scalarHomologyMap f K K hX hH hX hH n (ModuleCat.ofHom g)).hom
  map_zero' := by
    exact congrArg (fun h => h.hom) (scalarHomologyMap_zero f K K hX hH hX hH n)
  map_one' := by
    exact congrArg (fun h => h.hom) (scalarHomologyMap_id f hX hH n)
  map_add' g h := by
    exact congrArg (fun k => k.hom)
      (scalarHomologyMap_add f K K hX hH hX hH n (ModuleCat.ofHom g) (ModuleCat.ofHom h))
  map_mul' g h := by
    have q := scalarHomologyMap_comp f hX hH hX hH hX hH n
      (ModuleCat.ofHom h) (ModuleCat.ofHom g)
    exact congrArg (fun k => k.hom) q

/-- The actual map is the canonical S-linear comparison conjugate of native extension. -/
theorem scalarEndomorphismRingHom_apply (n : ℕ) (g : Module.End R (K.homology n)) :
    scalarEndomorphismRingHom f K hX hH n g =
      ((scalarExtensionHomologyIso f K hX hH n).hom ≫
        (ModuleCat.extendScalars f).map (ModuleCat.ofHom g) ≫
          (scalarExtensionHomologyIso f K hX hH n).inv).hom := rfl

/-- Original scalar endomorphisms become the actual target scalar endomorphisms. -/
theorem scalarEndomorphismRingHom_smul_one (n : ℕ) (r : R) :
    scalarEndomorphismRingHom f K hX hH n (r • (1 : Module.End R (K.homology n))) =
      f r • (1 : Module.End S (((extension f).obj K).homology n)) := by
  have q := scalarHomologyMap_smul f K K hX hH hX hH n r (𝟙 (K.homology n))
  rw [scalarHomologyMap_id] at q
  exact congrArg (fun k => k.hom) q

/-- A native chain endomorphism is sent to its actual extended native homology map. -/
theorem scalarEndomorphismRingHom_homologyMap (g : K ⟶ K) (n : ℕ) :
    scalarEndomorphismRingHom f K hX hH n (homologyMap g n).hom =
      (homologyMap ((extension f).map g) n).hom :=
  congrArg (fun k => k.hom) (scalarHomologyMap_homologyMap f K K hX hH hX hH g n)

end HomologicalComplex.ScalarBaseChange
