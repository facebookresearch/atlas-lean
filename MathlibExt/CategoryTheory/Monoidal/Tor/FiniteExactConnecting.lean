/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse

/-!
# Monic Tor connecting maps and naturality on classes

Let `0 → A → B → C → 0` be a short exact sequence over a commutative ring. If the
preceding Tor group of `B` vanishes, the native connecting homomorphism is monic.
Consequently, a Tor class is zero if and only if its connecting image is zero.

The coefficient and sequence naturality equations are also expressed on individual
classes. Both resolved-variable and symmetry-transported first-variable connecting
maps use the existing native exact windows. The scalar universe and the module lift
height are independent.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.UniverseTensor

universe u v

namespace ModuleCat.UniverseTensor

variable (R : Type u) [CommRing R]

/-- For `0 → A → B → C → 0`, vanishing of `Tor_{q+1}(M,B)` makes the native
connecting homomorphism `Tor_{q+1}(M,C) → Tor_q(M,A)` monic. -/
theorem nativeTorConnecting_mono_of_isZero (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (h₂ : IsZero (((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₂)) :
    Mono (nativeTorConnecting R M S hS q) := by
  let W := nativeTorLongExactWindow R M S hS q
  let hW := nativeTorLongExactWindow_exact R M S hS q
  let Q := W.sc' hW.toIsComplex 1 2 3 (by decide) (by decide) (by decide)
  have hQ : Q.Exact := hW.exact' 1 2 3 (by decide) (by decide) (by decide)
  exact (Q.exact_iff_mono (h₂.eq_of_src _ _)).mp hQ

/-- For `0 → A → B → C → 0`, vanishing of `Tor_{q+1}(B,N)` makes the native
first-variable connecting homomorphism `Tor_{q+1}(C,N) → Tor_q(A,N)` monic. -/
theorem nativeTorConnectingFirst_mono_of_isZero (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (h₂ : IsZero (((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₂).obj N)) :
    Mono (nativeTorConnectingFirst R N S hS q) := by
  let W := nativeTorLongExactWindowFirst R N S hS q
  let hW := nativeTorLongExactWindowFirst_exact R N S hS q
  let Q := W.sc' hW.toIsComplex 1 2 3 (by decide) (by decide) (by decide)
  have hQ : Q.Exact := hW.exact' 1 2 3 (by decide) (by decide) (by decide)
  exact (Q.exact_iff_mono (h₂.eq_of_src _ _)).mp hQ

/-- The native connecting map is injective on module elements when the preceding
middle Tor group vanishes. -/
theorem nativeTorConnecting_injective_of_isZero (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (h₂ : IsZero (((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₂)) :
    Function.Injective (nativeTorConnecting R M S hS q).hom := by
  letI := nativeTorConnecting_mono_of_isZero R M S hS q h₂
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- The native first-variable connecting map is injective on module elements when
the preceding middle Tor group vanishes. -/
theorem nativeTorConnectingFirst_injective_of_isZero (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (h₂ : IsZero (((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₂).obj N)) :
    Function.Injective (nativeTorConnectingFirst R N S hS q).hom := by
  letI := nativeTorConnectingFirst_mono_of_isZero R N S hS q h₂
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- Under vanishing of `Tor_{q+1}(M,B)`, the connecting image of a class is zero
exactly when that class is zero. -/
theorem nativeTorConnecting_apply_eq_zero_iff (M : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (h₂ : IsZero (((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₂))
    (x : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₃) :
    (nativeTorConnecting R M S hS q).hom x = 0 ↔ x = 0 := by
  let δ := nativeTorConnecting R M S hS q
  have hi : Function.Injective δ.hom :=
    nativeTorConnecting_injective_of_isZero R M S hS q h₂
  constructor
  · intro h
    apply hi
    change δ.hom x = δ.hom 0
    rw [map_zero]
    exact h
  · intro h
    rw [h, map_zero]

/-- Under vanishing of `Tor_{q+1}(B,N)`, the first-variable connecting image of a
class is zero exactly when that class is zero. -/
theorem nativeTorConnectingFirst_apply_eq_zero_iff (N : ModuleCat.{max u v} R)
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (h₂ : IsZero (((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₂).obj N))
    (x : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₃).obj N) :
    (nativeTorConnectingFirst R N S hS q).hom x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact nativeTorConnectingFirst_injective_of_isZero R N S hS q h₂
      (h.trans (nativeTorConnectingFirst R N S hS q).hom.map_zero.symm)
  · intro h
    rw [h, map_zero]

/-- Applying a coefficient map to a class before the native connecting map gives
the same element as applying the lower-degree coefficient map to its boundary. -/
theorem nativeTorConnecting_naturality_coefficient_apply
    {M M' : ModuleCat.{max u v} R} (f : M ⟶ M')
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (x : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₃) :
    (nativeTorConnecting R M' S hS q).hom
        ((((Tor (ModuleCat.{max u v} R) (q + 1)).map f).app S.X₃).hom x) =
      (((Tor (ModuleCat.{max u v} R) q).map f).app S.X₁).hom
        ((nativeTorConnecting R M S hS q).hom x) := by
  exact congrArg
    (fun k : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₃ ⟶
      ((Tor (ModuleCat.{max u v} R) q).obj M').obj S.X₁ => k.hom x)
    (nativeTorConnecting_naturality_coefficient R f S hS q)

/-- First-variable connecting maps satisfy coefficient naturality on each class,
with the second coefficient map used in both Tor degrees. -/
theorem nativeTorConnectingFirst_naturality_coefficient_apply
    {N N' : ModuleCat.{max u v} R} (g : N ⟶ N')
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (x : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₃).obj N) :
    (nativeTorConnectingFirst R N' S hS q).hom
        ((((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₃).map g).hom x) =
      (((Tor (ModuleCat.{max u v} R) q).obj S.X₁).map g).hom
        ((nativeTorConnectingFirst R N S hS q).hom x) := by
  exact congrArg
    (fun k : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₃).obj N ⟶
      ((Tor (ModuleCat.{max u v} R) q).obj S.X₁).obj N' => k.hom x)
    (nativeTorConnectingFirst_naturality_coefficient R g S hS q)

/-- For a morphism of short exact sequences, the connecting image of the mapped
right-end class is the image of its original boundary under the left-end map. -/
theorem nativeTorConnecting_naturality_sequence_apply (M : ModuleCat.{max u v} R)
    {S S' : ShortComplex (ModuleCat.{max u v} R)} (f : S ⟶ S')
    (hS : S.ShortExact) (hS' : S'.ShortExact) (q : ℕ)
    (x : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₃) :
    (nativeTorConnecting R M S' hS' q).hom
        ((((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).map f.τ₃).hom x) =
      (((Tor (ModuleCat.{max u v} R) q).obj M).map f.τ₁).hom
        ((nativeTorConnecting R M S hS q).hom x) := by
  exact congrArg
    (fun k : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₃ ⟶
      ((Tor (ModuleCat.{max u v} R) q).obj M).obj S'.X₁ => k.hom x)
    (nativeTorConnecting_naturality_sequence R M f hS hS' q)

/-- The symmetry-transported first-variable connecting maps satisfy sequence
naturality on each Tor class. -/
theorem nativeTorConnectingFirst_naturality_sequence_apply (N : ModuleCat.{max u v} R)
    {S S' : ShortComplex (ModuleCat.{max u v} R)} (f : S ⟶ S')
    (hS : S.ShortExact) (hS' : S'.ShortExact) (q : ℕ)
    (x : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₃).obj N) :
    (nativeTorConnectingFirst R N S' hS' q).hom
        ((((Tor (ModuleCat.{max u v} R) (q + 1)).map f.τ₃).app N).hom x) =
      (((Tor (ModuleCat.{max u v} R) q).map f.τ₁).app N).hom
        ((nativeTorConnectingFirst R N S hS q).hom x) := by
  exact congrArg
    (fun k : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₃).obj N ⟶
      ((Tor (ModuleCat.{max u v} R) q).obj S'.X₁).obj N => k.hom x)
    (nativeTorConnectingFirst_naturality_sequence R N f hS hS' q)

/-- If the preceding middle Tor group vanishes for the target coefficient, a mapped
boundary is nonzero exactly when the corresponding mapped Tor class is nonzero. -/
theorem nativeTorConnecting_coefficient_image_ne_zero_iff
    {M M' : ModuleCat.{max u v} R} (f : M ⟶ M')
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (h₂' : IsZero (((Tor (ModuleCat.{max u v} R) (q + 1)).obj M').obj S.X₂))
    (x : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj M).obj S.X₃) :
    (((Tor (ModuleCat.{max u v} R) q).map f).app S.X₁).hom
        ((nativeTorConnecting R M S hS q).hom x) ≠ 0 ↔
      (((Tor (ModuleCat.{max u v} R) (q + 1)).map f).app S.X₃).hom x ≠ 0 := by
  rw [← nativeTorConnecting_naturality_coefficient_apply R f S hS q x]
  exact not_congr (nativeTorConnecting_apply_eq_zero_iff R M' S hS q h₂' _)

/-- The same nonzero-class criterion holds for coefficient maps in the second
variable and the native first-variable connecting homomorphism. -/
theorem nativeTorConnectingFirst_coefficient_image_ne_zero_iff
    {N N' : ModuleCat.{max u v} R} (g : N ⟶ N')
    (S : ShortComplex (ModuleCat.{max u v} R)) (hS : S.ShortExact) (q : ℕ)
    (h₂' : IsZero (((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₂).obj N'))
    (x : ((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₃).obj N) :
    (((Tor (ModuleCat.{max u v} R) q).obj S.X₁).map g).hom
        ((nativeTorConnectingFirst R N S hS q).hom x) ≠ 0 ↔
      (((Tor (ModuleCat.{max u v} R) (q + 1)).obj S.X₃).map g).hom x ≠ 0 := by
  rw [← nativeTorConnectingFirst_naturality_coefficient_apply R g S hS q x]
  exact not_congr (nativeTorConnectingFirst_apply_eq_zero_iff R N' S hS q h₂' _)

end ModuleCat.UniverseTensor
