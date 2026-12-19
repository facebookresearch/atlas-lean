/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.Basic
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Nilradical reduction commutes with localization

For any submonoid `M` of a commutative algebra `A`, reduction of a localization at `M`
is isomorphic to localization of `A / nilradical A` at the image of `M`. The comparison
sends a fraction to the fraction of the residue classes. Its kernel before reduction is
exactly the nilradical of the localization.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace CommAlgCat

universe u v w t

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]

local notation "q" => Ideal.Quotient.mk (nilradical A)

variable (M : Submonoid A)
variable (S : Type w) [CommRing S] [Algebra R S] [Algebra A S]
  [IsScalarTower R A S] [IsLocalization M S]
variable (T : Type t) [CommRing T] [Algebra R T] [Algebra (A ⧸ nilradical A) T]
  [IsScalarTower R (A ⧸ nilradical A) T]
  [IsLocalization (M.map (Ideal.Quotient.mk (nilradical A))) T]

/-- The algebra map between the localizations induced by the quotient of the base algebra
by its nilradical. The denominators in `T` are the images of `M` under that quotient. -/
def localizationReductionMap : S →ₐ[R] T := by
  let h : M ≤ (M.map q).comap q := fun _ hx ↦ Submonoid.mem_map_of_mem q hx
  let f : S →+* T := IsLocalization.map T q h
  refine { f with commutes' := fun r ↦ ?_ }
  calc
    f (algebraMap R S r) = f (algebraMap A S (algebraMap R A r)) :=
      congrArg f (IsScalarTower.algebraMap_apply R A S r)
    _ = algebraMap (A ⧸ nilradical A) T (q (algebraMap R A r)) :=
      IsLocalization.map_eq h _
    _ = algebraMap R T r := (IsScalarTower.algebraMap_apply R (A ⧸ nilradical A) T r).symm

/-- The localization map induced by reduction takes `a/m` to `[a]/[m]`. -/
theorem localizationReductionMap_mk' (a : A) (m : M) :
    localizationReductionMap (R := R) M S T (IsLocalization.mk' S a m) =
      IsLocalization.mk' T (q a) ⟨q m, Submonoid.mem_map_of_mem q m.2⟩ :=
  IsLocalization.map_mk' _ a m

/-- The map from the localization to the localization of the reduction has kernel equal
to the nilradical of the original localization. -/
theorem ker_localizationReductionMap :
    RingHom.ker (localizationReductionMap (R := R) M S T).toRingHom = nilradical S := by
  have : IsReduced (A ⧸ nilradical A) :=
    isReduced_reduction (CommAlgCat.of R A)
  let e := IsLocalization.algEquiv (M.map q) T (Localization (M.map q))
  have : IsReduced T := isReduced_of_injective e.toRingEquiv e.injective
  ext z
  rw [RingHom.mem_ker, mem_nilradical]
  constructor
  · obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (M := M) (S := S) z
    intro hz
    change localizationReductionMap (R := R) M S T (IsLocalization.mk' S a m) = 0 at hz
    rw [localizationReductionMap_mk', IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨⟨d, hd⟩, hzero⟩ := hz
    obtain ⟨c, hc, rfl⟩ := hd
    have hab : q (c * a) = 0 := (map_mul q c a).trans hzero
    obtain ⟨n, hn⟩ := mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hab)
    refine ⟨n, ?_⟩
    rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_zero_iff]
    exact ⟨(⟨c, hc⟩ : M) ^ n, (mul_pow c a n).symm.trans hn⟩
  · intro hz
    exact IsReduced.eq_zero _ (hz.map (localizationReductionMap (R := R) M S T))

/-- Every fraction in the localization of the reduction lifts to a fraction in the original
localization: choose a representative of its numerator and a preimage of its denominator. -/
theorem localizationReductionMap_surjective :
    Function.Surjective (localizationReductionMap (R := R) M S T) := by
  intro z
  obtain ⟨⟨a, ⟨m, hm⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (M := M.map q) (S := T) z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨d, hd, rfl⟩ := hm
  exact ⟨IsLocalization.mk' S b ⟨d, hd⟩, localizationReductionMap_mk' M S T b ⟨d, hd⟩⟩

/-- Reduction of `S`, a localization of `A` at `M`, is isomorphic as an `R`-algebra to `T`,
a localization of the reduction of `A` at the image of `M`. The underlying map is induced
by the same base quotient and localization maps. -/
def reductionLocalizationEquiv : (S ⧸ nilradical S) ≃ₐ[R] T :=
  (Ideal.quotientEquivAlgOfEq R (ker_localizationReductionMap (R := R) M S T).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (localizationReductionMap_surjective (R := R) M S T))

/-- On the residue class of a fraction, the equivalence takes `[a/m]` to `[a]/[m]`. -/
theorem reductionLocalizationEquiv_mk' (a : A) (m : M) :
    reductionLocalizationEquiv (R := R) M S T
        (Ideal.Quotient.mk (nilradical S) (IsLocalization.mk' S a m)) =
      IsLocalization.mk' T (q a) ⟨q m, Submonoid.mem_map_of_mem q m.2⟩ := by
  exact (show reductionLocalizationEquiv (R := R) M S T
      (Ideal.Quotient.mk (nilradical S) (IsLocalization.mk' S a m)) =
      localizationReductionMap (R := R) M S T (IsLocalization.mk' S a m) from rfl).trans
    (localizationReductionMap_mk' M S T a m)

/-- The inverse sends a fraction of residue classes `[a]/[m]` to the residue class of `a/m`. -/
theorem reductionLocalizationEquiv_symm_mk' (a : A) (m : M) :
    (reductionLocalizationEquiv (R := R) M S T).symm
        (IsLocalization.mk' T (q a) ⟨q m, Submonoid.mem_map_of_mem q m.2⟩) =
      Ideal.Quotient.mk (nilradical S) (IsLocalization.mk' S a m) := by
  rw [← reductionLocalizationEquiv_mk' (R := R) M S T a m, AlgEquiv.symm_apply_apply]

end CommAlgCat
