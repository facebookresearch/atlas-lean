/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteCRT
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Dependent block grouping of higher-tuple Chinese remaindering

Reduction to each factor can be performed directly or through the product modulus of its
block. The comparison is the original higher-tuple CRT at both stages, with the native
categorical product over the dependent sum. Since the isomorphisms themselves agree,
the reconstruction maps also agree on the loci defined by all word equations.
-/

@[expose] public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

/-- The CRT modulus of a block is the product of its factor moduli, including `1` for an
empty block. -/
abbrev finiteCRTBlockModulus (m : Sigma J → ℕ) (i : I) : ℕ := ∏ j : J i, m ⟨i, j⟩

omit [Fintype I] in
/-- Pairwise coprimality on the original dependent labels implies pairwise coprimality of
the block product moduli. -/
theorem finiteCRTBlockCoprime (m : Sigma J → ℕ) (hc : Pairwise fun s t ↦ (m s).Coprime (m t)) :
    Pairwise fun i j ↦ (finiteCRTBlockModulus m i).Coprime (finiteCRTBlockModulus m j) := by
  intro i j hij
  apply Nat.coprime_fintype_prod_left_iff.mpr
  intro a
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro b
  exact hc (fun e ↦ hij (congrArg Sigma.fst e))

omit [Fintype I] [∀ i, Fintype (J i)] in
private theorem withinBlock {m : Sigma J → ℕ} (hc : Pairwise fun s t ↦ (m s).Coprime (m t))
    (i : I) : Pairwise fun a b : J i ↦ (m ⟨i, a⟩).Coprime (m ⟨i, b⟩) :=
  fun _ _ hab ↦ hc (fun h ↦ hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2))

variable (model : ∀ q : ℕ, CommRingObj (C := Type) (ZMod q))

local notation "D[" a "," k "," r "]" => higherInfinitesimalsTuple (ZMod a) k r
local notation "F[" m "," k "," r "]" => (fun s ↦ D[m s,k,r])
local notation "red[" m "," i "]" =>
  (↾(ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))) :
    ZMod (∏ j, m j) ⟶ ZMod (m i))

private abbrev transport {a b : ℕ} (h : a = b) (k r : ℕ) : letI := model; D[a,k,r] ≅ D[b,k,r] := by
  letI := model
  exact eqToIso (congrArg (fun q : ℕ ↦ D[q,k,r]) h)

private theorem transport_coord {a b : ℕ} (h : a = b) (k r : ℕ) (j : Fin r) :
    letI := model
    ∀ x : D[a,k,r], coord (ZMod b) k r j ((transport model h k r).hom x) =
      ZMod.castHom (h ▸ dvd_refl a : b ∣ a) (ZMod b) (coord (ZMod a) k r j x) := by
  let _ := model
  intro x
  subst b
  change coord (ZMod a) k r j x = ZMod.castHom (dvd_refl a) (ZMod a) (coord (ZMod a) k r j x)
  rw [ZMod.castHom_self]
  rfl

variable (m : Sigma J → ℕ) (hc : Pairwise fun s t ↦ (m s).Coprime (m t))
  (flatRing : letI := model; ∀ s, IsRingHom red[m,s])
  (blockRing : letI := model; ∀ i, IsRingHom red[finiteCRTBlockModulus m,i])
  (innerRing : letI := model; ∀ i (j : J i), IsRingHom red[(fun q : J i ↦ m ⟨i, q⟩),j])

/-- Apply the higher-tuple CRT first to the block product moduli, then within each block,
and flatten the result by the categorical product isomorphism over the dependent sum. -/
@[no_expose] def groupedCRTHigherTupleIso (k r : ℕ) :
    letI := model; D[∏ s, m s,k,r] ≅ ∏ᶜ F[m,k,r] := by
  letI := model
  letI := blockRing
  letI := innerRing
  exact transport model (Fintype.prod_sigma m) k r ≪≫
    finiteCRTHigherTupleIso (finiteCRTBlockModulus m) (finiteCRTBlockCoprime m hc) k r ≪≫
    Pi.mapIso (fun i ↦ finiteCRTHigherTupleIso (fun j : J i ↦ m ⟨i, j⟩) (withinBlock hc i) k r) ≪≫
    piPiIso J (fun i j ↦ D[m ⟨i, j⟩,k,r])

/-- The one-shot and two-stage CRT are equal as isomorphisms of the actual higher-tuple loci.
On each factor and each tuple coordinate, the two successive reductions equal direct
reduction. No nonemptiness of the blocks is required. -/
theorem finiteCRTHigherTupleIso_eq_grouped (k r : ℕ) :
    letI := model
    letI := flatRing
    finiteCRTHigherTupleIso m hc k r =
      groupedCRTHigherTupleIso model m hc blockRing innerRing k r := by
  let _ := model
  let _ := flatRing
  let _ := blockRing
  let _ := innerRing
  apply Iso.ext
  apply Pi.hom_ext
  rintro ⟨i, j⟩
  let outer := finiteCRTHigherTupleIso (finiteCRTBlockModulus m) (finiteCRTBlockCoprime m hc) k r
  let inner := finiteCRTHigherTupleIso (fun j : J i ↦ m ⟨i, j⟩) (withinBlock hc i) k r
  let t := transport model (Fintype.prod_sigma m) k r
  have hp : (groupedCRTHigherTupleIso model m hc blockRing innerRing k r).hom ≫
      Pi.π F[m,k,r] ⟨i, j⟩ =
      t.hom ≫ outer.hom ≫ Pi.π F[finiteCRTBlockModulus m,k,r] i ≫
        inner.hom ≫ Pi.π F[(fun q : J i ↦ m ⟨i, q⟩),k,r] j := by
    simp only [groupedCRTHigherTupleIso, Iso.trans_hom, Category.assoc, piPiIso, Pi.lift_comp_π]
    rw [Pi.mapIso_hom_π_assoc]
  rw [hp]
  apply hom_ext (ZMod (m ⟨i, j⟩)) k r
  intro v
  apply ConcreteCategory.ext_apply
  intro x
  let y := t.hom x
  let z := Pi.π F[finiteCRTBlockModulus m,k,r] i (outer.hom y)
  change coord (ZMod (m ⟨i, j⟩)) k r v
      (Pi.π F[m,k,r] ⟨i, j⟩ ((finiteCRTHigherTupleIso m hc k r).hom x)) =
    coord (ZMod (m ⟨i, j⟩)) k r v (Pi.π F[(fun q : J i ↦ m ⟨i, q⟩),k,r] j (inner.hom z))
  have h₁ := finiteCRTHigherTupleIso_hom_coord m hc k r ⟨i, j⟩ v x
  have h₂ := finiteCRTHigherTupleIso_hom_coord (fun q : J i ↦ m ⟨i, q⟩) (withinBlock hc i) k r j v z
  have h₃ := finiteCRTHigherTupleIso_hom_coord (finiteCRTBlockModulus m)
    (finiteCRTBlockCoprime m hc) k r i v y
  change coord (ZMod (∏ j : J i, m ⟨i, j⟩)) k r v z = _ at h₃
  rw [h₁, h₂, h₃]
  dsimp only [y, t]
  rw [transport_coord]
  simp only [← RingHom.comp_apply, ZMod.castHom_comp]

end CategoryTheory.higherInfinitesimalsTuple
