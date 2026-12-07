/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.FiniteCRTOrderStrata
import Mathlib.Data.Nat.GCD.BigOperators

/-! Finite Chinese remaindering of scalar order disks can be performed in blocks. Transport
along the equality of total moduli and the categorical rearrangement of the product make the
one-step and two-step isomorphisms equal. -/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj RingObj

namespace CategoryTheory.higherInfinitesimals

variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

/-- The modulus of a block is the product over its own labels. An empty block has modulus one. -/
abbrev crtBlockModulus (m : Sigma J → ℕ) (i : I) : ℕ := ∏ j : J i, m ⟨i, j⟩

/-- The product over all labels agrees with the product of block moduli. -/
theorem crtBlockModulus_prod (m : Sigma J → ℕ) :
    (∏ s, m s) = ∏ i, crtBlockModulus m i := Fintype.prod_sigma m

omit [Fintype I] in
/-- Disjoint blocks in a pairwise coprime family have pairwise coprime product moduli. -/
theorem crtBlockModulus_pairwise (m : Sigma J → ℕ)
    (hc : Pairwise fun s t ↦ (m s).Coprime (m t)) :
    Pairwise fun i j ↦ (crtBlockModulus m i).Coprime (crtBlockModulus m j) := by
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

variable (model : ∀ r : ℕ, RingObj (C := Type) (ZMod r))
variable (hm : letI := model; ∀ r (a b : ZMod r), μ[ZMod r] (a, b) = a * b)
variable (hz : letI := model; ∀ r (a : ZMod r), (0 : ZMod r ⟶ ZMod r) a = 0)

local notation "D[" a "," k "]" => higherInfinitesimals (ZMod a) k
local notation "coord" => higherInfinitesimals.ι
local notation "F[" m "," k "]" => (fun s ↦ D[m s,k])
local notation "Q[" m "," k "]" => (∏ᶜ F[m,k])

private abbrev crt {L : Type} [Fintype L] (a : L → ℕ)
    (h : Pairwise fun s t ↦ (a s).Coprime (a t)) (k : ℕ) :
    letI := model; D[∏ s, a s,k] ≅ Q[a,k] := by
  letI := model
  exact finiteCRTOrderIso a (hm _) (hz _) (fun s ↦ hm (a s)) (fun s ↦ hz (a s)) h k

private abbrev transport {a b : ℕ} (h : a = b) (k : ℕ) : letI := model; D[a,k] ≅ D[b,k] := by
  letI := model
  exact eqToIso (congrArg (fun r : ℕ ↦ D[r,k]) h)

private theorem transport_coord {a b : ℕ} (h : a = b) (k : ℕ) :
    letI := model
    ∀ x : D[a,k], coord (ZMod b) k ((transport model h k).hom x) =
      ZMod.castHom (h ▸ dvd_refl a : b ∣ a) (ZMod b) (coord (ZMod a) k x) := by
  let _ := model
  intro x
  subst b
  change coord (ZMod a) k x = ZMod.castHom (dvd_refl a) (ZMod a) (coord (ZMod a) k x)
  rw [ZMod.castHom_self]
  rfl

variable (m : Sigma J → ℕ) (hc : Pairwise fun s t ↦ (m s).Coprime (m t))

/-- The two-stage CRT first reduces to the block products, then reduces within each block
and rearranges the iterated categorical product to the product over the dependent sum. -/
@[no_expose] def groupedCRTOrderIso (k : ℕ) : letI := model; D[∏ s, m s,k] ≅ Q[m,k] := by
  letI := model
  exact transport model (crtBlockModulus_prod m) k ≪≫
    crt model hm hz (crtBlockModulus m) (crtBlockModulus_pairwise m hc) k ≪≫
    Limits.Pi.mapIso (fun i ↦ crt model hm hz (fun j : J i ↦ m ⟨i, j⟩) (withinBlock hc i) k) ≪≫
    Limits.piPiIso J (fun i j ↦ D[m ⟨i, j⟩,k])

/-- One-shot CRT and two-stage CRT are the same native disk isomorphism, including when
some blocks are empty. On each residue coordinate this is composition of reductions. -/
theorem finiteCRTOrderIso_eq_grouped (k : ℕ) :
    letI := model
    finiteCRTOrderIso m (hm _) (hz _) (fun s ↦ hm (m s)) (fun s ↦ hz (m s)) hc k =
      groupedCRTOrderIso model hm hz m hc k := by
  let _ := model
  apply Iso.ext
  apply Pi.hom_ext
  rintro ⟨i, j⟩
  let outer := crt model hm hz (crtBlockModulus m) (crtBlockModulus_pairwise m hc) k
  let inner := crt model hm hz (fun j : J i ↦ m ⟨i, j⟩) (withinBlock hc i) k
  let t := transport model (crtBlockModulus_prod m) k
  have hπ : (groupedCRTOrderIso model hm hz m hc k).hom ≫ Pi.π F[m,k] ⟨i, j⟩ =
      t.hom ≫ outer.hom ≫ Pi.π F[crtBlockModulus m,k] i ≫
        inner.hom ≫ Pi.π F[(fun j : J i ↦ m ⟨i, j⟩),k] j := by
    simp only [groupedCRTOrderIso, Iso.trans_hom, Category.assoc, Limits.piPiIso,
      Pi.lift_comp_π]
    rw [Limits.Pi.mapIso_hom_π_assoc]
  rw [hπ]
  apply ConcreteCategory.ext_apply
  intro x
  apply (mono_iff_injective (coord (ZMod (m ⟨i, j⟩)) k)).mp inferInstance
  let y := t.hom x
  let z := Pi.π F[crtBlockModulus m,k] i (outer.hom y)
  change coord (ZMod (m ⟨i, j⟩)) k (Pi.π F[m,k] ⟨i, j⟩ ((crt model hm hz m hc k).hom x)) =
    coord (ZMod (m ⟨i, j⟩)) k (Pi.π F[(fun j : J i ↦ m ⟨i, j⟩),k] j (inner.hom z))
  have h₁ := finiteCRTOrderIso_hom_coord m (hm _) (hz _) (fun s ↦ hm (m s))
    (fun s ↦ hz (m s)) hc k ⟨i, j⟩ x
  have h₂ := finiteCRTOrderIso_hom_coord (fun j : J i ↦ m ⟨i, j⟩) (hm _) (hz _)
    (fun j ↦ hm (m ⟨i, j⟩)) (fun j ↦ hz (m ⟨i, j⟩)) (withinBlock hc i) k j z
  have h₃ := finiteCRTOrderIso_hom_coord (crtBlockModulus m) (hm _) (hz _)
    (fun i ↦ hm (crtBlockModulus m i)) (fun i ↦ hz (crtBlockModulus m i))
    (crtBlockModulus_pairwise m hc) k i y
  change coord (ZMod (∏ j : J i, m ⟨i, j⟩)) k z = _ at h₃
  rw [h₁, h₂, h₃]
  dsimp only [y, t]
  rw [transport_coord model]
  simp only [← RingHom.comp_apply, ZMod.castHom_comp]

end CategoryTheory.higherInfinitesimals
