/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.StrictThreeCategory.HomStrict
public import MathlibExt.CategoryTheory.StrictThreeCategory.Transport.CompThreeZero

/-!
# Transport bridges for strict 3-categories

These lemmas connect the raw dependent transports of `StrictThreeData` with the `eqToHom`
conjugations used by bicategory and Gray-category component interfaces. They consolidate patterns
that otherwise recur in strict-to-weak constructions.

Raw zero-composition cast lemmas live in `Transport.CompThreeZero`, which imports only `Basic`;
raw consumers can use that leaf without importing this strict-to-weak hom bridge.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

universe u v w x

variable (C : StrictThreeCategory.{u, v, w, x})

/-- A 2-cell is heterogeneously equal to its boundary transport. -/
theorem castTwo_heq {a b : C.Obj} {f f' g g' : C.One a b}
    (hf : f = f') (hg : g = g') (α : C.Two f g) :
    HEq α (C.castTwo hf hg α) := by
  cases hf
  cases hg
  rfl

/-- A 3-cell is heterogeneously equal to its boundary transport. -/
theorem castThree_heq {a b : C.Obj} {f g : C.One a b}
    {α α' β β' : C.Two f g} (hα : α = α') (hβ : β = β')
    (Γ : C.Three α β) :
    HEq Γ (C.castThree hα hβ Γ) := by
  cases hα
  cases hβ
  rfl

/-- A 3-cell is heterogeneously equal to its two-layer boundary transport. -/
theorem castThreeOver_heq {a b : C.Obj} {f f' g g' : C.One a b}
    (hf : f = f') (hg : g = g') {α β : C.Two f g}
    (Γ : C.Three α β) :
    HEq Γ (C.castThreeOver hf hg Γ) := by
  cases hf
  cases hg
  rfl

/-- `castThree` is conjugation by equality-induced 3-cells. -/
theorem castThree_eqToHom {a b : C.Obj} {f g : C.One a b}
    {α α' β β' : C.Two f g} (hα : α = α') (hβ : β = β')
    (Γ : C.Three α β) :
    C.castThree hα hβ Γ = eqToHom hα.symm ≫ Γ ≫ eqToHom hβ := by
  cases hα
  cases hβ
  simp

/-- Post-composing a 3-cell with an equality-induced cell is target transport. -/
theorem comp_eqToHom_castThree {a b : C.Obj} {f g : C.One a b}
    {α β γ : C.Two f g} (Γ : C.Three α β) (h : β = γ) :
    Γ ≫ eqToHom h = C.castThree rfl h Γ := by
  cases h
  exact C.threeTwoIdRight Γ

/-- Pre-composing a 3-cell with an equality-induced cell is source transport. -/
theorem eqToHom_comp_castThree {a b : C.Obj} {f g : C.One a b}
    {α β γ : C.Two f g} (h : α = β) (Γ : C.Three β γ) :
    eqToHom h ≫ Γ = C.castThree h.symm rfl Γ := by
  cases h
  exact C.threeTwoIdLeft Γ

/-- Horizontal 1-composition of equality-induced 3-cells is equality-induced. -/
theorem compThreeOne_eqToHom {a b : C.Obj} {f g h : C.One a b}
    {α₁ β₁ : C.Two f g} {α₂ β₂ : C.Two g h}
    (k₁ : α₁ = β₁) (k₂ : α₂ = β₂) :
    C.compThreeOne (eqToHom k₁) (eqToHom k₂) =
      eqToHom (congrArg₂ (fun p q => C.compTwoOne p q) k₁ k₂) := by
  cases k₁
  cases k₂
  exact C.threeOneId _ _

/-- 0-composition of equality-induced 3-cells is equality-induced. -/
theorem compThreeZero_eqToHom {a b c : C.Obj}
    {f f' : C.One a b} {g g' : C.One b c}
    {α α' : C.Two f f'} {β β' : C.Two g g'}
    (h₁ : α = α') (h₂ : β = β') :
    C.compThreeZero (eqToHom h₁) (eqToHom h₂) =
      eqToHom (congrArg₂ (fun p q => C.compTwoZero p q) h₁ h₂) := by
  cases h₁
  cases h₂
  exact C.threeZeroId _ _

/-- Convert a strict `castThree` equality into its homogeneous `eqToHom` naturality square. -/
theorem eqToHom_naturality_of_castThree {a b : C.Obj}
    {f g : C.One a b} {α β α' β' : C.Two f g}
    {Γ : C.Three α β} {Δ : C.Three α' β'}
    {hs : α = α'} {ht : β = β'} (h : C.castThree hs ht Γ = Δ) :
    Γ ≫ eqToHom ht = eqToHom hs ≫ Δ := by
  rw [comp_eqToHom_castThree C Γ ht, eqToHom_comp_castThree C hs Δ]
  have hcast : C.castThree hs.symm rfl (C.castThree hs ht Γ) =
      C.castThree rfl ht Γ := by
    rw [C.castThree_castThree]
  rw [h] at hcast
  exact hcast.symm

/-- Compare two 3-cells whose transports land at the same 3-cell.

The resulting transport is oriented from `A` to `B`: first use the endpoint equalities for `A`
to reach the common target, then the inverses of the endpoint equalities for `B`. -/
theorem castThree_compare_of_common_target {a b : C.Obj} {f g : C.One a b}
    {α β α' β' μ ν : C.Two f g}
    (hsA : α = μ) (htA : β = ν) (hsB : α' = μ) (htB : β' = ν)
    (A : C.Three α β) (B : C.Three α' β') (M : C.Three μ ν)
    (hA : C.castThree hsA htA A = M)
    (hB : C.castThree hsB htB B = M) :
    C.castThree (hsA.trans hsB.symm) (htA.trans htB.symm) A = B := by
  calc
    C.castThree (hsA.trans hsB.symm) (htA.trans htB.symm) A =
        C.castThree hsB.symm htB.symm (C.castThree hsA htA A) :=
      (C.castThree_castThree hsA htA hsB.symm htB.symm A).symm
    _ = C.castThree hsB.symm htB.symm M := by rw [hA]
    _ = B := by
      rw [← hB, C.castThree_castThree]
      exact C.castThree_rfl B

/-- A `castTwo` equality is equivalent to conjugating the untransported 2-cell by equality-induced
2-cells. -/
theorem castTwo_eq_iff_eqToHom_conj {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    (α : C.Two f g) (β : C.Two f' g') :
    letI := homBicategoryStrict C a b
    C.castTwo hf hg α = β ↔
      α = eqToHom hf ≫ β ≫ eqToHom hg.symm := by
  let := homBicategoryStrict C a b
  subst hf
  subst hg
  change α = β ↔ α = C.compTwoOne (C.idTwo f) (C.compTwoOne β (C.idTwo g))
  rw [C.twoOneIdLeft, C.twoOneIdRight]

/-- Two-sided equality-induced 2-cell conjugation is exactly `castTwo`. -/
theorem eqToHom_conj_eq_castTwo {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    (α : C.Two f g) :
    letI := homBicategoryStrict C a b
    C.compTwoOne (C.compTwoOne (eqToHom hf.symm) α) (eqToHom hg) =
      C.castTwo hf hg α := by
  let := homBicategoryStrict C a b
  subst hf
  subst hg
  change C.compTwoOne (C.compTwoOne (C.idTwo f) α) (C.idTwo g) = α
  rw [C.twoOneIdLeft, C.twoOneIdRight]

/-- Conjugating a transported 2-cell back along the same boundary equalities recovers the original
2-cell. -/
theorem eqToHom_castTwo_conj_eq {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    (α : C.Two f g) :
    letI := homBicategoryStrict C a b
    C.compTwoOne (C.compTwoOne (eqToHom hf) (C.castTwo hf hg α))
      (eqToHom hg.symm) = α := by
  let := homBicategoryStrict C a b
  subst hf
  subst hg
  change C.compTwoOne (C.compTwoOne (C.idTwo f) α) (C.idTwo g) = α
  rw [C.twoOneIdLeft, C.twoOneIdRight]

/-- Two-sided equality whiskering is the `eqToHom` presentation of `castThreeOver`, up to the
heterogeneous endpoint identification forced by `castTwo`.

This is the two-layer companion of `castThree_eqToHom`. -/
theorem castThreeOver_eqToHom_conj {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    {α β : C.Two f g} (Γ : C.Three α β) :
    letI := homBicategoryStrict C a b
    HEq (C.castThreeOver hf hg Γ)
      (C.compThreeOne
        (C.compThreeOne (C.idThree (eqToHom hf.symm)) Γ)
        (C.idThree (eqToHom hg))) := by
  subst hf
  subst hg
  simp only [C.castThreeOver_rfl, eqToHom_refl]
  let leftWhiskered := C.compThreeOne (C.idThree (C.idTwo f)) Γ
  let bothWhiskered := C.compThreeOne leftWhiskered (C.idThree (C.idTwo g))
  have hLeftCast :
      C.castThree (C.twoOneIdLeft α) (C.twoOneIdLeft β) leftWhiskered = Γ :=
    C.threeOneIdLeft Γ
  have hLeft : HEq leftWhiskered Γ :=
    (castThree_heq C (C.twoOneIdLeft α) (C.twoOneIdLeft β) leftWhiskered).trans
      (heq_of_eq hLeftCast)
  have hRightCast :
      C.castThree
        (C.twoOneIdRight (C.compTwoOne (C.idTwo f) α))
        (C.twoOneIdRight (C.compTwoOne (C.idTwo f) β))
        bothWhiskered = leftWhiskered :=
    C.threeOneIdRight leftWhiskered
  have hRight : HEq bothWhiskered leftWhiskered :=
    (castThree_heq C
      (C.twoOneIdRight (C.compTwoOne (C.idTwo f) α))
      (C.twoOneIdRight (C.compTwoOne (C.idTwo f) β))
      bothWhiskered).trans (heq_of_eq hRightCast)
  exact hLeft.symm.trans hRight.symm

/-- Casting the two-sided equality whiskering of a 3-cell is exactly its `castThreeOver`
transport. This is the homogeneous strengthening of `castThreeOver_eqToHom_conj`. -/
theorem castThreeOver_eq_castThree_eqToHom_conj {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    {α β : C.Two f g} (Γ : C.Three α β) :
    letI := homBicategoryStrict C a b
    C.castThree (eqToHom_conj_eq_castTwo C hf hg α)
        (eqToHom_conj_eq_castTwo C hf hg β)
        (C.compThreeOne
          (C.compThreeOne (C.idThree (eqToHom hf.symm)) Γ)
          (C.idThree (eqToHom hg))) =
      C.castThreeOver hf hg Γ := by
  subst hf
  subst hg
  simp only [C.castThreeOver_rfl, eqToHom_refl]
  let leftWhiskered := C.compThreeOne (C.idThree (C.idTwo f)) Γ
  let bothWhiskered := C.compThreeOne leftWhiskered (C.idThree (C.idTwo g))
  have hsrc : eqToHom_conj_eq_castTwo C rfl rfl α =
      (C.twoOneIdRight (C.compTwoOne (C.idTwo f) α)).trans (C.twoOneIdLeft α) :=
    Subsingleton.elim _ _
  have htgt : eqToHom_conj_eq_castTwo C rfl rfl β =
      (C.twoOneIdRight (C.compTwoOne (C.idTwo f) β)).trans (C.twoOneIdLeft β) :=
    Subsingleton.elim _ _
  rw [hsrc, htgt]
  calc
    C.castThree
        ((C.twoOneIdRight (C.compTwoOne (C.idTwo f) α)).trans (C.twoOneIdLeft α))
        ((C.twoOneIdRight (C.compTwoOne (C.idTwo f) β)).trans (C.twoOneIdLeft β))
        bothWhiskered =
      C.castThree (C.twoOneIdLeft α) (C.twoOneIdLeft β)
        (C.castThree
          (C.twoOneIdRight (C.compTwoOne (C.idTwo f) α))
          (C.twoOneIdRight (C.compTwoOne (C.idTwo f) β)) bothWhiskered) := by
            rw [C.castThree_castThree]
    _ = C.castThree (C.twoOneIdLeft α) (C.twoOneIdLeft β) leftWhiskered := by
      rw [C.threeOneIdRight leftWhiskered]
    _ = Γ := C.threeOneIdLeft Γ

/-- Convert a strict equation involving `castThree (castThreeOver Γ)` into the exact homogeneous
`eqToHom` conjugation used by component interfaces. -/
theorem castThree_castThreeOver_eqToHom_conj {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    {α β : C.Two f g} {α' β' : C.Two f' g'}
    (hα : C.castTwo hf hg α = α') (hβ : C.castTwo hf hg β = β')
    (Γ : C.Three α β) (Δ : C.Three α' β')
    (h : C.castThree hα hβ (C.castThreeOver hf hg Γ) = Δ) :
    letI := homBicategoryStrict C a b
    let srcEq := (eqToHom_conj_eq_castTwo C hf hg α).trans hα
    let tgtEq := (eqToHom_conj_eq_castTwo C hf hg β).trans hβ
    eqToHom srcEq.symm ≫
        C.compThreeOne
          (C.compThreeOne (C.idThree (eqToHom hf.symm)) Γ)
          (C.idThree (eqToHom hg)) ≫
      eqToHom tgtEq = Δ := by
  let := homBicategoryStrict C a b
  let srcLeg := eqToHom_conj_eq_castTwo C hf hg α
  let tgtLeg := eqToHom_conj_eq_castTwo C hf hg β
  let W := C.compThreeOne
    (C.compThreeOne (C.idThree (eqToHom hf.symm)) Γ)
    (C.idThree (eqToHom hg))
  have hCast : C.castThree (srcLeg.trans hα) (tgtLeg.trans hβ) W = Δ := by
    calc
      _ = C.castThree hα hβ (C.castThree srcLeg tgtLeg W) :=
        (C.castThree_castThree srcLeg tgtLeg hα hβ W).symm
      _ = C.castThree hα hβ (C.castThreeOver hf hg Γ) :=
        congrArg (fun X => C.castThree hα hβ X)
          (C.castThreeOver_eq_castThree_eqToHom_conj hf hg Γ)
      _ = Δ := h
  exact (C.castThree_eqToHom (srcLeg.trans hα) (tgtLeg.trans hβ) W).symm.trans hCast

/-- Inverse-orientation form of `castThree_castThreeOver_eqToHom_conj`.

Given a strict equation from a two-layer transport to `Δ`, transport `Δ` back along the original
1-cell equalities and eliminate the resulting outer `castThree`. This is the form used by strict
zero-unit and zero-associativity laws. -/
theorem castThree_castThreeOver_eqToHom_conj_inv {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    {α β : C.Two f g} {α' β' : C.Two f' g'}
    (hα : C.castTwo hf hg α = α') (hβ : C.castTwo hf hg β = β')
    (Γ : C.Three α β) (Δ : C.Three α' β')
    (h : C.castThree hα hβ (C.castThreeOver hf hg Γ) = Δ) :
    letI := homBicategoryStrict C a b
    let backSrc := C.compTwoOne
      (C.compTwoOne (eqToHom hf) α') (eqToHom hg.symm)
    let backTgt := C.compTwoOne
      (C.compTwoOne (eqToHom hf) β') (eqToHom hg.symm)
    let backSrcEq : backSrc = α :=
      (congrArg (fun X => C.compTwoOne
        (C.compTwoOne (eqToHom hf) X) (eqToHom hg.symm)) hα.symm).trans
        (eqToHom_castTwo_conj_eq C hf hg α)
    let backTgtEq : backTgt = β :=
      (congrArg (fun X => C.compTwoOne
        (C.compTwoOne (eqToHom hf) X) (eqToHom hg.symm)) hβ.symm).trans
        (eqToHom_castTwo_conj_eq C hf hg β)
    eqToHom backSrcEq.symm ≫
        C.compThreeOne
          (C.compThreeOne (C.idThree (eqToHom hf)) Δ)
          (C.idThree (eqToHom hg.symm)) ≫
      eqToHom backTgtEq = Γ := by
  let := homBicategoryStrict C a b
  subst hf
  subst hg
  change α = α' at hα
  cases hα
  change β = β' at hβ
  cases hβ
  change Γ = Δ at h
  cases h
  let srcLeg := eqToHom_conj_eq_castTwo C (rfl : f = f) (rfl : g = g) α
  let tgtLeg := eqToHom_conj_eq_castTwo C (rfl : f = f) (rfl : g = g) β
  let W := C.compThreeOne
    (C.compThreeOne (C.idThree (eqToHom (rfl : f = f))) Γ)
    (C.idThree (eqToHom (rfl : g = g)))
  change eqToHom srcLeg.symm ≫ W ≫ eqToHom tgtLeg = Γ
  have hCast : C.castThree srcLeg tgtLeg W = Γ := by
    simpa only [C.castThreeOver_rfl] using
      (C.castThreeOver_eq_castThree_eqToHom_conj
        (rfl : f = f) (rfl : g = g) Γ)
  exact (C.castThree_eqToHom srcLeg tgtLeg W).symm.trans hCast

/-- A strict equality after a two-layer transport and a one-layer transport yields heterogeneous
equality before transport. This is the form consumed when a strict 0-composition law already
supplies its endpoint equations. -/
theorem heq_of_castThree_castThreeOver_eq {a b : C.Obj}
    {f f' g g' : C.One a b} (hf : f = f') (hg : g = g')
    {α β : C.Two f g} {α' β' A B : C.Two f' g'}
    (hs : C.castTwo hf hg α = A) (ht : C.castTwo hf hg β = B)
    (Γ : C.Three α β) (Δ : C.Three α' β')
    (hA : A = α') (hB : B = β')
    (h : C.castThree (hs.trans hA) (ht.trans hB)
      (C.castThreeOver hf hg Γ) = Δ) :
    HEq Γ Δ :=
  (castThreeOver_heq C hf hg Γ).trans
    ((castThree_heq C (hs.trans hA) (ht.trans hB)
      (C.castThreeOver hf hg Γ)).trans (heq_of_eq h))

end StrictThreeCategory
end CategoryTheory
