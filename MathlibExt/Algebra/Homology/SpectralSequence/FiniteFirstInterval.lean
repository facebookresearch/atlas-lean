/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Data.Int.Interval
public import Lean.Elab.Tactic.Omega

/-!
# Finite first-coordinate support of cohomological spectral sequences

Support in an interval of the first coordinate survives the native successor
homology computations. For the actual differential of bidegree `(r,1-r)`,
the interval `[a,b]` forces every differential to vanish when `b-a < r`.
At one position, the sharper incoming and outgoing criteria are respectively
`p-a < r` and `b-p < r`.

The comparisons between stationary pages use the native homology data of the
zero differentials and the original successor isomorphisms. They retain the
actual page maps. No bound on the second coordinate, totalization, filtration,
or abutment is part of these statements.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace CategoryTheory.SpectralSequence

section NativePages

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ℤ → ComplexShape I} {r₀ : ℤ}

/-- A zero position on the starting page remains zero on every later native page. -/
theorem isZero_page_of_isZero_start (S : SpectralSequence C c r₀) (i : I)
    (h : IsZero ((S.page r₀ le_rfl).X i)) (r : ℤ) (hr : r₀ ≤ r) :
    IsZero ((S.page r hr).X i) := by
  have hstage : ∀ k : ℕ, IsZero ((S.page (r₀ + k) (by omega)).X i) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
        have hz : IsZero ((S.page (r₀ + k) (by omega)).homology i) :=
          ShortComplex.isZero_homology_of_isZero_X₂ _ ih
        exact hz.of_iso
          (S.iso (r₀ + k) (r₀ + ((k + 1 : ℕ) : ℤ)) i (by omega) (by omega)).symm
  exact (hstage (r - r₀).toNat).of_iso
    (S.pageXIsoOfEq i r (r₀ + ((r - r₀).toNat : ℤ)) (by omega) hr)

/-- Native zero-differential homology followed by the original successor comparison. -/
def successorIsoOfZeroDifferentials (S : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (i : I)
    (hin : ((S.page r hr).sc i).f = 0) (hout : ((S.page r hr).sc i).g = 0) :
    (S.page r hr).X i ≅ (S.page (r + 1) (by omega)).X i :=
  (ShortComplex.LeftHomologyData.ofZeros ((S.page r hr).sc i) hin hout).homologyIso.symm ≪≫
    S.iso r (r + 1) i rfl hr

/-- The actual successor comparison keeps the original cycle-class projection. -/
@[reassoc]
theorem successorIsoOfZeroDifferentials_cycles (S : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (i : I)
    (hin : ((S.page r hr).sc i).f = 0) (hout : ((S.page r hr).sc i).g = 0) :
    (S.page r hr).iCycles i ≫ (S.successorIsoOfZeroDifferentials r hr i hin hout).hom =
      (S.page r hr).homologyπ i ≫ (S.iso r (r + 1) i rfl hr).hom := by
  let H := ShortComplex.LeftHomologyData.ofZeros ((S.page r hr).sc i) hin hout
  have hπ : (S.page r hr).homologyπ i ≫ H.homologyIso.hom =
      (S.page r hr).iCycles i := by
    rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
    exact H.cyclesIso_hom_comp_i
  change (S.page r hr).iCycles i ≫
    (H.homologyIso.inv ≫ (S.iso r (r + 1) i rfl hr).hom) = _
  rw [← hπ, Category.assoc, Iso.hom_inv_id_assoc]

namespace Hom

variable {S T : SpectralSequence C c r₀}

/-- Page equality transport retains the actual component of a spectral-sequence map. -/
@[reassoc]
theorem pageXIsoOfEq_naturality (f : S ⟶ T) (i : I)
    (r s : ℤ) (hrs : r = s) (hr : r₀ ≤ r) :
    (f.hom r hr).f i ≫ (T.pageXIsoOfEq i r s hrs hr).hom =
      (S.pageXIsoOfEq i r s hrs hr).hom ≫ (f.hom s (by omega)).f i := by
  subst s
  simp only [pageXIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]

/-- The stationary successor chart is natural for the actual native page morphisms. -/
@[reassoc]
theorem successorIsoOfZeroDifferentials_naturality (f : S ⟶ T)
    (r : ℤ) (hr : r₀ ≤ r) (i : I)
    (hSin : ((S.page r hr).sc i).f = 0) (hSout : ((S.page r hr).sc i).g = 0)
    (hTin : ((T.page r hr).sc i).f = 0) (hTout : ((T.page r hr).sc i).g = 0) :
    (f.hom r hr).f i ≫ (T.successorIsoOfZeroDifferentials r hr i hTin hTout).hom =
      (S.successorIsoOfZeroDifferentials r hr i hSin hSout).hom ≫
        (f.hom (r + 1) (by omega)).f i := by
  let a := (ShortComplex.LeftHomologyData.ofZeros ((S.page r hr).sc i) hSin hSout).
    homologyIso
  let b := (ShortComplex.LeftHomologyData.ofZeros ((T.page r hr).sc i) hTin hTout).
    homologyIso
  let H := ShortComplex.LeftHomologyMapData.ofZeros
    ((HomologicalComplex.shortComplexFunctor C (c r) i).map (f.hom r hr))
    hSin hSout hTin hTout
  have hc : a.inv ≫ homologyMap (f.hom r hr) i = (f.hom r hr).f i ≫ b.inv := by
    rw [show homologyMap (f.hom r hr) i = a.hom ≫ (f.hom r hr).f i ≫ b.inv from
      H.homologyMap_eq]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  change (f.hom r hr).f i ≫ (b.inv ≫ (T.iso r (r + 1) i rfl hr).hom) =
    (a.inv ≫ (S.iso r (r + 1) i rfl hr).hom) ≫ (f.hom (r + 1) (by omega)).f i
  rw [← Category.assoc, ← hc, Category.assoc, f.comm r (r + 1) i rfl hr,
    ← Category.assoc]

end Hom
end NativePages

section FirstInterval

variable {C : Type u} [Category.{v} C] [Abelian C] {r₀ : ℤ}
  (S : CohomologicalSpectralSequence C r₀)

/-- Actual zero page objects outside a finite interval in the first coordinate. -/
def FirstIntervalSupported (r a b : ℤ) (hr : r₀ ≤ r) : Prop :=
  ∀ p q : ℤ, p < a ∨ b < p → IsZero ((S.page r hr).X (p, q))

/-- Enlarging the interval retains the original zero objects. -/
theorem FirstIntervalSupported.mono {r a b a' b' : ℤ} {hr : r₀ ≤ r}
    (hS : S.FirstIntervalSupported r a b hr) (ha : a' ≤ a) (hb : b ≤ b') :
    S.FirstIntervalSupported r a' b' hr := by
  intro p q hp
  apply hS p q
  rcases hp with hp | hp
  · exact Or.inl (lt_of_lt_of_le hp ha)
  · exact Or.inr (lt_of_le_of_lt hb hp)

/-- The finite first-coordinate interval survives every native homology successor. -/
theorem firstIntervalSupported_of_start (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl) (r : ℤ) (hr : r₀ ≤ r) :
    S.FirstIntervalSupported r a b hr := by
  intro p q hp
  exact S.isZero_page_of_isZero_start (p, q) (hS p q hp) r hr

/-- Every total-degree diagonal of a supported page has finite nonzero support,
even when the second coordinate is unbounded. -/
theorem finite_nonzero_diagonal_of_firstIntervalSupported
    (r a b : ℤ) (hr : r₀ ≤ r) (hS : S.FirstIntervalSupported r a b hr) (n : ℤ) :
    {pq : ℤ × ℤ | pq.1 + pq.2 = n ∧ ¬ IsZero ((S.page r hr).X pq)}.Finite := by
  classical
  apply ((Set.finite_Icc a b).image (fun p : ℤ => (p, n - p))).subset
  rintro ⟨p, q⟩ ⟨hn, hne⟩
  have hp : a ≤ p ∧ p ≤ b := by
    constructor
    · by_contra h
      exact hne (hS p q (Or.inl (by omega)))
    · by_contra h
      exact hne (hS p q (Or.inr (by omega)))
  refine ⟨p, hp, ?_⟩
  apply Prod.ext
  · rfl
  · dsimp
    omega

/-- A differential of bidegree `(r,1-r)` cannot cross a strip of width smaller than r. -/
theorem firstInterval_d_eq_zero (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl) (r : ℤ) (hr : r₀ ≤ r)
    (hwidth : b - a < r) (i j : ℤ × ℤ) : (S.page r hr).d i j = 0 := by
  have hs := S.firstIntervalSupported_of_start a b hS r hr
  by_cases hi : i.1 < a ∨ b < i.1
  · exact (hs i.1 i.2 hi).eq_of_src _ _
  · by_cases hij : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel i j
    · change i + (r, 1 - r) = j at hij
      have hp : i.1 + r = j.1 := congrArg Prod.fst hij
      have hj : b < j.1 := by omega
      exact (hs j.1 j.2 (Or.inr hj)).eq_of_tgt _ _
    · exact (S.page r hr).shape i j hij

/-- The sharper outgoing bound at the actual first coordinate p. -/
theorem firstInterval_outgoing_eq_zero (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl) (r : ℤ) (hr : r₀ ≤ r)
    (i : ℤ × ℤ) (hout : b - i.1 < r) : ((S.page r hr).sc i).g = 0 := by
  let j := i + (r, 1 - r)
  have hij : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel i j := rfl
  have hz : IsZero ((S.page r hr).X j) :=
    S.firstIntervalSupported_of_start a b hS r hr j.1 j.2 (Or.inr (by dsimp [j]; omega))
  change (S.page r hr).dFrom i = 0
  rw [(S.page r hr).dFrom_eq hij, hz.eq_of_tgt _ 0, zero_comp]

/-- The sharper incoming bound at the actual first coordinate p. -/
theorem firstInterval_incoming_eq_zero (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl) (r : ℤ) (hr : r₀ ≤ r)
    (i : ℤ × ℤ) (hin : i.1 - a < r) : ((S.page r hr).sc i).f = 0 := by
  let j := i - (r, 1 - r)
  have hji : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel j i :=
    sub_add_cancel _ _
  have hz : IsZero ((S.page r hr).X j) :=
    S.firstIntervalSupported_of_start a b hS r hr j.1 j.2 (Or.inl (by dsimp [j]; omega))
  change (S.page r hr).dTo i = 0
  rw [(S.page r hr).dTo_eq hji, hz.eq_of_src _ 0, comp_zero]

/-- At an individual position, both earned local bounds give its native successor chart. -/
def firstIntervalSpotSuccessorIso (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl) (r : ℤ) (hr : r₀ ≤ r)
    (i : ℤ × ℤ) (hin : i.1 - a < r) (hout : b - i.1 < r) :
    (S.page r hr).X i ≅ (S.page (r + 1) (by omega)).X i :=
  S.successorIsoOfZeroDifferentials r hr i
    (S.firstInterval_incoming_eq_zero a b hS r hr i hin)
    (S.firstInterval_outgoing_eq_zero a b hS r hr i hout)

/-- Above the strip width, every position has the original native successor chart. -/
def firstIntervalSuccessorIso (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl) (r : ℤ) (hr : r₀ ≤ r)
    (hwidth : b - a < r) (i : ℤ × ℤ) :
    (S.page r hr).X i ≅ (S.page (r + 1) (by omega)).X i :=
  S.successorIsoOfZeroDifferentials r hr i
    (S.firstInterval_d_eq_zero a b hS r hr hwidth _ _)
    (S.firstInterval_d_eq_zero a b hS r hr hwidth _ _)

/-- A finite composite of the same stationary successor charts. -/
def firstIntervalPageIsoNat (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl) (R : ℤ) (hR : r₀ ≤ R)
    (hwidth : b - a < R) (i : ℤ × ℤ) :
    ∀ k : ℕ, (S.page R hR).X i ≅ (S.page (R + k) (by omega)).X i
  | 0 => S.pageXIsoOfEq i R (R + (0 : ℕ)) (by omega) hR
  | k + 1 => S.firstIntervalPageIsoNat a b hS R hR hwidth i k ≪≫
      S.firstIntervalSuccessorIso a b hS (R + k) (by omega) (by omega) i ≪≫
        S.pageXIsoOfEq i (R + k + 1) (R + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega)

/-- Every later integer page is identified through the original finite successor composite. -/
def firstIntervalPageIso (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl) (R : ℤ) (hR : r₀ ≤ R)
    (hwidth : b - a < R) (r : ℤ) (hr : R ≤ r) (i : ℤ × ℤ) :
    (S.page R hR).X i ≅ (S.page r (by omega)).X i :=
  S.firstIntervalPageIsoNat a b hS R hR hwidth i (r - R).toNat ≪≫
    S.pageXIsoOfEq i (R + ((r - R).toNat : ℤ)) r (by omega) (by omega)

namespace Hom

variable {S} {T : CohomologicalSpectralSequence C r₀}

/-- The stationary strip successor chart preserves arbitrary actual page maps. -/
@[reassoc]
theorem firstIntervalSuccessorIso_naturality (f : S ⟶ T) (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl)
    (hT : T.FirstIntervalSupported r₀ a b le_rfl)
    (r : ℤ) (hr : r₀ ≤ r) (hwidth : b - a < r) (i : ℤ × ℤ) :
    (f.hom r hr).f i ≫ (T.firstIntervalSuccessorIso a b hT r hr hwidth i).hom =
      (S.firstIntervalSuccessorIso a b hS r hr hwidth i).hom ≫
        (f.hom (r + 1) (by omega)).f i :=
  f.successorIsoOfZeroDifferentials_naturality r hr i _ _ _ _

/-- The finite successor composite is natural before transport of its page index. -/
@[reassoc]
theorem firstIntervalPageIsoNat_naturality (f : S ⟶ T) (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl)
    (hT : T.FirstIntervalSupported r₀ a b le_rfl)
    (R : ℤ) (hR : r₀ ≤ R) (hwidth : b - a < R) (i : ℤ × ℤ) (k : ℕ) :
    (f.hom R hR).f i ≫ (T.firstIntervalPageIsoNat a b hT R hR hwidth i k).hom =
      (S.firstIntervalPageIsoNat a b hS R hR hwidth i k).hom ≫
        (f.hom (R + k) (by omega)).f i := by
  induction k with
  | zero => exact f.pageXIsoOfEq_naturality i R (R + (0 : ℕ)) (by omega) hR
  | succ k ih =>
      dsimp only [firstIntervalPageIsoNat, Iso.trans_hom]
      rw [← Category.assoc, ih]
      simp only [Category.assoc]
      rw [f.firstIntervalSuccessorIso_naturality_assoc a b hS hT,
        f.pageXIsoOfEq_naturality]

/-- All later-page strip comparisons retain the given spectral-sequence morphism. -/
@[reassoc]
theorem firstIntervalPageIso_naturality (f : S ⟶ T) (a b : ℤ)
    (hS : S.FirstIntervalSupported r₀ a b le_rfl)
    (hT : T.FirstIntervalSupported r₀ a b le_rfl)
    (R : ℤ) (hR : r₀ ≤ R) (hwidth : b - a < R)
    (r : ℤ) (hr : R ≤ r) (i : ℤ × ℤ) :
    (f.hom R hR).f i ≫ (T.firstIntervalPageIso a b hT R hR hwidth r hr i).hom =
      (S.firstIntervalPageIso a b hS R hR hwidth r hr i).hom ≫
        (f.hom r (by omega)).f i := by
  dsimp only [firstIntervalPageIso, Iso.trans_hom]
  rw [← Category.assoc, f.firstIntervalPageIsoNat_naturality a b hS hT,
    Category.assoc, f.pageXIsoOfEq_naturality, ← Category.assoc]

end Hom
end FirstInterval
end CategoryTheory.SpectralSequence
