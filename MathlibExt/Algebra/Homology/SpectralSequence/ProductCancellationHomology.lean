/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.ProductCancellationPage
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Homology of the product cancellation pages

The incoming differential supplies the two incoming coordinates. On cycles,
discarding coordinate zero of the top product and retaining the future
incoming top coordinates gives the next page module. Zero insertion is a
section. The kernel of the readout consists exactly of the actual incoming
boundaries, so the native module homology quotient has this readout.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence.ProductCancellation

open CategoryTheory Limits

universe u v

variable (R : Type u) [CommRing R]
  (O T : Type (max u v)) [AddCommGroup O] [Module R O]
  [AddCommGroup T] [Module R T]

/-- The actual incoming differential at `(p,q)`, written at the preceding
position `(p-r,q-1+r)` for `r=2+k`. -/
def boundary (k : ℕ) (p q : ℤ) :
    Cell O T k (p - (2 + (k : ℤ))) (q - (1 - (2 + (k : ℤ)))) →ₗ[R]
      Cell O T k p q where
  toFun x := ⟨0, ⟨0, ⟨
    (fun hp hq hk => by
      have hp' := hp.down
      have hq' := hq.down
      have hk' := hk.down
      exact x.2.1 (PLift.up (by omega)) (PLift.up (by omega)) hk),
    (fun _hs hp =>
      if hq : q = 1 - (2 + (k : ℤ)) then
        x.1 (PLift.up (by have hp' := hp.down; omega))
          (PLift.up (by omega)) 0
      else 0)⟩⟩⟩
  map_add' x y := by
    apply Prod.ext
    · simp
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · rfl
        · funext hs hp
          by_cases hq : q = 1 - (2 + (k : ℤ)) <;> simp [hq]
  map_smul' a x := by
    apply Prod.ext
    · simp
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · rfl
        · funext hs hp
          by_cases hq : q = 1 - (2 + (k : ℤ)) <;> simp [hq]

/-- Incoming boundaries are closed for the original page differential. -/
theorem differential_boundary (k : ℕ) (p q : ℤ)
    (x : Cell O T k (p - (2 + (k : ℤ))) (q - (1 - (2 + (k : ℤ))))) :
    differential R O T k p q (boundary R O T k p q x) = 0 := by
  apply (differential_eq_zero_iff R O T k p q _).mpr
  exact ⟨rfl, fun _ _ => rfl⟩

/-- The native local short complex with these incoming and outgoing maps. -/
def localShortComplex (k : ℕ) (p q : ℤ) : ShortComplex (ModuleCat.{max u v} R) :=
  ShortComplex.moduleCatMk (boundary R O T k p q) (differential R O T k p q)
    (LinearMap.ext (differential_boundary R O T k p q))

/-- The concrete cycles of the local cancellation short complex. -/
abbrev Cycles (k : ℕ) (p q : ℤ) := LinearMap.ker (differential R O T k p q)

/-- The next-page readout drops coordinate zero of the top product and
keeps exactly those incoming top coordinates whose page is later. -/
def cyclesReadout (k : ℕ) (p q : ℤ) :
    Cycles R O T k p q →ₗ[R] Cell O T (k + 1) p q where
  toFun x := ⟨(fun hp hq j => x.1.1 hp hq (j + 1)), ⟨0, ⟨0,
    (fun hs hp => x.1.2.2.2
      (PLift.up (by have hs' := hs.down; omega)) hp)⟩⟩⟩
  map_add' _ _ := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · simp
        · rfl
  map_smul' _ _ := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · simp
        · rfl

/-- Insert a zero current coordinate in a top product and include exactly
the future incoming top coordinates in the current page module. -/
def zeroInsertion (k : ℕ) (p q : ℤ) :
    Cell O T (k + 1) p q →ₗ[R] Cell O T k p q where
  toFun x := ⟨(fun hp hq j => match j with
    | 0 => 0
    | j + 1 => x.1 hp hq j), ⟨0, ⟨0,
    (fun _hs hp =>
      if hs : 2 + ((k + 1 : ℕ) : ℤ) ≤ 1 - q then x.2.2.2 (PLift.up hs) hp
      else 0)⟩⟩⟩
  map_add' x y := by
    apply Prod.ext
    · funext hp hq j
      cases j <;> simp
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · simp
        · funext hs hp
          split_ifs <;> simp
  map_smul' a x := by
    apply Prod.ext
    · funext hp hq j
      cases j <;> simp
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · simp
        · funext hs hp
          split_ifs <;> simp

/-- Zero insertion lifts each next-page term to a genuine current-page
cycle; it makes no choice of a quotient representative. -/
def cyclesSection (k : ℕ) (p q : ℤ) :
    Cell O T (k + 1) p q →ₗ[R] Cycles R O T k p q :=
  (zeroInsertion R O T k p q).codRestrict _ (fun x => by
    apply LinearMap.mem_ker.mpr
    apply (differential_eq_zero_iff R O T k p q _).mpr
    exact ⟨rfl, fun _ _ => rfl⟩)

/-- The zero insertion followed by the readout is the identity on the next
page. In particular the actual cycle readout is surjective. -/
theorem cyclesReadout_cyclesSection (k : ℕ) (p q : ℤ)
    (x : Cell O T (k + 1) p q) :
    cyclesReadout R O T k p q (cyclesSection R O T k p q x) = x := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext hp hq hk
      have := hk.down
      exfalso
      omega
    · apply Prod.ext
      · funext hp hq hk
        have := hk.down
        exfalso
        omega
      · funext hs hp
        simp [cyclesReadout, cyclesSection, zeroInsertion, hs.down]

/-- The native cycle readout is epic by its explicit section. -/
theorem cyclesReadout_surjective (k : ℕ) (p q : ℤ) :
    Function.Surjective (cyclesReadout R O T k p q) :=
  fun x => ⟨cyclesSection R O T k p q x, cyclesReadout_cyclesSection R O T k p q x⟩

/-- Every actual incoming boundary has zero next-page readout. -/
theorem cyclesReadout_boundary (k : ℕ) (p q : ℤ)
    (x : Cell O T k (p - (2 + (k : ℤ))) (q - (1 - (2 + (k : ℤ))))) :
    cyclesReadout R O T k p q
      ⟨boundary R O T k p q x, LinearMap.mem_ker.mpr
        (differential_boundary R O T k p q x)⟩ = 0 := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext hs hp
        have hs' := hs.down
        have hq : q ≠ 1 - (2 + (k : ℤ)) := by omega
        simp [cyclesReadout, boundary, hq]

/-- Place the incoming lower coordinate in its preceding outgoing slot and
the current incoming top coordinate in the preceding top coordinate zero. -/
def boundaryPreimage (k : ℕ) (p q : ℤ) (x : Cycles R O T k p q) :
    Cell O T k (p - (2 + (k : ℤ))) (q - (1 - (2 + (k : ℤ)))) :=
  ⟨(fun hp hq j =>
    if j = 0 then x.1.2.2.2
      (PLift.up (by have hq' := hq.down; omega))
      (PLift.up (by have hp' := hp.down; have hq' := hq.down; omega))
    else 0), ⟨(fun hp hq hk => by
      have hp' := hp.down
      have hq' := hq.down
      have hk' := hk.down
      exact x.1.2.2.1 (PLift.up (by omega)) (PLift.up (by omega)) hk), ⟨0, 0⟩⟩⟩

/-- A cycle with zero readout has an explicit preimage under the actual
incoming differential. -/
theorem boundary_boundaryPreimage (k : ℕ) (p q : ℤ) (x : Cycles R O T k p q)
    (hx : cyclesReadout R O T k p q x = 0) :
    boundary R O T k p q (boundaryPreimage R O T k p q x) = x.1 := by
  obtain ⟨hout, htop⟩ := (differential_eq_zero_iff R O T k p q x.1).mp
    (LinearMap.mem_ker.mp x.2)
  apply Prod.ext
  · funext hp hq j
    cases j with
    | zero => exact (htop hp hq).symm
    | succ j =>
      have h := congrArg (fun y => y.1 hp hq j) hx
      exact h.symm
  · apply Prod.ext
    · exact hout.symm
    · apply Prod.ext
      · funext hp hq hk
        rfl
      · funext hs hp
        by_cases hq : q = 1 - (2 + (k : ℤ))
        · simp [boundary, boundaryPreimage, hq]
        · have hs' := hs.down
          have hs₁ : 2 + ((k + 1 : ℕ) : ℤ) ≤ 1 - q := by omega
          have h := congrArg (fun y => y.2.2.2 (PLift.up hs₁) hp) hx
          simpa only [cyclesReadout, boundary, dif_neg hq] using h.symm

/-- The kernel of the next-page readout is the range of the original
incoming differential lifted to cycles. -/
theorem cyclesReadout_ker (k : ℕ) (p q : ℤ) :
    (localShortComplex R O T k p q).moduleCatToCycles.range =
      LinearMap.ker (cyclesReadout R O T k p q) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr (cyclesReadout_boundary R O T k p q y)
  · intro hx
    refine ⟨boundaryPreimage R O T k p q x, ?_⟩
    apply Subtype.ext
    exact boundary_boundaryPreimage R O T k p q x (LinearMap.mem_ker.mp hx)

/-- The actual module homology quotient is the next cancellation page,
through the first isomorphism theorem applied to the earned readout. -/
def homologyEquiv (k : ℕ) (p q : ℤ) :
    (Cycles R O T k p q ⧸ (localShortComplex R O T k p q).moduleCatToCycles.range)
      ≃ₗ[R] Cell O T (k + 1) p q :=
  (Submodule.quotEquivOfEq _ _ (cyclesReadout_ker R O T k p q)).trans
    ((cyclesReadout R O T k p q).quotKerEquivOfSurjective
      (cyclesReadout_surjective R O T k p q))

/-- The homology equivalence reads a genuine cycle by dropping its current
top coordinate and retaining its future incoming top coordinates. -/
@[simp]
theorem homologyEquiv_mk (k : ℕ) (p q : ℤ) (x : Cycles R O T k p q) :
    homologyEquiv R O T k p q (Submodule.Quotient.mk x) =
      cyclesReadout R O T k p q x := by
  simp [homologyEquiv]

/-- The native short-complex homology is the next cancellation page module. -/
def homologyIso (k : ℕ) (p q : ℤ) :
    (localShortComplex R O T k p q).homology ≅
      ModuleCat.of R (Cell O T (k + 1) p q) :=
  (localShortComplex R O T k p q).moduleCatHomologyIso ≪≫
    (homologyEquiv R O T k p q).toModuleIso

/-- The native homology projection followed by the page chart is exactly
the original cycle readout, through the native module cycle comparison. -/
@[reassoc]
theorem homologyIso_π (k : ℕ) (p q : ℤ) :
    (localShortComplex R O T k p q).homologyπ ≫ (homologyIso R O T k p q).hom =
      (localShortComplex R O T k p q).moduleCatCyclesIso.hom ≫
        ModuleCat.ofHom (cyclesReadout R O T k p q) := by
  have hπ : (localShortComplex R O T k p q).moduleCatLeftHomologyData.π ≫
      (homologyEquiv R O T k p q).toModuleIso.hom =
        ModuleCat.ofHom (cyclesReadout R O T k p q) := by
    ext x
    exact homologyEquiv_mk R O T k p q x
  dsimp only [homologyIso, Iso.trans_hom]
  rw [← Category.assoc,
    (localShortComplex R O T k p q).π_moduleCatCyclesIso_hom,
    Category.assoc, hπ]

end CategoryTheory.SpectralSequence.ProductCancellation
