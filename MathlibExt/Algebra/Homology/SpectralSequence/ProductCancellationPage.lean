/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Product cancellation pages

Fix modules `O` and `T`. On page `r = 2 + k`, the top row consists of products
of `T`. A lower term has an outgoing `O` summand, its incoming `O` summand,
and a `T` summand arriving from the top row. The two `O` summands occur only
on page two. The incoming `T` summand at `(p,q)` occurs when
`r ≤ 1 - q ≤ p`.

The differential sends an outgoing `O` to its incoming copy and sends
coordinate zero of a top product to the incoming `T` summand. Its top and
outgoing coordinates are zero. These formulas give native cohomological
complexes of shape `(r, 1-r)`, with a literal cycle criterion and support
in the region `p ≥ 0`, `q ≤ 0`.

The guards are lifted propositions, so their dependent function modules
are canonically either the indicated module or zero.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence.ProductCancellation

open CategoryTheory Limits

universe u v

variable (R : Type u) [CommRing R]
  (O T : Type (max u v)) [AddCommGroup O] [Module R O]
  [AddCommGroup T] [Module R T]

/-- The top product on page `2+k`, present at nonnegative `p` and `q=0`.
Coordinate zero represents the target of the current page differential. -/
abbrev Top (k : ℕ) (p q : ℤ) :=
  PLift (0 ≤ p) → PLift (q = 0) → ℕ → T

/-- The outgoing lower module, present only on page two. -/
abbrev Outgoing (k : ℕ) (p q : ℤ) :=
  PLift (0 ≤ p) → PLift (q < 0) → PLift (k = 0) → O

/-- The copy receiving the outgoing module from `(p-2,q+1)`. -/
abbrev IncomingLower (k : ℕ) (p q : ℤ) :=
  PLift (2 ≤ p) → PLift (q ≤ -2) → PLift (k = 0) → O

/-- The module receiving the top coordinate of page `1-q`. -/
abbrev IncomingTop (k : ℕ) (p q : ℤ) :=
  PLift (2 + (k : ℤ) ≤ 1 - q) → PLift (1 - q ≤ p) → T

/-- The four summands of a product cancellation page. -/
abbrev Cell (k : ℕ) (p q : ℤ) :=
  Top T k p q × (Outgoing O k p q ×
    (IncomingLower O k p q × IncomingTop T k p q))

/-- The differential to the next position of shape `(2+k,-1-k)`.
It has zero top and outgoing coordinates. -/
def differential (k : ℕ) (p q : ℤ) :
    Cell O T k p q →ₗ[R]
      Cell O T k (p + (2 + (k : ℤ))) (q + (1 - (2 + (k : ℤ)))) where
  toFun x := ⟨0, ⟨0, ⟨
    (fun hp hq hk => by
      have hp' := hp.down
      have hq' := hq.down
      have hk' := hk.down
      exact x.2.1 (PLift.up (by omega)) (PLift.up (by omega)) hk),
    (fun _hs hp =>
      if hq : q = 0 then
        x.1 (PLift.up (by have hp' := hp.down; omega)) (PLift.up hq) 0
      else 0)⟩⟩⟩
  map_add' x y := by
    apply Prod.ext
    · simp
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · rfl
        · funext hs hp
          by_cases hq : q = 0 <;> simp [hq]
  map_smul' a x := by
    apply Prod.ext
    · simp
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · rfl
        · funext hs hp
          by_cases hq : q = 0 <;> simp [hq]

/-- Applying two consecutive differentials gives zero: the first image has
zero top and outgoing coordinates, which are the only coordinates read
by the second differential. -/
theorem differential_differential (k : ℕ) (p q : ℤ) (x : Cell O T k p q) :
    differential R O T k (p + (2 + (k : ℤ)))
      (q + (1 - (2 + (k : ℤ)))) (differential R O T k p q x) = 0 := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext hs hp
        simp [differential]

private def pageDifferential (k : ℕ) (i j : ℤ × ℤ) :
    ModuleCat.of R (Cell O T k i.1 i.2) ⟶
      ModuleCat.of R (Cell O T k j.1 j.2) :=
  if h : i + (2 + (k : ℤ), 1 - (2 + (k : ℤ))) = j then
    ModuleCat.ofHom (differential R O T k i.1 i.2) ≫
      eqToHom (congrArg (fun a : ℤ × ℤ => ModuleCat.of R (Cell O T k a.1 a.2)) h)
  else 0

/-- The native page complex at page `2+k`, with its actual cohomological
shape and the four cancellation coordinates. -/
def page (k : ℕ) :
    HomologicalComplex (ModuleCat.{max u v} R)
      (ComplexShape.up' (⟨2 + (k : ℤ), 1 - (2 + (k : ℤ))⟩ : ℤ × ℤ)) := by
  exact {
    X i := ModuleCat.of R (Cell O T k i.1 i.2)
    d := pageDifferential R O T k
    shape i j h := by
      change ¬i + (2 + (k : ℤ), 1 - (2 + (k : ℤ))) = j at h
      exact dif_neg h
    d_comp_d' i j l hij hjl := by
      change i + (2 + (k : ℤ), 1 - (2 + (k : ℤ))) = j at hij
      change j + (2 + (k : ℤ), 1 - (2 + (k : ℤ))) = l at hjl
      subst j
      subst l
      simp only [pageDifferential, dif_pos rfl, eqToHom_refl, Category.comp_id]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact differential_differential R O T k i.1 i.2 x
  }

/-- The top-product inclusion in a cancellation cell. -/
def topGenerator (k : ℕ) (p q : ℤ) : (ℕ → T) →ₗ[R] Cell O T k p q where
  toFun x := ⟨fun _ _ => x, ⟨0, ⟨0, 0⟩⟩⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- The outgoing lower-coordinate inclusion. -/
def outgoingGenerator (k : ℕ) (p q : ℤ) : O →ₗ[R] Cell O T k p q where
  toFun x := ⟨0, ⟨fun _ _ _ => x, ⟨0, 0⟩⟩⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- The incoming lower-coordinate inclusion. -/
def incomingLowerGenerator (k : ℕ) (p q : ℤ) : O →ₗ[R] Cell O T k p q where
  toFun x := ⟨0, ⟨0, ⟨fun _ _ _ => x, 0⟩⟩⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- The incoming top-coordinate inclusion. -/
def incomingTopGenerator (k : ℕ) (p q : ℤ) : T →ₗ[R] Cell O T k p q where
  toFun x := ⟨0, ⟨0, ⟨0, fun _ _ => x⟩⟩⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- The top differential is the literal coordinate-zero projection. -/
theorem differential_topGenerator (k : ℕ) (p : ℤ) (x : ℕ → T) :
    differential R O T k p 0 (topGenerator R O T k p 0 x) =
      incomingTopGenerator R O T k (p + (2 + (k : ℤ)))
        (0 + (1 - (2 + (k : ℤ)))) (x 0) := by
  simp [differential, topGenerator, incomingTopGenerator]

/-- On page two the outgoing lower coordinate maps by the identity to
its incoming copy. -/
theorem differential_outgoingGenerator (p q : ℤ) (x : O) :
    differential R O T 0 p q (outgoingGenerator R O T 0 p q x) =
      incomingLowerGenerator R O T 0 (p + (2 + ((0 : ℕ) : ℤ)))
        (q + (1 - (2 + ((0 : ℕ) : ℤ)))) x := by
  ext <;> simp [differential, outgoingGenerator, incomingLowerGenerator]

/-- Every incoming lower-coordinate generator is closed. -/
theorem differential_incomingLowerGenerator (k : ℕ) (p q : ℤ) (x : O) :
    differential R O T k p q (incomingLowerGenerator R O T k p q x) = 0 := by
  ext <;> simp [differential, incomingLowerGenerator]

/-- Every incoming top-coordinate generator is closed. -/
theorem differential_incomingTopGenerator (k : ℕ) (p q : ℤ) (x : T) :
    differential R O T k p q (incomingTopGenerator R O T k p q x) = 0 := by
  ext <;> simp [differential, incomingTopGenerator]

/-- A cell is closed precisely when its outgoing lower coordinate vanishes
and coordinate zero of every top product vanishes. -/
theorem differential_eq_zero_iff (k : ℕ) (p q : ℤ) (x : Cell O T k p q) :
    differential R O T k p q x = 0 ↔
      x.2.1 = 0 ∧ ∀ (hp : PLift (0 ≤ p)) (hq : PLift (q = 0)), x.1 hp hq 0 = 0 := by
  constructor
  · intro hx
    constructor
    · funext hp hq hk
      have hp' := hp.down
      have hq' := hq.down
      have hk' := hk.down
      let hp₂ : PLift (2 ≤ p + (2 + (k : ℤ))) := PLift.up (by omega)
      let hq₂ : PLift (q + (1 - (2 + (k : ℤ))) ≤ -2) := PLift.up (by omega)
      have h := congrArg (fun y => y.2.2.1 hp₂ hq₂ hk) hx
      simpa only [differential] using h
    · intro hp hq
      have hp' := hp.down
      have hq' := hq.down
      let hs : PLift (2 + (k : ℤ) ≤ 1 - (q + (1 - (2 + (k : ℤ))))) :=
        PLift.up (by omega)
      let hp₂ : PLift (1 - (q + (1 - (2 + (k : ℤ)))) ≤ p + (2 + (k : ℤ))) :=
        PLift.up (by omega)
      have h := congrArg (fun y => y.2.2.2 hs hp₂) hx
      simpa only [differential, dif_pos hq'] using h
  · rintro ⟨hout, htop⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext hp hq hk
          simp [differential, hout]
        · funext hs hp
          by_cases hq : q = 0
          · simpa only [differential, dif_pos hq] using htop
              (PLift.up (by have hp' := hp.down; omega)) (PLift.up hq)
          · simp [differential, hq]

/-- Cells in a negative first degree are zero. -/
theorem cell_eq_zero_of_fst_neg (k : ℕ) (p q : ℤ) (hp : p < 0)
    (x : Cell O T k p q) : x = 0 := by
  apply Prod.ext
  · funext hp'
    have := hp'.down
    exfalso
    omega
  · apply Prod.ext
    · funext hp'
      have := hp'.down
      exfalso
      omega
    · apply Prod.ext
      · funext hp'
        have := hp'.down
        exfalso
        omega
      · funext hs hp'
        have := hs.down
        have := hp'.down
        exfalso
        omega

/-- Cells in a positive second degree are zero. -/
theorem cell_eq_zero_of_snd_pos (k : ℕ) (p q : ℤ) (hq : 0 < q)
    (x : Cell O T k p q) : x = 0 := by
  apply Prod.ext
  · funext hp hq'
    have := hq'.down
    exfalso
    omega
  · apply Prod.ext
    · funext hp hq'
      have := hq'.down
      exfalso
      omega
    · apply Prod.ext
      · funext hp hq'
        have := hq'.down
        exfalso
        omega
      · funext hs
        have := hs.down
        exfalso
        omega

end CategoryTheory.SpectralSequence.ProductCancellation
