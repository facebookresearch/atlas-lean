/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.ProductCancellationSequence
public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageRewind
public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageInfinityVanishing
public import Mathlib.Algebra.Category.ModuleCat.Subobject

/-!
# Genuine infinity vanishing for product cancellation

Every lower coordinate dies on a finite page. In the top row the incoming
differentials are zero, and the native inverse page maps insert successive
zero product coordinates. Rewinding to the initial page therefore annihilates
each fixed coordinate at a finite stage. The genuine intersection of cycle
subobjects has zero arrow into the initial top product, so its quotient by
the genuine infinite boundaries is zero as well.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence.ProductCancellation

open CategoryTheory Limits

universe u v

variable (R : Type u) [CommRing R]
  (O T : Type (max u v)) [AddCommGroup O] [Module R O]
  [AddCommGroup T] [Module R T]

private theorem cell_isZero (k : ℕ) (p q : ℤ) (h : ∀ x : Cell O T k p q, x = 0) :
    IsZero (ModuleCat.of R (Cell O T k p q)) :=
  (IsZero.iff_id_eq_zero _).mpr (ModuleCat.hom_ext (LinearMap.ext h))

/-- A lower cell vanishes after its incoming page and after the page-two
outgoing cancellation. -/
theorem cell_eq_zero_lower_late (k : ℕ) (p q : ℤ) (hk : 1 ≤ k)
    (hq : q < 0) (hgap : 1 - q < 2 + (k : ℤ)) (x : Cell O T k p q) : x = 0 := by
  apply Prod.ext
  · funext hp hq'
    have := hq'.down
    exfalso
    omega
  · apply Prod.ext
    · funext hp hq' hk'
      have := hk'.down
      exfalso
      omega
    · apply Prod.ext
      · funext hp hq' hk'
        have := hk'.down
        exfalso
        omega
      · funext hs
        have := hs.down
        exfalso
        omega

/-- The actual incoming native differential at a top position is zero:
its predecessor lies in a positive second degree. -/
theorem top_incoming_eq_zero (r : ℤ) (hr : 2 ≤ r) (p : ℤ) :
    (((sequence R O T).page r hr).sc (p, 0)).f = 0 := by
  have hprev : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (p, 0) =
      (p - r, r - 1) := by
    apply (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev_eq'
    change (p - r, r - 1) + (r, 1 - r) = (p, 0)
    ext <;> dsimp <;> omega
  have hz := cell_isZero R O T (r - 2).toNat (p - r) (r - 1)
    (cell_eq_zero_of_snd_pos O T (r - 2).toNat (p - r) (r - 1) (by omega))
  have hx := hz.of_iso (pageAtXIso R O T r hr (p - r, r - 1))
  change ((sequence R O T).page r hr).d
    ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (p, 0)) (p, 0) = 0
  rw [hprev]
  exact hx.eq_zero_of_src _

/-- Evaluation of a top product coordinate in a cancellation cell. -/
def topEvaluation (k : ℕ) (p : ℤ) (hp : 0 ≤ p) (j : ℕ) : Cell O T k p 0 →ₗ[R] T where
  toFun x := x.1 (PLift.up hp) (PLift.up rfl) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of a top coordinate on an actual integer-indexed page. -/
def topProjection (r : ℤ) (hr : 2 ≤ r) (p : ℤ) (hp : 0 ≤ p) (j : ℕ) :
    ((sequence R O T).page r hr).X (p, 0) ⟶ ModuleCat.of R T :=
  (pageAtXIso R O T r hr (p, 0)).hom ≫
    ModuleCat.ofHom (topEvaluation R O T (r - 2).toNat p hp j)

private theorem cell_index_top (k l : ℕ) (h : k = l) (p : ℤ) (hp : 0 ≤ p) (j : ℕ) :
    eqToHom (congrArg (fun n : ℕ => ModuleCat.of R (Cell O T n p 0)) h) ≫
      ModuleCat.ofHom (topEvaluation R O T l p hp j) =
        ModuleCat.ofHom (topEvaluation R O T k p hp j) := by
  cases h
  simp

private theorem zeroInsertion_top_zero (k : ℕ) (p : ℤ) (hp : 0 ≤ p) :
    ModuleCat.ofHom (zeroInsertion R O T k p 0) ≫
      ModuleCat.ofHom (topEvaluation R O T k p hp 0) = 0 := by
  ext x
  rfl

private theorem zeroInsertion_top_succ (k : ℕ) (p : ℤ) (hp : 0 ≤ p) (j : ℕ) :
    ModuleCat.ofHom (zeroInsertion R O T k p 0) ≫
      ModuleCat.ofHom (topEvaluation R O T k p hp (j + 1)) =
        ModuleCat.ofHom (topEvaluation R O T (k + 1) p hp j) := by
  ext x
  rfl

/-- A native inverse top-page map inserts a zero current coordinate. -/
theorem inversePage_top_zero (r r' : ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r)
    (p : ℤ) (hp : 0 ≤ p) :
    (sequence R O T).inversePageOfIncomingZero r r' (p, 0) hrr' hr
      (top_incoming_eq_zero R O T r hr p) ≫ topProjection R O T r hr p hp 0 = 0 := by
  dsimp only [topProjection]
  rw [← Category.assoc, inversePage_model]
  simp only [Category.assoc]
  rw [zeroInsertion_top_zero, comp_zero, comp_zero]

/-- A native inverse top-page map shifts each future product coordinate
to the corresponding coordinate of the successor page. -/
theorem inversePage_top_succ (r r' : ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r)
    (p : ℤ) (hp : 0 ≤ p) (j : ℕ) :
    (sequence R O T).inversePageOfIncomingZero r r' (p, 0) hrr' hr
      (top_incoming_eq_zero R O T r hr p) ≫ topProjection R O T r hr p hp (j + 1) =
        topProjection R O T r' (by omega) p hp j := by
  dsimp only [topProjection]
  rw [← Category.assoc, inversePage_model]
  simp only [Category.assoc]
  rw [zeroInsertion_top_succ, cell_index_top]

/-- Rewinding `k` pages identifies every surviving top coordinate with
its original coordinate shifted by `k`. -/
theorem rewind_top_projection (p : ℤ) (hp : 0 ≤ p) (k j : ℕ) :
    initialPageRewind (sequence R O T) (p, 0) (fun l : ℕ => top_incoming_eq_zero R O T (2 + (l : ℤ)) (by omega) p) k ≫
      topProjection R O T 2 le_rfl p hp (k + j) =
        topProjection R O T (2 + (k : ℤ)) (by omega) p hp j := by
  induction k generalizing j with
  | zero =>
      simp only [initialPageRewind, Nat.zero_add, Int.natCast_zero, add_zero,
        Category.id_comp]
  | succ k ih =>
      have hj : (k + 1) + j = k + (j + 1) := by omega
      rw [hj]
      change (_ ≫ initialPageRewind (sequence R O T) (p, 0) (fun l : ℕ =>
        top_incoming_eq_zero R O T (2 + (l : ℤ)) (by omega) p) k)
          ≫
        topProjection R O T 2 le_rfl p hp (k + (j + 1)) = _
      rw [Category.assoc, ih]
      exact inversePage_top_succ R O T (2 + (k : ℤ)) (2 + ((k + 1 : ℕ) : ℤ))
        (by omega) (by omega) p hp j

/-- A finite rewind annihilates every initial top coordinate which has
already been cancelled by that page. -/
theorem rewind_top_zero (p : ℤ) (hp : 0 ≤ p) (k j : ℕ) (hj : j < k) :
    initialPageRewind (sequence R O T) (p, 0) (fun l : ℕ => top_incoming_eq_zero R O T (2 + (l : ℤ)) (by omega) p) k ≫
      topProjection R O T 2 le_rfl p hp j = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
      change (_ ≫ initialPageRewind (sequence R O T) (p, 0) (fun l : ℕ =>
        top_incoming_eq_zero R O T (2 + (l : ℤ)) (by omega) p) k)
          ≫
        topProjection R O T 2 le_rfl p hp j = 0
      by_cases h : j < k
      · rw [Category.assoc, ih j h, comp_zero]
      · have heq : j = k := by omega
        subst j
        have hk := rewind_top_projection R O T p hp k 0
        simp only [Nat.add_zero] at hk
        rw [Category.assoc, hk]
        exact inversePage_top_zero R O T (2 + (k : ℤ)) (2 + ((k + 1 : ℕ) : ℤ))
          (by omega) (by omega) p hp

/-- Genuine infinite cycles annihilate every coordinate of the original
top product, through the actual finite rewind and stage inclusion laws. -/
theorem initialPageCyclesInfinity_top_projection (p : ℤ) (hp : 0 ≤ p) (j : ℕ) :
    (initialPageCyclesInfinity (sequence R O T) (p, 0)).arrow ≫
      topProjection R O T 2 le_rfl p hp j = 0 :=
  initialPageCyclesInfinity_arrow_comp_eq_zero_of_rewind (sequence R O T) (p, 0)
    (fun l : ℕ => top_incoming_eq_zero R O T (2 + (l : ℤ)) (by omega) p) (topProjection R O T 2 le_rfl p hp j) (j + 1)
    (rewind_top_zero R O T p hp (j + 1) j (by omega))

/-- The genuine infinite-cycle object at a nonnegative top position is
zero, since all of its original product coordinates vanish. -/
theorem isZero_cyclesInfinity_top (p : ℤ) (hp : 0 ≤ p) :
    IsZero (initialPageCyclesInfinity (sequence R O T) (p, 0) : ModuleCat.{max u v} R) := by
  let f := (initialPageCyclesInfinity (sequence R O T) (p, 0)).arrow ≫
    (sequencePageTwoIso R O T p 0).hom
  have hf : f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · funext hp' hq j
      have h := initialPageCyclesInfinity_top_projection R O T p hp j
      have hx := congrArg (fun g => g x) h
      simpa only [topProjection, topEvaluation, sequencePageTwoIso, ModuleCat.comp_apply] using hx
    · apply Prod.ext
      · funext hp' hq hk
        have := hq.down
        exfalso
        omega
      · apply Prod.ext
        · funext hp' hq hk
          have := hq.down
          exfalso
          omega
        · funext hs
          have := hs.down
          exfalso
          omega
  letI : Mono f := inferInstance
  exact IsZero.of_mono_eq_zero f hf

/-- The genuine infinity quotient of a top cancellation position is zero. -/
theorem isZero_infinity_top (p : ℤ) (hp : 0 ≤ p) :
    IsZero (initialPageInfinity (sequence R O T) (p, 0)) := by
  change IsZero (cokernel (Subobject.ofLE
    (initialPageBoundariesInfinity (sequence R O T) (p, 0))
    (initialPageCyclesInfinity (sequence R O T) (p, 0))
    (initialPageBoundariesInfinity_le_cycles (sequence R O T) (p, 0))))
  exact IsZero.of_epi (cokernel.π _) (isZero_cyclesInfinity_top R O T p hp)

/-- Every lower cancellation position has zero genuine infinity term,
because its original cell is zero at a sufficiently late finite page. -/
theorem isZero_infinity_lower (p q : ℤ) (hq : q < 0) :
    IsZero (initialPageInfinity (sequence R O T) (p, q)) := by
  let k := (1 - q).toNat + 1
  have hk : 1 ≤ k := by omega
  have hgap : 1 - q < 2 + (k : ℤ) := by omega
  have heq : ((2 + (k : ℤ)) - 2).toNat = k := by omega
  have hz : IsZero (ModuleCat.of R (Cell O T ((2 + (k : ℤ)) - 2).toNat p q)) := by
    rw [heq]
    exact cell_isZero R O T k p q (cell_eq_zero_lower_late O T k p q hk hq hgap)
  exact isZero_initialPageInfinity_of_isZero_page (sequence R O T) (p, q) k
    (hz.of_iso (pageAtXIso R O T (2 + (k : ℤ)) (by omega) (p, q)))

/-- Every genuine infinity term of the native product cancellation
spectral sequence is zero. No convergence or filtration certificate is an input. -/
theorem isZero_infinity (i : ℤ × ℤ) : IsZero (initialPageInfinity (sequence R O T) i) := by
  obtain ⟨p, q⟩ := i
  by_cases hp : 0 ≤ p
  · rcases lt_trichotomy q 0 with hq | hq | hq
    · exact isZero_infinity_lower R O T p q hq
    · subst q
      exact isZero_infinity_top R O T p hp
    · have hz := cell_isZero R O T 0 p q (cell_eq_zero_of_snd_pos O T 0 p q hq)
      exact isZero_initialPageInfinity_of_isZero_page (sequence R O T) (p, q) 0
        (hz.of_iso (sequencePageTwoIso R O T p q))
  · have hp' : p < 0 := by omega
    have hz := cell_isZero R O T 0 p q (cell_eq_zero_of_fst_neg O T 0 p q hp')
    exact isZero_initialPageInfinity_of_isZero_page (sequence R O T) (p, q) 0
      (hz.of_iso (sequencePageTwoIso R O T p q))

end CategoryTheory.SpectralSequence.ProductCancellation
