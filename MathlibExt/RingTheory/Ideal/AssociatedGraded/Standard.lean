/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Avocado
module

public import Mathlib.Algebra.Module.SpanRank
public import MathlibExt.Algebra.DirectSum.InternalGradeAlgebra
public import MathlibExt.RingTheory.GradedAlgebra.Standard
public import MathlibExt.RingTheory.Ideal.AssociatedGraded.Ring

/-!
# Degree-one presentations from generators of an ideal

Let `I` be an ideal of a commutative ring `R`. A family `g : Fin r → R` spanning `I` gives
degree-one elements of `gr_I R = ⨁ n, I^n / I^(n+1)`, namely the included classes of the
generators modulo `I²`. These elements generate the total associated-graded algebra over
`R/I` and define a standard graded presentation with `r` generators.

For a finitely generated ideal, a family of size `I.spanFinrank` is chosen before forming
the presentation. This cardinality is minimal for generators of `I` as an `R`-module; the
degree-one family is the image of the chosen ideal generators.

See Atiyah–Macdonald, *Introduction to Commutative Algebra*, Chapter 11.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ideal

universe u

variable {R : Type u} [CommRing R]

/-- Degree-one symbols of a spanning family generate the ideal-adic graded algebra. -/
theorem associatedGraded_adjoin_degreeOne_eq_top
    (I : Ideal R) {r : ℕ} (g : Fin r → R)
    (hg : Ideal.span (Set.range g) = I) :
    Algebra.adjoin (R ⧸ I)
      (Set.range fun i =>
        DirectSum.of I.adicGradedPiece 1
          (I.adicSymbol 1
            ⟨g i, by
              simpa only [pow_one] using
                hg.le (Ideal.subset_span ⟨i, rfl⟩)⟩)) = ⊤ := by
  let gen : Fin r → I.adicAssociatedGraded := fun i =>
    DirectSum.of I.adicGradedPiece 1
      (I.adicSymbol 1
        ⟨g i, by
          simpa only [pow_one] using
            hg.le (Ideal.subset_span ⟨i, rfl⟩)⟩)
  let P : Subalgebra (R ⧸ I) I.adicAssociatedGraded :=
    Algebra.adjoin (R ⧸ I) (Set.range gen)
  change P = ⊤
  apply top_unique
  intro z hz
  clear hz
  induction z using DirectSum.induction_on with
  | zero => exact P.zero_mem
  | add x y hx hy => exact P.add_mem hx hy
  | of n q =>
      obtain ⟨x, rfl⟩ := I.adicSymbol_surjective n q
      exact Submodule.pow_induction_on_right'
        (M := (I : Submodule R R))
        (C := fun n x hx =>
          DirectSum.of I.adicGradedPiece n
            (I.adicSymbol n ⟨x, hx⟩) ∈ P)
        (fun a => by
          have h := P.algebraMap_mem (Ideal.Quotient.mk I a)
          rw [DirectSum.algebraMap_apply,
            I.associatedGradedGAlgebra_toFun_mk] at h
          exact h)
        (fun x y n hx hy hxP hyP => by
          have heq : (⟨x + y, Submodule.add_mem _ hx hy⟩ :
              (I ^ n : Ideal R)) = ⟨x, hx⟩ + ⟨y, hy⟩ := by
            apply Subtype.ext
            rfl
          rw [heq, map_add, map_add]
          exact P.add_mem hxP hyP)
        (fun n x hx hxP m hm => by
          have hm' : m ∈ Submodule.span R (Set.range g) := by
            rw [Ideal.submodule_span_eq, hg]
            exact hm
          refine Submodule.span_induction
            (p := fun m hmSpan =>
              DirectSum.of I.adicGradedPiece (n + 1)
                (I.adicSymbol (n + 1)
                  ⟨x * m, Ideal.mul_mem_mul hx (by
                    rw [← hg, ← Ideal.submodule_span_eq]
                    exact hmSpan)⟩) ∈ P)
            ?_ ?_ ?_ ?_ hm'
          · intro y hy
            obtain ⟨i, rfl⟩ := hy
            have hgen : gen i ∈ P :=
              Algebra.subset_adjoin ⟨i, rfl⟩
            have hmul := P.mul_mem hxP hgen
            dsimp only [gen] at hmul
            rw [DirectSum.of_mul_of] at hmul
            change DirectSum.of I.adicGradedPiece (n + 1)
              (I.adicGradedMul n 1 (I.adicSymbol n ⟨x, hx⟩)
                (I.adicSymbol 1 ⟨g i, by
                  simpa only [pow_one] using
                    hg.le (Ideal.subset_span ⟨i, rfl⟩)⟩)) ∈ P at hmul
            rw [I.adicGradedMul_symbol] at hmul
            exact hmul
          · have hz : I.adicSymbol (n + 1)
                ⟨x * 0, Ideal.mul_mem_mul hx (by
                  rw [← hg, ← Ideal.submodule_span_eq]
                  exact Submodule.zero_mem _)⟩ = 0 := by
              let z0 : (I ^ (n + 1) : Ideal R) := ⟨x * 0, by simp⟩
              change I.adicSymbol (n + 1) z0 = 0
              rw [show z0 = 0 by
                apply Subtype.ext
                change x * 0 = 0
                exact mul_zero x, map_zero]
            rw [hz, map_zero]
            exact P.zero_mem
          · intro a b ha hb ihA ihB
            have heq : (⟨x * (a + b), by
                  rw [mul_add]
                  exact Submodule.add_mem _
                    (Ideal.mul_mem_mul hx (by
                      rw [← hg, ← Ideal.submodule_span_eq]
                      exact ha))
                    (Ideal.mul_mem_mul hx (by
                      rw [← hg, ← Ideal.submodule_span_eq]
                      exact hb))⟩ :
                (I ^ (n + 1) : Ideal R)) =
              ⟨x * a, Ideal.mul_mem_mul hx (by
                rw [← hg, ← Ideal.submodule_span_eq]
                exact ha)⟩ +
                ⟨x * b, Ideal.mul_mem_mul hx (by
                  rw [← hg, ← Ideal.submodule_span_eq]
                  exact hb)⟩ := by
              apply Subtype.ext
              exact mul_add x a b
            rw [heq, map_add, map_add]
            exact P.add_mem ihA ihB
          · intro a m hm ih
            have hsmul := P.smul_mem ih (Ideal.Quotient.mk I a)
            rw [← DirectSum.of_smul, I.adicSymbol_apply,
              Module.Quotient.mk_smul_mk] at hsmul
            rw [I.adicSymbol_apply]
            convert hsmul using 1
            apply congrArg (DirectSum.of I.adicGradedPiece (n + 1))
            apply congrArg Submodule.Quotient.mk
            apply Subtype.ext
            exact mul_left_comm x a m)
        x.2

/-- Let `R` be a commutative ring, `I` an ideal and `g : Fin r → R` satisfy
`Ideal.span (Set.range g) = I`. The degree-one elements obtained by including `[g_i] ∈ I/I²`
into `gr_I R` generate that total algebra over `R/I`. They define a
`StandardGradedPresentation` of `I.adicAssociatedGraded`, with its internal coordinate grading
and with `r` specified generators. -/
noncomputable def associatedGradedStandardPresentationOfSpan
    (I : Ideal R) {r : ℕ} (g : Fin r → R)
    (hg : Ideal.span (Set.range g) = I) :
    GradedAlgebra.StandardGradedPresentation
      (R ⧸ I) I.adicAssociatedGraded
      (DirectSum.internalGrade
        (R ⧸ I) ℕ I.adicGradedPiece)
      r where
  generator i :=
    ⟨DirectSum.of I.adicGradedPiece 1
      (I.adicSymbol 1
        ⟨g i, by
          simpa only [pow_one] using
            hg.le (Ideal.subset_span ⟨i, rfl⟩)⟩),
      (DirectSum.mem_internalGrade_iff
        (R ⧸ I) ℕ I.adicGradedPiece _ 1).2 ⟨_, rfl⟩⟩
  adjoin_eq_top := associatedGraded_adjoin_degreeOne_eq_top I g hg

/-- Let `R` be a commutative ring, `I` an ideal and `g : Fin r → R` span `I`. For every
`i : Fin r`, the underlying total element of the `i`-th generator in
`associatedGradedStandardPresentationOfSpan I g hg` equals
`DirectSum.of I.adicGradedPiece 1 [g_i]`, where `[g_i]` is its initial form in `I/I²`.
The membership of `g i` in `I` follows from the spanning hypothesis. -/
@[simp]
theorem coe_associatedGradedStandardPresentationOfSpan_generator
    (I : Ideal R) {r : ℕ} (g : Fin r → R)
    (hg : Ideal.span (Set.range g) = I) (i : Fin r) :
    ((I.associatedGradedStandardPresentationOfSpan g hg).generator i :
        I.adicAssociatedGraded) =
      DirectSum.of I.adicGradedPiece 1
        (I.adicSymbol 1
          ⟨g i, by
            simpa only [pow_one] using
              hg.le (Ideal.subset_span ⟨i, rfl⟩)⟩) := by
  rfl

/-- Enumerate a chosen minimum-cardinality generating set of a finitely generated ideal
by its span finrank. -/
noncomputable def associatedGradedSpanFinrankGenerators
    (I : Ideal R) (hI : I.FG) :
    {g : Fin I.spanFinrank → R // Ideal.span (Set.range g) = I} := by
  classical
  have hIFG : (I : Submodule R R).FG := by
    rcases hI with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simpa only [Ideal.submodule_span_eq] using ht
  let S : Set R := (I : Submodule R R).generators
  have hS : S.Finite := Submodule.FG.finite_generators hIFG
  let s : Finset R := hS.toFinset
  have hsCard : s.card = I.spanFinrank := by
    change hS.toFinset.card = I.spanFinrank
    rw [← Set.ncard_eq_toFinset_card S hS]
    exact Submodule.FG.generators_ncard hIFG
  let e : s ≃ Fin I.spanFinrank := Finset.equivFinOfCardEq hsCard
  let g : Fin I.spanFinrank → R := fun i => (e.symm i : s).1
  refine ⟨g, ?_⟩
  have hrange : Set.range g = S := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (hS.mem_toFinset).mp (e.symm i : s).2
    · intro hx
      let y : s := ⟨x, (hS.mem_toFinset).mpr hx⟩
      exact ⟨e y, by simp [g, y]⟩
  rw [← Ideal.submodule_span_eq]
  simpa only [hrange, S] using Submodule.span_generators (I : Submodule R R)

/-- The chosen minimum-cardinality finrank-indexed family spans the ideal. -/
theorem associatedGradedSpanFinrankGenerators_span (I : Ideal R) (hI : I.FG) :
    Ideal.span (Set.range (associatedGradedSpanFinrankGenerators I hI).1) = I :=
  (associatedGradedSpanFinrankGenerators I hI).2

/-- For a finitely generated ideal `I` in a commutative ring `R`, enumerate a chosen
minimum-cardinality family of `R`-module generators with cardinality `I.spanFinrank`. Their
degree-one symbols give a `StandardGradedPresentation` over `R/I` of the total associated-graded
ring, with its internal coordinate grading and exactly `I.spanFinrank` specified generators. -/
@[no_expose]
noncomputable def associatedGradedStandardPresentation
    (I : Ideal R) (hI : I.FG) :
    GradedAlgebra.StandardGradedPresentation
      (R ⧸ I) I.adicAssociatedGraded
      (DirectSum.internalGrade
        (R ⧸ I) ℕ I.adicGradedPiece)
      I.spanFinrank :=
  I.associatedGradedStandardPresentationOfSpan
    (associatedGradedSpanFinrankGenerators I hI).1
    (associatedGradedSpanFinrankGenerators I hI).2

/-- The minimal-generator presentation is the spanning-family presentation for the chosen
minimum-cardinality finrank-indexed generators. This identifies its actual generators. -/
theorem associatedGradedStandardPresentation_eq (I : Ideal R) (hI : I.FG) :
    I.associatedGradedStandardPresentation hI =
      I.associatedGradedStandardPresentationOfSpan
        (associatedGradedSpanFinrankGenerators I hI).1
        (associatedGradedSpanFinrankGenerators I hI).2 := by
  unfold associatedGradedStandardPresentation
  rfl

end Ideal
