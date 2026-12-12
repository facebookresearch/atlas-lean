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

import MathlibExt.Algebra.Homology.SpectralSequence.LengthEuler
import Mathlib.Data.Rat.Defs

/-!
# A nonzero rational spectral Euler sum

Every page is ℚ at bidegree (0,0) and zero elsewhere. The page-to-successor maps are
constructed from native zero-differential homology. The finite support and finite length
premises are proved from this actual model, and the general spectral Euler theorem
recovers the nonzero value 1 on every later page.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace RationalLengthEulerTests

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev shape (r : ℤ) := ComplexShape.spectralSequenceNat ⟨-r, r - 1⟩

private def page (r : ℤ) : HomologicalComplex C (shape r) where
  X pq := if pq = (0, 0) then Q else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private def S : SpectralSequence C shape 1 where
  page r _ := page r
  iso r r' pq _ _ :=
    (ShortComplex.HomologyData.ofZeros ((page r).sc pq) rfl rfl).left.homologyIso ≪≫
      eqToIso (by rfl)

private theorem support (r : ℤ) (hr : 1 ≤ r) (p q : ℕ) (h : 0 < p ∨ 0 < q) :
    IsZero ((S.page r hr).X (p, q)) := by
  have hpq : (p, q) ≠ (0, 0) := by
    intro he
    have hp := congrArg Prod.fst he
    have hq := congrArg Prod.snd he
    simp only [Prod.fst, Prod.snd] at hp hq
    rcases h with h | h <;> omega
  change IsZero (if (p, q) = (0, 0) then Q else (0 : C))
  simpa only [if_neg hpq] using (isZero_zero : IsZero (0 : C))

private theorem finiteLength (r : ℤ) (hr : 1 ≤ r) (p : ℕ) (hp : p ≤ 0)
    (q : ℕ) (hq : q ≤ 0) : Module.length ℚ ((S.page r hr).X (p, q)) ≠ ⊤ := by
  have hp0 : p = 0 := by omega
  have hq0 : q = 0 := by omega
  subst p
  subst q
  change Module.length ℚ ℚ ≠ ⊤
  rw [Module.length_eq_one]
  simp

example : S.lengthEuler 2 (by omega) 0 0 = 1 := by
  simp [CategoryTheory.SpectralSequence.lengthEuler, S, page, Module.length_eq_one]

example : S.lengthEuler 3 (by omega) 0 0 = S.lengthEuler 2 (by omega) 0 0 :=
  (S.lengthEuler_succ 2 (by omega) 0 0 (finiteLength 2 (by omega))
    (support 2 (by omega))).2.2

example : S.lengthEuler 5 (by omega) 0 0 = 1 := by
  have h := (S.lengthEuler_from_secondPage 0 0 (finiteLength 2 (by omega))
    (support 2 (by omega)) 3).2.2
  have hzero : S.lengthEuler 2 (by omega) 0 0 = 1 := by
    simp [CategoryTheory.SpectralSequence.lengthEuler, S, page, Module.length_eq_one]
  exact h.trans hzero

example : S.lengthEuler 5 (by omega) 0 0 ≠ 0 := by
  have h := (S.lengthEuler_from_secondPage 0 0 (finiteLength 2 (by omega))
    (support 2 (by omega)) 3).2.2
  have hzero : S.lengthEuler 2 (by omega) 0 0 = 1 := by
    simp [CategoryTheory.SpectralSequence.lengthEuler, S, page, Module.length_eq_one]
  rw [h, hzero]
  decide

example : IsZero ((S.page 5 (by omega)).X (1, 0)) :=
  (S.lengthEuler_from_secondPage 0 0 (finiteLength 2 (by omega))
    (support 2 (by omega)) 3).2.1 1 0 (by omega)

end RationalLengthEulerTests
