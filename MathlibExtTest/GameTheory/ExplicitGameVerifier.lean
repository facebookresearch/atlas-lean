/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finsupp.Fin
public import MathlibExt.Analysis.Convex.StdSimplex
public import MathlibExt.GameTheory.ExplicitGameVerifier
public import MathlibExt.GameTheory.ExplicitGameVerifier.Specification

/-!
# Concrete diagnostics for computable explicit-game verifiers

Small diagnostic checks exercising the two Boolean checks
`ExplicitGame.isApproxNash` and `ExplicitBimatrix.isApproxNash` on typed
`Convexity.StdSimplex ℚ` probabilities, and auditing their specification theorems.
Checking only; no search claim.
-/

namespace MathlibExtTest.GameTheory.ExplicitGameVerifier

open Convexity MathlibExt.GameTheory

/-- `Fin 2` simplex constructor from concrete coordinates. -/
private noncomputable def mkFin2 (p0 p1 : ℚ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1)
    (hsum : p0 + p1 = 1) : StdSimplex ℚ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm (fun b : Fin 2 => if b.val = 0 then p0 else p1)
  nonneg := fun a => by
    have hcoe : ∀ b : Fin 2,
        (Finsupp.equivFunOnFinite.symm
          (fun b : Fin 2 => if b.val = 0 then p0 else p1)) b =
          (if b.val = 0 then p0 else p1) := fun _ => rfl
    fin_cases a
    · rw [hcoe]
      simpa using h0
    · rw [hcoe]
      simpa using h1
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Fin.sum_univ_two]
    simpa using hsum

/-- `Fin 1` simplex constructor. -/
private noncomputable def mkFin1 : StdSimplex ℚ (Fin 1) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 => (1 : ℚ))
  nonneg := fun a => by
    have hcoe : ∀ b : Fin 1,
        (Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 => (1 : ℚ))) b = (1 : ℚ) :=
      fun _ => rfl
    fin_cases a
    rw [hcoe]
    decide +kernel
  total := by
    have hcoe : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 => (1 : ℚ))) 0 =
        (1 : ℚ) := rfl
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Fin.sum_univ_one, hcoe]

/-- Simplex weights `(1/4, 3/4)` on `Fin 2`. -/
private noncomputable def s14 : StdSimplex ℚ (Fin 2) :=
  mkFin2 (1 / 4) (3 / 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Uniform simplex on `Fin 2`. -/
private noncomputable def sUniform2 : StdSimplex ℚ (Fin 2) :=
  mkFin2 (1 / 2) (1 / 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Pure action `0` on `Fin 2`. -/
private noncomputable def sPure0 : StdSimplex ℚ (Fin 2) :=
  mkFin2 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Pure action `1` on `Fin 2`. -/
private noncomputable def sPure1 : StdSimplex ℚ (Fin 2) :=
  mkFin2 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Row weights `(99/100, 1/100)` on `Fin 2`. -/
private noncomputable def sRow99 : StdSimplex ℚ (Fin 2) :=
  mkFin2 (99 / 100) (1 / 100) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Unique simplex on `Fin 1`. -/
private noncomputable def sOne1 : StdSimplex ℚ (Fin 1) :=
  mkFin1

/-- One player with two actions paying `(-2, 0)`. -/
private def GOne : ExplicitGame where
  numPlayers := 1
  numStrategies := fun _ => 2
  numStrategies_pos := fun _ => by decide +kernel
  payoff := fun _ s => if (s 0).val = 0 then (-2) else 0

/-- Profile `(1/4, 3/4)` for the one-player game. -/
private noncomputable def sigmaOne :
    (i : Fin GOne.numPlayers) → StdSimplex ℚ (GOne.Strategy i) :=
  fun _ => s14

/-- Zero-player game. -/
private def GZero : ExplicitGame where
  numPlayers := 0
  numStrategies := fun i => Fin.elim0 i
  numStrategies_pos := fun i => Fin.elim0 i
  payoff := fun i => Fin.elim0 i

/-- Vacuous profile for the zero-player game. -/
private noncomputable def sigmaZero :
    (i : Fin GZero.numPlayers) → StdSimplex ℚ (GZero.Strategy i) :=
  fun i => Fin.elim0 i

/-- Matching pennies: `A = [[1,-1],[-1,1]]`, `B = -A`. -/
private def GMp : ExplicitBimatrix where
  rows := 2
  cols := 2
  rows_pos := by decide +kernel
  cols_pos := by decide +kernel
  rowPayoff := fun i j => if i.val = j.val then 1 else (-1)
  colPayoff := fun i j => if i.val = j.val then (-1) else 1

/-- Two-row one-column game with `A = [[1],[0]]`, `B = 0`. -/
private def G21 : ExplicitBimatrix where
  rows := 2
  cols := 1
  rows_pos := by decide +kernel
  cols_pos := by decide +kernel
  rowPayoff := fun i _ => if i.val = 0 then 1 else 0
  colPayoff := fun _ _ => 0

example : ExplicitGame.isApproxNash GOne sigmaOne (1 / 2) = true := by
  decide +kernel

example : ExplicitGame.isApproxNash GOne sigmaOne (49 / 100) = false := by
  decide +kernel

example : ExplicitGame.isApproxNash GOne sigmaOne 0 = false := by
  decide +kernel

example : ExplicitGame.isApproxNash GZero sigmaZero 0 = true := by
  decide +kernel

example : ExplicitGame.isApproxNash GZero sigmaZero (-1) = false :=
  ExplicitGame.isApproxNash_neg_eps GZero sigmaZero (-1) (by decide +kernel)

example : ExplicitBimatrix.isApproxNash GMp sUniform2 sUniform2 0 = true := by
  decide +kernel

example : ExplicitBimatrix.isApproxNash GMp sPure0 sPure0 (199 / 100) = false := by
  decide +kernel

example : ExplicitBimatrix.isApproxNash GMp sPure0 sPure0 2 = true := by
  decide +kernel

example : ExplicitBimatrix.isApproxNash GMp sPure0 sPure1 0 = false := by
  decide +kernel

example : ExplicitBimatrix.isApproxNash GMp sUniform2 sUniform2 (-1) = false :=
  ExplicitBimatrix.isApproxNash_neg_eps GMp sUniform2 sUniform2 (-1)
    (by decide +kernel)

example : ExplicitBimatrix.isApproxNash G21 sRow99 sOne1 (1 / 100) = true := by
  decide +kernel

example : ExplicitBimatrix.isApproxNash G21 sRow99 sOne1 (99 / 10000) = false := by
  decide +kernel

#print axioms MathlibExt.GameTheory.ExplicitGame.isApproxNash
#print axioms MathlibExt.GameTheory.ExplicitBimatrix.isApproxNash
#print axioms MathlibExt.GameTheory.ExplicitGame.isApproxNash_neg_eps
#print axioms MathlibExt.GameTheory.ExplicitBimatrix.isApproxNash_neg_eps
#print axioms MathlibExt.GameTheory.ExplicitGame.isApproxNash_iff_isAdditiveApproxNashCost
#print axioms MathlibExt.GameTheory.ExplicitGame.isApproxNash_iff_forall_mixed
#print axioms MathlibExt.GameTheory.ExplicitGame.isApproxNash_zero_iff_isMixedNash
#print axioms MathlibExt.GameTheory.ExplicitBimatrix.isApproxNash_iff_isAdditiveApproxBimatrixNash
#print axioms MathlibExt.GameTheory.ExplicitBimatrix.isApproxNash_iff_forall_mixed
#print axioms MathlibExt.GameTheory.ExplicitBimatrix.isApproxNash_zero_iff_isBimatrixNash

end MathlibExtTest.GameTheory.ExplicitGameVerifier
