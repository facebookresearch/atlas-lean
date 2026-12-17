/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftOriginalPrefixTerms

/-!
# Actual original finite cutoffs of the literal shift completion

The completion differential is $\partial(x)_i=sx_{i+1}-x_i$.
Its length-$N$ cutoff retains lower rows $0,\ldots,N$ and upper rows
$0,\ldots,N-1$. Thus it commutes with the literal finite-window
differential, including the window with empty upper term.

The cutoffs are native cochain maps from the actual completion complex.
Successive cutoff is the original finite-window truncation, with every
remaining row index unchanged. These maps provide the degreewise square
needed to identify the original graded mixed finite-prefix quotient.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Actual original finite lower cutoff of the completion.**

The linear map $W\to V^{N+1}$ retains precisely the original rows
$0,\ldots,N$. It uses their original finite indices.

Source: derived here. -/
def directSumShiftCompletionLowerCut (N : ℕ) :
    directSumShiftCompletedCoordinates k →ₗ[k] directSumShiftWindowLower k N where
  toFun x i := x i.val
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl

/-- **Actual original finite upper cutoff of the completion.**

The linear map $W\to V^N$ retains upper rows $0,\ldots,N-1$,
corresponding to original positive weights $1,\ldots,N$.

Source: derived here. -/
def directSumShiftCompletionUpperCut (N : ℕ) :
    directSumShiftCompletedCoordinates k →ₗ[k] directSumShiftWindowUpper k N where
  toFun x i := x i.val
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl

/-- **Original finite cutoff square for the completed differential.**

The actual maps satisfy $\partial_N\operatorname{cut}_{N+1}=
\operatorname{cut}_N\partial$ in every original upper row.

Source: derived here. -/
theorem directSumShiftCompletionDifferential_cut (N : ℕ)
    (x : directSumShiftCompletedCoordinates k) :
    directSumShiftWindowDifferential k N (directSumShiftCompletionLowerCut k N x) =
      directSumShiftCompletionUpperCut k N (directSumShiftCompletedDifferential k x) := by
  funext i
  rfl

/-- **Actual degreewise original cutoff on supported completion terms.**

The degree map sends $(x,y)$ to the original finite lower and upper
cutoffs. It retains the same supported total degree in the finite-window
term submodule.

Source: derived here. -/
def directSumShiftCompletionDegreeCut (N : ℕ) (n : ℤ) :
    directSumShiftCompletionDegree k n →ₗ[k] directSumShiftWindowDegree k N n where
  toFun z := ⟨(directSumShiftCompletionLowerCut k N z.val.1,
      directSumShiftCompletionUpperCut k N z.val.2), by
    constructor
    · by_cases h : n = -1
      · exact Or.inl h
      · exact Or.inr (by simp [z.property.1.resolve_left h])
    · by_cases h : n = 0
      · exact Or.inl h
      · exact Or.inr (by simp [z.property.2.resolve_left h])⟩
  map_add' := by intro x y; apply Subtype.ext; rfl
  map_smul' := by intro a x; apply Subtype.ext; rfl

/-- **Actual original completion-to-window cochain map.**

The native cochain map is the degreewise original finite cutoff.
Its adjacent differential square is the literal component equation
$\partial_N\operatorname{cut}=\operatorname{cut}\partial$.

Source: derived here. -/
def directSumShiftCompletionCut (N : ℕ) :
    directSumShiftCompletionComplex k ⟶ directSumShiftWindowComplex k N :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (directSumShiftCompletionDegreeCut k N n))
    (fun n => by
      rw [directSumShiftCompletionComplex_d, directSumShiftWindowComplex_d]
      ext z
      apply Subtype.ext
      by_cases h : n = -1
      · simpa [directSumShiftCompletionDegreeCut,
          directSumShiftCompletionDegreeDifferential, directSumShiftWindowDegreeDifferential, h]
          using congrArg (fun y => ((0 : directSumShiftWindowLower k N), y))
            (directSumShiftCompletionDifferential_cut k N z.val.1).symm
      · simp [directSumShiftCompletionDegreeCut,
          directSumShiftCompletionDegreeDifferential, directSumShiftWindowDegreeDifferential, h])

/-- **Original successor cutoff law.**

Cutting to length $N+1$ and then applying the actual finite-window drop
is the original length-$N$ cutoff. This identity holds on the same
completion complex and every original retained coordinate.

Source: derived here. -/
theorem directSumShiftCompletionCut_drop (N : ℕ) :
    directSumShiftCompletionCut k (N + 1) ≫ directSumShiftWindowDrop k N =
      directSumShiftCompletionCut k N := by
  ext n z
  apply Subtype.ext
  rfl

end CochainComplex.NegativeCyclic
