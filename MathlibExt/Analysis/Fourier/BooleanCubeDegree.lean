/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import MathlibExt.Analysis.Fourier.BooleanCube

/-!
# Fourier degree on the Boolean cube

The Fourier support degree counts the largest number of coordinates in a character with a
nonzero coefficient. It gives a numerical form of the predicate `BooleanCube.MultilinearDegreeLE`.

## References

OpenAI, *Unbounded Violations of the Square-Root Degree Bound*, p. 1 (2026), defines
Fourier degree as the maximum size of a set with nonzero coefficient. Its
[Lean formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SquareRootDegree.lean#L30-L32)
uses the same finite supremum; here it is expressed using the `BooleanCube` library's coefficients.
-/

namespace BooleanCube

/-- **Fourier support degree.** The maximum cardinality of a set with a nonzero
Fourier coefficient, with value zero when the support is empty. -/
@[expose] public noncomputable def fourierSupportDegree (n : ℕ) (f : BoolCube n → ℝ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => boolFourierCoeff n f S ≠ 0)).sup Finset.card

/-- **Fourier support degree and degree bounds.** The support maximum is at
most $d$ exactly when every Fourier coefficient on more than $d$ coordinates
vanishes. -/
public theorem fourierSupportDegree_le_iff (n : ℕ) (f : BoolCube n → ℝ) (d : ℕ) :
    fourierSupportDegree n f ≤ d ↔ MultilinearDegreeLE n f d := by
  classical
  constructor
  · intro h S hS
    by_contra hn
    have hmem : S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun U => boolFourierCoeff n f U ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    have hcard : S.card ≤ fourierSupportDegree n f := Finset.le_sup (f := Finset.card) hmem
    exact (not_lt_of_ge (hcard.trans h)) hS
  · intro h
    unfold fourierSupportDegree
    apply Finset.sup_le
    intro S hS
    exact le_of_not_gt fun hlt => (Finset.mem_filter.mp hS).2 (h S hlt)

/-- **Nonzero Fourier coefficients bound the support degree.** If the Fourier
coefficient at `S` is nonzero, then `S.card` is at most the support degree. -/
public theorem card_le_fourierSupportDegree (n : ℕ) (f : BoolCube n → ℝ) {S : Finset (Fin n)}
    (hS : boolFourierCoeff n f S ≠ 0) : S.card ≤ fourierSupportDegree n f := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

end BooleanCube
