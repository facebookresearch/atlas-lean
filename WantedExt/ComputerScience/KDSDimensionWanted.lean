/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

public section

namespace Cslib.MachineLearning.PACLearning

/-- For positive `k` and `d`, a `k`-pseudo-cube is a finite nonempty subset of `Y^d` in which
each vector has at least `k` other members agreeing with it off each chosen coordinate. The
predicate is false if either parameter is zero. -/
def IsKPseudoCube {Y : Type*} (k d : ℕ) (B : Set (Fin d → Y)) : Prop :=
  1 ≤ k ∧ 1 ≤ d ∧ B.Finite ∧ B.Nonempty ∧
    ∀ b ∈ B, ∀ i : Fin d,
      k ≤ {b' | b' ∈ B ∧ b' ≠ b ∧ ∀ j : Fin d, j ≠ i → b' j = b j}.ncard

/-- Project every hypothesis onto the coordinates of a tuple. -/
def tupleProjection {X Y : Type*} {d : ℕ} (H : ConceptClass X Y)
    (x : Fin d → X) : Set (Fin d → Y) :=
  (fun h i => h (x i)) '' H

/-- For positive `k`, the empty tuple is shattered exactly when the class is nonempty, and a
tuple of positive length `d` is shattered exactly when its projection contains a `k`-pseudo-cube
of dimension `d`. No tuple is shattered for `k = 0`. -/
def KDSShatters {X Y : Type*} {d : ℕ} (k : ℕ) (H : ConceptClass X Y)
    (x : Fin d → X) : Prop :=
  1 ≤ k ∧ ((d = 0 ∧ H.Nonempty) ∨
    ∃ B : Set (Fin d → Y), B ⊆ tupleProjection H x ∧ IsKPseudoCube k d B)

/-- The supremum of shattered tuple lengths, retaining infinity for unbounded
lengths and returning zero when no positive length is shattered. -/
noncomputable def kDSDimension {X Y : Type*} (k : ℕ) (H : ConceptClass X Y) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : ∃ x : Fin d → X, KDSShatters k H x), (d : ℕ∞)

/-- **The `k`-pseudo-cube and `k`-DS dimension specification.** For positive `k`
and a nonempty hypothesis class, the dimension is the largest shattered tuple
length, or infinity when those lengths are unbounded. Empty tuples are shattered,
and singleton classes have dimension zero. In positive dimension the Boolean
1-pseudo-cubes are exactly the full cubes. A nonempty Boolean class 1-DS shatters a
tuple exactly when its entries are pairwise distinct and it VC-shatters their set. The
dimension therefore equals the supremum of
VC-shattered finite-set sizes, including infinity. Its equality with the
natural-number-valued `vcDim` requires `HasFiniteVCDim`.

The pseudo-cube definition is Definition 4 of M. Charikar and C. Pabbaraju,
*A Characterization of List Learnability*, STOC (2023), arXiv:2211.04956.
For `k = 1`, see N. Brukhim, D. Carmon, I. Dinur, S. Moran and A. Yehudayoff,
*A Characterization of Multiclass Learnability*, FOCS (2022), arXiv:2203.01550,
and A. Daniely and S. Shalev-Shwartz, *Optimal Learners for Multiclass Problems*,
COLT (2014), PMLR 35. No finiteness assumption is imposed on labels or hypotheses. -/
theorem_wanted kDSDimension_spec {X Y : Type*} (k : ℕ) (hk : 1 ≤ k)
    (H : ConceptClass X Y) (hH : H.Nonempty) :
    (∀ x : Fin 0 → X, KDSShatters k H x) ∧
    (kDSDimension k H = 0 ↔
      ∀ d : ℕ, 1 ≤ d → ∀ x : Fin d → X, ¬ KDSShatters k H x) ∧
    (∀ n : ℕ, kDSDimension k H = (n : ℕ∞) ↔
      (∃ x : Fin n → X, KDSShatters k H x) ∧
      ∀ (d : ℕ) (x : Fin d → X), KDSShatters k H x → d ≤ n) ∧
    (kDSDimension k H = ⊤ ↔
      ∀ n : ℕ, ∃ d : ℕ, n < d ∧ ∃ x : Fin d → X, KDSShatters k H x) ∧
    (∀ h : X → Y, kDSDimension k {h} = 0) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ B : Set (Fin d → Bool),
      IsKPseudoCube 1 d B ↔ B = Set.univ) ∧
    (∀ C : ConceptClass X Bool, C.Nonempty →
      (∀ (d : ℕ) (x : Fin d → X),
        KDSShatters 1 C x ↔ Function.Injective x ∧ SetShatters C (Set.range x)) ∧
      kDSDimension 1 C =
        ⨆ (W : Finset X) (_ : SetShatters C (W : Set X)), (W.card : ℕ∞) ∧
      (HasFiniteVCDim C → kDSDimension 1 C = (vcDim C : ℕ∞)))

end Cslib.MachineLearning.PACLearning
