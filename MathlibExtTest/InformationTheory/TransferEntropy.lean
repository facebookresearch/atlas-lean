/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.TransferEntropy

@[expose] public section

/-!
# Tests for transfer entropy

A deterministic law, with histories of length two, has transfer entropy `0`, computed through the
conditional mutual information, and so meets the independence criterion and the mean-divergence
formula. The existence theorem gives a law of two binary processes whose two transfer entropies
differ.
-/

open InformationTheory

namespace MathlibExtTest.InformationTheory.TransferEntropy

/-- A point mass on `(i_{n+1}, i^{(2)}_n, j^{(2)}_n)`. -/
noncomputable def pt : PMF (Bool × (Fin 2 → Bool) × (Fin 2 → Bool)) :=
  PMF.pure (true, ![false, true], ![true, true])

/-- The point mass has transfer entropy `0`, as a conditional mutual information. -/
theorem transferEntropy_pt : transferEntropy pt = 0 := by
  rw [(transferEntropy_eq_cmi pt).2.1, finiteConditionalMutualInformation_eq]
  simp [pt, PMF.pure_map]

/-- The independence criterion holds for the point mass. -/
example : ∀ a x y, pt (a, x, y) * (pt.map fun t ↦ t.2.1) x =
    (pt.map fun t ↦ (t.1, t.2.1)) (a, x) * (pt.map fun t ↦ t.2) (x, y) :=
  (transferEntropy_eq_cmi pt).2.2.2.1 transferEntropy_pt

/-- The mean divergence of item 1 is `0` on the point mass. -/
example : ∑ x, ∑ y, ((pt.map fun t ↦ t.2) (x, y)).toReal *
    ∑ a, (pt (a, x, y)).toReal / ((pt.map fun t ↦ t.2) (x, y)).toReal *
      Real.logb 2 ((pt (a, x, y)).toReal / ((pt.map fun t ↦ t.2) (x, y)).toReal /
        (((pt.map fun t ↦ (t.1, t.2.1)) (a, x)).toReal / ((pt.map fun t ↦ t.2.1) x).toReal)) =
    0 := by
  rw [← (transferEntropy_eq_cmi pt).1, transferEntropy_pt]

/-- Transfer entropy is not symmetric: for the law of the existence theorem, the transfer entropy
from `J` to `I` is not the one from `I` to `J`. -/
example : ∃ w : PMF (Fin 2 → Bool × Bool),
    transferEntropy (w.map fun x ↦ ((x 1).1, fun _ : Fin 1 ↦ (x 0).1, fun _ : Fin 1 ↦ (x 0).2)) ≠
      transferEntropy
        (w.map fun x ↦ ((x 1).2, fun _ : Fin 1 ↦ (x 0).2, fun _ : Fin 1 ↦ (x 0).1)) := by
  obtain ⟨w, -, h1, h0, -⟩ := exists_transferEntropy_directed_nonlinear
  exact ⟨w, by rw [h1, h0]; norm_num⟩

end MathlibExtTest.InformationTheory.TransferEntropy
