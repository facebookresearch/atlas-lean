/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.DeletionStability

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- Uniform deletion stability `β` bounds the absolute loss change from replacing one
training example by `2 * β`. The full and shorter fits are `A` and `B`, on ordered samples
of sizes `n + 1` and `n`; when `n = 0`, deletion leaves the empty tuple.

Source: O. Bousquet and A. Elisseeff, *Stability and Generalization*, JMLR 2 (2002),
Definition 6 and the replacement discussion on p. 504. -/
public theorem_wanted IsDeletionStable.abs_loss_sub_replacement_le {Z H : Type*} {n : ℕ}
    (L : H → Z → ℝ) (A : (Fin (n + 1) → Z) → H) (B : (Fin n → Z) → H) (β : ℝ)
    (h : IsDeletionStable L A B β) (S : Fin (n + 1) → Z) (i : Fin (n + 1)) (z' z : Z) :
    |L (A S) z - L (A (Function.update S i z')) z| ≤ 2 * β

end CSLibExt.MachineLearning.GeneralizationBounds
