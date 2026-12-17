/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Combinatorics.GoodLTCodesWanted
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace InformationTheory

open MathlibExt.Combinatorics.GoodLTCodesWanted.GoodLTC
open scoped NNReal

/-- **Constant rate, distance, and locality (c³-LTC) families.** A family of binary linear
codes is good and has testers with a uniform query bound and positive soundness exactly
when its lengths tend to infinity, its dimensions and minimum distances have uniform
positive linear lower bounds, and each code is the kernel of a parity-check matrix with
uniformly bounded row weights and positive normalized syndrome soundness.

Block lengths are positive, as in the usual rate and relative-distance conventions;
matrices have a positive finite number of rows so normalized syndrome weights are defined.
The constants are existential on each side: changing from a general local-view tester to
uniform sampling of parity checks may change the soundness constant. Repeated rows are
allowed. The symbol c³ denotes the three constant parameters, not a numeric cube.

Sources: Dinur, Evra, Livne, Lubotzky, and Mozes, "Locally testable codes with constant rate,
distance, and locality", STOC 2022, https://arxiv.org/abs/2111.04808; Panteleev and Kalachev,
"Asymptotically good quantum and locally testable classical LDPC codes", STOC 2022,
https://arxiv.org/abs/2111.03654; Goldreich, "On the locally testable code of Dinur et al.
(2021)", https://eccc.weizmann.ac.il/report/2021/175/. -/
theorem_wanted c3LocallyTestableFamily_iff_parityCheck
    (N : ℕ → ℕ) (C : (i : ℕ) → BinaryCode (N i)) (hN : ∀ i, 0 < N i) :
    (IsGood C ∧ ∃ (q : ℕ) (κ : ℝ≥0), 0 < κ ∧ ∀ i, Nonempty (LTC q κ (C i))) ↔
      (Filter.Tendsto N Filter.atTop Filter.atTop ∧
        ∃ (r δ : ℝ), 0 < r ∧ 0 < δ ∧
          ∃ (q : ℕ) (κ : ℝ≥0), 0 < κ ∧
            ∀ i, r * (N i : ℝ) ≤ (dim (C i) : ℝ) ∧
              δ * (N i : ℝ) ≤ (distance (C i) : ℝ) ∧
              ∃ m : ℕ, 0 < m ∧
                ∃ H : Matrix (Fin m) (Fin (N i)) (ZMod 2),
                  C i = LinearMap.ker H.mulVecLin ∧
                  (∀ a : Fin m, hammingNorm (H a) ≤ q) ∧
                  ∀ w : Fin (N i) → ZMod 2,
                    (hammingNorm (H.mulVec w) : ℝ) / m ≥
                      (κ : ℝ) * ((distanceFrom (C i) w : ℝ) / N i))

end InformationTheory
