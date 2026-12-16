/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.HodgeTheory

namespace MathlibExt.Combinatorics.MatroidHodgeTheoryWanted.HodgeTheoryTest

open MathlibExt.Combinatorics.Matroid.Chow

#check @hardLefschetz
#check @hodgeRiemann
#check @ampleHodgeRiemann_chowList

/-- The hard Lefschetz theorem for the class of `I ↦ |I| |E \ I|`. -/
example {α : Type*} (M : _root_.Matroid α) [M.Finite] [M.Loopless] (r : ℕ)
    (hr : M.eRank = r + 1) (q : ℕ) (hq : 2 * q ≤ r) (b : ChowRing M)
    (hb : b ∈ gradedPiece M (r - q)) :
    ∃! a : ChowRing M, a ∈ gradedPiece M q ∧
      ellClass M (fun I => (I.ncard : ℝ) * ((M.E \ I).ncard : ℝ)) ^ (r - 2 * q) * a = b :=
  hardLefschetz M r hr _ (isStrictlySubmodular_ncard_mul_ncard_diff M) q hq b hb

/-- The Hodge–Riemann relations in degree `0` for the class of `I ↦ |I| |E \ I|` and the degree
map `chowDegree`: `deg (a ℓ^r a) > 0` for nonzero `a ∈ A⁰(M)_ℝ` with `ℓ^{r+1} a = 0`. -/
example {α : Type*} (M : _root_.Matroid α) [M.Finite] [M.Loopless] (r : ℕ)
    (hr : M.eRank = r + 1) (a : ChowRing M) (ha : a ∈ gradedPiece M 0) (ha0 : a ≠ 0)
    (hker : ellClass M (fun I => (I.ncard : ℝ) * ((M.E \ I).ncard : ℝ)) *
      (ellClass M (fun I => (I.ncard : ℝ) * ((M.E \ I).ncard : ℝ)) ^ (r - 2 * 0) * a) = 0) :
    0 < (-1 : ℝ) ^ 0 * chowDegree M hr
      (a * (ellClass M (fun I => (I.ncard : ℝ) * ((M.E \ I).ncard : ℝ)) ^ (r - 2 * 0) * a)) :=
  hodgeRiemann M r hr _ (chowDegree_isDegreeMap M hr) _
    (isStrictlySubmodular_ncard_mul_ncard_diff M) 0 (by omega) a ha ha0 hker

end MathlibExt.Combinatorics.MatroidHodgeTheoryWanted.HodgeTheoryTest
