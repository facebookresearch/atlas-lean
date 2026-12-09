/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.WithBot
public import Domains.Biology.SingleMarkerIBDLod

/-! # Single-marker IBD1 LOD scores with independent allele errors -/

@[expose] public section

namespace WantedExt.Biology.SingleMarkerIBDLodWanted

open MathlibExt.Biology.PopulationGenetics.HardyWeinberg

/-- For alleles `a`, `b`, `c` and `d`, `ibdAlleles p` gives the first individual the ordered allele
pair `(a, b)` and the second `(c, d)` with probability `p a * p b * p d` when `a = c`, and `0`
otherwise. -/
theorem ibdAlleles_apply (p : PMF Bool) (a b c d : Bool) :
    ibdAlleles p ((a, b), (c, d)) =
      if a = c then p a * p b * p d else 0 := by
  simp only [ibdAlleles, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type,
    Fintype.sum_bool, PMF.map_apply]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [offspring_apply, gamete_iidGenotype, mul_assoc]

end WantedExt.Biology.SingleMarkerIBDLodWanted
