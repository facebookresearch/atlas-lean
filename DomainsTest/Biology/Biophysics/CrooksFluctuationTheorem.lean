/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.CrooksFluctuationTheorem

/-!
# Tests for the Crooks model and the work relation

A two-state chain with the uniform initial law and identity transitions has total path weight
`1`, and the axioms of the work relation are printed.
-/

namespace DomainsTest.Biology.Biophysics.CrooksFluctuationTheorem

open WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted

#print axioms WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted.sum_pathProb
#print axioms WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted.work_relation

-- Two steps of the identity chain on `Bool` from the uniform law.
example : ∑ x : Path Bool 2,
    pathProb (fun _ => (1 : ℝ) / 2) (fun _ s s' => if s = s' then 1 else 0) x = 1 :=
  sum_pathProb (by norm_num) _ (fun _ s => by simp)

end DomainsTest.Biology.Biophysics.CrooksFluctuationTheorem
