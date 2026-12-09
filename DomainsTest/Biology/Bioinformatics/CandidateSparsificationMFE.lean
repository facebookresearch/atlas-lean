/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.CandidateSparsificationMFE

/-!
# Tests of candidate starts at a fixed right endpoint

On `[0,4]` an optimal split at `2` is discarded on a tie. The split at `3` retains the same
energy and strictly beats leaving the last base unpaired, for both recursions. At the next
right endpoint neither list contains a start, so only the unpaired alternative remains.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.CandidateSparsificationMFE

open Cslib.Bioinformatics.RNA.SparseZuker
open Domains.Biology.Bioinformatics.CandidateSparsificationMFE

-- Closed energies by start and length: two nested intervals share the endpoint 4.
private def closed : ℕ → ℕ → WithTop ℤ
  | 0, 2 => -2
  | 2, 3 => -4
  | 3, 2 => -4
  | _, _ => ⊤

unseal extW fragWM in
example : wCandidateStarts closed 4 = {3} ∧ wmCandidateStarts closed 1 0 4 = {3} ∧
    extWp closed 2 3 = closed 2 3 ∧ fragWMp closed 1 0 2 3 = closed 2 3 + 1 ∧
    closed 2 3 + 1 < fragWM2 closed 1 0 2 3 := by
  decide +kernel

-- Both cuts attain -6 in the dense exterior table; the list keeps only the later one.
unseal extW fragWM in
example : extW closed 0 2 + closed 2 3 = -6 ∧ extW closed 0 3 + closed 3 2 = -6 ∧
    extWp closed 0 5 = -6 ∧ extW closed 0 4 = -2 := by
  decide +kernel

-- Both fragments pay the branch penalty, giving -4 rather than -6.
unseal extW fragWM in
example : fragWM closed 1 0 0 2 + (closed 2 3 + 1) = -4 ∧
    fragWM closed 1 0 0 3 + (closed 3 2 + 1) = -4 ∧
    fragWM2 closed 1 0 0 5 = -4 ∧ fragWM2 closed 1 0 0 4 = ⊤ := by
  decide +kernel

unseal extW fragWM in
example : wCandidateStarts closed 5 = ∅ ∧ wmCandidateStarts closed 1 2 5 = ∅ ∧
    extWp closed 0 6 = -6 ∧ fragWM2 closed 1 2 0 6 = -2 := by
  decide +kernel

-- Reuse the same lists at a different left endpoint. The candidate whose start is i is excluded.
unseal extW fragWM in
example : min (extW closed 3 (4 - 3)) (((wCandidateStarts closed 4).filter (3 < ·)).inf
    fun k => extW closed 3 (k - 3) + closed k (4 + 1 - k)) = 0 := by
  rw [wCandidateStarts_min closed 3 4 (by decide)]
  decide +kernel

unseal extW fragWM in
example : min (fragWM2 closed 1 0 4 (4 - 4) + 0)
    (((wmCandidateStarts closed 1 0 4).filter (4 < ·)).inf fun k =>
      fragWM closed 1 0 4 (k - 4) + (closed k (4 + 1 - k) + 1)) = ⊤ := by
  rw [wmCandidateStarts_min closed 1 0 4 4 le_rfl]
  decide +kernel

-- The replacement lemmas must return a later candidate here: neither fallback can attain the tie.
unseal extW fragWM in
example : ∃ e ∈ wCandidateStarts closed 4, 2 < e ∧
    extW closed 0 (e - 0) + closed e (4 + 1 - e) ≤ extW closed 0 2 + extW closed 2 3 := by
  have h := wSplit_replacement closed (i := 0) (k := 2) (j := 4) (by decide) (by decide)
    (by decide +kernel)
  exact h.resolve_left (by decide +kernel)

unseal extW fragWM in
example : ∃ e ∈ wmCandidateStarts closed 1 0 4, 2 < e ∧
    fragWM closed 1 0 0 (e - 0) + (closed e (4 + 1 - e) + 1) ≤
      fragWM closed 1 0 0 2 + fragWM closed 1 0 2 3 := by
  have h := wmSplit_replacement closed 1 0 (i := 0) (k := 2) (j := 4) (by decide) (by decide)
    (by decide +kernel)
  exact h.resolve_left (by decide +kernel)

end DomainsTest.Biology.Bioinformatics.CandidateSparsificationMFE
