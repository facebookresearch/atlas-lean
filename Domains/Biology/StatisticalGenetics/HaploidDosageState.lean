/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

/-! # Hidden states of the haploid dosage IBD model -/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted

/-- `none` is state 0. States 1–4 are respectively `some (true, true)`,
`some (true, false)`, `some (false, true)`, `some (false, false)`;
`true` selects haplotype A and `false` selects B in each individual. -/
abbrev State := Option (Bool × Bool)

end WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted
