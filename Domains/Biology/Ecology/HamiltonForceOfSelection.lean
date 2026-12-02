/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HamiltonFecunditySensitivity

/-!
# Hamilton's force of selection on survival

In a finite life table through age `N`, with positive survival factors at all ages,
nonnegative fecundity at all ages, and positive fecundity at some age in `1, …, N`,
let `r` solve the discrete Euler–Lotka equation. The survival indicator is the inverse
generation time before reproduction, never increases with age, and strictly decreases
from `a` to `a + 1` when `a + 1 ≤ N` and fecundity at `a + 1` is positive. The proof
splits the discounted fecundity tail at its first term.

## References

* W. D. Hamilton, *The moulding of senescence by natural selection*, Journal of Theoretical
  Biology 12 (1966), 12–45, Eq. (8). https://doi.org/10.1016/0022-5193(66)90184-6
* Annette Baudisch, *Hamilton's indicators of the force of selection*, Proceedings of the
  National Academy of Sciences 102 (2005), 8263–8268, Eq. (4a).
  https://doi.org/10.1073/pnas.0502155102
* James Holland Jones, *Notes on Hamilton (1966)*, Stanford lecture notes, p. 1.
  https://github.com/eehh-stanford/life_history_in_ten_papers/blob/master/Jones-Hamilton1966-notes.pdf
-/

@[expose] public section

namespace Domains.Biology.Ecology.HamiltonForceOfSelection

open Finset Real
open Domains.Biology.Ecology.HamiltonFecunditySensitivity

end Domains.Biology.Ecology.HamiltonForceOfSelection
