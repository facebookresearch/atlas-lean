/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted

/-! # Nuclide notation and nucleon bookkeeping -/

namespace WantedExt.Physics

/-- The atomic number `Z` is the proton count and the neutron count `N` is a natural number,
including zero. For `Z > 0`, the mass number `A Z N = Z + N` counts all nucleons and is positive.
At fixed `Z`, distinct neutron counts give distinct mass numbers: isotopes of the same element
have the same proton count and different neutron counts. Carbon-12 and carbon-13 both have
`Z = 6`, with `N = 6` and `N = 7`, respectively.

In nuclide notation `{}^{A}_{Z}X`, `X` denotes the element identified by atomic number `Z`.
These counts describe nuclear composition, without specifying an excitation state. The natural
number `A` is a nucleon count, not a measured mass in atomic mass units. The bookkeeping does
not assert that every pair of counts is realized by an existing or stable nucleus.

Source: S. J. Ling, J. Sanny and W. Moebs, [*University Physics*, volume 3, §10.1][openstax],
OpenStax (2016), equations (10.1) and (10.2).

[openstax]: https://openstax.org/books/university-physics-volume-3/pages/10-1-properties-of-nuclei -/
public theorem_wanted nuclide_nucleon_bookkeeping :
    let A : Nat → Nat → Nat := fun Z N => Z + N
    (∀ Z N : Nat, 0 < Z → 0 < A Z N) ∧
      (∀ Z N₁ N₂ : Nat, 0 < Z → (N₁ ≠ N₂ ↔ A Z N₁ ≠ A Z N₂)) ∧
      A 6 6 = 12 ∧ A 6 7 = 13

end WantedExt.Physics
