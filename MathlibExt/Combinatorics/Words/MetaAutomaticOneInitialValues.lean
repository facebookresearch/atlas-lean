/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.MetaAutomaticOne

/-!
# Initial values of the first meta-automatic sequence

## References

* John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of Integer Sequences
  29 (2026), Article 26.4.1, pp. 1–23, Definition 9 (p. 8).
-/

namespace MetaMathlibExt

/-- **Initial values of $\mathcal{M}_1$.** The first meta-automatic sequence takes the values
$0$ and $1$ at indices $0$ and $1$, respectively. -/
public theorem metaAutomaticOne_initial_values :
    metaAutomaticOne 0 = false ∧ metaAutomaticOne 1 = true := by
  simp [metaAutomaticOne]

end MetaMathlibExt
