/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.Amortized.Framework
public import CSLibExt.Algorithms.Lean.DataStructures.Amortized.Unary
public import CSLibExt.Algorithms.Lean.DataStructures.Amortized.LogLemmas
public import CSLibExt.Algorithms.Lean.DataStructures.Amortized.Examples
public import CSLibExt.Algorithms.Lean.DataStructures.Amortized.ExamplesTablesQueues

/-!
# Amortized analysis

Generic potential-method frameworks and data-structure instances:
the rose-tree framework (`Amortized.Framework`), the unary sequence
framework (`Amortized.Unary`), logarithm lemmas
(`Amortized.LogLemmas`), and binary-counter, multipop,
dynamic-table, and queue instances (`Amortized.Examples`,
`Amortized.ExamplesTablesQueues`). The skew-heap instantiation is in
`SkewHeap.Amortized`.

References: T. Nipkow, "Amortized Complexity", Archive of Formal
Proofs (2014, BSD), as cited in each submodule; T. Nipkow (ed.),
*Functional Data Structures and Algorithms: A Proof Assistant
Approach*, ACM Books, 2025, Chapter 19, for a textbook treatment.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace Amortized


end Amortized

end Cslib.Algorithms.Lean
