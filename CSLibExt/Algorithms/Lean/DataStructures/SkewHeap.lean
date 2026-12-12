/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SkewHeap.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.SkewHeap.PriorityQueue
public import CSLibExt.Algorithms.Lean.DataStructures.SkewHeap.Amortized

/-!
# Skew heaps

Skew heaps are mergeable priority queues whose merge swaps the
children at every node on the merge path. Import the submodules
separately when only one API is needed: `SkewHeap.Basic` (carrier,
merge, and operations), `SkewHeap.PriorityQueue` (abstract
priority-queue structures and correctness), and
`SkewHeap.Amortized` (potential, logarithmic amortized bounds, and
exact-length linear-height insertion witnesses).

References: T. Nipkow, "Skew Heap" and "Amortized Complexity",
Archive of Formal Proofs (2014, BSD), as cited in each submodule;
T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof
Assistant Approach*, ACM Books, 2025, §14.1 and Chapter 22, for a
textbook treatment.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace SkewHeap


end SkewHeap

end Cslib.Algorithms.Lean
