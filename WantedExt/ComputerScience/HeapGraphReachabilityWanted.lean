/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.IMP.HeapGraph

namespace Cslib.IMP.HeapGraph

/-- **Heaps as graphs and reachability.** An abstract heap has a finite set of allocated cells,
a directed successor relation representing stored pointers, and a set of root cells, as in
`HeapGraph`. Construct the finite set containing exactly the cells reachable from some root
along successor edges. Reachability is `HeapGraph.Reachable`, which includes paths of length
zero. Finiteness of the reachable set follows from finiteness of the allocated cells; the
address type need not be finite, and the heap and root set may be empty.

Source: R. Jones, A. Hosking and E. Moss, *The Garbage Collection Handbook*, CRC Press, 2011,
§1.2 and Figure 1.3. -/
def_wanted reachableAllocatedCells {Addr : Type*} (H : HeapGraph Addr) :
    { reachable : Finset {a // a ∈ H.cells} // ∀ v, v ∈ reachable ↔ H.Reachable v }

end Cslib.IMP.HeapGraph
