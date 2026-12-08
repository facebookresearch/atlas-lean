/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.PACLearning.GraphDimension
public import CSLibExt.MachineLearning.PACLearning.Growth
public import MathlibExt.Combinatorics.SetFamily.VCDim
public import Mathlib.Data.ENat.Lattice

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PACLearning.GraphDimensionWanted

open scoped Classical in
/-- The extended binary VC dimension is the supremum of the ordinary finite VC dimensions
of all sample traces. Thus unbounded dimensions have value `⊤`, rather than a natural number. -/
noncomputable def extendedVCDim {X : Type*} (C : Set (X → Bool)) : ℕ∞ :=
  ⨆ W : Finset X, ((traceFamily C W).vcDim : ℕ∞)

open scoped Classical in
/-- **Graph dimension and VC dimension.** For any class `C` of functions `X → β`, its
graph dimension `graphDim` equals the extended VC dimension of its Boolean graph classifiers
`(x, y) ↦ decide (c x = y)`. For Boolean labels, graph dimension equals the extended
ordinary binary VC dimension. Both dimensions include infinity; no finiteness or
nonemptiness condition is imposed on the types or classes. This is the trace-`vcDim`
presentation of the characterisations proved for `graphDim` in the PAC-learning library.

Sources: B. K. Natarajan, *On Learning Sets and Functions*, Machine Learning (1989);
S. Ben-David, N. Cesa-Bianchi, D. Haussler and P. M. Long, *Characterizations of Learnability
for Classes of {0, ..., n}-Valued Functions*, Journal of Computer and System Sciences (1995). -/
theorem_wanted graphDimension {X β : Type*} (C : Set (X → β)) :
    graphDim C = extendedVCDim ((fun c (p : X × β) => decide (c p.1 = p.2)) '' C) ∧
      ∀ D : Set (X → Bool), graphDim D = extendedVCDim D

end Cslib.MachineLearning.PACLearning.GraphDimensionWanted
