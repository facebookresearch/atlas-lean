/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.IsingModel.Onsager.DisorderLine

/-!
# Diagnostics for periodic Ising disorder lines

The initial draft exposes the actual Gibbs and seam definitions. Physics examples and
axiom diagnostics accompany the completed proofs.
-/

open StatMech.Onsager.SquareLattice.DisorderLine

#check disorderObservable
#check gibbsExpectation
#check flipCouplings
#check cut
