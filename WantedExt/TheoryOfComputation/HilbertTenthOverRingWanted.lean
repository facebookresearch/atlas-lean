/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.HilbertTenthOverRing
public import CSLibExt.TheoryOfComputation.HilbertTenthOverRingHilbertTenthDecidableAlgebraicCongr
public import CSLibExt.TheoryOfComputation.HilbertTenthOverRingHilbertTenthDecidableCongr

/-!
# Hilbert's tenth problem over a ring does not depend on the coding

The notions are in `CSLibExt.Computability.Decidability.HilbertTenthOverRing`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.HilbertTenthOverRingWanted

open Cslib.Decidability.HilbertTenth

end Cslib.HilbertTenthOverRingWanted
