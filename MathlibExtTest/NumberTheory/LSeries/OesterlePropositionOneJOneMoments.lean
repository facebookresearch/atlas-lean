/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.LSeries.OesterlePropositionOneJOneMoments

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterlePropositionOneJOneMoments`. -/

namespace OesterlePropositionOneJOneMomentsTest

open MetaMathlibExt.OesterlePropositionOneJOne

#check @moment
#check @poly_le
#check @B_eq

/-- The zeroth moment of the Γ measure is `1`. -/
example : m 0 = 1 := m_values.1

end OesterlePropositionOneJOneMomentsTest
