/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourteenthFermatNumberMarkedDivisorOrder

open MetaMathlibExt

example : ¬(Nat.fermatNumber 14).Prime := fourteenth_fermat_number_marked_divisor_order.2.2.2.1
