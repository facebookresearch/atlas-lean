/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.OrdersNeg15Neg23

open BinaryQuadraticForm.FormClass

example [Fact (¬IsSquare (-23 : ℤ))] [Fact ((-23 : ℤ) % 4 = 0 ∨ (-23 : ℤ) % 4 = 1)] :
    orderOf (mk (D := (-23)) 2 1 3 (by decide) (by decide)) = 3 := class_orders_neg15_neg23.2.2
