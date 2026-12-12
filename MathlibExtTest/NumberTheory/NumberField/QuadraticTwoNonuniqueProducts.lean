/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.QuadraticTwoNonuniqueProducts

#print axioms Zsqrtd.neg_thirteen_two_products
#print axioms Zsqrtd.ten_two_products

example : Irreducible (3 : Zsqrtd 10) := Zsqrtd.ten_two_products.2.2.1
