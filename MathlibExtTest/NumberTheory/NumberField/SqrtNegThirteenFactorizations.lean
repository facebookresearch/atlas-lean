/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.SqrtNegThirteenFactorizations

#print axioms Zsqrtd.neg_thirteen_two_products

example : Irreducible (7 : Zsqrtd (-13)) := Zsqrtd.neg_thirteen_two_products.2.2.1
