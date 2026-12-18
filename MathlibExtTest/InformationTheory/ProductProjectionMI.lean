/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ProductProjectionMI

open MeasureTheory InformationTheory
open scoped ENNReal

-- With one reference fixed at the true marginal, finite-valued equality pins down the other one.
example (p : ProbabilityMeasure (Bool × Bool)) (a b : ProbabilityMeasure Bool)
    (hfin : ENNReal.ofReal (Real.log 2) * measureMutualInformation p ≠ ⊤)
    (he : klDiv (p : Measure (Bool × Bool)) ((a : Measure Bool).prod b) =
      ENNReal.ofReal (Real.log 2) * measureMutualInformation p) :
    (p : Measure (Bool × Bool)).map Prod.snd = (b : Measure Bool) :=
  (((mutualInformation_product_projection p).2 hfin a b).mp he).2
