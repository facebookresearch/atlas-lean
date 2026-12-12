/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TernaryConfusionCapacity

open Real

-- When half the inputs are confusion symbols, the largest mutual information is half a bit.
example := (InformationTheory.ternary_confusion_capacity.1 (1/2) (by constructor <;> norm_num)).2
