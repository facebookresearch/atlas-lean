/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BaseChangeOver

/-!
# Tests for base change of sections and of morphisms over a scheme
-/

@[expose] public section

open AlgebraicGeometry

#check @baseChangeSection
#check @baseChangeSection_fst
#check @baseChangeSection_snd
#check @baseChangeMap
#check @baseChangeMap_fst
#check @baseChangeMap_snd
#check @baseChangeMap_id
#check @baseChangeMap_comp
