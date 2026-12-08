/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Shared Morse-theory API

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This neutral helper module is shared by the Morse inequalities and weak Morse inequality wanted entries. The definitions are the trusted (non-hole) helpers from leanprover/lean-eval at commit 38361be884302c7edce1908c4aef8296eb2cb27e, distributed under the Apache License, Version 2.0; unchanged apart from the namespace.
-/
module

public import Mathlib
public import MathlibExt.Geometry.MorseTheorySharedDefs

@[expose] public section

namespace MathlibExt.Geometry.MorseTheoryShared

open scoped ContDiff

end MathlibExt.Geometry.MorseTheoryShared
