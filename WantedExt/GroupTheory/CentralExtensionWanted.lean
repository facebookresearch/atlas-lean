/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralExtension

/-!
# Central extension (forwarding module)

`IsCentral` and `central_extension_abelian_kernel` are proved in
`MathlibExt.GroupTheory.CentralExtension`, with the same names. This module re-exports them so
that existing imports of `WantedExt.GroupTheory.CentralExtensionWanted` keep working.
-/
