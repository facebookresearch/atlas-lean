/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemesExistence

/-!
# Principal type schemes under an unchanged context

This module re-exports `Cslib.HindleyMilner.exists_isPrincipalScheme`, the second corollary of
Damas and Milner's completeness theorem: an expression with a type scheme in `Γ` has a principal
type scheme in `Γ` itself.
-/
