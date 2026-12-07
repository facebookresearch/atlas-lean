/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Bridges
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Coop.Composition
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Hom.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Hom.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Hom.CoopIso
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport

/-!
# Pseudofunctor duality umbrella

Public re-export of the split implementation modules under
`Pseudofunctor.Duality.*` and `Pseudofunctor.Equivalence.*`. Downstream
tricategory duality imports this umbrella to access `Pseudofunctor.co`,
`coop`, `StrongTrans.co`, `coop`, `Hom.co`, `coop`, supporting bridges
for duality coherence, and equivalence-transport lemmas.

This umbrella re-exports `Basic`, `Bridges`, `Co`, `Coop`, the strong
transformation and equivalence duality modules, and `Equivalence.Transport`
listed in the import block. Equivalence transport (`Transport.lean`) is now
included so the documented re-export is truthful.

## Main declarations

* `Pseudofunctor.co` – 2-cell dual of pseudofunctors
* `Pseudofunctor.coop` – 1- and 2-cell dual of pseudofunctors
* `Pseudofunctor.StrongTrans.co` – dual on strong transformations, direction preserved
* `Pseudofunctor.StrongTrans.coop` – dual on strong transformations, direction reversed
* `Pseudofunctor.StrongTrans.Hom.co` – dual on modifications, direction reversed
* `Pseudofunctor.StrongTrans.Hom.coop` – dual on modifications, direction reversed
* `Pseudofunctor.equivalenceCo` – `co` dual of a pseudofunctor equivalence
* `Pseudofunctor.equivalenceCoop` – `coop` dual of a pseudofunctor equivalence
* `Bicategory.Equivalence.appEquiv` – pointwise equivalence from pseudofunctor equivalence
* `Bicategory.Equivalence.symm'` – symmetry for bicategorical equivalences
* `Equivalence.Transport` – transport/rebase of equivalences along definitional equalities
  (`transport_*`, `rebase_*`)
-/

@[expose] public section

end
