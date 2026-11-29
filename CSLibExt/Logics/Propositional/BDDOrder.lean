/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.BDD.Basic

/-!
# Ordering of reduced ordered binary decision diagrams

Recover the ordering hypothesis needed by BDD operations from an `IsROBDD` certificate.
-/

public section

set_option autoImplicit false

namespace Cslib.Logic.LegacyPL.BDD

/-- **Ordering of an ROBDD.** In a reduced ordered binary decision diagram, all variable
indices are at least zero and strictly increase along every path. -/
theorem IsROBDD.orderedFrom {t : BDD} (h : IsROBDD t) : OrderedFrom 0 t := h.1

end Cslib.Logic.LegacyPL.BDD
