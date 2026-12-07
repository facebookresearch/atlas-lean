/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

/-
Completed Apache source port from TauCeti, commit 62bbc0596dc3539d488232e4e924a338548ea0a9.
Original copyright and authors are retained; module/namespace paths are adapted for Atlas.
Source: https://github.com/TauCetiProject/TauCeti/blob/62bbc0596dc3539d488232e4e924a338548ea0a9/TauCeti/CategoryTheory/Monoidal/Mod/InternalHom.lean
License: https://github.com/TauCetiProject/TauCeti/blob/62bbc0596dc3539d488232e4e924a338548ea0a9/LICENSE
-/

public import MathlibExt.CategoryTheory.Monoidal.Mod.TensorHom
public import MathlibExt.CategoryTheory.Monoidal.Mod.InternalHomFromSource

/-!
# Compatibility import for module internal Homs

The unbraided tensor–Hom adjunction is provided by `Mod.TensorHom`. The internal Hom
with the source scalar action is `Mod.internalHomFromSource`; its one-argument
`Mod.internalHom` and source-action evaluation names remain compatibility forwards.
The target-action equalizer is a distinct construction and is not identified here.
-/
