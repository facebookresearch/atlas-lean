/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.PaletteWordBoundarySplice
public meta import MathlibExt.Combinatorics.Words.PaletteWordBoundarySplice

open PaletteSplice
private def t := Tpl.more ({true,false} : Finset Bool) false (.one {true})
#guard count t true == 0
#guard count t false == 1
#guard row t false == {[true]}
#guard count (Tpl.more ({true,false} : Finset Bool) true (.one {false})) false == 1
#guard count (Tpl.more ({true,false} : Finset Bool) true (.one ∅)) false == 0
