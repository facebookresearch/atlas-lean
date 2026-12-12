/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.FiniteDictionaryResidualInventory
public meta import CSLibExt.Computability.Automata.FiniteDictionaryResidualInventory

open DictionaryResidual
#guard rest {[true,false],[false,false]} [true] == {([false] : List Bool)}
#guard (live {[true,false],[false,false]}).card == 3
#guard rest {[true]} [false] == ∅
