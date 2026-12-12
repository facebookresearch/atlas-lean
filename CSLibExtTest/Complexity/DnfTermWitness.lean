/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.DnfTermWitness
public meta import CSLibExt.Complexity.DnfTermWitness

open TermWitness
#guard search [[(3,true),(3,false)],[(1,false),(2,true)]] == some [(1,false),(2,true)]
#guard search [[(1,false),(1,true)]] == none
#guard search [] == none
#guard search [[],[(0,true)]] == some []
#guard assign [(1,false),(2,true),(2,true)] 2
#guard !(assign [(1,false),(2,true)] 7)
