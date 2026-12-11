/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.BalancedAvoidance
public meta import CSLibExt.Computability.Languages.ContextFree.BalancedAvoidance

open BalancedAvoidance
#guard monitor.eval [] == 0
#guard monitor.eval [false,true,true,false] == 7
#guard monitor.eval [true,true,false,false] == 7
#guard monitor.eval [true,true,false,true] == 2
#guard monitor.eval [false,true,false,true] == 2
#guard monitor.eval [true,true,true,false,false,true] == 7
