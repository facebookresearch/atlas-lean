/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.HeterogeneousPortItinerary
public meta import CSLibExt.Computability.Complexity.HeterogeneousPortItinerary

open PortItinerary
private def g := Equiv.prodComm Bool Bool
#guard (travel false [(g,true),(Equiv.refl _,false)]).1
#guard ((travel false [(g,true),(Equiv.refl _,false)]).2.map Prod.snd) == [false,false]
example := counts g (Equiv.refl _) false true
