/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.ProtocolActiveMassCost
public meta import MathlibExt.Computability.CommunicationComplexity.ProtocolActiveMassCost

open ActiveMass MathlibExt.Computability.CommunicationComplexity
private def proto : Protocol Bool Bool :=
  .alice id (.output true) (.bob id (.output false) (.output true))
private def samp := [((true,false),3),((false,true),2)]
#guard debit 1 proto samp == 5
#guard debit 2 proto samp == 8
#guard debit 0 proto samp == 0
