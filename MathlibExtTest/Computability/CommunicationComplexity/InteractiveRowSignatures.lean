/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.InteractiveRowSignatures
public meta import MathlibExt.Computability.CommunicationComplexity.InteractiveRowSignatures

open RowSignature MathlibExt.Computability.CommunicationComplexity
private def p : Protocol Bool Bool := .bob id (.alice id (.output false) (.output true)) (.output true)
#guard signature p false == [false]
#guard slots p == 1
#guard p.eval false true
