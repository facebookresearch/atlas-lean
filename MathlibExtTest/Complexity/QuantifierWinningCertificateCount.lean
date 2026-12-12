/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.QuantifierWinningCertificateCount
public meta import MathlibExt.Complexity.QuantifierWinningCertificateCount

open QuantifiedCert
#guard tally true (.node false (.node true (.leaf true) (.leaf true)) (.leaf true)) == 2
#guard tally false (.node false (.leaf false) (.leaf false)) == 2
#guard truth (.node true (.leaf false) (.leaf false)) == false
