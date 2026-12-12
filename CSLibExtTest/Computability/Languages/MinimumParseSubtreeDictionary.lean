/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.MinimumParseSubtreeDictionary
public meta import CSLibExt.Computability.Languages.MinimumParseSubtreeDictionary

open ParseDict
#guard (parts (.fork (.tip true) (.tip true))).card == 2
#guard (parts (.fork (.tip false) (.tip true))).card == 3
