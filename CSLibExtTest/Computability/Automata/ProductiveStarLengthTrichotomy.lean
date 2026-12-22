/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.ProductiveStarLengthTrichotomy
public meta import CSLibExt.Computability.Automata.ProductiveStarLengthTrichotomy

open RegexExtent RegularExpression
#guard classify (.comp .zero (.star (.char true))) == .dead
#guard classify (.star (.epsilon : RegularExpression Bool)) == .top []
#guard classify (.comp (.char true) (.star (.char false))) == .ray [true] [false] []
