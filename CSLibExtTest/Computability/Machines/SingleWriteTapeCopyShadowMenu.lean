/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.SingleWriteTapeCopyShadowMenu
public meta import CSLibExt.Computability.Machines.SingleWriteTapeCopyShadowMenu

open TapeShadow
#guard label (n:=2) (fun i => if i=0 then .inl 1 else .inl 0) 1 == 1
#guard label (n:=2) (fun i => if i=0 then .inl 1 else .inr 0) 1 == 0
