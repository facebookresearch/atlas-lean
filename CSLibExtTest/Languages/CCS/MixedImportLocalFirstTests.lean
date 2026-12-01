/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.CCS.Choice
public import Cslib.Languages.CCS.Semantics

@[expose] public section

namespace CslibTest.Languages.CCS.MixedImportLocalFirst

inductive LocalAction where
  | send
  deriving DecidableEq

inductive UpstreamName where
  | channel
  deriving DecidableEq

inductive UpstreamConstant where
  | server
  deriving DecidableEq

def localProcess : Cslib.CCS.Local.Process LocalAction :=
  Cslib.CCS.Local.Process.prefix .send Cslib.CCS.Local.Process.nil

example : Cslib.CCS.Local.Process.Step localProcess .send .nil := by
  exact .prefix _ _

def upstreamBody : Cslib.CCS.Process UpstreamName UpstreamConstant :=
  Cslib.CCS.Process.pre (.name .channel) .nil

def upstreamDefs : UpstreamConstant → Option (Cslib.CCS.Process UpstreamName UpstreamConstant)
  | .server => some upstreamBody

def upstreamProcess : Cslib.CCS.Process UpstreamName UpstreamConstant :=
  Cslib.CCS.Process.const .server

example : Cslib.CCS.Tr (defs := upstreamDefs) upstreamProcess (.name .channel) .nil := by
  exact .const rfl .pre

end CslibTest.Languages.CCS.MixedImportLocalFirst
