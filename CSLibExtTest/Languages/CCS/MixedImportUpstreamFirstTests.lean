/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Languages.CCS.Semantics
public import CSLibExt.Languages.CCS.Choice

@[expose] public section

namespace CslibTest.Languages.CCS.MixedImportUpstreamFirst

inductive LocalAction where
  | receive
  deriving DecidableEq

inductive UpstreamName where
  | channel
  deriving DecidableEq

inductive UpstreamConstant where
  | client
  deriving DecidableEq

def localProcess : Cslib.CCS.Local.Process LocalAction :=
  Cslib.CCS.Local.Process.prefix .receive Cslib.CCS.Local.Process.nil

example : Cslib.CCS.Local.Process.Step localProcess .receive .nil := by
  exact .prefix _ _

def upstreamBody : Cslib.CCS.Process UpstreamName UpstreamConstant :=
  Cslib.CCS.Process.pre (.coname .channel) .nil

def upstreamDefs : UpstreamConstant → Option (Cslib.CCS.Process UpstreamName UpstreamConstant)
  | .client => some upstreamBody

def upstreamProcess : Cslib.CCS.Process UpstreamName UpstreamConstant :=
  Cslib.CCS.Process.const .client

example : Cslib.CCS.Tr (defs := upstreamDefs) upstreamProcess (.coname .channel) .nil := by
  exact .const rfl .pre

end CslibTest.Languages.CCS.MixedImportUpstreamFirst
