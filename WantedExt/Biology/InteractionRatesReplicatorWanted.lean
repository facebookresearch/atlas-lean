/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Domains.Biology.InteractionRatesReplicator

/-!
# Replicator dynamics with density-dependent recruitment

Interaction-rate rescaling, frequency and size equations, and fixed-frequency density attraction.

This module re-exports the proved statement, and the definitions that moved with it, from
`Domains.Biology.InteractionRatesReplicator`, along with its other imports
`Batteries.Util.ProofWanted` and `Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos`.
-/
