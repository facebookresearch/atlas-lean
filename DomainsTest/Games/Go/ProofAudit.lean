/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Protocol
public import Domains.Games.Go.PureEyeLeaf
public import Domains.Games.Go.TwoEyes
public import Domains.Games.Go.GoSemantics

/-! Compiled provenance diagnostics for the public Go model and strategy path. -/

#print axioms Go.Board.mem_component_iff
#print axioms Go.Board.flood_fixed
#print axioms Go.Board.mem_territory_iff_reachable
#print axioms Go.State.exempt_pass_legal
#print axioms Go.ProtocolState.finished_rejects_actions
#print axioms Go.GameSpec.Follows.sound
#print axioms Go.GameSpec.Certificate.has_realization
#print axioms Go.Board.chain_survives_opponent_capture
#print axioms Go.TwoEyes.seed_survives_capture
#print axioms Go.State.sanko_step_rank_lt
#print axioms Go.State.sanko_no_infinite
#print axioms Go.PureEyeFamily.protected_survives_opponent_capture
#print axioms Go.PureEyeFamily.holds_after_owner_capture
#print axioms Go.PureEyeFamily.holds_after_opponent_capture
#print axioms Go.PureEyeFamily.cleared_score_wins
#print axioms Go.PureEyeFamily.certificate
#print axioms Go.PureEyeLeaf.Witness.validate_correct
#print axioms Go.PureEyeLeaf.check_sound

#print axioms Go.Rules.areaPskNoSuicide
