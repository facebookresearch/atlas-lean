/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DiagonalTranscriptColoring

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Protocol

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Protocol V V) (ok : P.Computes (fun x y => decide (G.Adj x y))) (h : P.depth ≤ 3) :
    G.Colorable 8 := SimpleGraph.Colorable.mono
      (Nat.pow_le_pow_right (by decide : 0 < 2) h) (diagonal_transcript_coloring G P ok).1
