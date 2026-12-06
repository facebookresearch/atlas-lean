/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Shared model for comparing two random letter sequences

Definitions used by more than one `WantedExt` module on comparing two random letter sequences
(`LongestMatchShiftsWanted` and `AlignmentScorePhaseTransitionWanted`). As in Arratia and Waterman
(1985, 1994), the letters of both sequences are indexed from `1` and are independent and
identically distributed. Mathlib states such a hypothesis as separate `iIndepFun` and
`IdentDistrib` assumptions; `IIDLetters` bundles them for the letters the scores read, and assumes
nothing about the unused letters at index `0`.
-/
module

public import MathlibExt.Probability.FiniteWordMatchTail
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
