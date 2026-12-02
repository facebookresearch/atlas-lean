/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Hamilton's force of selection on age-specific survival and fecundity

Discrete ages `x = 1, …, N`, survivorship `l_x = ∏_{a < x} p_a` from age-specific survival
probabilities `p_a > 0`, fecundities `m_x ≥ 0` (some positive), and intrinsic rate `r`, the
unique real root of `∑_x e^{-rx} l_x m_x = 1`. With the generation time
`T = ∑_x x e^{-rx} l_x m_x`, Hamilton (1966) showed
`∂r/∂ ln p_a = (∑_{x = a+1}^N e^{-rx} l_x m_x) / T` and `∂r/∂m_a = e^{-ra} l_a / T`. The
survival indicator equals `1/T` at every age before first reproduction, never increases with
age, and drops from age `a` to `a + 1` exactly when `m_{a+1} > 0`. The maximum age `N` is
finite, as in Hamilton's life tables.

Sources: W. D. Hamilton, "The moulding of senescence by natural selection", J. Theor. Biol. 12
(1966) 12–45, eq. (8); A. Baudisch, "Hamilton's indicators of the force of selection", Proc.
Natl. Acad. Sci. USA 102 (2005) 8263–8268, eqs. (4a) and (9); J. H. Jones, "Notes on Hamilton
(1966)", Stanford lecture notes.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Domains.Biology.Ecology.HamiltonFecunditySensitivity
public import Domains.Biology.Ecology.HamiltonForceOfSelection

@[expose] public section

namespace WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted

open Finset Filter Topology Real
open Domains.Biology.Ecology.HamiltonFecunditySensitivity
open Domains.Biology.Ecology.HamiltonForceOfSelection








end WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted
