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





/-- Survival probabilities with `p_a` multiplied by `e^u` (a shift of `ln p_a` by `u`). -/
noncomputable def scaleSurvival (p : ℕ → ℝ) (a : ℕ) (u : ℝ) : ℕ → ℝ :=
  Function.update p a (exp u * p a)

/-- **Hamilton's survival sensitivity** (Hamilton 1966, eq. (8)). With `p_x > 0` for every age
`x`, `m_x ≥ 0`, some `m_x > 0` for `1 ≤ x ≤ N`, and `r` a root of the Euler–Lotka equation, the
root `R(u)` of the equation after shifting `ln p_a` by `u` exists near `u = 0`, equals `r` at
`0`, and has derivative `(∑_{x=a+1}^N e^{-rx} l_x m_x) / T` there.

Sources: Hamilton (1966), eq. (8); Baudisch (2005), eq. (4a). -/
public theorem_wanted hasDerivAt_root_log_survival (N : ℕ) (p m : ℕ → ℝ)
    (hp : ∀ a, 0 < p a) (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ)
    (hr : lotkaSum N p m r = 1) (a : ℕ) :
    ∃ R : ℝ → ℝ, R 0 = r ∧ (∀ᶠ u in 𝓝 0, lotkaSum N (scaleSurvival p a u) m (R u) = 1) ∧
      HasDerivAt R (survivalIndicator N p m r a) 0



end WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted
