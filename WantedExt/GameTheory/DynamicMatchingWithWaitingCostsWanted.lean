/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace WantedExt.GameTheory

open BigOperators

structure Queue where
  sH : ℕ
  sL : ℕ
  sh : ℕ
  sl : ℕ
deriving DecidableEq, Repr

structure MatchProfile where
  mHh : ℕ
  mHl : ℕ
  mLh : ℕ
  mLl : ℕ
deriving DecidableEq, Repr

abbrev Arrival := Bool × Bool

abbrev Mechanism := List Arrival → MatchProfile

def Feasible (s : Queue) (m : MatchProfile) : Prop :=
  m.mHh + m.mHl ≤ s.sH ∧ m.mLh + m.mLl ≤ s.sL ∧
    m.mHh + m.mLh ≤ s.sh ∧ m.mHl + m.mLl ≤ s.sl

instance (s : Queue) (m : MatchProfile) : Decidable (Feasible s m) := by
  unfold Feasible
  infer_instance

def leftover (s : Queue) (m : MatchProfile) : Queue :=
  ⟨s.sH - m.mHh - m.mHl, s.sL - m.mLh - m.mLl,
   s.sh - m.mHh - m.mLh, s.sl - m.mHl - m.mLl⟩

def zeroQueue : Queue := ⟨0, 0, 0, 0⟩

def addArrival (k : Queue) (a : Arrival) : Queue :=
  ⟨k.sH + (if a.1 then 1 else 0), k.sL + (if a.1 then 0 else 1),
   k.sh + (if a.2 then 1 else 0), k.sl + (if a.2 then 0 else 1)⟩

def pairSurplus (Usq : Bool → Bool → ℝ) (Urd : Bool → Bool → ℝ)
    (x y : Bool) : ℝ := Usq x y + Urd y x

noncomputable def welfare (Usq : Bool → Bool → ℝ) (Urd : Bool → Bool → ℝ)
    (c : ℝ) (s : Queue) (m : MatchProfile) : EReal :=
  if Feasible s m then
    let k := leftover s m
    ((m.mHh : ℝ) * pairSurplus Usq Urd true true +
     (m.mHl : ℝ) * pairSurplus Usq Urd true false +
     (m.mLh : ℝ) * pairSurplus Usq Urd false true +
     (m.mLl : ℝ) * pairSurplus Usq Urd false false -
     c * ((k.sH + k.sL + k.sh + k.sl : ℕ) : ℝ) : ℝ)
  else ⊥

def arrivalProb (p : ℝ) (a : Arrival) : ℝ :=
  (if a.1 then p else 1 - p) * (if a.2 then p else 1 - p)

def pathProb (p : ℝ) (T : ℕ) (as : Fin T → Arrival) : ℝ :=
  ∏ t, arrivalProb p (as t)

noncomputable def stepWelfare (Usq : Bool → Bool → ℝ) (Urd : Bool → Bool → ℝ)
    (c : ℝ) (μ : Mechanism) (st : Queue × List Arrival × EReal)
    (a : Arrival) : Queue × List Arrival × EReal :=
  let (k, pref, acc) := st
  let s := addArrival k a
  let pref' := pref ++ [a]
  let m := μ pref'
  let k' := leftover s m
  let w := welfare Usq Urd c s m
  (k', pref', acc + w)

noncomputable def pathSum (Usq : Bool → Bool → ℝ) (Urd : Bool → Bool → ℝ)
    (c : ℝ) (μ : Mechanism) (T : ℕ) (as : Fin T → Arrival) : EReal :=
  (List.foldl (stepWelfare Usq Urd c μ) (zeroQueue, [], 0) (List.ofFn as)).2.2

noncomputable def expectedSum (p : ℝ) (Usq : Bool → Bool → ℝ)
    (Urd : Bool → Bool → ℝ) (c : ℝ) (μ : Mechanism) (T : ℕ) : EReal :=
  ∑ as : Fin T → Arrival, (pathProb p T as : EReal) * pathSum Usq Urd c μ T as

noncomputable def avgWelfare (p : ℝ) (Usq : Bool → Bool → ℝ)
    (Urd : Bool → Bool → ℝ) (c : ℝ) (μ : Mechanism) (T : ℕ) : EReal :=
  ((1 / (T : ℝ) : ℝ) : EReal) * expectedSum p Usq Urd c μ T

noncomputable def averageWelfare (p : ℝ) (Usq : Bool → Bool → ℝ)
    (Urd : Bool → Bool → ℝ) (c : ℝ) (μ : Mechanism) : EReal :=
  Filter.liminf (fun T : ℕ => avgWelfare p Usq Urd c μ T) Filter.atTop

def isOptimal (p : ℝ) (Usq : Bool → Bool → ℝ) (Urd : Bool → Bool → ℝ)
    (c : ℝ) (μstar : Mechanism) : Prop :=
  ∀ μ, averageWelfare p Usq Urd c μ ≤ averageWelfare p Usq Urd c μstar

/-- **Dynamic matching with waiting costs and average welfare.** Each period one square
and one round arrive; `true` encodes `H`/`h` and `false` encodes `L`/`l`, with each side
`H`/`h` with probability `p`, independently across sides and periods. Individual match
surpluses are `Usq` (squares) and `Urd` (rounds); pair surplus is
`pairSurplus x y = Usq x y + Urd y x`. Monotonicity (`H`/`L` prefer `h` to `l`;
`h`/`l` prefer `H` to `L`), supermodularity
(`U_Hh + U_Ll - U_Hl - U_Lh > 0`) and positive waiting cost `c` hold. Queues
`⟨sH, sL, sh, sl⟩` count waiting agents by type; a match profile
`⟨mHh, mHl, mLh, mLl⟩` is feasible when `mHh + mHl ≤ sH`, `mLh + mLl ≤ sL`,
`mHh + mLh ≤ sh` and `mHl + mLl ≤ sl`. Leftovers are
`k_x = s_x - m_xh - m_xl` and `k_y = s_y - m_Hy - m_Ly`; the next queue is
`s^{t+1} = k^t + arrivals` from `k^0 = 0`, and the mechanism sees the current
period's arrivals before choosing `m^t = μ(arrivals of periods 1..t)`. Unmatched
agents wait (paying `c` per period) and leave only by matching. Period welfare is
`w(s, m) = Σ m_xy * (Usq x y + Urd y x) - c * Σ k_z` when feasible, and `⊥`
otherwise. A mechanism maps arrival histories to match profiles; its average welfare is
`v(μ) = liminf_T (1/T) * Σ_{paths of length T} (∏_t P(a_t)) * Σ_t w(s^t, m^t)`,
with `P(a) = p` or `1 - p` on each side independently, and `μ*` is optimal when
`v(μ) ≤ v(μ*)` for all `μ`. The bounds `0 ≤ p ≤ 1` and independence are the source's
probability conventions.

Source: Mariagiovanna Baccara, SangMok Lee and Leeat Yariv, "Optimal dynamic matching",
Theoretical Economics 15 (2020), 1221–1278, Section 2 and Section 3.1,
https://doi.org/10.3982/TE3740 -/
public def_wanted dynamicMatchingWithWaitingCosts (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Usq : Bool → Bool → ℝ) (Urd : Bool → Bool → ℝ)
    (hH : Usq true true > Usq true false)
    (hL : Usq false true > Usq false false)
    (hh : Urd true true > Urd true false)
    (hl : Urd false true > Urd false false)
    (c : ℝ) (hc : 0 < c)
    (hsuper : pairSurplus Usq Urd true true + pairSurplus Usq Urd false false -
      pairSurplus Usq Urd true false - pairSurplus Usq Urd false true > 0) :
    { feasible : Queue → MatchProfile → Prop //
      ∀ s m, feasible s m ↔ Feasible s m } ×
    { welfareFn : Queue → MatchProfile → EReal //
      ∀ s m, welfareFn s m = welfare Usq Urd c s m } ×
    { avgWelf : Mechanism → EReal //
      ∀ μ, avgWelf μ = averageWelfare p Usq Urd c μ } ×
    { isOpt : Mechanism → Prop //
      ∀ μstar, isOpt μstar ↔ ∀ μ,
        averageWelfare p Usq Urd c μ ≤ averageWelfare p Usq Urd c μstar }

end WantedExt.GameTheory
